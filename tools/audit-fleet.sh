#!/bin/sh
# THE FLEET AUDIT (FEAT-14). The modules of our own fleet (lean/PEqualNP/<program>/, every program folder but Defs and
# Outside) have no recorded statement, so the checker never judges them; only the outside proofs that import one make
# the verifier replay it. This script runs the verifier's `audit` kind (lean/CheckLemma.lean: the kernel replay, the
# theorem named after its module, the axiom walk; no statement) on each statement module and says, per module, which
# axioms its theorem rests on. Anything outside propext, Classical.choice and Quot.sound, a `sorry`, a declaration the
# kernel refuses or a missing theorem is REJECTED. .github/workflows/fleet-audit.yml runs it on main in the locked
# sandbox; by hand:
#
#   tools/audit-fleet.sh statements               the statement modules, one name a line: lean/PEqualNP/<program>/L<n>*.lean
#   tools/audit-fleet.sh modules                  every module under lean/PEqualNP/ but the outside folder that does not
#                                                 reach an outside proof through its imports: what builds with the outside
#                                                 folder aside
#   tools/audit-fleet.sh outside-dependent        the modules of our own that do reach one (they build only with it present)
#   tools/audit-fleet.sh audit [-o <file.json>] [module...]
#                                                 the verifier's audit of each module named (default: every statement
#                                                 module). The modules and the verifier must be built first, from lean/:
#                                                   lake build checklemma $(../tools/audit-fleet.sh statements)
#                                                 or a few by name. One line a module on stdout:
#                                                   AUDIT pass <module> axioms [...]
#                                                   AUDIT rejected <module> <class> <the verifier's reason>
#                                                   AUDIT fault <module> <why it could not be audited>
#                                                 -o also writes them as JSON: {checker_version, commit, modules: [{module,
#                                                 result, class, axioms, detail}]}, for the catalogue.
#
# Environment (audit): AUDIT_LAKE, the lake command, split on spaces (default `lake`; the workflow passes lake-locked.sh,
# which runs the verifier as pnpverify); AUDIT_VERIFIER, the verifier binary (default lean/.lake/build/bin/checklemma);
# AUDIT_BATCH, modules a verifier run (default 60: each run loads the pinned library once); AUDIT_TIMEOUT, seconds a
# run (default 3600, where `timeout` exists).
# Exit: 0 every module passed; 1 a module was REJECTED (and none was a fault); 3 a fault or a wrong call.
# Nothing here writes into the tree; the list file each verifier run is handed is a temporary file.
set -u
here=$(cd "$(dirname "$0")" && pwd)
root=$(dirname "$here")
lean="$root/lean"
command -v python3 >/dev/null 2>&1 || { echo "audit-fleet: python3 is needed" >&2; exit 3; }

# graph <what>: statements | modules | outside-dependent, read from the files and their import lines (text only).
graph() {
  (cd "$lean" && python3 -I - "$1" <<'PY'
import os, re, sys
sys.setrecursionlimit(20000)
what = sys.argv[1]
mods = {}
for d, _, fs in os.walk("PEqualNP"):
    for f in fs:
        if f.endswith(".lean"):
            p = os.path.join(d, f)
            m = p[:-5].replace(os.sep, ".")
            if m.startswith("PEqualNP.Outside."):
                continue
            with open(p, encoding="utf-8", errors="replace") as h:
                mods[m] = [l.split()[1] for l in h if re.match(r"import \S", l)]
memo = {}
def reaches(m, path=()):
    if m == "PEqualNP.Outside" or m.startswith("PEqualNP.Outside."): return True
    if m in memo: return memo[m]
    if m not in mods or m in path: return False
    memo[m] = any(reaches(i, path + (m,)) for i in mods[m]); return memo[m]
STATEMENT = re.compile(r"PEqualNP\.(?!Defs\.|Outside\.)[A-Za-z0-9_]+\.L[0-9]+[A-Za-z0-9_]*")
if what == "statements":
    out = [m for m in mods if STATEMENT.fullmatch(m)]
elif what == "modules":
    out = [m for m in mods if not reaches(m)]
else:
    out = [m for m in mods if reaches(m)]
sys.stdout.buffer.write("".join(m + "\n" for m in sorted(out)).encode())
PY
  )
}

case "${1:-}" in
  statements|modules|outside-dependent) graph "$1"; exit $? ;;
  audit) shift ;;
  *) sed -n '2,31p' "$0" | sed 's/^# \{0,1\}//' >&2; exit 3 ;;
esac

json=""
if [ "${1:-}" = "-o" ]; then
  [ $# -ge 2 ] || { echo "audit-fleet: -o needs a file" >&2; exit 3; }
  json=$2; shift 2
fi
work=$(mktemp -d "${TMPDIR:-/tmp}/audit-fleet.XXXXXX") || exit 3
trap 'rm -rf "$work"' EXIT
if [ $# -eq 0 ]; then
  graph statements > "$work/modules" || exit 3
else
  for m in "$@"; do printf '%s\n' "$m"; done > "$work/modules"
fi
# Module names only: the name is passed to the verifier and printed.
if grep -Evqx '[A-Za-z][A-Za-z0-9_]*(\.[A-Za-z0-9_]+)*' "$work/modules"; then
  echo "audit-fleet: not a module name: $(grep -Evx '[A-Za-z][A-Za-z0-9_]*(\.[A-Za-z0-9_]+)*' "$work/modules" | head -n 1)" >&2; exit 3
fi
lake_cmd=${AUDIT_LAKE:-lake}
verifier=${AUDIT_VERIFIER:-}
if [ -z "$verifier" ]; then
  verifier="$lean/.lake/build/bin/checklemma"
  # Git Bash: lake is a Windows program and wants the Windows path of the .exe.
  if [ ! -e "$verifier" ] && [ -e "$verifier.exe" ]; then verifier="$(cd "$lean/.lake/build/bin" && pwd -W 2>/dev/null || pwd)/checklemma.exe"; fi
fi
[ -e "$verifier" ] || { echo "audit-fleet: no verifier at $verifier (lake build checklemma, in lean/)" >&2; exit 3; }
limit=${AUDIT_TIMEOUT:-3600}
case "$limit" in ''|*[!0-9]*) echo "audit-fleet: AUDIT_TIMEOUT must be a number of seconds" >&2; exit 3 ;; esac
batch=${AUDIT_BATCH:-60}
case "$batch" in ''|0|*[!0-9]*) echo "audit-fleet: AUDIT_BATCH must be a positive number" >&2; exit 3 ;; esac
tmo=""; if command -v timeout >/dev/null 2>&1; then tmo="timeout -k 30 $limit"; fi
# BATCHES: one verifier run reads the pinned library once and audits the module it is named and every module of its
# list file (lean/CheckLemma.lean, `audit`), so a module costs seconds instead of a library load each.
awk -v b="$batch" -v d="$work" '{ f = sprintf("%s/batch.%06d", d, int((NR - 1) / b)); print > f }' "$work/modules"

tab=$(printf '\t'); : > "$work/results.tsv"; worst=0
for chunk in "$work"/batch.*; do
  [ -f "$chunk" ] || continue
  first=$(head -n 1 "$chunk")
  rm -f "$work/list"; tail -n +2 "$chunk" > "$work/list"; chmod 0444 "$work/list"
  # shellcheck disable=SC2086 # the lake command and the timeout are command words, split on purpose
  (cd "$lean" && $tmo $lake_cmd env "$verifier" "$first" "$work/list" audit) > "$work/out" 2> "$work/err"
  c=$?
  tr -d '\r' < "$work/out" | tr "$tab" ' ' > "$work/lines"
  last=$(tail -n 1 "$work/lines" | cut -c1-2000)
  [ -n "$last" ] || last=$(tail -n 1 "$work/err" | tr -d '\r' | tr "$tab" ' ' | cut -c1-2000)
  while IFS= read -r m; do
    # The verifier's own line for this module, matched on the name as a whole field.
    line=$(awk -v m="$m" '($1 == "AUDIT" || $1 == "AUDIT-REJECTED") && $2 == m { print; exit } $1 == "AUDIT-FAULT" && $2 == m ":" { print; exit }' "$work/lines" | cut -c1-2000)
    case "$line" in
      "AUDIT $m axioms ["*)
        axs=$(printf '%s\n' "$line" | sed -n 's/^AUDIT [^ ]* axioms \(\[[^]]*\]\);.*/\1/p')
        echo "AUDIT pass $m axioms $axs"
        printf '%s\tpass\t\t%s\t\n' "$m" "$axs" >> "$work/results.tsv" ;;
      "AUDIT-REJECTED $m ("*)
        cls=$(printf '%s\n' "$line" | sed -n 's/^AUDIT-REJECTED [^ ]* (\([a-z-]*\)): .*/\1/p'); why=${line#*): }
        echo "AUDIT rejected $m $cls $why"
        printf '%s\trejected\t%s\t\t%s\n' "$m" "$cls" "$why" >> "$work/results.tsv"
        [ "$worst" -ge 1 ] || worst=1 ;;
      "AUDIT-FAULT $m: "*)
        why=${line#"AUDIT-FAULT $m: "}
        echo "AUDIT fault $m $why"
        printf '%s\tfault\t\t\t%s\n' "$m" "$why" >> "$work/results.tsv"; worst=3 ;;
      *)
        # No line of its own. A REJECTED line for the whole run (the definitions root, before any module) rejects
        # every module, which rests on that root; anything else is a fault: the verifier stopped before it.
        cls=$(printf '%s\n' "$last" | sed -n 's/^REJECTED (\([a-z-]*\)): .*/\1/p')
        if [ "$c" = 1 ] && [ -n "$cls" ]; then
          why=${last#*): }
          echo "AUDIT rejected $m $cls $why"
          printf '%s\trejected\t%s\t\t%s\n' "$m" "$cls" "$why" >> "$work/results.tsv"
          [ "$worst" -ge 1 ] || worst=1
        else
          echo "AUDIT fault $m the verifier stopped (exit $c) before it reached this module: $last"
          printf '%s\tfault\t\t\texit %s: %s\n' "$m" "$c" "$last" >> "$work/results.tsv"; worst=3
        fi ;;
    esac
  done < "$chunk"
done

if [ -n "$json" ]; then
  version=$(sed -n "s/^export const CHECKER_VERSION = '\([^']*\)'.*/\1/p" "$root/tools/check-lean.mjs")
  commit=$(git -C "$root" rev-parse HEAD 2>/dev/null || echo unknown)
  python3 -I - "$work/results.tsv" "$json" "$version" "$commit" <<'PY' || exit 3
import json, sys
tsv, out, version, commit = sys.argv[1:5]
rows = []
with open(tsv, encoding="utf-8", errors="replace") as h:
    for line in h:
        module, result, cls, axioms, detail = (line.rstrip("\n").split("\t") + [""] * 5)[:5]
        inner = axioms.strip()[1:-1].strip() if axioms.startswith("[") else ""
        rows.append({"module": module, "result": result, "class": cls or None,
                     "axioms": [a.strip() for a in inner.split(",") if a.strip()] if result == "pass" else None,
                     "detail": detail or None})
with open(out, "w", encoding="utf-8", newline="\n") as h:
    json.dump({"checker_version": version, "commit": commit, "modules": rows}, h, indent=1, ensure_ascii=False)
    h.write("\n")
PY
fi
n=$(grep -c . "$work/results.tsv"); p=$(grep -c "${tab}pass${tab}" "$work/results.tsv")
echo "audit-fleet: $p of $n module(s) passed"
exit "$worst"
