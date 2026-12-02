#!/usr/bin/env bash
# Run: bash tools/test-all.sh [--strict] [--tooling-change] [--verbose] [node] [python] [bash]
#
# Every test suite of the tooling, in one command, with one summary. Three groups, all run when none is named:
#   node     node --test .github/scripts/*.test.mjs tools/*.test.mjs      (the guard, landing, the workflow shell, memory, the checker*)
#   python   python3 -I <each tools/*.test.py>                            (the runner reader and its trials)
#   bash     bash <each tools/test_pnp_*.sh> and notes/data/lrat-link/test_genrow_utf8.sh   (tools/pnp.sh on local stubs)
# Nothing here reaches the desk or GitHub: the tests use loopback servers and stub programs in temporary folders.
# *tools/check-lean.test.mjs judges the fixtures of lean/CheckerSuite/ only where Lean and the prebuilt Mathlib are
#  installed (`lake exe cache get` in lean/); elsewhere those cases are skipped inside the node suite.
#
# Each suite ends as PASS, SKIP or FAIL. A suite that cannot run on this machine says SKIPPED and exits 77 (today: the
# two locale tests, without an en_US.ISO8859-1 locale); that is a SKIP, kept apart from FAIL. The output of a suite
# that passed is not shown (--verbose shows it); a failed suite's output is shown whole.
#   --strict           a SKIP counts as a failure (the tests workflow runs this way, after installing the locale)
#   --tooling-change   this branch changes tools/ or .github/ on purpose: sets PNP_TOOLING_CHANGE=1, so the one test
#                      that requires those folders to equal origin/main (tools/read-col0-v2.test.py) is skipped by name
# Exit 0 when nothing failed, 1 when a suite failed (or was skipped under --strict), 2 for a wrong call or a missing tool.
# The suites are written for Linux and macOS (on Windows: WSL2). The workflow that runs this: .github/workflows/tests.yml
set -uo pipefail
root="$(cd "$(dirname "$0")/.." && pwd)"; cd "$root"
strict=0; verbose=0; only=""
while [ $# -gt 0 ]; do
  case "$1" in
    --strict) strict=1 ;;
    --tooling-change) export PNP_TOOLING_CHANGE=1 ;;
    -v|--verbose) verbose=1 ;;
    node|python|bash) only="$only $1 " ;;
    -h|--help) sed -n '2,19p' "$0" | sed 's/^# \{0,1\}//'; exit 0 ;;
    *) echo "unknown: $1 (bash tools/test-all.sh --help)" >&2; exit 2 ;;
  esac
  shift
done
want() { [ -z "$only" ] || case "$only" in *" $1 "*) return 0 ;; *) return 1 ;; esac; }
for tool in node python3 git curl; do
  command -v "$tool" >/dev/null 2>&1 || { echo "missing: $tool (the test suites need node, python3, git and curl)" >&2; exit 2; }
done
log="$(mktemp -d)"; trap 'rm -rf "$log"' EXIT
passed=0; failed=0; skipped=0; failures=""; skips=""
# run <name> <command...>: one suite; its exit status decides PASS (0), SKIP (77) or FAIL (anything else)
run() {
  local name="$1" rc; shift
  "$@" > "$log/out" 2>&1; rc=$?
  case "$rc" in
    0) passed=$((passed + 1)); echo "PASS  $name"; [ "$verbose" = 0 ] || sed 's/^/      /' "$log/out" ;;
    77) skipped=$((skipped + 1)); skips="$skips  $name"$'\n'; echo "SKIP  $name"; grep -m 1 '^SKIPPED' "$log/out" | cut -c1-300 | sed 's/^/      /' ;;
    *) failed=$((failed + 1)); failures="$failures  $name (exit $rc)"$'\n'; echo "FAIL  $name (exit $rc)"; sed 's/^/      /' "$log/out" ;;
  esac
}
if want node; then run "node --test (.github/scripts, tools)" node --test .github/scripts/*.test.mjs tools/*.test.mjs; fi
if want python; then for t in tools/*.test.py; do run "$t" python3 -I "$t"; done; fi
if want bash; then for t in tools/test_pnp_*.sh notes/data/lrat-link/test_genrow_utf8.sh; do run "$t" bash "$t"; done; fi
echo
echo "test-all: $passed passed, $failed failed, $skipped skipped"
[ -z "$skips" ] || printf 'skipped:\n%s' "$skips"
[ -z "$failures" ] || printf 'failed:\n%s' "$failures"
if [ "$failed" -gt 0 ]; then exit 1; fi
if [ "$skipped" -gt 0 ] && [ "$strict" = 1 ]; then echo "test-all: --strict, and $skipped suite(s) were skipped" >&2; exit 1; fi
exit 0
