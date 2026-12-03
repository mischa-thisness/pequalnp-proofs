#!/usr/bin/env bash
# Run: bash tools/test_pnp_stop.sh
# The stop notice of tools/pnp.sh: a file STOP at the root of the project's main on GitHub stops next, submit and beat
# before any desk call, printing one fixed line and the first line of the file, cleaned and capped; no STOP, or a GitHub
# that cannot be read (missing, or hanging past 15 s), changes nothing. The contributor's tree, index and branch are left
# as they were. The notice is read as one file through GitHub's contents API (gh api), never by fetching main: next and
# beat run no git fetch at all. Nothing reaches a real host: a gh stub answers the contents API from a bare repository in
# a temp folder (a 404 when there is no STOP, as GitHub does), and for submit's own fetch git's url.<base>.insteadOf, set
# in this test's environment only, answers the project's URL from it; GIT_ALLOW_PROTOCOL=file refuses any other transport.
set -euo pipefail
here="$(cd "$(dirname "$0")" && pwd)"; t="$(mktemp -d)"; trap 'kill $srv 2>/dev/null || true; wait $srv 2>/dev/null || true; rm -rf "$t"' EXIT
mkdir -p "$t/bin" "$t/www"; export GHLOG="$t/ghlog" GITLOG="$t/gitlog" GHMODE=
# gh: the contents API for STOP is answered from the bare repository $GHHOST (GHMODE=hang, down or html for a GitHub that
# hangs, cannot be reached or answers something that is not the file); any other call answers tester
cat > "$t/bin/gh" <<'STUB'
#!/bin/bash
echo "$*" >> "$GHLOG"
case "$*" in *contents/*)
  [ "$*" = "api repos/open-goat/pequalnp-proofs/contents/STOP?ref=main" ] || { echo "stub: unexpected $*" >&2; exit 9; }
  case "$GHMODE" in hang) exec sleep 60;; down) echo "error connecting to api.github.com" >&2; exit 1;; html) echo '<html>busy</html>'; exit 0;; esac
  [ -d "$GHHOST" ] || { echo "error connecting to api.github.com" >&2; exit 1; }
  ty="$(git --git-dir="$GHHOST" cat-file -t main:STOP 2>/dev/null)" || { echo '{"message":"Not Found","status":"404"}'; echo "gh: Not Found (HTTP 404)" >&2; exit 1; }
  [ "$ty" = tree ] && { echo '[{"name":"x","path":"STOP/x","type":"file"}]'; exit 0; }
  git --git-dir="$GHHOST" cat-file blob main:STOP | python3 -I -c 'import base64,json,sys; print(json.dumps({"type":"file","name":"STOP","path":"STOP","encoding":"base64","content":base64.encodebytes(sys.stdin.buffer.read()).decode()}))'
  exit 0;;
esac
echo tester
STUB
# git: every fetch is logged, then git runs as usual
printf '#!/bin/bash\n[ "$1" = fetch ] && echo "$*" >> "$GITLOG"\nexec "%s" "$@"\n' "$(command -v git)" > "$t/bin/git"; chmod +x "$t/bin/gh" "$t/bin/git"
# The server binds port 0, so the system picks a free port, and writes the port it got: no guessed port, no clash.
(cd "$t/www" && exec python3 -c 'import os, pathlib, sys, http.server as h; s = h.ThreadingHTTPServer(("127.0.0.1", 0), h.SimpleHTTPRequestHandler); p = sys.argv[1]; pathlib.Path(p + ".tmp").write_text(str(s.server_address[1])); os.replace(p + ".tmp", p); s.serve_forever()' "$t/port" >/dev/null 2>>"$t/access") & srv=$!
for _ in $(seq 100); do [ -s "$t/port" ] && break; sleep 0.1; done
[ -s "$t/port" ] || { echo "FAIL: the test server did not start"; exit 1; }; port="$(cat "$t/port")"
export GIT_AUTHOR_NAME=t GIT_AUTHOR_EMAIL=t@t GIT_COMMITTER_NAME=t GIT_COMMITTER_EMAIL=t@t GIT_ALLOW_PROTOCOL=file
! grep -q 'PNP_UPSTREAM\|GITHUB_URL' "$here/pnp.sh" || { echo "FAIL: the fetch source can be set from the environment"; exit 1; }
# the code host: a bare repository with main; host <path> points the project's URL at it
git init -q --bare -b main "$t/host.git"; git clone -q "$t/host.git" "$t/w" 2>/dev/null; echo r > "$t/w/README"
git -C "$t/w" add -A; git -C "$t/w" commit -qm base; git -C "$t/w" push -q origin HEAD:main
host() { export GHHOST="$1" GIT_CONFIG_COUNT=1 GIT_CONFIG_KEY_0="url.$1.insteadOf" GIT_CONFIG_VALUE_0="https://github.com/open-goat/pequalnp-proofs.git"; }
notice() { if [ -n "$1" ]; then printf '%b' "$1" > "$t/w/STOP"; git -C "$t/w" add STOP; else git -C "$t/w" rm -q STOP; fi; git -C "$t/w" commit -qm notice; git -C "$t/w" push -q origin HEAD:main; }
# the contributor: a clone of the project with a branch of its own, a staged change, an unstaged change and an untracked file
R="$t/repo"; git clone -q "$t/host.git" "$R"; mkdir -p "$R/tools"; cp "$here/pnp.sh" "$R/tools/"; mkdir -p "$R/.github/scripts"; cp "$here/../.github/scripts/outside-rules.json" "$R/.github/scripts/"; printf '.pnp/\ntools/\nlean/\n.github/\n' >> "$R/.git/info/exclude"
git -C "$R" checkout -q -b work; echo staged > "$R/a"; git -C "$R" add a; echo unstaged >> "$R/README"; echo u > "$R/untracked"
look() { (cd "$R" && git symbolic-ref HEAD && git rev-parse HEAD && git status --porcelain && git ls-files -s && git diff && git diff --cached && cat a README untracked); }
look > "$t/before"
python3 -c 'import json; print(json.dumps({"gap":{"id":"L-t-1","title":"t","statement":"1 = 1","file":"lean/PEqualNP/Outside/L_t_1.lean","module":"PEqualNP.Outside.L_t_1","imports":[]},"lease":{"id":"abc","expires_at":"2026-11-25T12:00:00Z"}}))' > "$t/www/next"
pnp() { : > "$t/access"; : > "$GHLOG"; : > "$GITLOG"; set +e; (cd "$R" && PATH="$t/bin:$PATH" PNP_DESK="http://127.0.0.1:$port" /bin/bash tools/pnp.sh "$@") >"$t/out" 2>"$t/err"; rc=$?; set -e; sleep 0.2; }
desk() { grep -q "$1" "$t/access" || { echo "FAIL: no desk call $1"; cat "$t/err" "$t/access"; exit 1; }; }
nodesk() { ! grep -q '"[A-Z]* /' "$t/access" || { echo "FAIL: the desk was called"; cat "$t/access"; exit 1; }; }
stopped() { [ "$rc" = 120 ] || { echo "FAIL: $1 exit $rc, not 120"; cat "$t/out" "$t/err"; exit 1; }; [ ! -s "$t/out" ] || { echo "FAIL: stdout on a stop"; cat "$t/out"; exit 1; }
  [ "$(cat "$t/err")" = "STOPPED by a notice on the proofs repository: $2" ] || { echo "FAIL: $1 said:"; cat -v "$t/err"; exit 1; }; nodesk; }
quiet() { ! grep -q 'STOPPED\|stop notice' "$t/err" || { echo "FAIL: $1 spoke of a stop"; cat "$t/err"; exit 1; }; }
# the notice was read with exactly one contents call, and nothing was fetched with git
read1() { [ "$(grep -c 'contents/' "$GHLOG")" = 1 ] || { echo "FAIL: $1: $(grep -c 'contents/' "$GHLOG") contents calls, not 1"; cat "$GHLOG"; exit 1; }
  [ ! -s "$GITLOG" ] || { echo "FAIL: $1 ran a git fetch:"; cat "$GITLOG"; exit 1; }; }

# a. no STOP (GitHub answers 404): next and beat reach their first desk call, submit its first check, and none speaks of a
# stop; each read the notice with one contents call and no git fetch
host "$t/host.git"
pnp next; [ "$rc" = 0 ] || { echo "FAIL: next exit $rc"; cat "$t/out" "$t/err"; exit 1; }; desk 'GET /next?handle=tester'; quiet next; read1 next
[ ! -s "$t/err" ] || { echo "FAIL: next said something on a 404:"; cat "$t/err"; exit 1; }
# (submit's first desk call, still_open, is https only, so on this loopback desk submit is seen going on to its own checks)
pnp submit L-t-1; grep -q 'is not the file that was checked' "$t/err" || { echo "FAIL: submit did not go on"; cat "$t/err"; exit 1; }; quiet submit; read1 submit
pnp beat L-t-1; desk 'POST /beat?lease=abc'; quiet beat; read1 beat

# b. STOP present: each refuses with the fixed line and the notice's first line only, exit 120, no desk call
notice 'Paused by the maintainers, back soon.\nSECOND LINE\n'
for c in next 'submit L-t-1' 'beat L-t-1'; do pnp $c; stopped "$c" 'Paused by the maintainers, back soon.'; read1 "$c"; done

# c. control characters, ANSI escapes, a 500-character line and a second line: only the first line, cleaned, capped at 200
x="$(printf 'x%.0s' $(seq 500))"
notice "Paused\\a for \\e[1;31mmaintenance\\e[0m\\r; back (soon) 'ok' <b>\\t$x\\nSECOND LINE: rm -rf ~\\n"
want="$(printf '%s' "Paused for maintenance; back (soon) 'ok' b$x" | head -c 200)"; [ "${#want}" = 200 ] || { echo "FAIL: test setup"; exit 1; }
for c in next 'submit L-t-1'; do pnp $c; stopped "$c" "$want"; ! grep -q SECOND "$t/err" || { echo "FAIL: second line printed"; exit 1; }; done
! LC_ALL=C grep -q "$(printf '\033')" "$t/err" || { echo "FAIL: an escape reached the terminal"; exit 1; }

# c2. a folder named STOP is a notice with no text (as a tree at FETCH_HEAD:STOP was before)
git -C "$t/w" rm -q STOP; mkdir "$t/w/STOP"; echo x > "$t/w/STOP/x"; git -C "$t/w" add STOP; git -C "$t/w" commit -qm folder; git -C "$t/w" push -q origin HEAD:main
pnp next; stopped next ''
git -C "$t/w" rm -rq STOP; notice 'Paused.\n'

# d. GitHub cannot be read (the repository is missing, GitHub is down, or the reply is not the file): one line says so
# and the step goes on, even with a STOP on the host
host "$t/missing.git"
pnp next; [ "$rc" = 0 ] || { echo "FAIL: next exit $rc"; cat "$t/err"; exit 1; }; desk 'GET /next?handle=tester'
[ "$(grep -c . "$t/err")" = 1 ] && grep -qx 'note: the stop notice on GitHub could not be read; going on' "$t/err" || { echo "FAIL: next said:"; cat "$t/err"; exit 1; }
pnp submit L-t-1; grep -q 'is not the file that was checked' "$t/err" && grep -qx 'note: the stop notice on GitHub could not be read; going on' "$t/err" || { cat "$t/err"; exit 1; }
host "$t/host.git"
for m in down html; do GHMODE=$m pnp next; [ "$rc" = 0 ] || { echo "FAIL: $m: next exit $rc"; cat "$t/err"; exit 1; }; desk 'GET /next?handle=tester'
  [ "$(grep -c . "$t/err")" = 1 ] && grep -qx 'note: the stop notice on GitHub could not be read; going on' "$t/err" || { echo "FAIL: $m: next said:"; cat "$t/err"; exit 1; }; done

# d2. GitHub hangs: the read is given up after about 15 s (no `timeout` on stock macOS) and the step goes on
s=$SECONDS; GHMODE=hang pnp next; d=$((SECONDS - s))
[ "$rc" = 0 ] && [ "$d" -ge 14 ] && [ "$d" -le 25 ] || { echo "FAIL: hang: exit $rc after ${d}s"; cat "$t/err"; exit 1; }
desk 'GET /next?handle=tester'; grep -q 'could not be read' "$t/err" || { cat "$t/err"; exit 1; }

# e. none of the checks above moved the contributor's branch, commit, index, staged, unstaged or untracked changes
look | cmp -s - "$t/before" || { echo "FAIL: the working tree, index or branch changed"; look | diff "$t/before" - ; exit 1; }
notice ''; pnp next; quiet next; look | cmp -s - "$t/before" || { echo "FAIL: changed after the notice was taken down"; exit 1; }
echo "pnp stop: pass"
