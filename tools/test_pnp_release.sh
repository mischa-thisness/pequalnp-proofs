#!/usr/bin/env bash
# Run: bash tools/test_pnp_release.sh
# The lease id is a bearer token (audit SEC-11) and the pull request is public (SEC-16):
#   - beat and release send only a lease id of the desk's form, url-encoded; a saved id of any other form sends nothing;
#     release takes a reason word and an optional sha256 only, url-encoded;
#   - submit releases the lease right after the pull request; a desk that does not answer is tried 3 more times and then
#     named loudly with the command to run (exit 1); a 4xx (the lease is not live) ends it;
#   - PNP_X and PNP_LINKEDIN go into the description only in their plain form, with a note that it is public; a git
#     e-mail address that is not a GitHub noreply one is named in a note.
# Offline: a loopback desk that answers as told, gh, lake and git's network verbs stubbed, as in test_pnp_take.sh.
set -euo pipefail
here="$(cd "$(dirname "$0")" && pwd)"; t="$(mktemp -d)"; srv=; trap 'kill $srv 2>/dev/null || true; wait $srv 2>/dev/null || true; rm -rf "$t"' EXIT
mkdir -p "$t/bin"; export LOG="$t/log" LEASE="$t/lease" RMODE="$t/rmode"; echo abc > "$LEASE"; echo 200 > "$RMODE"
python3 - "$t/port" <<'PY' & srv=$!
import json, os, sys
from http.server import ThreadingHTTPServer, BaseHTTPRequestHandler
GAP = {"id": "L-x-1", "title": "t", "statement": "1 = 1", "file": "lean/PEqualNP/Outside/L_x_1.lean", "module": "PEqualNP.Outside.L_x_1", "imports": []}
class H(BaseHTTPRequestHandler):
    def log_message(self, *a): pass
    def send(self, code, body):
        self.send_response(code); self.send_header("Content-Type", "application/json"); self.send_header("Content-Length", str(len(body))); self.end_headers(); self.wfile.write(body)
    def do_GET(self):
        if self.path.startswith("/step"): return self.send(404, b"{}")
        self.send(200, json.dumps({"gap": GAP, "lease": {"id": open(os.environ["LEASE"]).read().strip(), "expires_at": "2099-01-01T00:00:00Z"}}).encode())
    def do_POST(self):
        open(os.environ["LOG"], "a").write("POST " + self.path + "\n")
        if self.path.startswith("/release"):
            m = int(open(os.environ["RMODE"]).read().strip()); return self.send(m, b'{"released":"L-x-1"}')
        return self.send(200, b'{"lease":{"id":"abc","expires_at":"2099-01-01T00:00:00Z"}}')
s = ThreadingHTTPServer(("127.0.0.1", 0), H)
with open(sys.argv[1] + ".tmp", "w") as f: f.write(str(s.server_address[1]))
os.replace(sys.argv[1] + ".tmp", sys.argv[1])
s.serve_forever()
PY
for _ in $(seq 100); do [ -s "$t/port" ] && break; sleep 0.1; done
[ -s "$t/port" ] || { echo "FAIL: the test server did not start"; exit 1; }; port="$(cat "$t/port")"
export GIT_AUTHOR_NAME=t GIT_AUTHOR_EMAIL=t@t GIT_COMMITTER_NAME=t GIT_COMMITTER_EMAIL=t@t GIT_ALLOW_PROTOCOL=file
mkdir -p "$t/up/lean/PEqualNP/Outside"; git -C "$t/up" init -q -b main; echo x > "$t/up/lean/PEqualNP/Outside/L_x_9.lean"; git -C "$t/up" add -A; git -C "$t/up" commit -qm base
real="$(command -v git)"
printf '#!/bin/bash\nif [ "$1" = push ]; then exit 0; fi\nif [ "$1" = fetch ]; then exec "%s" fetch -q --no-prune "%s" "${@:5}"; fi\nexec "%s" "$@"\n' "$real" "$t/up" "$real" > "$t/bin/git"
# gh pr create writes its --body to a file of its own, so the description is read whole
printf '#!/bin/bash\ncase "$*" in *contents/STOP*) echo "gh: Not Found (HTTP 404)" >&2; exit 1;; esac\nif [ "$1" = pr ]; then echo "pr create" >> "$LOG"; while [ $# -gt 0 ]; do [ "$1" = --body ] && printf "%%s" "$2" > "$LOG.body"; shift; done; exit 0; fi\necho tester\n' > "$t/bin/gh"
printf '#!/bin/sh\ntrue\n' > "$t/bin/lake"; chmod +x "$t/bin/git" "$t/bin/gh" "$t/bin/lake"
pnp() { set +e; (cd "$R" && PATH="$t/bin:$PATH" PNP_DESK="http://127.0.0.1:$port" /bin/bash tools/pnp.sh "$@") >"$t/out" 2>"$t/err"; rc=$?; set -e; }
fail() { echo "FAIL: $1"; echo "--- stdout"; cat "$t/out"; echo "--- stderr"; cat "$t/err"; echo "--- desk"; cat "$LOG" 2>/dev/null; exit 1; }
fresh() { R="$t/repo-$1"; rm -rf "$R"; git clone -q "$t/up" "$R"; mkdir -p "$R/tools" "$R/.github/scripts"; cp "$here/pnp.sh" "$R/tools/"; cp "$here/../.github/scripts/outside-rules.json" "$R/.github/scripts/"; printf '.pnp/\ntools/\n.github/\n' >> "$R/.git/info/exclude"
  pnp next; [ "$rc" = 0 ] || fail "next"; printf 'import Mathlib\n\ntheorem PEqualNP.Outside.L_x_1 : (1 = 1) := rfl\n' > "$R/lean/PEqualNP/Outside/L_x_1.lean"; pnp check L-x-1; [ "$rc" = 0 ] || fail "check"; : > "$LOG"; rm -f "$LOG.body"; }
has() { grep -qxF -- "$2" "$t/err" "$t/out" || fail "$1: no line: $2"; }
H=0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef

# 1. beat and release: the lease id url-encoded in the query, the reason and the sha256 too
fresh beat; pnp beat L-x-1; [ "$rc" = 0 ] && grep -qx 'POST /beat?lease=abc' "$LOG" || fail "beat"
: > "$LOG"; pnp release L-x-1 exhausted "$H"; [ "$rc" = 0 ] && grep -qx "POST /release?lease=abc&reason=exhausted&program=$H" "$LOG" || fail "release with a program"
: > "$LOG"; pnp release L-x-1 'other&lease=x'; [ "$rc" = 1 ] && [ ! -s "$LOG" ] || fail "a reason that is not one word was sent"
pnp release L-x-1 exhausted 'abc&x=1'; [ "$rc" = 1 ] && [ ! -s "$LOG" ] || fail "a program that is not a sha256 was sent"
echo "ok beat and release"
# 2. a saved lease id that is not of the desk's form is never sent
echo 'a&reason=x' > "$LEASE"; fresh badlease; echo abc > "$LEASE"
pnp beat L-x-1; [ "$rc" = 1 ] && [ ! -s "$LOG" ] || fail "beat sent a malformed lease id"
pnp release L-x-1 other; [ "$rc" = 1 ] && [ ! -s "$LOG" ] || fail "release sent a malformed lease id"
pnp submit L-x-1 --unleased; [ "$rc" = 0 ] || fail "submit with a malformed lease id"
! grep -q '^POST /release' "$LOG" && ! grep -q 'Lease:' "$LOG.body" || fail "a malformed lease id reached the desk or the description"
echo "ok a malformed lease id"
# 3. submit: the pull request, then the release; the credit lines in their plain form, with the notes
fresh submit; PNP_X=@good_name PNP_LINKEDIN=https://www.linkedin.com/in/some-name pnp submit L-x-1; [ "$rc" = 0 ] || fail "submit"
[ "$(grep -n 'pr create' "$LOG" | cut -d: -f1)" -lt "$(grep -n '^POST /release?lease=abc&reason=submitted$' "$LOG" | cut -d: -f1)" ] || fail "not the pull request, then the release"
printf 'Lease: abc\n**X handle**: @good_name\n**LinkedIn profile**: https://www.linkedin.com/in/some-name\n' | cmp -s - "$LOG.body" || fail "the description: $(cat "$LOG.body")"
has submit "note: the X handle and LinkedIn lines go into the public description of the pull request, and a merge may copy them into the project's public history"
grep -qF "note: this commit carries a git e-mail address that is not a GitHub noreply address" "$t/err" || fail "no e-mail note"
has submit "submitted; the verdict comes as a comment on the pull request. Next: git checkout main && tools/pnp.sh next"
echo "ok submit"
# 4. credit lines not in their plain form are left out, said once each; a noreply address gets no note
fresh plain; GIT_AUTHOR_EMAIL=1+t@users.noreply.github.com PNP_X='@x <b>bold</b>' PNP_LINKEDIN='https://example.com/in/x' pnp submit L-x-1; [ "$rc" = 0 ] || fail "submit, odd credit lines"
printf 'Lease: abc\n' | cmp -s - "$LOG.body" || fail "odd credit lines reached the description: $(cat "$LOG.body")"
has plain "note: PNP_X is not an X handle of the form @name; it is left out of the pull request"
has plain "note: PNP_LINKEDIN is not a profile address of the form https://www.linkedin.com/in/name; it is left out of the pull request"
! grep -q 'public description\|e-mail address' "$t/err" || fail "a note with nothing to say"
echo "ok credit lines"
# 5. the desk does not answer the release: tried 4 times in all, then named, exit 1; a 4xx ends it quietly
fresh down; echo 503 > "$RMODE"; pnp submit L-x-1; echo 200 > "$RMODE"
[ "$rc" = 1 ] && [ "$(grep -c '^POST /release' "$LOG")" = 4 ] || fail "release not tried 4 times (exit $rc)"
has down "the pull request is open, but the desk did not answer the release. Its description names your lease, so give it back now: tools/pnp.sh release L-x-1 submitted"
fresh gone; echo 410 > "$RMODE"; pnp submit L-x-1; echo 200 > "$RMODE"
[ "$rc" = 0 ] && [ "$(grep -c '^POST /release' "$LOG")" = 1 ] || fail "a 4xx release was retried or failed (exit $rc)"
has gone "the desk answered 410 to the release: the lease is not live any more"
echo "ok release answers"
! grep -qi traceback "$t/err" || fail "a traceback"
echo "pnp release: pass"
