#!/usr/bin/env bash
# Run: bash tools/test_pnp_outside.sh
# Outside code is opt-in (audit SEC-8): check builds a file whose imports reach a module written by an outside
# contributor (PEqualNP.Outside.*, directly or through a project module) only with PNP_ALLOW_OUTSIDE_IMPORTS=1. Without
# it, check refuses before lake runs, names the modules and the opt-in, and records nothing; with it, or when the imports
# reach only the project's own modules, lake runs. next names such imports on an OUTSIDE line. Offline: lake and gh are
# stubs, the desk is a loopback server, and git's insteadOf keeps the stop check off every real host.
set -euo pipefail
here="$(cd "$(dirname "$0")" && pwd)"; t="$(mktemp -d)"; srv=; trap 'kill $srv 2>/dev/null || true; wait $srv 2>/dev/null || true; rm -rf "$t"' EXIT
export GIT_ALLOW_PROTOCOL=file GIT_CONFIG_COUNT=1 GIT_CONFIG_KEY_0=url./nonexistent-host-for-test.insteadOf GIT_CONFIG_VALUE_0=https://github.com/
mkdir -p "$t/bin" "$t/www"; printf '#!/bin/sh\ncase "$*" in *contents/STOP*) echo "gh: Not Found (HTTP 404)" >&2; exit 1;; esac\necho tester\n' > "$t/bin/gh"; printf '#!/bin/sh\necho "$2" >> "$LAKED"\n' > "$t/bin/lake"; chmod +x "$t/bin/gh" "$t/bin/lake"; export LAKED="$t/laked"
R="$t/repo"; mkdir -p "$R/tools" "$R/lean/PEqualNP/Outside" "$R/lean/PEqualNP/Fleet" "$R/.pnp"; git -C "$R" init -q; cp "$here/pnp.sh" "$R/tools/"; mkdir -p "$R/.github/scripts"; cp "$here/../.github/scripts/outside-rules.json" "$R/.github/scripts/"
printf 'import Mathlib\n' > "$R/lean/PEqualNP/Defs.lean"
printf 'import Mathlib\nimport PEqualNP.Defs\n' > "$R/lean/PEqualNP/Fleet/Own.lean"                   # reaches only the project
printf 'import Mathlib\nimport PEqualNP.Defs\nimport PEqualNP.Outside.L_z_3\n' > "$R/lean/PEqualNP/Fleet/Uses.lean"   # reaches an outside module
(cd "$t/www" && exec python3 -c 'import os, pathlib, sys, http.server as h; s = h.ThreadingHTTPServer(("127.0.0.1", 0), h.SimpleHTTPRequestHandler); p = sys.argv[1]; pathlib.Path(p + ".tmp").write_text(str(s.server_address[1])); os.replace(p + ".tmp", p); s.serve_forever()' "$t/port" >/dev/null 2>&1) & srv=$!
for _ in $(seq 100); do [ -s "$t/port" ] && break; sleep 0.1; done
[ -s "$t/port" ] || { echo "FAIL: the test server did not start"; exit 1; }; port="$(cat "$t/port")"
F=lean/PEqualNP/Outside/L_x_1.lean; M=PEqualNP.Outside.L_x_1
pnp() { set +e; (cd "$R" && PATH="$t/bin:$PATH" PNP_DESK="http://127.0.0.1:$port" /bin/bash tools/pnp.sh "$@") >"$t/out" 2>"$t/err"; rc=$?; set -e; }
# unit <import>...: the desk's answer for L-x-1 with those imports, taken with next; the file then imports them all
unit() { python3 -c 'import json,sys; print(json.dumps({"gap":{"id":"L-x-1","title":"t","statement":"True","file":sys.argv[1],"module":sys.argv[2],"imports":sys.argv[3:]},"lease":{"id":"abc","expires_at":"2099-01-01T00:00:00Z"}}))' "$F" "$M" "$@" > "$t/www/next"
  rm -f "$R/$F"; pnp next; [ "$rc" = 0 ] || { echo "FAIL: next"; cat "$t/out" "$t/err"; exit 1; }
  { printf 'import Mathlib\n'; for m in "$@"; do printf 'import %s\n' "$m"; done; printf '\ntheorem %s : (True) := trivial\n' "$M"; } > "$R/$F"; }
built() { rm -f "$LAKED"; pnp check L-x-1; [ "$rc" = 0 ] && grep -qx "$M" "$LAKED" 2>/dev/null && [ -s "$R/.pnp/L-x-1.checked" ] || { echo "FAIL $1: not built (exit $rc)"; cat "$t/out" "$t/err"; exit 1; }; echo "ok $1"; }
refused() { rm -f "$LAKED"; pnp check L-x-1; [ "$rc" = 1 ] && [ ! -e "$LAKED" ] && [ ! -e "$R/.pnp/L-x-1.checked" ] || { echo "FAIL $1: not refused before lake (exit $rc)"; cat "$t/out" "$t/err"; exit 1; }
  for w in "$2" "PNP_ALLOW_OUTSIDE_IMPORTS=1 tools/pnp.sh check L-x-1" "your gh token, your SSH keys"; do grep -qF -- "$w" "$t/err" || { echo "FAIL $1: no words: $w"; cat "$t/err"; exit 1; }; done; echo "ok $1"; }

# 1. only the project's own modules: built, and next says nothing about outside code
unit PEqualNP.Defs PEqualNP.Fleet.Own; ! grep -q '^OUTSIDE' "$t/out" || { echo "FAIL: an OUTSIDE line for a project-only unit"; exit 1; }
built "project modules only"
# 2. an outside module the desk lists: next says so, check refuses before lake
unit PEqualNP.Defs PEqualNP.Outside.L_y_2
grep -q '^OUTSIDE .*PEqualNP.Outside.L_y_2.*PNP_ALLOW_OUTSIDE_IMPORTS=1' "$t/out" || { echo "FAIL: next did not name the outside import"; cat "$t/out"; exit 1; }
refused "a direct outside import" "reach 1 module(s) written by outside contributors (PEqualNP.Outside.L_y_2)"
# 3. ... and built with the opt-in
PNP_ALLOW_OUTSIDE_IMPORTS=1 built "a direct outside import, opted in"
PNP_ALLOW_OUTSIDE_IMPORTS=yes refused "an opt-in that is not 1" "PEqualNP.Outside.L_y_2"
# 4. an outside module reached through a project module: refused all the same
unit PEqualNP.Fleet.Uses; refused "an outside import through a project module" "(PEqualNP.Outside.L_z_3)"
PNP_ALLOW_OUTSIDE_IMPORTS=1 built "an outside import through a project module, opted in"
# 5. a desk answer whose module is another file's (a merged outside module): never built, opt-in or not
python3 -c 'import json,sys; print(json.dumps({"gap":{"id":"L-x-1","title":"t","statement":"True","file":sys.argv[1],"module":"PEqualNP.Outside.L_y_2","imports":["PEqualNP.Defs"]},"lease":{"id":"abc","expires_at":"2099-01-01T00:00:00Z"}}))' "$F" > "$t/www/next"
rm -f "$R/$F"; pnp next; [ "$rc" = 0 ] || { echo "FAIL: next"; cat "$t/out" "$t/err"; exit 1; }
printf 'import Mathlib\nimport PEqualNP.Defs\n\ntheorem %s : (True) := trivial\n' "$M" > "$R/$F"
for opt in 0 1; do
  rm -f "$LAKED"; PNP_ALLOW_OUTSIDE_IMPORTS=$opt pnp check L-x-1
  [ "$rc" = 1 ] && [ ! -e "$LAKED" ] && [ ! -e "$R/.pnp/L-x-1.checked" ] && grep -qF "names the module PEqualNP.Outside.L_y_2, not PEqualNP.Outside.L_x_1" "$t/err" \
    || { echo "FAIL: a module other than the file's was not refused before lake (PNP_ALLOW_OUTSIDE_IMPORTS=$opt, exit $rc)"; cat "$t/out" "$t/err"; exit 1; }
done
echo "ok a module other than the file's"
echo "pnp outside: pass"
