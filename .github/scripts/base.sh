#!/bin/bash
# THE PINNED LIBRARY (SEC-6, 2026-12). The check workflows (authoritative.yml, library-build.yml) and the tests workflow
# run it after `lake exe cache get`, before the verifier or the definitions are built on the library. Every pin it
# checks is in .github/base.lock, a reviewed file of the repository.
#
#   base.sh packages <lean dir>                     the lock line `packages <sha256 of lake-manifest.json> <digest>` of
#                                                   the compiled library under <lean dir>/.lake/packages
#   base.sh verify-packages <lean dir> <lock>       FAULT unless that digest is the one <lock> pins for lake-manifest.json
#
# THE LIBRARY DIGEST: the sha256 of the sorted `SHA256 (<path>) = <hash>` lines of every .olean, .olean.server and
# .olean.private under lean/.lake/packages/*/.lake/build/lib/lean, but the modules `lake exe cache` compiles from the
# pinned sources for itself before it downloads anything (Mathlib's Cache library and Batteries.Tactic.OpenPrivate):
# those are never downloaded, and a proof cannot import them. The rest is what the Mathlib cache unpacks, the same bytes
# on every platform, so the digest can be computed on any machine with the pinned toolchain and lake-manifest.json.
# A link anywhere in those build folders is a FAULT: a link would put a file out of the digest's reach.
#
# EXIT: 0 done; 1 FAULT (one line `FAULT: ...`).
set -euo pipefail
fault() { echo "FAULT: $1"; exit 1; }
hex64() { printf '%s' "$1" | grep -Eqx '[0-9a-f]{64}'; }

# digest <lean dir>: sets DIGEST and COUNT (no command substitution around it, so a FAULT line reaches the log).
digest() {
  local p=$1/.lake/packages
  [ -d "$p" ] || fault "there is no compiled library at $p"
  [ -z "$(cd "$p" && find . -path './*/.lake/build/*' -type l -print -quit)" ] || fault "a link is in the compiled library under $p"
  (
    cd "$p"
    find . -path './*/.lake/build/lib/lean/*' -type f \( -name '*.olean' -o -name '*.olean.server' -o -name '*.olean.private' \) \
      ! -path './mathlib/.lake/build/lib/lean/Cache/*' ! -path './mathlib/.lake/build/lib/lean/Cache.olean*' \
      ! -path './batteries/.lake/build/lib/lean/Batteries/Tactic/OpenPrivate.olean*' -print
  ) | LC_ALL=C sort > "$TMPLIST"
  COUNT=$(wc -l < "$TMPLIST" | tr -d ' ')
  [ "$COUNT" -gt 0 ] || fault "the compiled library under $p holds no .olean file"
  DIGEST=$(cd "$p" && tr '\n' '\0' < "$TMPLIST" | xargs -0 sha256sum --tag | sha256sum | cut -d' ' -f1)
  hex64 "$DIGEST" || fault "the compiled library under $p could not be hashed"
}

verify_packages() {
  local lean=$1 lock=$2 m want
  [ -f "$lock" ] || fault "no lock file $lock"
  m=$(sha256sum < "$lean/lake-manifest.json" | cut -d' ' -f1)
  want=$(awk -v m="$m" '$1 == "packages" && $2 == m { print $3; exit }' "$lock")
  [ -n "$want" ] || fault "$lock pins no compiled library for this lake-manifest.json (sha256 $m); add the line that base.sh packages lean prints after lake exe cache get"
  hex64 "$want" || fault "the pinned library digest in $lock is not 64 hex digits"
  digest "$lean"
  [ "$DIGEST" = "$want" ] || fault "the compiled library is not the pinned one (digest $DIGEST of $COUNT files, $lock pins $want); nothing was built"
  echo "the compiled library: digest $DIGEST of $COUNT files (the pinned one)"
}

TMPLIST=$(mktemp); trap 'rm -f "$TMPLIST"' EXIT
cmd=${1:-}; [ $# -gt 0 ] && shift
case "$cmd" in
  packages) [ $# = 1 ] || fault "usage: base.sh packages <lean dir>"; digest "$1"
            echo "packages $(sha256sum < "$1/lake-manifest.json" | cut -d' ' -f1) $DIGEST" ;;
  verify-packages) [ $# = 2 ] || fault "usage: base.sh verify-packages <lean dir> <lock>"; verify_packages "$@" ;;
  *) fault "usage: base.sh packages|verify-packages ..." ;;
esac
