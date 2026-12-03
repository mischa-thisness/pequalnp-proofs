#!/bin/bash
# THE PREBUILT BASE (PERF-3, 2026-12) AND THE PINNED LIBRARY (SEC-6, 2026-12). One script for the base workflow
# (.github/workflows/base.yml), which builds the archive on main, and the check workflows (authoritative.yml,
# library-build.yml), which restore it. Every pin it checks is in .github/base.lock, a reviewed file of the repository.
#
#   base.sh key <base tree> <elan version>         the archive key of the tree (below), one line of 64 hex digits
#   base.sh packages <lean dir>                     the lock line `packages <sha256 of lake-manifest.json> <digest>` of
#                                                   the compiled library under <lean dir>/.lake/packages
#   base.sh verify-packages <lean dir> <lock>       FAULT unless that digest is the one <lock> pins for lake-manifest.json
#   base.sh pack <W> <out dir> <key>                the archive of <W>/elan and <W>/base/lean/.lake, cut in parts, and
#                                                   its lock line `archive <key> <sha256> <bytes>` as the last line
#   base.sh restore <W> <lock> <key> <repo>         the recorded archive of <key>, from the release base-<key> of <repo>
#                                                   (gh, GH_TOKEN), checked against <lock>, extracted into <W>
#
# THE KEY: the sha256 of what the archive is built from and nothing else: this format, the elan release, the toolchain
# and library pins of base.lock, and the bytes of lean/lean-toolchain, lean/lake-manifest.json, lean/lakefile.toml,
# lean/CheckLemma.lean, lean/PEqualNP/Defs.lean and every committed file under lean/PEqualNP/Defs/. A change to any of
# them is a new key, which has no recorded archive until the base workflow builds one on main and a maintainer records
# its hash: until then every check takes the cold path (the toolchain, `lake exe cache get`, the build), as before.
#
# THE LIBRARY DIGEST: the sha256 of the sorted `SHA256 (<path>) = <hash>` lines of every .olean, .olean.server and
# .olean.private under lean/.lake/packages/*/.lake/build/lib/lean, but the modules `lake exe cache` compiles from the
# pinned sources for itself before it downloads anything (Mathlib's Cache library and Batteries.Tactic.OpenPrivate):
# those are never downloaded, and a proof cannot import them. The rest is what the Mathlib cache unpacks, the same bytes
# on every platform, so the digest can be computed on any machine with the pinned toolchain and lake-manifest.json.
# A link anywhere in those build folders is a FAULT: a link would put a file out of the digest's reach.
#
# EXIT: 0 done; 1 FAULT (one line `FAULT: ...`; nothing was extracted); 2 (restore only) no archive recorded for the key,
# or it could not be downloaded (5 tries): the caller takes the cold path, which is what every run did before.
set -euo pipefail
FORMAT=1
waits="10 20 30 60"
fault() { echo "FAULT: $1"; exit 1; }
hex64() { printf '%s' "$1" | grep -Eqx '[0-9a-f]{64}'; }
try() {
  for w in $waits ''; do
    "$@" && return 0
    [ -n "$w" ] || return 1
    echo "base: a download failed; trying again in $w s"
    sleep "$w"
  done
}

# The pins of base.lock that the archive rests on (its archive lines are not: recording one never changes a key).
pins() { grep -E '^(toolchain|packages) ' "$1" | LC_ALL=C sort || true; }

key() {
  local tree=$1 elan=$2 f files
  [ -f "$tree/.github/base.lock" ] || fault "no .github/base.lock in $tree"
  files=$(git -C "$tree" ls-files -- lean/lean-toolchain lean/lake-manifest.json lean/lakefile.toml lean/CheckLemma.lean \
            lean/PEqualNP/Defs.lean lean/PEqualNP/Defs/ | LC_ALL=C sort)
  [ -n "$files" ] || fault "the tree $tree lists none of the files the archive is built from"
  while IFS= read -r f; do
    [ -f "$tree/$f" ] && [ ! -L "$tree/$f" ] || fault "$f is not a plain file of the tree"
  done <<< "$files"
  {
    echo "pnp-base $FORMAT"
    echo "elan $elan"
    pins "$tree/.github/base.lock"
    while IFS= read -r f; do
      printf '%s %s\n' "$(sha256sum < "$tree/$f" | cut -d' ' -f1)" "$f"
    done <<< "$files"
  } | sha256sum | cut -d' ' -f1
}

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

pack() {
  local W=$1 out=$2 k=$3 sha bytes
  hex64 "$k" || fault "the key is not 64 hex digits"
  [ -x "$W/elan/bin/elan" ] && [ -d "$W/elan/toolchains" ] || fault "no elan with a toolchain at $W/elan"
  [ -d "$W/base/lean/.lake/packages" ] || fault "no compiled library at $W/base/lean/.lake/packages"
  [ -f "$W/base/lean/.lake/build/bin/checklemma" ] || fault "no verifier at $W/base/lean/.lake/build/bin/checklemma"
  # Base code only: an outside-written module is never in the archive.
  [ -z "$(find "$W/base/lean/.lake/build" -path '*/PEqualNP/Outside*' -print -quit)" ] || fault "an outside module is in the build; it is never archived"
  mkdir -p "$out"; rm -f "$out"/base.tar.zst.*
  # Parts below the 2 GiB a release asset may hold; the hash is of the parts joined in name order.
  tar -C "$W" -cf - elan base/lean/.lake | zstd -q -T0 -10 | split -b 1900m -d -a 3 - "$out/base.tar.zst."
  sha=$(cat "$out"/base.tar.zst.* | sha256sum | cut -d' ' -f1)
  bytes=$(cat "$out"/base.tar.zst.* | wc -c | tr -d ' ')
  echo "archive $k $sha $bytes"
}

restore() {
  local W=$1 lock=$2 k=$3 repo=$4 rec want bytes got
  hex64 "$k" || fault "the key is not 64 hex digits"
  [ -f "$lock" ] || fault "no lock file $lock"
  rec=$(awk -v k="$k" '$1 == "archive" && $2 == k { print $3, $4; exit }' "$lock")
  if [ -z "$rec" ]; then echo "base archive: none recorded for key $k; the cold path"; exit 2; fi
  want=${rec% *}; bytes=${rec#* }
  hex64 "$want" && printf '%s' "$bytes" | grep -Eqx '[1-9][0-9]*' || fault "the archive line of $lock for key $k is malformed"
  [ ! -e "$W/elan" ] && [ ! -e "$W/base/lean/.lake" ] || fault "$W/elan or $W/base/lean/.lake is already there; the archive is restored into an empty place only"
  # tmp is global: the EXIT trap runs after this function has returned.
  tmp=$(mktemp -d "${RUNNER_TEMP:-/tmp}/base.XXXXXX"); trap 'rm -rf "$tmp" "$TMPLIST"' EXIT
  fetch() { rm -f "$tmp"/base.tar.zst.*; gh release download "base-$k" --repo "$repo" --dir "$tmp" --pattern 'base.tar.zst.*'; }
  if ! try fetch; then echo "base archive: the release base-$k could not be downloaded (5 tries); the cold path"; exit 2; fi
  ls "$tmp"/base.tar.zst.* >/dev/null 2>&1 || { echo "base archive: the release base-$k holds no part; the cold path"; exit 2; }
  # The hash before anything is extracted; other bytes are never retried and never extracted.
  got=$(cat "$tmp"/base.tar.zst.* | sha256sum | cut -d' ' -f1)
  [ "$got" = "$want" ] || fault "the base archive's sha256 is not the recorded one (got $got); nothing was extracted"
  [ "$(cat "$tmp"/base.tar.zst.* | wc -c | tr -d ' ')" = "$bytes" ] || fault "the base archive's size is not the recorded one; nothing was extracted"
  echo "base archive $k: sha256 $got (the recorded one), $bytes bytes"
  # Only its two folders, whatever else it named.
  mkdir -p "$W"
  # A failed extraction is a FAULT, never exit 2 (tar's own fatal code): the cold path would build on a half-written place.
  cat "$tmp"/base.tar.zst.* | zstd -q -dc | tar -C "$W" -xf - elan base/lean/.lake \
    || fault "the base archive could not be extracted (it matched its recorded sha256)"
  [ -x "$W/elan/bin/elan" ] && [ -d "$W/base/lean/.lake/packages" ] || fault "the base archive did not hold elan and the compiled library"
}

TMPLIST=$(mktemp); trap 'rm -f "$TMPLIST"' EXIT
cmd=${1:-}; [ $# -gt 0 ] && shift
case "$cmd" in
  key) [ $# = 2 ] || fault "usage: base.sh key <base tree> <elan version>"; key "$@" ;;
  packages) [ $# = 1 ] || fault "usage: base.sh packages <lean dir>"; digest "$1"
            echo "packages $(sha256sum < "$1/lake-manifest.json" | cut -d' ' -f1) $DIGEST" ;;
  verify-packages) [ $# = 2 ] || fault "usage: base.sh verify-packages <lean dir> <lock>"; verify_packages "$@" ;;
  pack) [ $# = 3 ] || fault "usage: base.sh pack <W> <out dir> <key>"; pack "$@" ;;
  restore) [ $# = 4 ] || fault "usage: base.sh restore <W> <lock> <key> <repo>"; restore "$@" ;;
  *) fault "usage: base.sh key|packages|verify-packages|pack|restore ..." ;;
esac
