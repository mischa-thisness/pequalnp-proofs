#!/bin/sh
# The pinned Lean toolchain, installed by a PINNED elan (red team ruling, 2026-11-25).
#
#   install-elan.sh <elan version, like v4.4.0> <sha256 of that release's linux x86_64 asset> <ELAN_HOME> <toolchain> <lock>
#
# WHY: the step used to pipe https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh into sh,
# and that script fetches the elan of releases/latest: code nobody pinned, run before the judged step. Now
# the one asset of one named release is downloaded into an empty temporary folder, its sha256 is compared
# with the pinned one BEFORE anything is extracted or run, and any other bytes stop the run with one fixed
# FAULT line (fail closed). The version and the hash are the workflow's ELAN_VERSION and ELAN_SHA256.
# WHY THE RETRIES (2026-11-24/25: about one run in ten failed on this download, curl (56) and HTTP 503,
# for twelve minutes): five tries, waits growing to a minute. Only a failed download is tried again; bytes
# that do not match the hash are never retried, they are a FAULT at once.
# THE TOOLCHAIN PIN (SEC-6, 2026-12): the Lean toolchain is no longer fetched by `elan toolchain install`, which checks
# no hash. The one asset lean-<version>-linux.tar.zst of the release <toolchain> names is downloaded the same way, its
# sha256 compared with the line `toolchain <toolchain> <sha256>` of <lock> (.github/base.lock) BEFORE anything of it is
# extracted, and it is unpacked where elan keeps that toolchain. The toolchain also brings leantar, which
# `lake exe cache get` runs. A toolchain with no line in <lock> is a FAULT: a bump of lean/lean-toolchain carries its pin.
set -eu
waits="10 20 30 60"
fault() { echo "FAULT: $1"; exit 1; }
[ $# = 5 ] || fault "usage: install-elan.sh <elan version> <elan sha256> <ELAN_HOME> <toolchain> <lock>"
ver=$1; want=$2; home=$3; toolchain=$4; lock=$5
printf '%s' "$ver" | grep -Eqx 'v[0-9]+\.[0-9]+\.[0-9]+' || fault "the pinned elan version is not of the form v1.2.3"
printf '%s' "$want" | grep -Eqx '[0-9a-f]{64}' || fault "the pinned elan sha256 is not 64 hex digits"
printf '%s' "$toolchain" | grep -Eqx 'leanprover/lean4:v[0-9]+\.[0-9]+\.[0-9]+(-rc[0-9]+)?' || fault "the toolchain is not a release of the form leanprover/lean4:v1.2.3"
lv=${toolchain#leanprover/lean4:v}
[ -f "$lock" ] || fault "there is no lock file of pins at $lock"
twant=$(awk -v t="$toolchain" '$1 == "toolchain" && $2 == t { print $3; exit }' "$lock")
[ -n "$twant" ] || fault "the toolchain $toolchain has no pinned sha256 in the lock file; nothing was downloaded"
printf '%s' "$twant" | grep -Eqx '[0-9a-f]{64}' || fault "the pinned toolchain sha256 is not 64 hex digits"
command -v zstd >/dev/null 2>&1 || fault "zstd is not on this runner; the toolchain could not be unpacked"
arch=$(uname -m)
[ "$arch" = x86_64 ] || fault "this runner is not x86_64; the pinned elan asset is the x86_64 one"
url="https://github.com/leanprover/elan/releases/download/$ver/elan-x86_64-unknown-linux-gnu.tar.gz"
turl="https://github.com/leanprover/lean4/releases/download/v$lv/lean-$lv-linux.tar.zst"
tmp=$(mktemp -d); trap 'rm -rf "$tmp"' EXIT
# Five tries of the download; the waits between them grow.
try() {
  for w in $waits ''; do
    "$@" && return 0
    [ -n "$w" ] || return 1
    echo "elan install: a download failed; trying again in $w s"
    sleep "$w"
  done
}
fetch() { rm -f "$tmp/elan.tar.gz"; curl -sSfL --proto '=https' --proto-redir '=https' --connect-timeout 20 --max-time 300 \
            --max-filesize 100000000 -o "$tmp/elan.tar.gz" "$url"; }
try fetch || fault "the pinned elan installer could not be downloaded (5 tries)"
got=$(sha256sum "$tmp/elan.tar.gz" | cut -d' ' -f1)
[ "$got" = "$want" ] || fault "the elan installer's sha256 is not the pinned one; nothing was extracted or run"
echo "elan $ver: sha256 $got (the pinned one)"
mkdir "$tmp/x"
tar -xzf "$tmp/elan.tar.gz" -C "$tmp/x" elan-init
[ -f "$tmp/x/elan-init" ] && [ ! -L "$tmp/x/elan-init" ] || fault "the elan archive holds no plain elan-init"
ELAN_HOME="$home" "$tmp/x/elan-init" -y --no-modify-path --default-toolchain none
# The toolchain download itself fails the same way, so it gets the same tries; its bytes are checked as elan's were.
tfetch() { rm -f "$tmp/lean.tar.zst"; curl -sSfL --proto '=https' --proto-redir '=https' --connect-timeout 20 --max-time 900 \
             --max-filesize 2000000000 -o "$tmp/lean.tar.zst" "$turl"; }
try tfetch || fault "the pinned Lean toolchain could not be downloaded (5 tries)"
got=$(sha256sum "$tmp/lean.tar.zst" | cut -d' ' -f1)
[ "$got" = "$twant" ] || fault "the Lean toolchain's sha256 is not the pinned one; nothing of it was extracted"
echo "Lean toolchain $toolchain: sha256 $got (the pinned one)"
# Where elan keeps that toolchain (leanprover/lean4:v1.2.3 is the folder leanprover--lean4---v1.2.3), filled by one rename.
dest="$home/toolchains/leanprover--lean4---v$lv"
[ ! -e "$dest" ] || fault "the toolchain folder $dest is already there"
mkdir -p "$home/toolchains" "$tmp/t"
zstd -q -dc "$tmp/lean.tar.zst" | tar -xf - -C "$tmp/t" --strip-components=1 "lean-$lv-linux"
[ -f "$tmp/t/bin/lean" ] && [ ! -L "$tmp/t/bin/lean" ] && [ -f "$tmp/t/bin/lake" ] && [ ! -L "$tmp/t/bin/lake" ] \
  || fault "the toolchain archive holds no plain bin/lean and bin/lake"
mv "$tmp/t" "$dest"
