#!/bin/sh
# The `lake` the authoritative workflow hands to the checker (through PEQUALNP_REAL_LAKE, the
# place tools/bin/lake reads the real lake from). The checker itself is not changed.
#
# `lake build` is the one command that compiles the proof file, and a Lean file can run code
# while it compiles. So every build runs as the account `outsider`: no network, an empty
# environment, no way to gain privileges, and write access to nothing but the output
# directories of its own module.
# `lake env <verifier> ...` is the verifier's run (SEC-2, 2026-12). The verifier parses the compiled
# files that build wrote, so it is not run by the workflow's own account (passwordless sudo, owner of
# the record files) either: it runs as a THIRD account, pnpverify, in the same kind of namespace, with
# no network, no new privileges, a read-only tree and no writable directory of it at all. What it can
# write is its standard output and error, the pipes check-lean.mjs reads. The statement it reads is a
# copy this account makes in a directory pnpverify can read and not write.
# No other lake command is run here.
# The system's own tools only, whatever a build left on the runner's PATH (red team, second wall).
PATH=/usr/bin:/bin; export PATH
set -eu
: "${PNP_TC_BIN:?the toolchain bin directory}" "${PNP_GITCONFIG:?the git config file}"
: "${PNP_RW_DIRS:?the output directories of the build, colon-separated}"
here=$(cd "$(dirname "$0")" && pwd)
case "${1:-}" in
  build)
    code=0
    # The whole output of the build is kept (the checker passes on only its last lines), then
    # handed to the caller unchanged, stream by stream. The directory and the two files are
    # created by THIS account, closed to every other (0700): the locked build holds only the
    # two open descriptors, as it held the caller's pipes before. It can write text into them
    # and nothing else, so their content is as untrusted as any build output.
    log=$(mktemp -d "${PNP_BUILD_LOGS:-${TMPDIR:-/tmp}}/build.XXXXXX")
    # Its own namespaces: no network; its own process tree, whose first process is the build, so
    # when the build ends the kernel ends everything it started; its own IPC objects; its own mounts,
    # where everything is read-only but the places it must write (locked-ns.sh, which says why).
    : > "$log/ns"
    # The ready file is opened (as root, descriptor 4) BEFORE the namespace is made, and inherited.
    sudo -n /bin/sh -c 'exec 4>>"$1"; shift; exec /usr/bin/unshare --net --ipc --mount --pid --fork -- /bin/sh "$@"' pnp-ready \
        "$log/ns" "$here/locked-ns.sh" "$log/ns" "$PNP_TC_BIN" "${PNP_LEAN_THREADS:-${LEAN_NUM_THREADS:-3}}" "$PNP_GITCONFIG" "$PNP_RW_DIRS" outsider "$PNP_TC_BIN/lake" "$@" \
      > "$log/out" 2> "$log/err" || code=$?
    # Nothing a build started may outlive it: the compiled result is read only once it is still.
    sudo -n /usr/bin/pkill -KILL -u outsider || true
    # A namespace that did not say it was ready: the build never ran as it should. That is OUR fault,
    # never the proof's: the marker file tells the workflow, which reports a FAULT, never a verdict.
    if ! grep -qx 'namespace ready' "$log/ns" 2>/dev/null; then
      echo "the locked build's namespace was not ready (exit $code)" > "$log/nsfail"; code=97
    fi
    printf '%s\n' "lake $* (exit $code)" > "$log/cmd"
    cat "$log/out"; cat "$log/err" >&2
    exit "$code" ;;
  env)
    # THE VERIFIER, the one `lake env` the checker runs: env <verifier> <module> <statement> <check|refute|reduce>.
    # Anything else is refused (exit 3, which the checker reports as a fault, never a verdict).
    : "${PNP_VERIFY_USER:?the account of the verifier}" "${PNP_VERIFY_DIR:?the directory of the statement copies of the verifier}"
    : "${PNP_VERIFIER:?the verifier binary}"
    if [ "$#" -ne 5 ] || [ "$2" != "$PNP_VERIFIER" ] || [ ! -f "$4" ]; then
      echo "lake-locked.sh: lake env runs only the verifier: env $PNP_VERIFIER <module> <statement file> <kind>" >&2; exit 3
    fi
    case "$PNP_VERIFY_USER" in pnpverify) ;; *) echo "lake-locked.sh: the verifier runs as pnpverify only" >&2; exit 3 ;; esac
    # Its log directory holds the ready file (out and err stay empty, for the workflow's readers of build
    # logs; no cmd file, so a rejection is never printed as a failed build).
    log=$(mktemp -d "${PNP_BUILD_LOGS:-${TMPDIR:-/tmp}}/verify.XXXXXX"); : > "$log/ns"; : > "$log/out"; : > "$log/err"; code=0
    # The statement, copied by THIS account (the checker's private copy is closed to every other one) into a
    # fresh directory the verifier's account can read and cannot write (0755 and 0444, owned by this account).
    stmt=$(mktemp -d "$PNP_VERIFY_DIR/statement.XXXXXX")
    cp "$4" "$stmt/statement.lean"; chmod 0444 "$stmt/statement.lean"; chmod 0755 "$stmt"
    # Its standard output and error are the checker's pipes, unchanged: it writes there and nowhere else.
    sudo -n /bin/sh -c 'exec 4>>"$1"; shift; exec /usr/bin/unshare --net --ipc --mount --pid --fork -- /bin/sh "$@"' pnp-ready \
        "$log/ns" "$here/locked-ns.sh" "$log/ns" "$PNP_TC_BIN" "${PNP_LEAN_THREADS:-${LEAN_NUM_THREADS:-3}}" "$PNP_GITCONFIG" "" "$PNP_VERIFY_USER" \
        "$PNP_TC_BIN/lake" env "$2" "$3" "$stmt/statement.lean" "$5" || code=$?
    sudo -n /usr/bin/pkill -KILL -u "$PNP_VERIFY_USER" || true
    rm -rf "$stmt"
    # Not made ready: the verifier never ran as it must. Our fault (the workflow reads nsfail: a FAULT).
    if ! grep -qx 'namespace ready' "$log/ns" 2>/dev/null; then
      echo "the verifier's namespace was not ready (exit $code)" > "$log/nsfail"; code=97
    fi
    exit "$code" ;;
  probe)
    # The same namespace with a command that does nothing, run by the workflow BEFORE any outside file
    # is placed: a runner on which the namespace cannot be made ready stops there, with no file judged.
    # Once for the build's account, and once for the verifier's when the workflow names one.
    for acct in outsider ${PNP_VERIFY_USER:-}; do
      rw=$PNP_RW_DIRS; [ "$acct" = outsider ] || rw=
      log=$(mktemp -d "${PNP_BUILD_LOGS:-${TMPDIR:-/tmp}}/probe.XXXXXX"); : > "$log/ns"; code=0
      sudo -n /bin/sh -c 'exec 4>>"$1"; shift; exec /usr/bin/unshare --net --ipc --mount --pid --fork -- /bin/sh "$@"' pnp-ready \
          "$log/ns" "$here/locked-ns.sh" "$log/ns" "$PNP_TC_BIN" 1 "$PNP_GITCONFIG" "$rw" "$acct" /bin/true 2> "$log/err" || code=$?
      if grep -qx 'namespace ready' "$log/ns" 2>/dev/null && [ "$code" = 0 ]; then
        echo "the namespace of the locked build ($acct): ready; $(grep -m 1 '^mounts: ' "$log/ns")"; continue
      fi
      why=`tr -cd 'A-Za-z0-9_./:, \n-' < "$log/err" | head -n 5 | tr '\n' ' '`
      echo "the namespace of the locked build ($acct) could not be made ready (exit $code): $why"
      exit 1
    done
    exit 0 ;;
  *)
    echo "lake-locked.sh: lake ${1:-} is not run here (only build, env <verifier> and probe)" >&2
    exit 3 ;;
esac
