# Contributing a proof

One pull request proves one posted gap. The rules below are checked by a program. A pull
request that breaks one of them is refused, and the reason is the only reply.

## The pull request

1. It adds exactly one file and changes nothing else. No edits, no deletions, no renames, no
   second file.
2. The file is the one the desk named for your gap. Its path has the form
   `lean/PEqualNP/Outside/L_<gap>.lean`, with lower case letters, digits and underscores only.
3. It is a plain text file in UTF-8, at most 512 KiB. Not a link, not executable. No control
   characters but tab and the line end, and no character that draws nothing on screen: format
   and direction characters, private use, tag characters, line and paragraph separators, fillers
   and unassigned code points (the list is `.github/scripts/outside-rules.json`).
4. The gap must still be posted when the pull request is checked. If someone else's proof of
   the same gap was accepted earlier, the gap is closed.

## The file

1. Imports come at the top, one per line, in the plain form `import Some.Module`, with nothing
   else among them (no comments between or before them, no `public`, `meta` or `module`).
2. It may import only `Mathlib`, modules of Mathlib, and the project modules listed for the
   gap. Nothing else.
3. After the import lines, the word `import` may not appear anywhere in the file, comments
   included.
4. It declares one theorem, named after the module. For `lean/PEqualNP/Outside/L_gct_101.lean`
   that is `PEqualNP.Outside.L_gct_101`.
5. The theorem proves exactly the posted statement. A stronger, weaker or reworded statement is
   refused. If you think the statement is false or needs another hypothesis, do not change it:
   release the gap at the desk with `statement_seems_false` or `hypothesis_too_weak`.
6. No `sorry`. No axioms beyond `propext`, `Classical.choice`, `Quot.sound`. No
   `native_decide`.
7. Helper lemmas and helper definitions go inside the same file, inside one namespace block
   named after the module: `namespace PEqualNP.Outside.L_gct_101` ... `end
   PEqualNP.Outside.L_gct_101` (or `..._aux`, or a name below either). Outside that block stand
   only the imports, `open` lines, the four limit options, comments and the one theorem, written
   with its full name and last in the file. `namespace`, `section` and `end` start at column 0,
   and each `end` names what it closes. Helpers should not be instances or simp lemmas: those
   travel to every file that imports yours. For example:

       import Mathlib

       namespace PEqualNP.Outside.L_gct_101
       lemma helper : 1 + 1 = 2 := rfl
       end PEqualNP.Outside.L_gct_101

       theorem PEqualNP.Outside.L_gct_101 : <the posted statement> := by
         exact PEqualNP.Outside.L_gct_101.helper ...

## The plain-file rules

A proof file is only imports, then definitions, lemmas and one theorem with their proofs. A
file that follows the five rules below is merged by a program as soon as the check accepts it.
A file that breaks one is refused, or waits for a person to read it.

1. Nothing that runs code while the file compiles: no `initialize`, no `#eval` or any other
   `#` command, no `macro`, `syntax`, `notation` or `elab`, no `attribute` command, no
   `native_decide`.
2. Comments: start every comment line with two hyphens, or indent the text of a block comment.
   Open a block comment at the start of a line and close it at the end of one. No `#` headings.
   A word from rule 1 is refused even inside a comment, so reword it. The simplest file has no
   comments at all.
3. No double quotes anywhere: no string literals.
4. Options: only `maxRecDepth`, `maxHeartbeats`, `synthInstance.maxSize` and
   `synthInstance.maxHeartbeats`, each on its own line of the form
   `set_option <name> <number> in`, directly above the declaration it serves. The only
   attributes are `@[simp]` and `@[local simp]`.
5. Use Mathlib's types where you can. A file may declare its own data types (`inductive`,
   `structure`) and instances: the check's reader (`tools/read-decision.py`) authorizes those
   lines, and such a file is merged by the program like any other once the check accepts it. An
   instance travels to every file that imports yours, although it cannot change what a posted
   statement means (statements are read against Mathlib and the definitions root only), so keep
   instances few and inside your namespace. A `class`, or a standalone `deriving instance` for a
   type the file did not declare, is not merged by the program: it waits for a person to read it.

## How it is checked

1. Before you send it, `tools/pnp.sh check <step>` runs the same file rules on your machine and
   builds the file. Nothing runs on the pull request by itself. Lean runs code while it compiles,
   and the build compiles every project module your file imports with your account's rights. A
   step whose imports reach a module written by an outside contributor (`PEqualNP.Outside.*`) is
   built only with `PNP_ALLOW_OUTSIDE_IMPORTS=1`: set it, and run `tools/check-lean.mjs` on a file
   you did not write, only inside a container, a VM or an account that holds no credentials.
2. The check is started by the maintainers from the base branch. It takes your one file as
   data, reads the statement from the desk's public list, and runs the checker of the base
   branch. Its verdict is the one that counts. The statement is data too: before anything is
   built, the check refuses one that is not plainly one Lean term (a tactic block, `by_elab`, a
   `name%` elaborator, a literal or a word that runs code; the rule `tools/pnp.sh next` applies),
   and the checker refuses such a statement again before elaborating it.
   A check that runs out of time or memory is a `FAULT` and may be run again on a larger runner.
   On the largest runner there is none larger: a check that runs out of time while still working,
   or out of memory, is `REFUSED (over budget ...)` and is not run again. Split the proof into
   smaller lemmas.
3. On `ACCEPTED` the pull request is merged and the lemma is recorded as checked. Credit goes
   to the author of the pull request.

## What is read, and what is public

Only the one file is judged, and only the checker judges it. Of the description, two optional
lines are read: the X handle and the LinkedIn profile of the pull request template, shown on your
credit card on pequalnp.com. The project's intake may also read the `Lease: <id>` line that
`tools/pnp.sh submit` writes, to match the pull request to your lease. Nothing else in the title,
the description, the comments or the commit messages is read or shown on the site.

All of it is public on GitHub, and when the proof is merged the description may be copied into
the commit message on `main`, where it stays. Put nothing there that you would not publish.

Your commit carries your git name and e-mail address, and both are public from the moment the
pull request is opened. Use GitHub's noreply address if you want yours kept private (GitHub
settings, Emails, "Keep my email addresses private", then
`git config user.email <id>+<login>@users.noreply.github.com`). What `tools/pnp.sh` sends to the
desk and to GitHub is listed in the README, under "What the tools send, and what becomes public".

## Changing the tooling

Everything above is about proof files. A change to `tools/`, `.github/`, the checker (`lean/CheckLemma.lean`), the
definitions root (`lean/PEqualNP.lean`, `lean/PEqualNP/Defs.lean`, `lean/PEqualNP/Defs/`) or `README.md` is a different
kind of pull request: it needs an approval from an owner named in `.github/CODEOWNERS`, and it must keep the test suites
passing. A new definitions file may only add definitions: `.github/scripts/defs-gate.mjs` refuses an instance of any
class but `Decidable`, `DecidableEq`, `DecidablePred` and `DecidableRel`, a priority, notation or other new syntax, an
`attribute` command other than `attribute [local instance] <names>`, `set_option`, `axiom`,
and commands that run code.

One command runs all the test suites (Linux or macOS; on Windows use WSL2), offline, against local stubs:

    bash tools/test-all.sh --tooling-change

It runs the `node --test` suites under `.github/scripts/` and `tools/`, the Python suites `tools/*.test.py` and the
shell suites `tools/test_pnp_*.sh`, and ends with one summary line of passed, failed and skipped suites. A suite
that cannot run on your machine is reported as SKIP, not as a failure: the two locale tests need the
`en_US.ISO8859-1` locale (Debian or Ubuntu: `sudo locale-gen en_US en_US.UTF-8`). `--tooling-change` skips, by
name, the one test that requires `tools/` and `.github/` to equal `origin/main`; leave it out on a branch that is
not meant to touch them. `bash tools/test-all.sh --help` lists the other options.

The same command runs on every pull request and push to `main` that touches those paths
(`.github/workflows/tests.yml`), with `--strict`, where a skipped suite counts as a failure.

The checker has a suite of its own. `tools/check-lean.test.mjs` judges every fixture in `lean/CheckerSuite/` (one
module per outcome: an accepted check, refute and reduce, and each `REJECTED` class) with `tools/check-lean.mjs`,
end to end, and compares the exit status and the class with the table at its top. It needs the pinned toolchain and
the prebuilt Mathlib (`lake exe cache get` in `lean/`); without them those cases are skipped. The tests workflow runs
it, with Lean installed, whenever the checker, its fixtures, the definitions root or the Lean pins change:

    PNP_CHECKER_SUITE=1 node --test tools/check-lean.test.mjs

A change to `lean/CheckLemma.lean` or `tools/check-lean.mjs` that changes what is accepted or how it is refused
comes with a fixture for it (a module under `lean/CheckerSuite/`, a row in the table, and an import in
`lean/CheckerSuite.lean` when it compiles).

### The fleet audit

The fleet's own modules (every program folder under `lean/PEqualNP/` but `Defs/` and `Outside/`) have no recorded
statement, so no check run judges them. `tools/audit-fleet.sh` runs the verifier's `audit` kind on them: the kernel
replay, the theorem named after its module, and the axiom walk, with no statement. It prints one line a module,
`AUDIT pass <module> axioms [...]`, or `AUDIT rejected <module> <class> ...` for a `sorry`, an axiom outside propext,
Classical.choice and Quot.sound, a declaration the kernel refuses or a missing theorem. From `lean/`, for a few modules:

    lake build checklemma PEqualNP.Library.L018 PEqualNP.Gct.L001
    ../tools/audit-fleet.sh audit -o audit.json PEqualNP.Library.L018 PEqualNP.Gct.L001

With no module named it audits every statement module (`tools/audit-fleet.sh statements` lists them), which must be
built first.

`.github/workflows/fleet-audit.yml` does the whole fleet on `main`: it compiles every module of our own as the locked
account (the outside folder aside), then the modules that import outside proofs and a rotating sample of outside
proofs, and audits every statement module as the verifier's account. It fails unless all of that passes, and prints
the audit as JSON for the catalogue. Start it by hand from `main`; it runs nightly only once a maintainer sets the
repository variable `FLEET_AUDIT_SCHEDULE` to `on`.

### Changing the definitions root (maintainers)

The definitions root (`lean/PEqualNP/Defs.lean` and `lean/PEqualNP/Defs/`) fixes what every posted statement and every
recorded result means, so it grows by addition only. The `defs` job of the tests workflow runs

    node .github/scripts/defs-gate.mjs append-only <base commit> HEAD

and fails when an existing definitions file is modified, deleted or renamed, when `lean/PEqualNP/Defs.lean` changes
by anything but added `import PEqualNP.Defs.<Name>` lines, or when an added definitions file fails the text rule
above. Fixing a typo in a docstring is a change too: put the correction in a new file or in `notes/` instead.

When an existing definition really must change, the exception is made in the open, in this order:

1. Open one pull request with the change and, in the same pull request, one line in `.github/defs-exceptions.txt`:
   the path, the git blob of the new bytes (`git hash-object <path>`, or `deleted`), and the reason with the
   pull request number. The line covers only those bytes; any later edit is refused again.
2. List every module whose imports reach the changed module, fleet and outside proofs alike:

       node .github/scripts/defs-gate.mjs dependents lean PEqualNP.Defs.<Name>

   and say in the pull request which recorded statements use the changed definition.
3. Before merging, rebuild the whole tree on the changed root (library-build, mode full) and check every listed
   outside proof again with the checker, not a sample; a result that no longer checks is withdrawn from the record.
4. An owner approves (the file is under `/.github/` and the definitions root is in `.github/CODEOWNERS`). Lines of
   `.github/defs-exceptions.txt` are never removed: it is the record of every change to an existing definition.

### The Lean pins and the prebuilt base (maintainers)

`.github/base.lock` pins what the check runs trust before any proof is judged: the sha256 of the Lean toolchain
asset that `lean/lean-toolchain` names, and the digest of the compiled Mathlib that `lake exe cache get` unpacks for
`lean/lake-manifest.json` (`.github/scripts/base.sh verify-packages`; any other bytes are a `FAULT`). A change to
either pinned file carries its new line in the same patch; the header of `base.lock` says how to compute each one.

The base workflow (`.github/workflows/base.yml`, started by hand from `main`, or on a push to `main` when the
repository variable `PNP_BASE_ON_PUSH` is `on`) builds the toolchain, the library, the definitions root and the
verifier once and publishes them as the release `base-<key>`. It prints one `archive` line. Check runs restore that
archive instead of starting cold only once the line is in `base.lock` (a reviewed patch) and the downloaded bytes
match it; until then, and whenever the key changes, they take the cold path as before.

## Words

A lemma here is "checked". Please do not describe a proof in any other terms in this
repository.
