# Proof completion and Git checkpoint workflow

The owner's standing instruction is **one focused commit and remote push after
each completed Lean proof unit, before the next proof target begins**. Push
to `seth-schultz/lattice-collab`, branch `seth-gh-2026-10-31`, using the
`seth-schultz` GitHub account. Earlier history is preserved.

A unit is one intended theorem, or its smallest coherent dependency group.
Supporting definitions and inseparable helper lemmas belong in that commit.
Do not collect independently finished results into a later bulk commit.
Compilation alone is not proof completion, and exploratory calculations are
not completed Lean results.

Sampled means, observed frequencies and numerical trends are discovery evidence
only. An exact normalized sum uses every member of its specified finite domain
and divides by the exact cardinality. Sphere integrals are likewise defined
mathematical objects, not sampled measurements. Their use in a proof must
retain the intended domain and all required universal quantifiers; empirical
agreement never supplies an identity, inequality or missing RH premise.

1. Record the exact intended objects, quantifiers, suppliers and owned paths in
   a task packet. Check existing source/review evidence for duplication.
2. Formalize with default proof limits, no admissions, unproved custom axioms
   or native shortcuts. Retain signs, order, original weights/cuts and height.
3. Build the affected proof and its integrated dependencies reproducibly. Reuse
   unchanged, verified historical evidence where appropriate; do not repeat a
   whole-corpus build for a documentation change or routine iteration.
4. Audit all relevant declarations and their transitive axioms, including private
   and generated dependencies. Obtain independent intended-object/scope review
   of frozen sources. Keep substantive unsupplied hypotheses explicit.
5. Update the minimal dependency map, current state, next task and handoff with
   exact proof scope, evidence and remaining obligations. A conditional theorem
   must retain its conditional status.
6. Inspect the diff, stage only that proof unit and essential source/build/review
   records, run the repository's checks and credential hook, then commit. Keep
   dependency caches, compiled objects, credentials, local jobs and unrelated
   changes out. Preserve original evidence; do not refresh hashes to conceal
   changes.
7. Confirm the commit succeeded, inspect its actual SHA and changed-file list,
   and record the SHA in the active runtime handoff. Git history is authoritative.
   Do not put a guessed or self-referential commit hash in its own commit. The
   subsequent tracked handoff can refer to the preceding proof commit.
8. Push the commit normally to `origin` on `seth-gh-2026-10-31`. Confirm the
   authenticated account, destination and applicable branch rules; retain the
   security hooks. Verify the actual remote SHA after success and inspect the
   resulting GitHub checks. Record push and CI outcomes separately.
9. Only after the commit and push succeed dispatch the next proof target. If
   validation, review, a hook or push fails, preserve the candidate and exact
   diagnostics, repair the failure and keep the gate pending. Do not disable
   hooks, bypass branch protections or silently move on.

After compaction, run `python3 tools/resume.py`, read the current task and inspect
`git status`, the latest commit and the remote branch. Reconcile any completed
proof awaiting commit or push before beginning another target. Restore a live
nonauthor coordinator;
saved handles are not running jobs.

The owner explicitly added automatic remote pushes on 31 October 2026. This
standing authorization covers the repository, branch and account above; do
not request it again for each normal proof push. It supersedes the earlier
local-only rule. Never force-push, merge into main or change branch protections
to satisfy this workflow. A successful push does not by itself establish CI
success or add mathematical evidence.

The RH endpoint remains open until the actual theorem and all its substantive
dependencies have been proved. A successful commit is a durable checkpoint,
not an additional mathematical argument.
