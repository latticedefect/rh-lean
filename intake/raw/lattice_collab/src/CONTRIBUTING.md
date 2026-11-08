# Contribution conventions

Keep `lean_verified`, `lean_conditional`, `paper_argument`, `exact_external`,
`numerical_discovery` and `open` distinct. A status change requires exact source
statements, reproducible validation, axiom evidence and independent scope review.
The committed claim inventory records the original 145 statuses; it is not a
claim that RH has been proved.

Create focused branches from the agreed integration base. This publication
branch starts from `main`; it does not merge unrelated research branches.
Use small coherent commits describing the change and validation. Do not force
push shared branches. A future merge into protected `main` requires the live
GitHub review rules and a passing **Secret scan**. Check current rules before
merging; the publication-time rule record is in `docs/publication.md`.

**Commit and push every completed Lean proof unit before the next target.**
The unit must pass the intended-object build, transitive axiom audit and
independent review. Include its proof, essential evidence and updated dependency
map/current handoff in the same focused commit. See the exact boundary and
recovery requirements in [research workflow](docs/research-workflow.md).
The owner has authorized normal pushes to `seth-schultz/lattice-collab` on
`seth-gh-2026-10-31` using the `seth-schultz` GitHub account. Verify the remote
SHA and inspect GitHub checks; never force-push or bypass protections.

Follow [CREDENTIAL_SECURITY.txt](CREDENTIAL_SECURITY.txt), install Gitleaks and
enable the existing hooks:

```sh
git config --local core.hooksPath .githooks
git config --local motu.gitleaksPath /absolute/path/to/gitleaks
```

Keep credentials, provider/session state, transcripts, dependency caches and
generated build products out of commits. Do not disable security hooks or
weaken scanner rules to make a check pass.

For every computation, record source hashes, command, environment, inputs and
verdict. Keep exploratory calculations separate from universal proof. Cloud
execution and external publication need their own authorization. Local runs go
in ignored `local/` or build directories; promote only relevant evidence.

Preserve immutable imported evidence and the original provenance baseline.
Intentional changes to mathematical sources need a change record and review;
never update baseline hashes merely to conceal a mismatch. Consult the exact
statement and known failed scope before extending a result.

No project-wide license or public redistribution rights are inferred by this
private research publication. No source work was deleted by the curated export.
