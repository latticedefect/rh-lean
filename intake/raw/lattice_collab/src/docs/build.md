# Reproducible source build

Use Python 3.10+ and Elan/Lake. `lean-toolchain` pins Lean 4.28.0; the build
checks its commit `7e01a1bf5c70fc6167d49c345d3bf80596e9a79b`. Mathlib is pinned
to `8f9d9cff6bd728b17a24e163c9402775d9e6a365`; `lake-manifest.json` also locks
its eight transitive packages. Keep this lockfile when obtaining dependencies.

```sh
lake exe cache get
python3 tools/verify_publication.py
python3 tools/source_inventory.py
python3 tools/build_proofs.py --with-prime --jobs 8 --output .build/proofs
```

The first command obtains pinned dependency packages and their Mathlib cache.
It does not supply this project's compiled proofs. Do not run `lake update`
merely to get started: intentional dependency upgrades require a separate
review and full rebuild. No project objects or dependencies are committed.

The builder validates the exact Lean version and dependency revisions, then
compiles the selected source DAG. Dependency search paths contain locked
packages and this run's fresh project outputs. Repeated `Audit`/`Inventory`
module names have separate release contexts. The legacy `Generations` proof is
compiled as its established merged file, with all component sources retained;
components are not independently asserted to compile.

The main inventory contains 459 source files and 369 targets: 251 modern
mathematical modules, 110 release audits/inventories and eight merged legacy
contexts. Prime adds three source targets. Ninety legacy component files are
provenance inputs to merged contexts rather than separate targets.

Each mathematical/merged source receives a generated inventory and transitive
axiom audit covering every constant defined by its module, including private
and generated declarations. Modern modules retain per-declaration reports.
The large merged `Generations` context uses one shared traversal to collect
the union over its complete inventory, alongside its 739 original named reports.
Transitive axioms must be among `propext`, `Classical.choice`, `Quot.sound`.
Original release axiom commands are also checked. A successful compile alone
is not the final acceptance criterion.

`BUILD_RESULT.json`, compiler logs, generated audit sources and objects are
written under the selected ignored output directory. Use a new output path
for an independent clean build. Lower `--jobs` for less memory; eight workers
were selected for this publication machine. Default Lean proof limits remain
unchanged. No GPU arithmetic is used in kernel verification.

The optional `--docker` mode uses the original locally available Linux ARM64
audit image by its exact SHA-256. It disables network access and mounts no
historical project objects. This image is **not a public distribution
dependency**: collaborators should use the native pinned Lake route above.
The publication's native Lake configuration was independently smoke-tested
with the same locked dependency packages; full compilation used the local
offline image. See [publication checks](publication.md) for the exact scope.

For an existing complete main build, the Prime supplement can validate its
fresh dependency objects and build separately using `--prime-only` and
`--main-build PATH`; `--with-prime` is the normal new-checkout command.
See `python3 tools/build_proofs.py --help` for these options.

## Exploring the source

`formal/modern/` contains the current mathematical modules. Locate a claim by
its identifier in `evidence/claim-coverage.json`; each evidence entry names the
original source, exported path, hash and declaration where recorded. Consult
the exact definition and hypotheses, not only the theorem name or status.

The baseline verifier deliberately reports changes to imported sources.
When developing a proof, preserve that baseline and create a task packet plus
new source under `research/candidates/<task>/`. After the full source build,
an example `research/candidates/example/Next.lean` can import the verified
modern modules and be checked independently:

```sh
mkdir -p .build/candidates
lake env sh -c 'export LEAN_PATH="$PWD/.build/proofs/objects/modern:$LEAN_PATH"; exec lean --root=research/candidates/example -o .build/candidates/Next.olean research/candidates/example/Next.lean'
```

This is an authoring check, not a release or automatic claim promotion. Include
named axiom checks while iterating; final acceptance needs complete declaration
coverage, a clean integrated build and independent intended-object review.
Record intentional source/manifest changes and the new validation before
updating the active map. Do not disguise edited proofs by silently refreshing
provenance hashes. The existing snapshot remains recoverable in Git history.

Historical Python/C++ scripts and shell wrappers are evidence, not the portable
build interface. Some require omitted large generated ledgers or source-host
contexts. Use the documented materializer and replay boundaries in
[evidence/README.md](../evidence/README.md); arbitrary archived scripts are not
promised to run from the checkout root.
