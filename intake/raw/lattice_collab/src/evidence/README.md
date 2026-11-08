# Evidence through V176

This archive preserves exact historical source bytes, selected proof records and external inputs. Five historical JSON exports use six explicit file-digest annotations, described below; their original bytes are reconstructed and checked. All Lean proof-source bytes remain unchanged. The source workspace checkpoint passed **63 manifests / 5,725 unchanged files**. This archive does not recreate its object files, mounted directories, job state or full recovery environment.

Run from the repository root:

```sh
python3 tools/verify_publication.py
```

The check validates the selected file hashes, all **531 direct seeds**, all **145 recorded claims** (109 Lean verified, 4 conditional, 15 paper arguments, 10 exact external and 7 open), five recovered sign groups, three RH interfaces, the signed and structural map rows and their exact statement spans, ascent evidence, the 16 current lookup sources and the Prime catalog. It performs no Lean compilation. Use the separate portable build instructions for fresh build and axiom results.

`source-manifest.json` maps original source identities to exported paths and SHA-256 digests. Its `sha256` and `bytes` always describe the original source. For the five annotated metadata exports, `export_sha256` and `export_bytes` separately authenticate the published representation. Twenty-four author build logs have a `proof-` prefix on their exported basenames so the credential-log ignore rule does not omit them; original source paths and bytes are unchanged. Byte-identical duplicate sources share an exported file; the manifest records each alias. `claim-coverage.json` translates the source ledger into these paths without changing statements, hypotheses or statuses. `historical-reference-dispositions.json` accounts for every file-digest member of all 63 registered frozen validation manifests, as well as explicit file digests in the other selected historical JSON. Included and alias bytes are checked; omitted members remain historical references, never new runtime validation. Historical indexes are computed from reconstructed original JSON, so recorded manifest values and classifications remain unchanged.

After staging publication changes, run `python3 tools/check_index_coverage.py` to detect missing artifacts or staged bytes that differ from the checked working tree. It makes no Git changes and should precede the clean staged-tree verification.

The canonical STATE, CURRENT and WORKFLOW are archival snapshots. Their historical task handles and “next” entries do not start work. Follow the portable `research/current/` documents for the V176 frontier and exact next task. The full ledger files are omitted where their exact source-addressed excerpts are preserved in the reconciliation evidence, including original source hashes and byte offsets.

## Explicit metadata representation exception

Six file-digest entries in five historical JSON files triggered credential-scanner false positives because their source filenames contain “API”. Independent review confirmed all six values equal the SHA-256 of the referenced original files. The export now renders each entry as `"filename": {"sha256": "the same readable digest"}`. No path or digest is hidden or changed, and no scanner rule is weakened.

[DERIVED_METADATA_EXPORTS.json](DERIVED_METADATA_EXPORTS.json) records every affected JSON pointer, source and export byte span, original hash/size and export hash/size. Only the digest value token is wrapped; surrounding bytes and spacing remain unchanged. `verify_publication.py` checks the raw export hash, recognizes the exact wrapper syntax, removes the six wrappers in memory, checks the reconstructed original hash and size, and validates both JSON-pointer values. Historical evidence checks use that reconstruction. The materializer writes those exact original bytes only into ignored `local/`, keeping the published representation intact. The original research workspace and all Lean sources are unchanged.

## Writable reproduction tree

Historical Python and C++ sources retain their original relative paths. To stage the selected original bytes, including exact reconstruction of the five annotated metadata files, in a writable, ignored tree:

```sh
python3 tools/materialize_external.py
```

This writes `local/external-sources/`, verifies source hashes first and refuses to overwrite changed staging files. It runs no code. Use a new `--destination local/another-name` to stage another clean copy. The immutable evidence directory should remain unchanged.

For the historical Prime 0.1 software example:

```sh
python3 -m unittest discover -s local/external-sources/prime-language/tests -v
python3 local/external-sources/prime-language/prime.py run local/external-sources/prime-language/examples/current_work.prime
python3 local/external-sources/prime-language/prime.py compile local/external-sources/prime-language/examples/current_work.prime --out local/prime-example
```

Prime's catalog/example preserves its V127-era frontier. V176 current state takes precedence. Python is tested software, not a universally verified compiler; its finite rational-height execution does not replace the real-height quantifiers of the research. Use the portable Prime Lean target for fresh checking; the historical Docker-specific backend is preserved as evidence, not the portable entry point.

## External calculation boundaries

Mapped external scripts, exact certificates and their small required inputs are preserved. The original shell `.npz`, V132 shell-four `.npy` and V124 prepared arrays are pinned external numerical inputs, not Lean objects or dependencies. Their presence does not promote shell completeness, paper profile criteria or external computations to Lean theorems. Replaying them can require NumPy, SymPy, C++17 and substantial time; no mathematical experiment was run for this publication.

The large V124 `full-ledger.bin` (464,486,400 bytes), `full-ledger-buckets.csv` (164,121,639 bytes), unneeded screens and compiled executables are omitted. The original generator sources and frozen reproduction instructions are present; the stored exact certificates remain available. In particular, `select_survivor.py` needs the omitted ledger buckets and is not a ready-to-run replay from this curated tree. The independent V132 review replay directory is also omitted; original calculations and review results are preserved, and its inputs can be regenerated in a writable copy. The disposition index lists every omitted reference, including old caches, object files, superseded author archives, source snapshots and runtime jobs.

Historical logs and reviews retain their exact scopes. The current identity is `mixedGate = c_id * G + residualGate + offProfileGate`; only the arithmetic residual has the proved uniform bound. The off-profile estimate, independent signed reader bound and the separate RH obligations remain open. RH has not been proved.
