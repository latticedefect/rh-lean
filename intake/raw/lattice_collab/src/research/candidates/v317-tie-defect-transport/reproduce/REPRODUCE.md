# V317 reproduction

**Purpose.** This directory lets you rebuild the frozen V317 release (`../FREEZE.json`, commit 5e4709e) from the committed files. The frozen checker `../check.py` (SHA-256 bf80e2de9f241c96f17f6965dae20ab7a27e199160b859adb191bdaf06d7a1cf, recorded in `../FREEZE.json` and in `../evidence/BUILD_RESULT.json` as `check_script_sha256`) was kept local and uncommitted. It writes its supplier pins as SHA-256 digests in Python source, and the repository's gitleaks scanner (generic-api-key) reports those digests in `.py` files.

**What changed.** Nothing frozen. No V317 Lean source, evidence file, FREEZE.json, frozen check.py or scanner config was edited. The proof statements are unchanged. This directory adds three files:

- `CHECK_PINS.json`. Every pin of the frozen check.py, copied exactly, plus the committed V317 records that the reproduction compares against.
- `check.py`. The frozen checker in the V318 layout: pins are read from `CHECK_PINS.json`, whose SHA-256 must be given as `--pins-sha256`.
- `REPRODUCE.md`. This file.

**Same route.** The new checker uses the same route as the frozen one:

- the native pinned Lean 4.28.0 executable and the locked Mathlib packages of the V288 native setup;
- no lake, no network, default proof limits;
- the same 13 suppliers, in the same order, with the same import lists;
- the same owned modules (`V317Ring`, `V317Involution`, `V317Native`) and audit module (`V317Audit`);
- the same forbidden-token scan, import checks, compile commands, LEAN_PATH, log rules, inventory, endpoint and transitive-axiom checks;
- the same BUILD_RESULT.json fields and the same AXIOM_AUDIT.json format.

## Command

Run it through the shared runner, into a fresh directory under `.build/v317-tie-defect-transport/`. `WT` is the worktree root, `/Volumes/data/Projects/motu/.rh-worktrees/lattice-collab`.

```
mkdir $WT/.build/v317-tie-defect-transport/<fresh>
python3 /Volumes/data/Projects/motu/tools/rh_collab/rh_collab.py run --host <host> --session <session> \
  --task v317-reproduce --workspace $WT/.build/v317-tie-defect-transport/<fresh> --memory-gb 24 --threads 16 \
  -- python3 -B $WT/research/candidates/v317-tie-defect-transport/reproduce/check.py \
  --output $WT/.build/v317-tie-defect-transport/<fresh> --write-host <host> --write-session <session> \
  --pins-sha256 17a371275baf7d358c120dc6dc1c8e1ee20c78f49db9b1d4e308959b89295096
```

The last argument is the SHA-256 of `CHECK_PINS.json`. ProductBlindness peaks at about 14 GB, so 24 GB covers the job.

## Pin mapping (frozen check.py to CHECK_PINS.json)

| Frozen check.py | CHECK_PINS.json |
|---|---|
| line 39, `LEAN = NATIVE / '<relpath>'` | `lean_executable_relpath` |
| line 40, `LEAN_SHA256` | `lean_executable_sha256` |
| line 41, `LEAN_VERSION_PREFIX` | `lean_version_prefix` |
| line 43, `MATHLIB_REV` | `mathlib_rev` |
| lines 44-48, `SCOPE_PACKETS[0]` (path, digest) | `scope_packets[0]` (`RESEARCH` written as `lattice-graph/research`, relative to the motu root) |
| lines 50-65, `SUPPLIERS[i]` (path, digest, imports), i = 0..12 | `suppliers[i]` (same order; `MODERN` written as `formal/modern`, `CAND` as `research/candidates`, relative to the worktree root) |

These entries are not in the frozen check.py:

- `owned_sources`. The four owned sources, pinned to the committed `FREEZE.json` `sources` record.
- `frozen_release`. Pins for:
  - the frozen check.py (marked `committed: false`);
  - `FREEZE.json`;
  - `evidence/BUILD_RESULT.json` and `evidence/AXIOM_AUDIT.json`;
  - the 12 committed `evidence/V317*.{log,raw,stderr}` files;
  - the frozen build workspace (`.build/v317-tie-defect-transport/release01`).

These names stay in Python exactly as in the frozen checker: `NATIVE`, `PACKAGES`, `OWNED`, `AUDIT`, `IMPORTS`, `NS`, `ENDPOINTS`, `LIBRARY`, `FORBIDDEN`, `AUDIT_EMISSIONS` and `SCOPE`. `CHECK_PINS.json` was generated from the frozen check.py by reading its syntax tree, without executing it. The generator also checked every value against the committed `FREEZE.json`, `evidence/BUILD_RESULT.json` and the current source bytes.

## Differences from the frozen check.py

1. **Location.** The checker sits in `reproduce/`. It reads the Lean sources from the parent directory, and the worktree root is `parents[3]`.
2. **Pins.** Pins are read from `CHECK_PINS.json`, and `--pins-sha256` is required. BUILD_RESULT.json uses schema `v317-reproduce-check-1` and adds `check_pins`, `check_pins_sha256` and `frozen_check_script`. Its `check_script_sha256` is the hash of this checker.
3. **Stage 1 adds two checks.** Each owned source must equal its FREEZE.json pin. If the local frozen check.py is present, it must equal its pin.
4. **Stage 6 is new.** It compares the fresh run with the committed V317 evidence and writes `REPRODUCE_COMPARE.json`. Any mismatch fails the run.
   - **Compared exactly:**
     - for every module: `exit_code` and the hashes of source, object, log, raw stdout and raw stderr;
     - every content field of BUILD_RESULT.json: declarations, axiom records, inventory, direct dependencies, supplier axioms, endpoint axioms, package heads, manifest and parser hashes, and the other content fields;
     - the 12 committed evidence log files, byte for byte;
     - AXIOM_AUDIT.json, byte for byte after the location mapping below;
     - the FREEZE.json source, object, endpoint and union records.
   - **Compared after location mapping:** absolute paths (commands, cwd, log and object paths, LEAN_PATH). Each path is mapped from this run's directory to the frozen `release01` directory before comparing.
   - **Not compared:** timestamps, resource usage, checker hash, wrapper and writer identity. These differ from run to run.
   - **Every frozen field is classified.** The run fails on any frozen field that is not in one of these classes.

## Verification (reproduce01)

**Result: this checker reproduces the frozen V317 build.** The run used session a3ae392c, task `v317-reproduce`, 24 GB, 16 threads and no GPU. It went into `.build/v317-tie-defect-transport/reproduce01` and exited with code 0: stages 1-5 PASS and stage 6 MATCH, with 0 mismatches.

- **Objects.** 17 of 17 compiled objects (13 suppliers and 4 targets) have the same SHA-256 as `evidence/BUILD_RESULT.json` and `FREEZE.json` (`supplier_objects_fresh`, `source_objects`).
- **Module fields.** 102 of 102 exact module fields are equal. That is 17 modules times 6 fields: exit code and the source, object, log, raw stdout and raw stderr hashes.
- **Location fields.** 119 of 119 module location fields and 4 of 4 top-level location fields are equal after mapping `reproduce01` to `release01`.
- **Content fields.** 17 of 17 top-level content fields are equal, including the 74 declarations and their order, the 74 transitive axiom records, 374 direct-dependency records, 374 direct-supplier axiom records and 24 endpoint axiom sets.
- **Evidence files.** 12 of 12 committed `evidence/V317*.{log,raw,stderr}` files are byte-identical to the fresh files.
- **Axiom audit.** `AXIOM_AUDIT.json` is byte-identical to the committed `evidence/AXIOM_AUDIT.json` once the build directory name is mapped. Its transitive union is `Classical.choice`, `Quot.sound`, `propext`.
- **FREEZE.json.** Its source, object, endpoint, count and union records are all equal.

Two independent checks were also run outside the checker:

- All 29 files pinned in `FREEZE.json` re-hash unchanged.
- An `AXIOM_AUDIT.json` with `/reproduce01/` replaced by `/release01/` equals the committed file byte for byte.

Run outputs, the receipts and the wrapper log stay in `.build/v317-tie-defect-transport/reproduce01/` and `reproduce01-run.log`, outside this directory.
