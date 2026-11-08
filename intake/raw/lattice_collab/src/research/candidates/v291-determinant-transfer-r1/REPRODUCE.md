# V291 P/F author evidence and reproduction

This unit is accepted at P/F scope; see [ROOT_ACCEPTANCE.json](ROOT_ACCEPTANCE.json)
and [review/REVIEW.md](review/REVIEW.md). The historical author records remain
labelled `lean_candidate`, correctly distinguishing them from independent acceptance. The exact P/F hypotheses, constants and exclusions are in
[INTENDED_PF.md](INTENDED_PF.md). The original specification, raw author audit,
handoff and seven logs remain unchanged under `evidence/`. No Lean execution,
review verdict, release registration or acceptance was performed while
preparing these portable author records.

## Recorded author builds

`evidence/AUTHOR_AUDIT.json` has SHA-256
`09c78df382b61a401a5741e8b959eb97bf0ceb5b0693a352dc3751ed914818c4`;
`evidence/AUTHOR_HANDOFF.json` has SHA-256
`ebd3ae6d1b245c6e288f103bb404a5991734a4bd401408d1bd6bf25f63b49c33`.
Their historical development paths and commands are provenance, not portable
execution prerequisites. `FREEZE.json`, SHA-256
`91ec7dee98a10d50f9fdaf8c99f39fbb05384a093a821a5cc266f530507af0ba`,
pins all 22 original files; normalization preserves each byte.

`evidence/BUILD_RESULT.json` maps the raw author fields to the unchanged
`tools/verify_current_proofs.py` contract and identifies added metadata. Its
`PASS` applies only to recorded author compilation and audit; `proof_status`
remains `lean_candidate`. Seven successful records were selected:

| Attempt | Module | Retained source |
| --- | --- | --- |
| 001 | `TwistedLocalizationBound` | `../v287-twisted-localization-bound/TwistedLocalizationBound.lean` |
| 002 | `EndpointMass` | `../v288-endpoint-mass-r4/EndpointMass.lean` |
| 003 | `EndpointCoeffDeficit` | `../v291-endpoint-cover/EndpointCoeffDeficit.lean` |
| 004 | `EndpointBounds` | `../v291-endpoint-cover/EndpointBounds.lean` |
| 005 | `WindowLPFindings` | `../v282-window-lp-findings/WindowLPFindings.lean` |
| 008 | `DeterminantTransfer` | `DeterminantTransfer.lean` |
| 009 | `TransferAudit` | `TransferAudit.lean` |

All nine author compile attempts succeeded. Attempts 006 and 007 preceded
the final lint/status-comment repairs. The selected records total 46.003134
compile seconds; all nine total 60.616092 seconds. This selection is not a
single fresh combined acceptance run. The six mathematical logs are empty.
Each selected source, output object and log matches its historical successful
snapshot. Actual imported project-object hashes agree with the selected supplier
records. The verifier key `Audit` aliases the actual module `TransferAudit`.
No object or cache is included in this portable evidence.

`TransferAudit.log` contains exactly 35 distinct `V291PF_DECL` names and 35
matching transitive axiom records: 19 public-source declarations and 16
additional generated/private names, selected by exact defining module.
The existing `tools/axiom_records.py` parser supplies the normalized records.
Only `propext`, `Classical.choice` and `Quot.sound` occur. Declaration order
follows the retained log; the raw owned-name inventory is the same set in
Python lexical order, and its axiom-record order already equals the log.
The complete 559 direct constants and 92 direct source/object-module identities
remain in `AUTHOR_AUDIT.json`; the normalized record references those inventories
instead of duplicating them.

## Environment and trust boundary

The author used official native Lean 4.28.0 `darwin_aarch64`, compiler commit
`7e01a1bf5c70fc6167d49c345d3bf80596e9a79b`, with `lean -j1` and default proof
limits. The frozen native preparation SHA-256 is
`08c50af5fe4edcd54ccf7f8c48909aeb1507cadd45e252035ccde0aca8874b14`.
All selected commands use that preparation's compiler. Metadata was checked
against its toolchain inventory and nine dependency revisions, and the accepted
core `../v291-endpoint-cover/evidence/BUILD_RESULT.json` (SHA-256
`418695f1d4ae12583f882384c4233b0db216f63d3b2cace59e7f4465bf88354a`).
The core `ROOT_ACCEPTANCE.json` has SHA-256
`27bad4abdfeb6254af8c3297e1b39b1f8221e565ef5034589bbd0da21d1eb3c4`
and accepts E/D only. This is inherited, source-matched environment provenance,
not a new compiler-version query or P/F acceptance.

`lean-toolchain` selects `leanprover/lean4:v4.28.0`; `lake-manifest.json` pins
Mathlib at `8f9d9cff6bd728b17a24e163c9402775d9e6a365` and eight companion
packages. External library objects came from the upstream compiled cache for
those source revisions, with recorded identities. They were not rebuilt from
source here. The seven project modules were compiled from their identified
sources. No full Mathlib source rebuild is claimed.

`source_manifest_sha256` and `build_inventory_sha256` identify unchanged
repository-baseline provenance for the verifier. Those formal manifests were
not native compilation inputs; these targets import no `formal/` module.
`lake_manifest_sha256` also identifies the actual dependency lock. Historical
absolute paths and host control records are not needed to reproduce the
mathematics in a separate checkout.

## Portable seven-module reproduction

Run from a clean repository checkout with the standard pinned Lean/Lake
toolchain available. `lake exe cache get` retrieves the published library cache.
These commands are documented, not executed for normalization. They create
fresh project objects and logs in a temporary directory and preserve frozen
candidate files. Proof limits remain at defaults.

```sh
set -eu
lake exe cache get
lean --version
V291PF_REPRO_ROOT=$PWD
V291PF_REPRO_DIR=$(mktemp -d)
export V291PF_REPRO_DIR
mkdir "$V291PF_REPRO_DIR/objects" "$V291PF_REPRO_DIR/logs"
V291PF_REPRO_LIBS=$(python3 -B - <<'PYLIBS'
import json
from pathlib import Path
root = Path.cwd()
lock = json.loads((root / 'lake-manifest.json').read_text())
print(':'.join(str(root / '.lake/packages' / p['name'] / '.lake/build/lib/lean')
               for p in lock['packages']))
PYLIBS
)
export LEAN_PATH="$V291PF_REPRO_DIR/objects:$V291PF_REPRO_LIBS"
v291pf_compile() (
  cd "$V291PF_REPRO_ROOT/$1"
  lean -j1 -o "$V291PF_REPRO_DIR/objects/$2.olean" "$2.lean" \
    > "$V291PF_REPRO_DIR/logs/$2.log" 2>&1
)
v291pf_compile research/candidates/v287-twisted-localization-bound TwistedLocalizationBound
v291pf_compile research/candidates/v288-endpoint-mass-r4 EndpointMass
v291pf_compile research/candidates/v291-endpoint-cover EndpointCoeffDeficit
v291pf_compile research/candidates/v291-endpoint-cover EndpointBounds
v291pf_compile research/candidates/v282-window-lp-findings WindowLPFindings
v291pf_compile research/candidates/v291-determinant-transfer-r1 DeterminantTransfer
v291pf_compile research/candidates/v291-determinant-transfer-r1 TransferAudit
python3 -B - <<'PYCHECK'
import hashlib, json, os, re, sys
from pathlib import Path
sys.path.insert(0, 'tools')
from axiom_records import ALLOWED_AXIOMS, parse_axioms
base = Path('research/candidates/v291-determinant-transfer-r1')
logs = Path(os.environ['V291PF_REPRO_DIR']) / 'logs'
for item in json.loads((base / 'FREEZE.json').read_text())['files']:
    assert hashlib.sha256(Path(item['path']).read_bytes()).hexdigest() == item['sha256']
for name in ['TwistedLocalizationBound', 'EndpointMass', 'EndpointCoeffDeficit',
             'EndpointBounds', 'WindowLPFindings', 'DeterminantTransfer']:
    assert (logs / (name + '.log')).read_bytes() == b''
fresh = (logs / 'TransferAudit.log').read_text()
retained = (base / 'evidence/TransferAudit.log').read_text()
names = re.findall(r'V291PF_DECL ([^\n]+)', fresh)
records = parse_axioms(fresh)
assert len(names) == len(set(names)) == len(records) == 35
assert sorted(names) == sorted(r['declaration'] for r in records)
assert names == re.findall(r'V291PF_DECL ([^\n]+)', retained)
assert records == parse_axioms(retained)
assert not ({a for r in records for a in r['axioms']} - ALLOWED_AXIOMS)
print('PASS: seven fresh project modules and 35 complete permitted-axiom records')
print('Objects and logs:', logs.parent)
PYCHECK
```

Every compilation must exit zero, the six mathematical logs must be empty,
and the complete declaration and axiom records must match the retained audit.
Object bytes may differ across platforms; portable reproduction does not
require cross-platform object-hash equality. These checks supplement semantic
source review and do not establish intended-object agreement by themselves.

## Independent typed harness and acceptance

The reviewer owns `review/ExpectedSurfacePF.lean` and
`review/ExpectedSurfacePFAudit.lean`. Those sources and their results are now
frozen. Run these additional commands in the same shell after the seven-module
recipe, using the same fresh objects and `v291pf_compile` function:

```sh
v291pf_compile research/candidates/v291-determinant-transfer-r1/review ExpectedSurfacePF
v291pf_compile research/candidates/v291-determinant-transfer-r1/review ExpectedSurfacePFAudit
```

Require both exits to be zero and the `ExpectedSurfacePF.log` to be empty.
Parse `ExpectedSurfacePFAudit.log` with the existing `parse_axioms` function;
its `V291PF_REVIEW_DECL` names must be distinct and exactly cover its permitted
axiom records. Compare the complete names, records and count with the frozen
retained reviewer evidence. These are two additional reviewer modules,
not part of the seven historical author selections or their 35-constant audit.

The typed checks must cover the literal V282/V288/V291 objects, real x and width
quantifiers, box/W/J_B, F's additional J_U, constants 7168 and 14336, and the
complete nonprime complement. Use the reviewer-owned instructions and frozen
results for exact expected propositions and counts. Neither this document nor
the author record supplies a reviewer verdict or an invented harness result.

`python3 tools/verify_current_proofs.py` checks registered accepted evidence;
it performs no kernel build and does not accept an unregistered candidate.
Root owns release registration and any `lean_verified` promotion. On the
shared motu host, a reproduction additionally follows the existing rh_collab
reservation and resource protocol. The portable recipe above describes a
separate clean checkout and is not execution admission on that host.
