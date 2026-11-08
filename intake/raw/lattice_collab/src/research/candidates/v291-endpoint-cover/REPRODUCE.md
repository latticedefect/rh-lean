# V291 evidence and reproduction

The core endpoints 1–3 have passed independent review and a fresh seven-module
build. See review/REVIEW.md and review/VALIDATION.json. The author records below
retain their original candidate status and build provenance. The exact intended
scope is [INTENDED_CORE.md](INTENDED_CORE.md); the original specification and
unchanged author records are retained under `evidence/`.

## Recorded author builds

`evidence/AUTHOR_AUDIT.json` (SHA-256
`bf3aa7fcf751c5f9500275804073ae834a8007cb04e643f6e5f6b915fcd31b35`)
and `evidence/AUTHOR_HANDOFF.json` (SHA-256
`e1591b47402d67ae91a2121b5e31cfee1cd5ec78954ed1179194f7dcef915432`)
retain the historical development paths and original commands.
`evidence/BUILD_RESULT.json` is a field mapping for the unchanged
`tools/verify_current_proofs.py` contract, with its added fields identified.
Its `PASS` describes author compilation and audit only; that historical author record remains `lean_candidate`; acceptance is recorded
separately by the independent review and ROOT_ACCEPTANCE.json.

The five successful records were selected from development attempts 001,
002, 006, 008 and 009. They are not a single combined acceptance run:

| Order | Module | Retained source |
| --- | --- | --- |
| 1 | `TwistedLocalizationBound` | `../v287-twisted-localization-bound/TwistedLocalizationBound.lean` |
| 2 | `EndpointMass` | `../v288-endpoint-mass-r4/EndpointMass.lean` |
| 3 | `EndpointCoeffDeficit` | `EndpointCoeffDeficit.lean` |
| 4 | `EndpointBounds` | `EndpointBounds.lean` |
| 5 | `EndpointAudit` | `EndpointAudit.lean` |

All five exited zero. The four mathematical logs are empty. Each successful
record identifies its source, output object, log, actual command, timing and
imported project-object hashes. Those dependency hashes match the preceding
successful records. The frozen sources and retained logs match the historical
successful snapshots byte for byte. The selected successes total 33.229839
compile seconds; 54.256679 seconds covers the complete nine-attempt author
sequence, including diagnostics. No rebuild was performed for normalization.
The verifier key `Audit` aliases the actual module `EndpointAudit`.

`EndpointAudit.log` has exactly 95 distinct `V291_DECL` lines and 95 matching
transitive axiom records: 32 public-source, 5 private-source and 58 generated
constants. Inventory is by defining module, including generated names in an
upstream namespace. The unchanged `tools/axiom_records.py` parser supplies the
normalized records, which equal the original author audit. Only `propext`,
`Classical.choice` and `Quot.sound` occur. Complete identities for 696 direct
constants and 111 direct source/object modules remain in `AUTHOR_AUDIT.json`;
the normalized record references those lists instead of duplicating them.

## Environment and trust boundary

The author used the official Lean 4.28.0 `darwin_aarch64` release, compiler
commit `7e01a1bf5c70fc6167d49c345d3bf80596e9a79b`, with `lean -j1` and default
proof limits. The exact native preparation SHA-256 is
`08c50af5fe4edcd54ccf7f8c48909aeb1507cadd45e252035ccde0aca8874b14`.
All recorded author commands select that preparation's compiler. Environment
metadata comes from this preparation and the already retained V288
`../v288-endpoint-mass-r4/evidence/BUILD_RESULT.json` (SHA-256
`ce5f412a9389a97dd80aa48dc57f7ae11e1cef04a79e5ea6c6cbf60467226b25`),
not a new compiler query. The frozen compiler/Lake executable identities and
nine dependency revisions agree between those records.

The repository's `lean-toolchain` selects `leanprover/lean4:v4.28.0`.
`lake-manifest.json` pins Mathlib at
`8f9d9cff6bd728b17a24e163c9402775d9e6a365` and all eight companion packages.
External library `.olean` files came from the upstream compiled cache for
those revisions; they were not rebuilt from source here. The five project
modules were compiled from their identified sources. No claim of a complete
Mathlib source rebuild is made. Compiled objects/caches are not part of this
portable evidence.

`source_manifest_sha256` and `build_inventory_sha256` identify the unchanged
repository baseline for the evidence verifier. Those formal manifests are
provenance, not inputs to the native compilation; these modules import no
`formal/` module. `lake_manifest_sha256` also identifies the dependency lock
used by the native environment. Host control records are not prerequisites
for reproducing the mathematics.

## Independent reproduction

Run this from a clean repository checkout with the standard pinned Lean/Lake
toolchain available. `lake exe cache get` retrieves the published library
cache. This route is documented, not executed as part of evidence
normalization. It creates fresh project objects and logs in a temporary
directory and leaves every frozen candidate file unchanged.

```sh
set -eu
lake exe cache get
lean --version
V291_REPRO_ROOT=$PWD
V291_REPRO_DIR=$(mktemp -d)
export V291_REPRO_DIR
mkdir "$V291_REPRO_DIR/objects" "$V291_REPRO_DIR/logs"
V291_REPRO_LIBS=$(python3 -B - <<'PYLIBS'
import json
from pathlib import Path
root = Path.cwd()
lock = json.loads((root / 'lake-manifest.json').read_text())
print(':'.join(str(root / '.lake/packages' / p['name'] / '.lake/build/lib/lean')
               for p in lock['packages']))
PYLIBS
)
export LEAN_PATH="$V291_REPRO_DIR/objects:$V291_REPRO_LIBS"
v291_compile() (
  cd "$V291_REPRO_ROOT/$1"
  lean -j1 -o "$V291_REPRO_DIR/objects/$2.olean" "$2.lean"     > "$V291_REPRO_DIR/logs/$2.log" 2>&1
)
v291_compile research/candidates/v287-twisted-localization-bound TwistedLocalizationBound
v291_compile research/candidates/v288-endpoint-mass-r4 EndpointMass
v291_compile research/candidates/v291-endpoint-cover EndpointCoeffDeficit
v291_compile research/candidates/v291-endpoint-cover EndpointBounds
v291_compile research/candidates/v291-endpoint-cover EndpointAudit
v291_compile research/candidates/v291-endpoint-cover/review ExpectedSurface
v291_compile research/candidates/v291-endpoint-cover/review ExpectedSurfaceAudit
python3 -B - <<'PYCHECK'
import hashlib, json, os, re, sys
from pathlib import Path
sys.path.insert(0, 'tools')
from axiom_records import ALLOWED_AXIOMS, parse_axioms
base = Path('research/candidates/v291-endpoint-cover')
logs = Path(os.environ['V291_REPRO_DIR']) / 'logs'
for item in json.loads((base / 'FREEZE.json').read_text())['files']:
    assert hashlib.sha256(Path(item['path']).read_bytes()).hexdigest() == item['sha256']
for name in ['TwistedLocalizationBound', 'EndpointMass', 'EndpointCoeffDeficit', 'EndpointBounds']:
    assert (logs / (name + '.log')).read_bytes() == b''
fresh = (logs / 'EndpointAudit.log').read_text()
retained = (base / 'evidence/EndpointAudit.log').read_text()
names = re.findall(r'V291_DECL ([^\n]+)', fresh)
records = parse_axioms(fresh)
assert len(names) == len(set(names)) == len(records) == 95
assert sorted(names) == sorted(r['declaration'] for r in records)
assert names == re.findall(r'V291_DECL ([^\n]+)', retained)
assert records == parse_axioms(retained)
assert not ({a for r in records for a in r['axioms']} - ALLOWED_AXIOMS)
htext = (logs / 'ExpectedSurfaceAudit.log').read_text()
hnames = re.findall(r'V291_REVIEW_DECL ([^\n]+)', htext)
hrecords = parse_axioms(htext)
assert len(hnames) == len(set(hnames)) == len(hrecords) == 21
assert sorted(hnames) == sorted(r['declaration'] for r in hrecords)
assert not ({a for r in hrecords for a in r['axioms']} - ALLOWED_AXIOMS)
assert (logs / 'ExpectedSurface.log').read_bytes() == b''
print('PASS: seven fresh modules; 95 proof and 21 intended-surface audit records')
print('Objects and logs:', logs.parent)
PYCHECK
```

Every compilation must exit zero. The four mathematical logs must remain
empty; the complete inventory and axiom records must match the retained
audit. Object bytes may differ on another platform, so cross-platform object
hash equality is not required. These checks supplement source review; they
do not independently establish that the theorem statements are the intended
objects.

The independent reviewer separately owns the typed `ExpectedSurface` harness,
its compiled intended propositions and actual-definition equalities, and its
complete generated-constant axiom audit. The independent run passed all these checks; its full evidence is in
review/INDEPENDENT_BUILD.json and the retained review logs. `python3 tools/verify_current_proofs.py` checks registered
accepted evidence; it performs no kernel build and does not accept an
unregistered author candidate. Root owns later release registration and any
`lean_verified` promotion.

On the shared motu host, all builds additionally use its rh_collab reservation and
resource protocol. The portable commands above describe reproduction in a separate checkout.
