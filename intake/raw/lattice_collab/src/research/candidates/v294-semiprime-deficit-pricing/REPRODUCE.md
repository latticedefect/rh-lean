# V294 author evidence and reproduction

This unit is accepted at the finite G/L and SG/SL scope, with final release
assembly pending. See [ROOT_ACCEPTANCE.json](ROOT_ACCEPTANCE.json),
[REVIEW.md](REVIEW.md) and [VALIDATION.json](VALIDATION.json). The historical
author evidence remains labelled `lean_candidate`, distinguishing it from
independent acceptance. The exact G1/G2/L and SG1/SG2/SL hypotheses, constants and exclusions
are in [INTENDED_G_L.md](INTENDED_G_L.md) and [INTENDED_SG_SL.md](INTENDED_SG_SL.md).
No Lean execution or acceptance occurred while preparing these metadata files.

## Recorded author builds

The unchanged `evidence/AUTHOR_AUDIT.json` has SHA-256
`07906310c397dddb354e9a444a700e90a78cf983a1efc008df2dbe6902bbc49f`;
`evidence/AUTHOR_HANDOFF.json` has SHA-256
`e182e7a93765eedeafa150380350366ee76722e573f785f51e54017aa848a642`.
The 22-file `FREEZE.json` is
`388c7e89f8fc4b442d7fc58921493d41355ff622aabc80f8322097b3a179145f`.
Historical development paths preserve provenance and are not portable prerequisites.

| Attempt | Module | Retained source |
| --- | --- | --- |
| 001 | `TwistedLocalizationBound` | `../v287-twisted-localization-bound/TwistedLocalizationBound.lean` |
| 002 | `EndpointMass` | `../v288-endpoint-mass-r4/EndpointMass.lean` |
| 003 | `EndpointCoeffDeficit` | `../v291-endpoint-cover/EndpointCoeffDeficit.lean` |
| 004 | `EndpointBounds` | `../v291-endpoint-cover/EndpointBounds.lean` |
| 009 | `SemiprimePricing` | `SemiprimePricing.lean` |
| 012 | `SymmetricPricing` | `SymmetricPricing.lean` |
| 013 | `CombinedAudit` | `CombinedAudit.lean` |

Every selected compilation exited zero; the six mathematical logs are empty.
The selected source, snapshot, object and log identities match, as do actual
project dependency-object identities. The seven records total 38.453388 seconds.
All 13 attempts total 71.771398 seconds: 53.514553 base and 18.256845 extension.
Attempts 005 and 006 failed for `SemiprimePricing`; 011 failed for
`SymmetricPricing`. Their source snapshots, log paths, hashes, exits and timing
remain under `failed_attempts` in both author records. No failure was relabelled
as a successful build. Other intermediate successes are not the selected final
sources. The symmetric extension reused the five hash-matched base objects
for development only and freshly compiled its two extension modules. These
seven selections are not a single fresh combined acceptance run.

`BUILD_RESULT.json` aliases the actual `CombinedAudit` module as `targets.Audit`.
That target preserves the actual source, object and zero exit. Its `log` and
`log_sha256` identify the explicitly derived `AUDIT_COMPAT.log`; `raw_log`,
`raw_log_sha256` and transformation provenance identify unchanged kernel stdout.
The compatibility file is not claimed to be a compiler log.
It retains 66 exact defining-module owned constants: 42 from `SemiprimePricing`
and 24 from `SymmetricPricing`, totaling 31 public and 35 generated constants.
Every axiom record uses the canonical `declaration` key, exactly once. Only
`propext`, `Classical.choice` and `Quot.sound` occur. The complete 631 direct
constants and 116 direct source/object-module identities remain in the raw
author audit. The normalized record references this inventory without calling
external cached objects fresh source builds.

## Environment and trust boundary

The recorded native toolchain is official Lean 4.28.0 `darwin_aarch64`, commit
`7e01a1bf5c70fc6167d49c345d3bf80596e9a79b`, using `lean -j1` and default proof
limits. Frozen preparation SHA-256:
`08c50af5fe4edcd54ccf7f8c48909aeb1507cadd45e252035ccde0aca8874b14`.
The compiler path, executable identities and all nine dependency revisions
match that preparation and accepted V291 core environment metadata. This is
source-matched provenance, not a new compiler-version query or acceptance.

`lean-toolchain` selects `leanprover/lean4:v4.28.0`; `lake-manifest.json` pins
Mathlib `8f9d9cff6bd728b17a24e163c9402775d9e6a365` and eight companion packages.
External library objects came from the upstream compiled cache for those
revisions. No full Mathlib source rebuild is claimed. The formal source and
build manifests are repository-verifier provenance, not native inputs to these
targets; the Lake manifest is also the actual dependency lock.

## Portable seven-module reproduction

Run in a separate clean checkout with the pinned Lean/Lake toolchain available.
The commands below are documentation, not an admission to run on the shared
motu host, where existing rh_collab reservation/resource rules still apply.
They compile fresh project objects and logs outside the frozen candidate.

```sh
set -eu
lake exe cache get
lean --version
V294_REPRO_ROOT=$PWD
V294_REPRO_DIR=$(mktemp -d)
export V294_REPRO_DIR
mkdir "$V294_REPRO_DIR/objects" "$V294_REPRO_DIR/logs"
V294_REPRO_LIBS=$(python3 -B - <<'PYLIBS'
import json
from pathlib import Path
root = Path.cwd()
lock = json.loads((root / 'lake-manifest.json').read_text())
print(':'.join(str(root / '.lake/packages' / p['name'] / '.lake/build/lib/lean')
               for p in lock['packages']))
PYLIBS
)
export LEAN_PATH="$V294_REPRO_DIR/objects:$V294_REPRO_LIBS"
v294_compile() (
  cd "$V294_REPRO_ROOT/$1"
  lean -j1 -o "$V294_REPRO_DIR/objects/$2.olean" "$2.lean" \
    > "$V294_REPRO_DIR/logs/$2.log" 2>&1
)
v294_compile research/candidates/v287-twisted-localization-bound TwistedLocalizationBound
v294_compile research/candidates/v288-endpoint-mass-r4 EndpointMass
v294_compile research/candidates/v291-endpoint-cover EndpointCoeffDeficit
v294_compile research/candidates/v291-endpoint-cover EndpointBounds
v294_compile research/candidates/v294-semiprime-deficit-pricing SemiprimePricing
v294_compile research/candidates/v294-semiprime-deficit-pricing SymmetricPricing
v294_compile research/candidates/v294-semiprime-deficit-pricing CombinedAudit
python3 -B - <<'PYCHECK'
import hashlib, json, os, re
from pathlib import Path
base = Path('research/candidates/v294-semiprime-deficit-pricing')
logs = Path(os.environ['V294_REPRO_DIR']) / 'logs'
for item in json.loads((base / 'FREEZE.json').read_text())['files']:
    assert hashlib.sha256(Path(item['path']).read_bytes()).hexdigest() == item['sha256']
for name in ['TwistedLocalizationBound', 'EndpointMass', 'EndpointCoeffDeficit',
             'EndpointBounds', 'SemiprimePricing', 'SymmetricPricing']:
    assert (logs / (name + '.log')).read_bytes() == b''
def parse(text):
    owned = [{'declaration': n, 'module': m} for n, m in
             re.findall(r'^V294_OWNED declaration=(\S+) module=(\S+)$', text, re.M)]
    axioms = [{'declaration': n, 'axioms': [a.strip() for a in ax.split(',') if a.strip()]}
              for n, ax in re.findall(
                  r'^V294_AXIOMS declaration=(\S+) axioms=\[([^\]]*)\]$', text, re.M)]
    names = [r['declaration'] for r in owned]
    assert len(names) == len(set(names)) == len(axioms) == 66
    assert names == [r['declaration'] for r in axioms]
    assert {r['module'] for r in owned} == {'SemiprimePricing', 'SymmetricPricing'}
    assert not ({a for r in axioms for a in r['axioms']} -
                {'propext', 'Classical.choice', 'Quot.sound'})
    return owned, axioms
fresh = parse((logs / 'CombinedAudit.log').read_text())
retained = parse((base / 'evidence/CombinedAudit.log').read_text())
assert fresh == retained
record = json.loads((base / 'evidence/BUILD_RESULT.json').read_text())
assert fresh[0] == record['defining_module_records']
assert fresh[1] == record['complete_constant_axioms']
print('PASS: seven fresh project modules and 66 complete permitted-axiom records')
print('Objects and logs:', logs.parent)
PYCHECK
```

All seven exits must be zero and all six mathematical logs empty. Compare the
complete owned-module and axiom inventories, not merely counts. Object bytes
may differ across platforms, so portable reproduction does not require object
hash equality across platforms. Compilation alone does not establish intended
mathematical scope.

## Independent review and repository registration

The independent review freshly rebuilt all seven project modules and compiled
`review/ExpectedGraphSurface.lean` and `review/ExpectedGraphAudit.lean` against
those fresh objects. All nine exits were zero with no warnings or retries;
all seven project objects and raw logs matched the selected author evidence.
The harness contains 41 permitted-axiom records covering its owned constants.
For reproduction in the same shell after the seven-module recipe, run:

```sh
v294_compile research/candidates/v294-semiprime-deficit-pricing/review ExpectedGraphSurface
v294_compile research/candidates/v294-semiprime-deficit-pricing/review ExpectedGraphAudit
```

Require both exits zero, an empty `ExpectedGraphSurface.log`, and the complete
41-record harness inventory and axioms equal to retained reviewer evidence;
use reviewer-owned `review/audit_schema.py` for its structured format.
The semantic review inspected all six exact endpoints, literal definitions and
shared box/W hypotheses; `J_B` on the localized/pricing conclusions; constants
512 and 1024; prices `M*graphBudget` and `2*M*graphBudget`; arbitrary bounded
finite prime sets; both orientations, squares and zero degrees. Exact harness definitions,
results and declaration counts are retained in reviewer evidence. Root alone
owns release registration and canonical promotion.

The frozen candidate uses structured `V294_OWNED declaration=... module=...`
and `V294_AXIOMS declaration=... axioms=[...]` records, including multiline
axiom lists. The pinned `tools/axiom_records.py` accepts standard Lean
`#print axioms` output only, and `verify_current_proofs.py` expects bare
marker/declaration lines. The supplemental `evidence/normalize_audit.py`
validates a strict raw-owned/raw-axiom/canonical-author bijection and emits one
`V294_COMPAT_DECL` line and standard quoted axiom line per declaration. It
preserves raw declaration and axiom-list order and retains defining modules.
It rejects malformed, duplicate, missing, extra, legacy-key and forbidden-axiom
records, checks the public/generated partition, and verifies the raw log hash
against the author build. The projection is deterministic derived metadata,
not Lean/kernel stdout; endpoint, definition and direct-dependency output
remains in the unchanged full raw log. Its header records the raw log, author
audit and renderer SHA-256 values.

After the fresh raw-audit comparison above, reproduce the compatibility output:

```sh
python3 -B research/candidates/v294-semiprime-deficit-pricing/evidence/normalize_audit.py \
  --raw "$V294_REPRO_DIR/logs/CombinedAudit.log" \
  --author-audit research/candidates/v294-semiprime-deficit-pricing/evidence/AUTHOR_AUDIT.json \
  --output "$V294_REPRO_DIR/logs/AUDIT_COMPAT.log"
cmp "$V294_REPRO_DIR/logs/AUDIT_COMPAT.log" \
  research/candidates/v294-semiprime-deficit-pricing/evidence/AUDIT_COMPAT.log
```

The raw compiled audit must be byte-identical for this provenance-preserving
projection. A different platform's pretty-printing may require a separately
reviewed provenance record even if its declarations and axioms agree; do not
silently replace the frozen stdout or author identity. No compiler is invoked
by the renderer. Local normalization checks included the unchanged parser
round trip and 11 duplicate/missing/extra/schema/forbidden negative cases.
Independent review reran the renderer on its own fresh raw audit, obtained
identical compatibility bytes, and cross-checked the legacy parser records.
[review/COMPAT_REVIEW.json](review/COMPAT_REVIEW.json) records that PASS.
Neither frozen parser nor raw log was changed. `python3 tools/verify_current_proofs.py`
checks registered evidence and is not a kernel build or a candidate-acceptance
command.
