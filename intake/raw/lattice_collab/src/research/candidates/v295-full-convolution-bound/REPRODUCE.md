# V295 portable proof reproduction

Status: author build and complete audit passed; independent intended-object
review passed; root accepted the stated unconditional combined scope. Release
integration and Git publication are separate steps. This portable recipe has
not been executed as part of preparing this file; the completed native runs are
recorded in [review/REVIEW.md](review/REVIEW.md). The mathematical endpoints and
their exclusions are in [README.md](README.md).

## Pins and portability

Use a separate clean checkout of the `lattice-collab` repository containing
this candidate and the seven upstream paths below. Its `lean-toolchain` must
select `leanprover/lean4:v4.28.0`; its `lake-manifest.json` must retain Mathlib
`8f9d9cff6bd728b17a24e163c9402775d9e6a365` and the eight locked companion
packages. Do not update the lock or substitute a similarly named candidate.

The documentation inputs are:

| File | SHA-256 |
| --- | --- |
| `SOURCE_PREPARATION.json` | `37349b221d15416b23466132fd8d768643ebf4f5a07c8079408060ee1e81a9d2` |
| `AUTHOR_BUILD_PLAN.json` | `a844284879559d66c6695bd9d1df4102674d9cccc791fc2773d11c66d81c4355` |

The author plan is historical machine provenance: it includes absolute native
toolchain/cache paths, executable hashes, the original session, and source and
object identities. `author_build.py` and `finalize_evidence.py` implement that
admitted local workflow; they are not advertised as relocatable commands.
The recipe below instead uses the checkout's pinned Lean/Lake environment and
remaps each exact planned source relative to the recorded repository root.
It neither edits the plan nor assumes that its original absolute paths exist.

Run this only on a separately authorized machine. These commands are not an
admission to execute on the shared motu host, whose driver and resource rules
continue to apply. Prerequisites are a POSIX shell, Python 3, Git, and the pinned
Lean/Lake toolchain via elan. Dependency cache retrieval needs network access.

## Verify sources, then build fresh project objects

Start at the root of the separate checkout, the directory containing
`lean-toolchain`, `lake-manifest.json`, and `research/candidates`. The following
preflight checks frozen plan bytes and every selected source against its exact
plan pin. It performs no declaration or axiom audit.

```sh
set -eu
V295_REPRO_ROOT=$PWD
export V295_REPRO_ROOT
python3 -B - <<'PYPINS'
import hashlib, json
from pathlib import Path
root = Path.cwd()
base = root / 'research/candidates/v295-full-convolution-bound'
pins = {
    'SOURCE_PREPARATION.json': '37349b221d15416b23466132fd8d768643ebf4f5a07c8079408060ee1e81a9d2',
    'AUTHOR_BUILD_PLAN.json': 'a844284879559d66c6695bd9d1df4102674d9cccc791fc2773d11c66d81c4355',
}
for name, expected in pins.items():
    assert hashlib.sha256((base / name).read_bytes()).hexdigest() == expected, name
assert (root / 'lean-toolchain').read_text().strip() == 'leanprover/lean4:v4.28.0'
lock = json.loads((root / 'lake-manifest.json').read_text())
mathlib = [p for p in lock['packages'] if p['name'] == 'mathlib']
assert len(mathlib) == 1
assert mathlib[0]['rev'] == '8f9d9cff6bd728b17a24e163c9402775d9e6a365'
plan = json.loads((base / 'AUTHOR_BUILD_PLAN.json').read_text())
old_root = Path(plan['repository'])
for module, old_path in plan['modules'].items():
    relative = Path(old_path).relative_to(old_root)
    source = root / relative
    assert source.name == module + '.lean'
    assert hashlib.sha256(source.read_bytes()).hexdigest() == plan['pins'][old_path], relative
print('Selected source pins match; no proof build or audit performed yet.')
PYPINS

# Retain the lock; fetch its dependency cache, not new dependency revisions.
lake exe cache get
lean --version
python3 -B - <<'PYDEPS'
import json, subprocess
from pathlib import Path
root = Path.cwd()
lock = json.loads((root / 'lake-manifest.json').read_text())
for package in lock['packages']:
    actual = subprocess.check_output(
        ['git', '-C', str(root / '.lake/packages' / package['name']),
         'rev-parse', 'HEAD'], text=True).strip()
    assert actual == package['rev'], package['name']
PYDEPS

V295_REPRO_DIR=$(mktemp -d)
export V295_REPRO_DIR
mkdir "$V295_REPRO_DIR/objects" "$V295_REPRO_DIR/logs"
V295_REPRO_LIBS=$(python3 -B - <<'PYLIBS'
import json
from pathlib import Path
root = Path.cwd()
lock = json.loads((root / 'lake-manifest.json').read_text())
print(':'.join(str(root / '.lake/packages' / p['name'] / '.lake/build/lib/lean')
               for p in lock['packages']))
PYLIBS
)
export LEAN_PATH="$V295_REPRO_DIR/objects:$V295_REPRO_LIBS"
v295_compile() (
  cd "$V295_REPRO_ROOT/$1"
  lean -j1 -o "$V295_REPRO_DIR/objects/$2.olean" "$2.lean" \
    > "$V295_REPRO_DIR/logs/$2.log" 2>&1
)

# Seven upstream modules, selected by their full repository paths.
v295_compile research/candidates/v251-mixed-cell-identities MixedCellIdentities
v295_compile research/candidates/v282-window-lp-findings WindowLPFindings
v295_compile research/candidates/v287-twisted-localization-bound TwistedLocalizationBound
v295_compile research/candidates/v288-endpoint-mass-r4 EndpointMass
v295_compile research/candidates/v291-endpoint-cover EndpointCoeffDeficit
v295_compile research/candidates/v291-endpoint-cover EndpointBounds
v295_compile research/candidates/v291-determinant-transfer-r1 DeterminantTransfer

# Fifteen owned mathematical modules, followed by the author audit.
for V295_REPRO_MODULE in \
  FullConvolutionArithmetic FullConvolutionProduct FullConvolutionInverse \
  FullConvolutionSupport FullConvolutionDescent FullConvolutionNormalization \
  FullConvolutionRenewal FullConvolutionRenewalBound FullConvolutionConstants \
  FullConvolutionMean FullConvolutionPrefixes FullConvolutionLog \
  FullConvolutionAbel FullConvolutionKernel FullConvolutionBound \
  FullConvolutionAudit
do
  v295_compile research/candidates/v295-full-convolution-bound "$V295_REPRO_MODULE"
done

# Fresh independent surface and the corrected audit harness.
v295_compile research/candidates/v295-full-convolution-bound/review ExpectedSurface
v295_compile research/candidates/v295-full-convolution-bound/review/correction-r2 ExpectedAudit
printf 'Fresh project objects and logs: %s\n' "$V295_REPRO_DIR"
```

Check that the displayed compiler is Lean 4.28.0 before continuing if the local
toolchain selection differs. Every compilation must exit zero; `set -e` stops
this sequential recipe at the first failure. Retain that failure and its log
instead of treating a partial build as success. The command uses default Lean
proof limits and `-j1`, and imports project objects only from the newly created
object directory. It does not reuse development or accepted project `.olean`
files. The recipe has 25 final targets. Inspect all 23 mathematical, upstream,
and surface-harness logs for warnings or errors; retain the complete
`FullConvolutionAudit.log` and corrected `ExpectedAudit.log` as raw compiler
output. The original `review/ExpectedAudit.lean` is failed-attempt history and
is deliberately excluded from this successful reproduction recipe.

This fresh project build trusts the upstream compiled Mathlib/dependency cache
for the locked revisions. It is not a fresh source build of Mathlib, a replay
of the original machine's binary identities, or an independent acceptance
review. Object bytes can differ across platforms; preserve each platform's
toolchain, source, dependency, object, command, exit, and log identities rather
than requiring the historical machine's object hashes.

## Reconcile the complete audits

The raw author audit prints the literal intended objects and endpoints, then
`V295_MODULE`, `V295_OWNED`, `V295_AXIOMS`, and `V295_DIRECT` records. Reconcile
every defining-module inventory, including generated/private constants; require
exactly one axiom record per owned constant; reject duplicate, missing, extra,
or malformed records. The only allowed transitive axioms are `propext`,
`Classical.choice`, and `Quot.sound`. Complete declaration and dependency counts
must be derived from the fresh compiled environment and checked against the
reviewed V295 inventory.
The full external direct-used constant union and every source/object identity
must also be checked. An endpoint-only axiom listing is insufficient.

The completed local author workflow retains this raw audit and creates strict
normalized evidence plus a bijective legacy-compatible projection.
`lean-full-check.log` is labelled derived metadata;
`run/FullConvolutionAudit.log` remains the authoritative raw output. Preserve
both and their transformation provenance. The independently reconciled audit
contains 329 candidate constants and exactly 329 candidate axiom records,
including private and generated declarations. Its 1145 directly used external
constants cover 201 defining modules. The 45 independent `ExpectedSurface`
constants have exactly 45 further permitted axiom records. The combined
candidate/harness source/object identity union covers 211 modules. Reconcile
these complete sets and identities, not only their counts. This portable build
recipe does not replace the reviewed metadata-validation workflow.

## Completed independent review and correction history

The independent review checked all fifteen mathematical modules, literal
definitions and quantifiers, actual suppliers, coefficients, all lower
prime-power terms, endpoint hypotheses, and transitive axioms. Its 45 surface
statements are in `review/ExpectedSurface.lean`; its successful audit source is
`review/correction-r2/ExpectedAudit.lean`. The latter is the audit used by the
recipe above. The original `review/ExpectedAudit.lean` and its failed log remain
immutable historical evidence.

The native independent run built the 23 original modules and `ExpectedSurface`
successfully, then the initial `ExpectedAudit` failed to parse because its local
binder used Lean's reserved keyword `prefix`. The separately reviewed correction
changed only that binder and its four uses to `recordPrefix`. One changed-helper
attempt compiled the corrected audit, reusing all 24 successful builds with
zero unchanged-module rebuilds. Thus there are 25 successful final targets,
one initial failed harness attempt, and one corrected attempt. All 23 original
object and log hashes equal the author run; their mathematical logs and the
surface-harness log are clean. The syntax failure did not affect a mathematical
module. Frozen mathematics, scripts, and logs are preserved unchanged.

The retained evidence is `review/INDEPENDENT_BUILD.json` (SHA-256
`206991cb88cf2bc11c3c52dad4ae81669dc49d04b29bf4150e2f78afa16e49a8`).
The successful raw independent audit is
`review/correction-r2/run/ExpectedAudit.log` (SHA-256
`c1d07c5f800bd97e8fc716e7c82507615e5e48f9bddc5174b1cf0be4c689d567`).
All 69 frozen inputs remained intact, and the compiled inventory independently
reproduced the original author audit. Native builds used pinned Lean 4.28.0,
default proof limits, one thread, and the accepted compiled Mathlib and companion
cache; no fresh Mathlib source build is claimed.

The accepted theorem bounds the full convolution and the combined and compensated
readers by `630*(1+Real.log(4*x))^2` for every real `x ≥ 256` and width 2 or 4,
with the actual inverse, coefficient-mass, and prefix suppliers proved
unconditionally. It does not bound the two combined summands separately.
Independent signed-reader control, `TwoWidthBound`, S, I, and RH remain open;
V200's proved uniform transfer and the actual-height connection are preserved.
