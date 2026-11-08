# V298 portable proof reproduction

This portable recipe has **not been executed**. The recorded native author
build and independent 40-module reproduction both passed, followed by complete
axiom audits, independent intended-object review and root acceptance. Those
completed native runs are documented in ../review/REVIEW.md; this relocatable
recipe is separate documentation, not another executed validation.
The [scope](SCOPE.md) separates the unconditional combined estimate from
`ProjectedTwoWidthBound -> RiemannHypothesis`; H remains open.

Use a separate clean checkout containing the exact V298 candidate, all 23
planned upstream sources, and both final review harnesses. Requirements are
Python 3, Git and the pinned Lean/Lake toolchain via elan. Retain Lean 4.28.0,
Mathlib `8f9d9cff6bd728b17a24e163c9402775d9e6a365` and all eight companion
package revisions in `lake-manifest.json`. Do not update the lock. Cache
retrieval uses the network. These commands do not grant execution on the shared
motu host, where driver and resource admission rules still apply.

The author/review plans and native runners retain historical absolute toolchain,
cache and workspace paths. They are provenance, not relocatable commands. This
recipe translates each planned mathematical source relative to the recorded
repository root and builds fresh objects under a new temporary directory. It
uses `review/ExpectedSurface.lean` and `review/ExpectedAudit.lean` directly;
there is no V298 `correction-r2` target.

From the root of the separate checkout, verify the selected input pins first:

```sh
set -eu
python3 -B - <<'PYPINS'
import hashlib, json
from pathlib import Path
root = Path.cwd().resolve()
base = root / 'research/candidates/v298-projected-reader-r1'
pins = {
    'AUTHOR_BUILD_PLAN.json': '79c2c319c1f160624cb5aee116c8f859625b5eea53a4a8472127719cc9735835',
    'SOURCE_PREPARATION.json': '8bdc23589eb0a21c0ad5b3fad5903f1255d723f48c08c68cf0a06eaf487b37e8',
    'AUTHOR_FREEZE.json': 'fc04863ac6a39b50df9ab7ae851563560e770c3962e07bafeb2b2e3797e498ee',
    'audit_schema.py': 'b255836470c35fcb0322281f06bf397f74a379feff0a8c66ac780032f12664e3',
    'review/REBUILD_PLAN.json': '3ff00a296057db8f9dca8bdda9882aed24758139d7bf9af39824c7b1041de0ba',
    'review/ExpectedSurface.lean': 'f261c361b990403020648d4360e52b901402edf227b5373592da0cccd9a01176',
    'review/ExpectedAudit.lean': '2a2371601a0c6af75116d85eeeaf1c465b66368d9669913179e1c5d779e4833f',
}
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
for name, expected in pins.items():
    assert sha(base / name) == expected, name
assert (root / 'lean-toolchain').read_text().strip() == 'leanprover/lean4:v4.28.0'
assert sha(root / 'lake-manifest.json') == 'e3ce02d32872a6142e5db68c9ef1766b4ffa59758068a95186bdfed926749942'
plan = json.loads((base / 'AUTHOR_BUILD_PLAN.json').read_text())
assert len(plan['modules']) == 38
for module, original in plan['modules'].items():
    source = root / Path(original).relative_to(Path(plan['repository']))
    assert source.resolve().is_relative_to(root) and source.name == module + '.lean'
    assert sha(source) == plan['pins'][original], module
print('Selected plan/source pins match; no proof build or axiom audit yet.')
PYPINS

# Retrieve compiled dependency cache for the unchanged lock.
lake exe cache get
```

Build the 38 planned author modules, then the two independent harnesses. This
code verifies dependency revisions and compiler version, uses default proof
limits with `-j1`, stops at the first compiler failure, and saves fresh command,
source, object and log identities. Keep the printed output directory, including
any failure evidence.

```sh
python3 -B - <<'PYBUILD'
import hashlib, json, os, subprocess, tempfile
from pathlib import Path
root = Path.cwd().resolve()
base = root / 'research/candidates/v298-projected-reader-r1'
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
load = lambda p: json.loads(p.read_text())
plan = load(base / 'AUTHOR_BUILD_PLAN.json')
review = load(base / 'review/REBUILD_PLAN.json')
assert sha(base / 'AUTHOR_BUILD_PLAN.json') == '79c2c319c1f160624cb5aee116c8f859625b5eea53a4a8472127719cc9735835'
assert sha(base / 'review/REBUILD_PLAN.json') == '3ff00a296057db8f9dca8bdda9882aed24758139d7bf9af39824c7b1041de0ba'
assert sha(root / 'lake-manifest.json') == 'e3ce02d32872a6142e5db68c9ef1766b4ffa59758068a95186bdfed926749942'
lock = load(root / 'lake-manifest.json')
for package in lock['packages']:
    actual = subprocess.check_output(['git', '-C', str(root / '.lake/packages' / package['name']),
                                      'rev-parse', 'HEAD'], text=True).strip()
    assert actual == package['rev'], package['name']
version = subprocess.check_output(['lean', '--version'], text=True).strip()
assert 'version 4.28.0,' in version
assert 'commit 7e01a1bf5c70fc6167d49c345d3bf80596e9a79b' in version
out = Path(tempfile.mkdtemp(prefix='v298-reproduce-'))
(out / 'objects').mkdir()
(out / 'logs').mkdir()
print('Retain fresh build evidence:', out, flush=True)
env = {k: v for k, v in os.environ.items() if not k.startswith('LEAN')}
libraries = [root / '.lake/packages' / p['name'] / '.lake/build/lib/lean' for p in lock['packages']]
env['LEAN_PATH'] = ':'.join(map(str, [out / 'objects'] + libraries))
modules = {m: root / Path(p).relative_to(Path(plan['repository'])) for m, p in plan['modules'].items()}
dependencies = dict(plan['project_dependencies'])
for module in ('ExpectedSurface', 'ExpectedAudit'):
    modules[module] = base / 'review' / (module + '.lean')
    dependencies[module] = review['harness_dependencies'][module]
assert len(modules) == 40
records = {}
for module, source in modules.items():
    assert source.resolve().is_relative_to(root)
    expected = (plan['pins'][plan['modules'][module]] if module in plan['modules']
                else review['review_files'][module + '.lean'])
    assert sha(source) == expected, module
    assert set(dependencies[module]) <= set(records), module
    obj, log = out / 'objects' / (module + '.olean'), out / 'logs' / (module + '.log')
    command = ['lean', '-j1', '-o', str(obj), str(source)]
    with log.open('xb') as stream:
        result = subprocess.run(command, cwd=source.parent, env=env, stdout=stream, stderr=subprocess.STDOUT)
    records[module] = {'source': str(source), 'source_sha256': expected, 'source_sha256_after': sha(source),
        'command': command, 'cwd': str(source.parent), 'exit_code': result.returncode,
        'object': str(obj), 'object_sha256': sha(obj) if obj.exists() else None,
        'log': str(log), 'log_sha256': sha(log),
        'dependency_object_sha256': {d: records[d]['object_sha256'] for d in dependencies[module]}}
    (out / 'BUILD_RECORDS.json').write_text(json.dumps({'lean_version': version,
        'dependency_git_heads': {p['name']: p['rev'] for p in lock['packages']},
        'lean_path': env['LEAN_PATH'], 'targets': records}, indent=2) + '\n')
    if result.returncode:
        raise SystemExit('Compiler failed: ' + module + '; retain ' + str(log))
    assert sha(source) == expected, 'Source changed during build: ' + module
    if module not in ('ProjectedAudit', 'ExpectedAudit'):
        assert log.read_bytes() == b'', 'Inspect unexpected diagnostics: ' + str(log)
print('40 fresh targets compiled. Complete audit reconciliation and scope review remain required.', flush=True)
PYBUILD
```

These builds trust compiled Mathlib and companion caches at the locked
revisions. They do not rebuild Mathlib from source or reproduce the historical
machine's binary identities. Object bytes can vary across platforms; keep the
fresh platform's evidence. Only the new temporary directory supplies project
objects. The recipe never imports development or accepted project `.olean`
files and never runs the historical native author/reviewer runners.

Retain `ProjectedAudit.log` and `ExpectedAudit.log` as raw compiler output.
Reconcile every `V298_MODULE`, `V298_OWNED`, `V298_AXIOMS` and `V298_DIRECT`
record using the frozen `audit_schema.py` grammar. Require the exact ordered
823 owned/private/generated declarations and 823 axiom records, not merely
matching counts; require the recorded 1,635 external direct constants and 307
defining modules. The independent audit contains those same candidate records
plus `V298_REVIEW_*` records for `ExpectedSurface`; reconcile all harness-owned
and direct records with the final independent evidence. Reject malformed,
missing, duplicate, extra or forbidden-axiom records. Allowed axioms are only
`propext`, `Classical.choice` and `Quot.sound`.

The complete direct-used source/object identity union and all literal endpoint
surfaces also require reconciliation. Compilation and this recipe alone are
not independent mathematical acceptance. `evidence/lean-full-check.log` is a
derived compatibility projection; it does not replace either raw audit. The
final native review/validation, portable metadata verification, root acceptance
and Git publication are separate records and gates.
