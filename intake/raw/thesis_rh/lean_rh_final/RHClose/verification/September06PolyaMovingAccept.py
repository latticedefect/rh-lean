"""Validate completed moving-weight checks and save a source/receipt recovery copy.

Run after the acceptance MCP session exited zero and root's final host
process check was empty. This script launches no Lean or dependency process.
"""
import hashlib
import json
from pathlib import Path
import re
import shutil

root = Path(__file__).resolve().parents[2]
v = root / 'RHClose/verification'
prefix = 'September06PolyaMoving'
allowed = {'propext', 'Classical.choice', 'Quot.sound'}


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def read(path):
    return json.loads(path.read_text())


def axioms(path):
    output = path.read_text()
    assert not re.search(r'warning:|error:|sorryAx', output), path
    rows = re.findall(r"'([^']+)' depends on axioms: \[([^]]*)\]", output)
    for name, raw in rows:
        assert {x.strip() for x in raw.split(',') if x.strip()} <= allowed, name
    return [name for name, _ in rows]


names = read(v / f'{prefix}.public-declarations.json')
modules = {}
for module, expected in names.items():
    source = root / 'RHClose' / f'{module}.lean'
    pub = re.findall(r'^(?:noncomputable )?(?:def|theorem|lemma|instance)\s+(\w+)',
                     source.read_text(), re.M)
    assert [f'RHClose.{module}.{n}' for n in pub] == expected
    candidates = []
    for path in v.glob(f'September06{module}Attempt*.json'):
        receipt = read(path)
        if receipt['exit_code'] == 0 and receipt['source_sha256'] == sha(source):
            candidates.append(path)
    assert candidates, module
    path = max(candidates, key=lambda p: p.stat().st_mtime)
    receipt = read(path)
    assert receipt['output_sha256'] == sha(path.with_suffix('.out'))
    assert axioms(path.with_suffix('.out')) == expected
    assert receipt['dependency_builds'] is False and receipt['lean_num_threads'] == 2
    for relative, digest in receipt['cache_sha256'].items():
        assert sha(root / relative) == digest
    modules[module] = {
        'source_sha256': sha(source), 'names': expected,
        'public_declarations': len(expected), 'selected_receipt': path.name,
        'cache_sha256': receipt['cache_sha256'],
    }

combined = read(v / f'{prefix}Axioms.json')
assert combined['exit_code'] == 0
assert combined['source_sha256'] == sha(v / f'{prefix}Axioms.lean')
assert combined['output_sha256'] == sha(v / f'{prefix}Axioms.out')
assert axioms(v / f'{prefix}Axioms.out') == [n for group in names.values() for n in group]

requests = 0
for session, expected_count, memory in [('September06PolyaMoving', 11, 4096)]:
    receipt = read(v / f'{session}.safe-mcp.json')
    requested = read(v / f'{session}.safe-mcp-requests.json')
    assert receipt['transport'] == 'actual lean-lsp-mcp over MCP stdio'
    assert receipt['max_normal_file_workers'] == 1
    assert receipt['max_serial_scratch_workers'] == 1
    assert receipt['lean_memory_limit_mb'] == memory
    assert receipt['dependency_builds_disabled'] is True
    assert len(receipt['requests']) == len(requested) == expected_count
    for entry, request in zip(receipt['requests'], requested):
        assert entry['request'] == request
        assert entry['source_sha256'] == sha(Path(request['arguments']['file_path']))
        response = entry['response']
        assert not response.get('isError', response.get('is_error', False))
        data = response['structuredContent']
        if request['name'] == 'lean_verify':
            assert set(data['axioms']) <= allowed and data['warnings'] == []
        else:
            result = data['result']
            assert result['success'] is True and result['partial'] is False
            assert result['timed_out'] is False and result['failed_dependencies'] == []
            assert all(item['severity'] == 'info' for item in result['items'])
    requests += expected_count

gate = (root / 'RHClose/Gate.lean').read_text().splitlines()
for module, group in names.items():
    assert gate.count(f'import RHClose.{module}') == 1
    for name in group:
        assert gate.count(f'#print axioms {name}') == 1

previous_count = 0
for file in ['September06PolyaEnergyLimits.accepted-manifest.json',
             'September06PolyaProbabilityContraction.accepted-manifest.json',
             'September06PolyaPrimeTail.accepted-manifest.json']:
    for module, info in read(v / file)['modules'].items():
        assert sha(root / 'RHClose' / f'{module}.lean') == info['source_sha256']
        previous_count += 1
chapter_hash = 'be3610b86b85fc8a8b3fcd2a6099e1c3066c0bc4509dffc434f446a509083053'
assert sha(root.parents[1] / '04_substrate/chapter.md') == chapter_hash

process = read(v / 'September06PolyaMovingProcessExit.json')
assert process['combined_CLI_exit_code'] == process['guarded_MCP_session_exit_code'] == 0
assert process['completed_MCP_requests'] == 11
assert process['final_host_lean_lake_process_check'] == 'empty'

manifest = {
    'result': 'ACCEPTED', 'date': '2026-09-06', 'RH_proved': False,
    'modules': modules, 'public_declarations_audited': sum(map(len, names.values())),
    'allowed_axioms': sorted(allowed), 'actual_guarded_MCP_acceptance_requests': requests,
    'MCP_acceptance_sessions_exit_code': [0],
    'MCP_transport_cleanup': 'An ignored BaseSubprocessTransport event-loop-closed exception appeared after all 11 successful responses. Exit0 and final host check empty; raw output retained.',
    'compiler_lane': 'unowned; all Sol agents returned their lanes',
    'final_lean_lake_process_check': 'empty; independently checked by root before freezing',
    'resource_limits': 'One CLI at a time, never overlapping MCP; guarded MCP at most one normal and one serial scratch worker. Two threads; 4096 MiB for every selected, combined and MCP process. No dependency or project build.',
    'Gate_scope': 'Four imports and 24 queries match the passed isolated audit; full Gate not built.',
    'chapter4_sha256': chapter_hash, 'previous_proof_sources_unchanged': previous_count,
    'mathematical_boundary': 'Fixed compact C1 moving prime sum/rate limits are proved. The actual Phi-cutoff epsilon adapter, full prime-rate summability/limit, continuum-energy identity and sharp energy comparison remain unproved. No rate-to-energy implication is assumed.',
}
files = [root / 'RHClose' / f'{module}.lean' for module in names]
files += [root / 'RHClose' / f for f in [
    'Gate.lean', 'AGENTS.md', 'AGENT-RECOVERY-2026-09-06.md',
    'ASSET-INVENTORY-2026-09-06.md', 'POLYA-MOVING-WEIGHT-2026-09-06.md',
]]
for pattern in [
    'September06PolyaMoving*', 'September06MovingPrimeReuseAudit.md',
    'September06ExistingComparisonReuse.md', 'September06PolyaExteriorReview.md',
    'September06PolyaSharpThresholdAnalysis.md', 'September06ContinuumReuse*',
    'September06SafeLeanMcp.py', 'September06WeightedSelectedCheck.py',
]:
    files.extend(p for p in v.glob(pattern) if p.is_file())
files = sorted(set(files))
target = v / f'{prefix}.accepted-manifest.json'
recovery = v / f'{prefix}Recovery'
assert not target.exists() and not recovery.exists(), 'Preserve prior acceptance artifacts'
manifest['files_sha256'] = {str(p.relative_to(root)): sha(p) for p in files}
target.write_text(json.dumps(manifest, indent=2) + '\n')
files.append(target)
recovery.mkdir()
copied = {}
for source in files:
    relative = source.relative_to(root)
    destination = recovery / relative
    destination.parent.mkdir(parents=True, exist_ok=True)
    shutil.copy2(source, destination)
    assert sha(destination) == sha(source)
    copied[str(relative)] = sha(destination)
(recovery / 'manifest.json').write_text(json.dumps(copied, indent=2) + '\n')
print(json.dumps({'accepted_manifest': str(target), 'manifest_sha256': sha(target),
                  'public_declarations': manifest['public_declarations_audited'],
                  'MCP_acceptance_requests': requests, 'recovery_files': len(copied)}, indent=2))
