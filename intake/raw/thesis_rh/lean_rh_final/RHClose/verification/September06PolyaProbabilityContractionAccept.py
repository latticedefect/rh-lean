"""Validate completed receipts and freeze this bounded continuation's work.

Run only after both guarded MCP sessions exited zero and the final host
Lean/Lake process check was empty. No proof processes are launched here.
"""
import hashlib
import json
from pathlib import Path
import re
import shutil

root = Path(__file__).resolve().parents[2]
verification = root / 'RHClose/verification'
prefix = 'September06PolyaProbabilityContraction'
allowed = {'propext', 'Classical.choice', 'Quot.sound'}


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def read_json(path):
    return json.loads(path.read_text())


def axiom_reports(path):
    output = path.read_text()
    assert not re.search(r'warning:|error:|sorryAx', output), path
    reports = re.findall(r"'([^']+)' depends on axioms: \[([^]]*)\]", output)
    for name, raw in reports:
        assert {a.strip() for a in raw.split(',') if a.strip()} <= allowed, name
    return [name for name, _ in reports]


names = read_json(verification / f'{prefix}.public-declarations.json')
tags = {
    'PolyaProbability': 'September06PolyaProbabilityAttempt10',
    'PolyaContraction': 'September06PolyaContractionAttempt2',
    'PolyaKernelComparisonObstruction': 'September06PolyaKernelComparisonAttempt4',
}
modules = {}
for module, tag in tags.items():
    source = root / 'RHClose' / f'{module}.lean'
    receipt = read_json(verification / f'{tag}.json')
    output = verification / f'{tag}.out'
    public = re.findall(r'^(?:noncomputable )?(?:def|theorem|lemma|instance)\s+(\w+)',
                        source.read_text(), re.M)
    assert [f'RHClose.{module}.{name}' for name in public] == names[module]
    assert axiom_reports(output) == names[module]
    assert receipt['exit_code'] == 0
    assert receipt['source_sha256'] == digest(source)
    assert receipt['output_sha256'] == digest(output)
    assert receipt['dependency_builds'] is False
    assert receipt['lean_num_threads'] == 2
    for relative, expected in receipt['cache_sha256'].items():
        assert digest(root / relative) == expected, relative
    modules[module] = {
        'source_sha256': digest(source), 'names': names[module],
        'public_declarations': len(public), 'selected_receipt': f'{tag}.json',
        'cache_sha256': receipt['cache_sha256'],
    }

combined = read_json(verification / f'{prefix}Axioms.json')
assert combined['exit_code'] == 0
assert combined['source_sha256'] == digest(verification / f'{prefix}Axioms.lean')
assert combined['output_sha256'] == digest(verification / f'{prefix}Axioms.out')
assert axiom_reports(verification / f'{prefix}Axioms.out') == [
    name for group in names.values() for name in group
]

request_count = 0
for session, count, memory in [
    (prefix, 9, 6144), ('September06PolyaKernelComparison', 2, 4096)
]:
    receipt = read_json(verification / f'{session}.safe-mcp.json')
    requested = read_json(verification / f'{session}.safe-mcp-requests.json')
    assert receipt['transport'] == 'actual lean-lsp-mcp over MCP stdio'
    assert receipt['max_normal_file_workers'] == 1
    assert receipt['max_serial_scratch_workers'] == 1
    assert receipt['lean_memory_limit_mb'] == memory
    assert receipt['dependency_builds_disabled'] is True
    assert len(receipt['requests']) == len(requested) == count
    for entry, request in zip(receipt['requests'], requested):
        assert entry['request'] == request
        assert entry['source_sha256'] == digest(Path(request['arguments']['file_path']))
        response = entry['response']
        assert not response.get('isError', response.get('is_error', False))
        structured = response['structuredContent']
        if request['name'] == 'lean_verify':
            assert set(structured['axioms']) <= allowed
            assert structured['warnings'] == []
        else:
            result = structured['result']
            assert result['success'] is True and result['partial'] is False
            assert result['timed_out'] is False and result['failed_dependencies'] == []
            assert all(item['severity'] == 'info' for item in result['items'])
    request_count += count

gate = (root / 'RHClose/Gate.lean').read_text()
for module, group in names.items():
    assert gate.splitlines().count(f'import RHClose.{module}') == 1
    for name in group:
        assert gate.splitlines().count(f'#print axioms {name}') == 1

previous = read_json(verification / 'September06PolyaEnergyLimits.accepted-manifest.json')
for module, info in previous['modules'].items():
    assert digest(root / 'RHClose' / f'{module}.lean') == info['source_sha256']
chapter = root.parents[1] / '04_substrate/chapter.md'
chapter_hash = 'be3610b86b85fc8a8b3fcd2a6099e1c3066c0bc4509dffc434f446a509083053'
assert digest(chapter) == chapter_hash

manifest = {
    'result': 'ACCEPTED', 'date': '2026-09-06', 'RH_proved': False,
    'modules': modules, 'public_declarations_audited': sum(map(len, names.values())),
    'allowed_axioms': sorted(allowed), 'actual_guarded_MCP_requests': request_count,
    'MCP_sessions_exit_code': [0, 0],
    'final_lean_lake_process_check': 'empty; independently checked by root before freezing',
    'compiler_lane': 'unowned; all three Sol agents finished and returned their lanes',
    'Gate_scope': 'Three imports and 36 queries match the passed isolated audit; full Gate not built.',
    'resource_limits': 'One serialized CLI, never overlapping MCP; MCP one normal file worker and one serial scratch worker. Two Lean threads; 6144 MiB heavy environment, 4096 MiB elementary kernel module. No dependency or project build.',
    'chapter4_sha256': chapter_hash,
    'previous_six_energy_modules_unchanged': True,
    'numerical_and_asymptotic_results': 'Exploratory only; no certified numerical lower bound, finite-prime zero-gap theorem, or prime-rate limit is accepted.',
}
files = [root / 'RHClose' / f'{module}.lean' for module in names]
files += [root / 'RHClose' / relative for relative in [
    'Gate.lean', 'AGENTS.md', 'AGENT-RECOVERY-2026-09-06.md',
    'ASSET-INVENTORY-2026-09-06.md', 'POLYA-PROBABILITY-CONTRACTION-2026-09-06.md',
]]
patterns = [
    'September06PolyaProbability*', 'September06PolyaContractionAttempt*',
    'September06PolyaKernelComparison*', 'September06PolyaComparison*',
    'September06PolyaNullDirectionsAudit.md', 'September06PolyaPrimeTailAudit.md',
    'September06SafeLeanMcp.py', 'September06WeightedSelectedCheck.py',
]
for pattern in patterns:
    files.extend(p for p in verification.glob(pattern) if p.is_file())
files = sorted(set(files))
target = verification / f'{prefix}.accepted-manifest.json'
recovery = verification / f'{prefix}Recovery'
assert not target.exists() and not recovery.exists(), 'Preserve existing accepted snapshots'
manifest['files_sha256'] = {str(p.relative_to(root)): digest(p) for p in files}
target.write_text(json.dumps(manifest, indent=2) + '\n')
files.append(target)
recovery.mkdir()
copied = {}
for source in files:
    relative = source.relative_to(root)
    destination = recovery / relative
    destination.parent.mkdir(parents=True, exist_ok=True)
    shutil.copy2(source, destination)
    assert digest(destination) == digest(source)
    copied[str(relative)] = digest(destination)
(recovery / 'manifest.json').write_text(json.dumps(copied, indent=2) + '\n')
print(json.dumps({'accepted_manifest': str(target), 'manifest_sha256': digest(target),
                  'public_declarations': manifest['public_declarations_audited'],
                  'MCP_requests': request_count, 'recovery_files': len(copied)}, indent=2))
