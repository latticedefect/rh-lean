"""Independently parse the Lean literal tables and compare to the frozen export.

This checks the generated Lean text, without importing/running its generator.
Kernel verification is a separate obligation recorded in the build receipts.
"""
import ast
from fractions import Fraction
import hashlib
import json
from pathlib import Path
import re

HERE = Path(__file__).resolve().parent
SOURCE = HERE.parent / 'HomShellData167.lean'
TYPES = HERE.parent / 'September06HomShellData167Types.lean'
EXPORT = HERE / 'September06HomShellExport.json'
source = SOURCE.read_text()
data = json.loads(EXPORT.read_text())
sources = {SOURCE: source, TYPES: TYPES.read_text()}

def vector_text(text, name):
    match = re.search(r'\bdef ' + re.escape(name) + r'\s*:', text)
    assert match is not None, ('Missing definition', name)
    assignment = text.index(':=', match.end()) + 2
    match = re.match(r'\s*!\[', text[assignment:])
    assert match is not None, ('Expected literal vector', name)
    start = assignment + match.end() - 1
    depth = 0
    for end in range(start, len(text)):
        if text[end] == '[':
            depth += 1
        elif text[end] == ']':
            depth -= 1
            if depth == 0:
                return text[start:end + 1]
    raise ValueError('Unclosed literal ' + name)

def literal(text, name):
    return ast.literal_eval(vector_text(text, name).replace('!', ''))

def rational(obj):
    return Fraction(obj['num'], obj['den'])

table_names = ['hessian', 'scaledInverse', 'homBasis', 'latticeNorm', 'coordinateBound']
tables = {'normWeight': literal(sources[TYPES], 'normWeight')}
# Verify the public definitions actually select these rows in this order.
# Reading all row files alone would miss an incorrectly wired aggregator.
for name in table_names:
    refs = [part.strip() for part in vector_text(source, name)[1:-1].split(',')]
    assert refs == [f'{name}Row{i}' for i in range(15)], ('Row wiring', name)
    tables[name] = []
for i in range(15):
    row_path = HERE.parent / f'September06HomShellData167Row{i}.lean'
    row_source = row_path.read_text()
    sources[row_path] = row_source
    for name in table_names:
        tables[name].append(literal(row_source, f'{name}Row{i}'))
assert tables['normWeight'] == [1, 1, 167, 167]
assert len(data['hom_lattices']) == 225
seen = set()
for row in data['hom_lattices']:
    i, j = row['i'], row['j']
    assert (i, j) not in seen
    seen.add((i, j))
    assert tables['hessian'][i][j] == row['normalized_hessian']
    assert tables['scaledInverse'][i][j] == [
        [167 * rational(x) for x in line] for line in row['inverse_hessian']]
    assert tables['homBasis'][i][j] == [
        [rational(x) for x in line] for line in row['hom_ideal_basis_in_quaternion_1_i_j_k']]
    assert tables['latticeNorm'][i][j] == rational(row['hom_ideal_norm'])
    assert tables['coordinateBound'][i][j] == row['coordinate_absolute_bounds']
assert seen == {(i, j) for i in range(15) for j in range(15)}
receipt = {
    'source': str(SOURCE), 'source_sha256': hashlib.sha256(source.encode()).hexdigest(),
    'source_files': [{'path': str(path), 'sha256': hashlib.sha256(text.encode()).hexdigest()}
                     for path, text in sources.items()],
    'export_sha256': hashlib.sha256(EXPORT.read_bytes()).hexdigest(),
    'public_aggregator_selects_rows_in_order': True,
    'all_225_pairs_present_once': True,
    'all_six_lean_literal_tables_match_independent_export': True,
    'basis_orientation': 'rows; ambient coefficient map is transpose(P) times z',
    'shell_target': 'quadraticValue H z = 4; normalized reduced norm = 2',
    'kernel_verification': 'separate build and axiom receipts; not asserted by this Python check',
}
HERE.joinpath('September06HomShellIndependentAudit.json').write_text(json.dumps(receipt, indent=2)+'\n')
print(json.dumps(receipt, indent=2))
