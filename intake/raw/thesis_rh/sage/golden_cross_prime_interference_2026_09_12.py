"""Exact arithmetic check of receipt 336's recorded level-167 prime wave.

Uses only Python's standard library. No Brandt recomputation or Lean build.
Field elements are (r,s) = r+s*sqrt(5), with rational r,s.
"""
import ast
from fractions import Fraction as F
import hashlib
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
SOURCE = HERE / '_out/336_wave_function_across_golden_rungs.jsonl'
OUT = HERE / '_out/golden_cross_prime_interference_2026_09_12.json'


def add(x, y):
    return (x[0] + y[0], x[1] + y[1])


def neg(x):
    return (-x[0], -x[1])


def mul(x, y):
    return (x[0]*y[0] + 5*x[1]*y[1], x[0]*y[1] + x[1]*y[0])


def affine(node):
    """Parse the recorded affine polynomial in PARI's y, without eval."""
    if isinstance(node, ast.Constant) and isinstance(node.value, int):
        return (F(node.value), F(0))
    if isinstance(node, ast.Name) and node.id == 'y':
        return (F(1, 2), F(1, 2))
    if isinstance(node, ast.UnaryOp) and isinstance(node.op, ast.USub):
        return neg(affine(node.operand))
    if isinstance(node, ast.BinOp):
        a, b = affine(node.left), affine(node.right)
        if isinstance(node.op, ast.Add):
            return add(a, b)
        if isinstance(node.op, ast.Sub):
            return add(a, neg(b))
        if isinstance(node.op, ast.Mult):
            return mul(a, b)
    raise ValueError(ast.dump(node))


def rank(rows):
    a = [list(row) for row in rows]
    r = 0
    for j in range(len(a[0])):
        k = next((k for k in range(r, len(a)) if a[k][j]), None)
        if k is None:
            continue
        a[r], a[k] = a[k], a[r]
        pivot = a[r][j]
        a[r] = [x/pivot for x in a[r]]
        for k in range(len(a)):
            if k != r:
                scale = a[k][j]
                a[k] = [x-scale*y for x, y in zip(a[k], a[r])]
        r += 1
    return r


data = [json.loads(s) for s in SOURCE.read_text().splitlines()]
rung = next(s for s in data if s.get('tag') == 'rung' and s.get('P') == 167)
gold = rung['golden'][0]
assert gold['label'] == '-phi'
nodes = ast.parse(gold['wave_head'], mode='eval').body.elts
coeff = [affine(x) for x in nodes]
primes = rung['primes'][:len(coeff)]
one, zero = (F(1), F(0)), (F(0), F(0))
a2, a3, a5 = coeff[:3]
assert add(add(mul(a2, a2), a2), neg(one)) == zero
assert add(a2, a3) == a5 == neg(one)
assert mul(a2, a3) == neg(one)

# Every entry of the full cross-prime Gram kernel, exactly. The second
# component is the coefficient of delta*sqrt(5) for unequal normalized weights.
gram = [[mul(a, b)[0] for b in coeff] for a in coeff]
weighted_sqrt5 = [[mul(a, b)[1] for b in coeff] for a in coeff]
for i, (r, s) in enumerate(coeff):
    for j, (t, u) in enumerate(coeff):
        assert gram[i][j] == r*t + 5*s*u
        assert weighted_sqrt5[i][j] == r*u + s*t
assert rank(gram) == 2
assert gram[0][1] == -1 and weighted_sqrt5[0][1] == 0
# The coherent (2,3,-5) coefficient relation is in the kernel of both parts.
for matrix in (gram, weighted_sqrt5):
    assert all(row[0] + row[1] - row[2] == 0 for row in matrix)

# Exact vector-valued specialization with a nontrivial rational positive metric.
vectors = [[F(((i+2)*(j+3)) % 11 - 5, j+1) for j in range(4)]
           for i in range(len(coeff))]
metric = [F(1), F(2), F(1, 3), F(5, 2)]
def inner(v, w):
    return sum(g*x*y for g, x, y in zip(metric, v, w))
X = [sum(c[0]*v[j] for c, v in zip(coeff, vectors)) for j in range(4)]
Y = [sum(c[1]*v[j] for c, v in zip(coeff, vectors)) for j in range(4)]
diag = sum(gram[i][i]*inner(v, v) for i, v in enumerate(vectors))
whole = sum(gram[i][j]*inner(v, w) for i, v in enumerate(vectors)
            for j, w in enumerate(vectors))
assert whole == inner(X, X) + 5*inner(Y, Y)
irr = sum(weighted_sqrt5[i][j]*inner(v, w) for i, v in enumerate(vectors)
          for j, w in enumerate(vectors))
assert irr == 2*inner(X, Y)

# Numerical norm inputs from the existing PARI receipt, not newly certified.
poles = [json.loads(s) for s in
         (HERE / '_out/338_born_rule_rankin_selberg_photon.jsonl').read_text().splitlines()]
norms = [float(s['petersson']) for s in poles
         if s.get('tag') == 'C_pole' and s.get('P') == 167]
delta_abs = abs((norms[0]-norms[1])/(norms[0]+norms[1]))
report = {
    'status': 'exact checks of recorded coefficients; no upstream or Lean rebuild',
    'source_sha256': hashlib.sha256(SOURCE.read_bytes()).hexdigest(),
    'level': 167, 'recorded_primes': primes,
    'coefficients_r_plus_s_sqrt5': [[str(r), str(s)] for r, s in coeff],
    'a2_plus_a3_eq_a5_eq_minus_one': True, 'a2_times_a3_eq_minus_one': True,
    'equal_weight_gram': [[str(x) for x in row] for row in gram],
    'unequal_weight_sqrt5_part': [[str(x) for x in row] for row in weighted_sqrt5],
    'gram_rank': rank(gram), 'all_144_gram_entries_checked': True,
    'all_144_weight_correction_entries_checked': True,
    'coherent_2_3_minus_5_relation_checked': True,
    'vector_check_full_energy': str(whole), 'vector_check_diagonal_only': str(diag),
    'vector_check_cross_term': str(whole-diag),
    'petersson_receipt_abs_normalized_weight_imbalance': delta_abs,
    'two_prime_remainder_coefficient_from_receipt': 5*(1-delta_abs**2)/4,
    'embedding_sign_not_inferred_from_receipt_order': True,
}
OUT.write_text(json.dumps(report, indent=2)+'\n')
print(json.dumps({k: v for k, v in report.items()
                  if k not in ('equal_weight_gram', 'unequal_weight_sqrt5_part')}, indent=2))
