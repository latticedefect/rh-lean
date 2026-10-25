"""Exact phase-generator algebra from cuboctahedral ordered-pair orbits.

Uses integer/Fraction arithmetic only. The trigonometric continuation and
stability formulas are proved in the accompanying note, not sampled here.
"""
from fractions import Fraction as Q
from itertools import permutations, product
from pathlib import Path
import json

root = Path(__file__).resolve().parent
data = json.loads((root / '_out/kissing_pair_rotation_projection_2026_09_12.json').read_text())
V = list(map(tuple, data['vertices']))
n = len(V)
checks = 0


def check(x):
    global checks
    assert x
    checks += 1


def mul(a, b):
    return [[sum(a[i][k] * b[k][j] for k in range(len(b)))
             for j in range(len(b[0]))] for i in range(len(a))]


def scale(c, a):
    return [[c * v for v in row] for row in a]


def trans(a):
    return list(map(list, zip(*a)))


def add(a, b):
    return [[x + y for x, y in zip(r, s)] for r, s in zip(a, b)]


def trace(a):
    return sum(a[i][i] for i in range(len(a)))


I = [[int(i == j) for j in range(n)] for i in range(n)]
zero = scale(0, I)
idx = {v: i for i, v in enumerate(V)}
antipode = [idx[tuple(-x for x in v)] for v in V]
C = [[int(j == antipode[i]) for j in range(n)] for i in range(n)]
orbits = [set(map(tuple, x)) for x in data['groups']['proper_rotations']['orbits']]
oi = {p: i for i, o in enumerate(orbits) for p in o}
swap = [oi[(antipode[i], antipode[j])] for o in orbits for i, j in [min(o)]]
pairs = [(i, j) for i, j in enumerate(swap) if i < j]
check(len(pairs) == 2)
odd = [[[int((r, c) in orbits[i]) - int((r, c) in orbits[j])
         for c in range(n)] for r in range(n)] for i, j in pairs]
S = next(a for a in odd if a == trans(a))
A = next(a for a in odd if a == scale(-1, trans(a)))
P = scale(Q(1, 8), mul(S, S))
Z = mul(C, P)
check(mul(P, P) == P)
check(trans(P) == P)
check(trace(P) == 6)
check(mul(S, S) == scale(8, P))
check(mul(A, A) == scale(-8, P))
check(mul(S, A) == scale(8, Z))
check(mul(A, S) == scale(-8, Z))
check(mul(Z, Z) == P)
check(trace(Z) == 0)
check(mul(C, C) == I)
for B in (S, A):
    check(mul(C, mul(B, C)) == scale(-1, B))
    check(mul(P, B) == B == mul(B, P))
    check(all(sum(row) == 0 for row in B))
    check(all(sum(row) == 0 for row in trans(B)))

# An explicit three-copy doublet: even quadratic functions and their S-images.
E = [[x*y, y*z, z*x] for x, y, z in V]
O = mul(S, E)
I3 = [[int(i == j) for j in range(3)] for i in range(3)]
check(mul(trans(E), E) == scale(4, I3))
check(mul(trans(O), O) == scale(32, I3))
check(mul(trans(E), O) == scale(0, I3))
check(mul(C, E) == E)
check(mul(C, O) == scale(-1, O))
check(mul(A, E) == O)
check(mul(A, O) == scale(-8, E))
check(mul(P, E) == E)
check(mul(P, O) == O)
check(P == add(scale(Q(1, 4), mul(E, trans(E))),
               scale(Q(1, 32), mul(O, trans(O)))))

group = []
for p in permutations(range(3)):
    parity = (-1) ** sum(p[i] > p[j] for i in range(3) for j in range(i+1, 3))
    for signs in product((-1, 1), repeat=3):
        if parity * signs[0] * signs[1] * signs[2] != 1:
            continue
        g = [idx[tuple(signs[k] * v[p[k]] for k in range(3))] for v in V]
        group.append(g)
        for B in (S, A, P, Z):
            check([[B[g[i]][g[j]] for j in range(n)] for i in range(n)] == B)
        Eg = [E[g[i]] for i in range(n)]
        Og = [O[g[i]] for i in range(n)]
        r = scale(Q(1, 4), mul(trans(E), Eg))
        check(r == scale(Q(1, 32), mul(trans(O), Og)))
        check(Eg == mul(E, r))
        check(Og == mul(O, r))

# Exact Burnside trace on the explicit three-dimensional representation:
# average |trace(r)|^2 = 1 proves complex irreducibility.
characters = [trace(scale(Q(1, 4), mul(trans(E), [E[g[i]] for i in range(n)])))
              for g in group]
check(sum(c*c for c in characters) == len(group))

receipt = {
    'exact_checks_passed': checks,
    'active_dimension': int(trace(P)), 'complement_dimension': n-int(trace(P)),
    'inversion_signature_on_active': [3, 3],
    'S': S, 'A': A, 'C': C, 'P': [[str(x) for x in row] for row in P],
    'Z': [[str(x) for x in row] for row in Z],
    'even_basis_unnormalized': E, 'odd_basis_unnormalized': O,
    'basis_norm_squares': [4, 32],
    'normalization': 'X=S/sqrt(8), Y=i*A/sqrt(8); X^2=Y^2=Z^2=P; XY=iZ',
    'boundary': 'Finite geometry and phase algebra only. No physical time law, blocked-mode rule, or xi resonance identity.'
}
out = root / '_out' / (Path(__file__).stem + '.json')
out.write_text(json.dumps(receipt, indent=2) + '\n')
print(f'{checks} exact checks passed; active dimension 6 = 3 x 2; photon annihilated by S,A.')
print(out)
