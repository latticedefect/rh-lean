# Step 1: the icosian ring, pi of reduced norm 167, O = I cap pi I pi^-1; index, discriminant, Eichler checks.
# Usage (repo root): sage -python compute/sage/icosian_167/ic_build.py <data_dir>
import sys, os, json, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from ic_core import *
from sage.all import QQ, ZZ, matrix, vector, factor
from itertools import product as iprod

OUT = sys.argv[1]; t0 = time.time()
units = icosian_units()
U = matrix(QQ, [coords(u) for u in units])
MI = hnf(U)
assert MI.nrows() == 8 and is_order(MI)
Iring = Ideal(MI, 1)
G_I = Iring.gram()                  # 2 Tr(nrd)
detI = G_I.det()
nunits = qfmin_count(G_I, 4)    # elements of reduced norm 1
assert nunits == 120
disc_I = matrix(QQ, [[Tr(K((elt(r) * elt(s)).reduced_trace())) for s in MI.rows()] for r in MI.rows()]).det()

# pi: a + b i + c j + d k, integers, pure part orthogonal to (1,1,1) (b + c + d = 0), a^2+b^2+c^2+d^2 = 167
cands = []
for a in range(0, 13):
    for b in range(-12, 13):
        for c in range(-12, 13):
            d = -b - c
            if a * a + b * b + c * c + d * d == 167:
                cands.append((a, b, c, d))
cands.sort(key=lambda t: (-t[0], t))
a, b, c, d = cands[0]
pi = A(a) + b * qi + c * qj + d * qk
assert pi.reduced_norm() == 167
piv = coords(pi); assert is_sub(matrix(QQ, [piv]), MI)
pinv = pi ** -1
Mconj = hnf(matrix(QQ, [coords(pi * elt(r) * pinv) for r in MI.rows()]))
assert is_order(Mconj) and Mconj != MI
MO = intersect(MI, Mconj)
assert is_order(MO)
index = MO.det() / MI.det()
O = Ideal(MO, 1)
G_O = O.gram(); detO = G_O.det()
disc_O = matrix(QQ, [[Tr(K((elt(r) * elt(s)).reduced_trace())) for s in MO.rows()] for r in MO.rows()]).det()
# reduced discriminant: d(O) = d_K^4 * N(discrd)^2  =>  N(discrd) = sqrt(|disc_O| / 625)
Nrd_disc = (abs(disc_O) / 625).sqrt()
# Eichler: O contains Z[phi] + 167*I, squarefree reduced discriminant (167) at a split place => hereditary = Eichler
assert is_sub(167 * MI, MO)
nO1 = qfmin_count(G_O, 4)
res = {
    'n_units_I': len(units), 'I_basis_rows': [[str(x) for x in r] for r in MI.rows()],
    'gram_2TrNrd_det_I': str(detI), 'disc_trd_I': str(disc_I),
    'pi_candidates_hex_plane': [list(t) for t in cands], 'pi': [a, b, c, d], 'nrd_pi': 167,
    'O_basis_rows': [[str(x) for x in r] for r in MO.rows()],
    'index_I_over_O': str(1 / index if index < 1 else index), 'index_expected': 167 ** 2,
    'gram_2TrNrd_det_O': str(detO), 'ratio_det': str(detO / detI),
    'disc_trd_O': str(disc_O), 'N_reduced_disc_O': str(Nrd_disc), 'N_reduced_disc_expected': 167 ** 2,
    'O_is_order': True, 'O_contains_167I': True, 'O1_units': nO1, 'secs': round(time.time() - t0, 2),
}
json.dump(res, open(os.path.join(OUT, 'build.json'), 'w'), indent=1)
print(json.dumps({k: v for k, v in res.items() if 'rows' not in k}, indent=1))
