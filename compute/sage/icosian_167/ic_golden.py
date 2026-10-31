# P2 follow-up: the eigenspace V = ker(B(2)^2 + 5 B(2) + 5) and the action of every B(P) on it, against the golden pair
# 167a of S_2(Gamma_0(167)) (base change: a_(l) = a_l^2 - 2l at inert l, a_P = a_p at P | p split).
# Also the B(2) spectrum summary. Usage (repo root): sage -python compute/sage/icosian_167/ic_golden.py <data_dir>
import sys, os, json
from sage.all import ZZ, QQ, matrix, identity_matrix, PolynomialRing, ModularSymbols, RealField

D = sys.argv[1]
R = PolynomialRing(QQ, 'x'); x = R.gen()
cls = json.load(open(os.path.join(D, 'classes.json'))); h = len(cls['e'])
names = ['2', '3', '11a', '11b', '19a', '19b', '29a', '29b', '31a', '31b']
B = {}; Nn = {}
for n in names:
    d = json.load(open(os.path.join(D, f'B_{n}.json')))
    M = matrix(QQ, h, h)
    for i, row in enumerate(d['B_sparse_rows']):
        for j, v in row:
            M[i, j] = v
    B[n] = M; Nn[n] = d['norm']
V = (B['2'] ** 2 + 5 * B['2'] + 5 * identity_matrix(QQ, h)).right_kernel()
basis = V.basis_matrix()   # rows
out = {'dim_V': int(V.dimension())}
S0 = ModularSymbols(167, 2, sign=1).cuspidal_subspace().decomposition()
gold = [A for A in S0 if A.dimension() == 2][0]
for n in names:
    # action of B(n) on V (V is B(n)-stable since everything commutes): column-vector convention
    C = basis * B[n].transpose()
    coeffs = basis.solve_left(C)   # C = coeffs * basis
    cp = R(coeffs.charpoly('x'))
    if n in ('2', '3'):
        l = int(n); pred = R((gold.hecke_matrix(l) ** 2 - 2 * l).charpoly('x'))
    else:
        pred = R(gold.hecke_matrix(Nn[n]).charpoly('x'))
    out[n] = {'charpoly_on_V': str(cp), 'predicted_from_167a': str(pred), 'match': bool(cp == pred)}
    print(n, out[n], flush=True)
# B(2) spectrum summary (float, from the analysis factorisation)
an = json.load(open(os.path.join(D, 'analysis.json')))
ev = an['B2_cusp_eigenvalues_sorted']
out['B2_summary'] = {'photon': 5, 'n_cusp': len(ev), 'min': min(ev), 'max': max(ev),
                     'n_distinct_4dp': len(set(round(t, 4) for t in ev)),
                     'cusp_factor_degrees_mult': an['primes']['2']['cusp_charpoly_factor_degrees']}
json.dump(out, open(os.path.join(D, 'golden.json'), 'w'), indent=1)
