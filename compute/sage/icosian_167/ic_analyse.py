# Step 4: checks (row sums, Eichler symmetry, commutativity) and the registered predictions P1-P4.
# Usage (repo root): sage -python compute/sage/icosian_167/ic_analyse.py <data_dir>
import sys, os, json, time
from sage.all import (ZZ, QQ, matrix, diagonal_matrix, PolynomialRing, ModularSymbols, DirichletGroup, RealIntervalField,
                      RealField, sqrt, ones_matrix, vector, identity_matrix)

D = sys.argv[1]; t0 = time.time()
R = PolynomialRing(ZZ, 'x'); x = R.gen()
cls = json.load(open(os.path.join(D, 'classes.json')))
e = cls['e']; h = len(e)
names = ['2', '3', '11a', '11b', '19a', '19b', '29a', '29b', '31a', '31b']
conj = {'11a': '11b', '19a': '19b', '29a': '29b', '31a': '31b'}
inert = {'2': 2, '3': 3}
B = {}; Nn = {}
for n in names:
    d = json.load(open(os.path.join(D, f'B_{n}.json')))
    M = matrix(ZZ, h, h, sparse=False)
    for i, row in enumerate(d['B_sparse_rows']):
        for j, v in row:
            M[i, j] = v
    B[n] = M; Nn[n] = d['norm']
out = {'h': h, 'primes': {}}
Dinv = diagonal_matrix(QQ, [QQ(1) / t for t in e])
one = vector(ZZ, [1] * h)
# ---- checks ----
comm = {}
for a in names:
    for b in names:
        if a < b:
            comm[f'{a},{b}'] = bool(B[a] * B[b] == B[b] * B[a])
out['commute_all_pairs'] = all(comm.values()); out['commute_pairs_checked'] = len(comm)


def realroots(f, prec=200):
    RI = RealIntervalField(prec)
    rts = f.roots(RI, multiplicities=False)
    return rts


# ---- Q-side predictions for base change (Jacquet-Langlands + Langlands base change) ----
S0 = ModularSymbols(167, 2, sign=1).cuspidal_subspace()
assert S0.dimension() == 14
eps = [c for c in DirichletGroup(835, QQ) if c.conductor() == 5 and c.order() == 2][0]
S1 = ModularSymbols(eps, 2, sign=1).cuspidal_subspace().new_subspace()
d1 = S1.dimension()
out['S2_Gamma0_167_dim'] = 14; out['S2_835_chi5_new_dim'] = int(d1)
y = R.gen()


def bc_factor(n):
    """Predicted base-change factor of the cusp charpoly of B(P) (degree 14 + d1/2)."""
    if n in inert:
        l = inert[n]
        f0 = (S0.hecke_matrix(l) ** 2 - 2 * l).charpoly('x')
        g = (S1.hecke_matrix(l) ** 2 + 2 * l).charpoly('x')       # chi5(l) = -1; pairs f, f x chi5 = conj(f)
    else:
        p = Nn[n]
        f0 = S0.hecke_matrix(p).charpoly('x')
        g = S1.hecke_matrix(p).charpoly('x')                      # chi5(p) = +1
    g = R(g); f0 = R(f0)
    sq = g.factor(); half = R(1)
    for fac, m in sq:
        assert m % 2 == 0, ('chi5 part not a square', n)
        half *= fac ** (m // 2)
    return f0, half


spec2 = None
for n in names:
    M = B[n]; q = Nn[n]
    rec = {'norm': q}
    rec['row_sums_ok'] = bool(M * one == (q + 1) * one)
    S = Dinv * M
    rec['eichler_symmetric_diag(1/e)B'] = bool(S == S.transpose())
    cp = R(M.charpoly('x'))
    m_eis = 0; c = cp
    while c(q + 1) == 0:
        c = c // (x - (q + 1)); m_eis += 1
    rec['eisenstein_multiplicity'] = m_eis
    cusp = c
    rec['minus_(N+1)_multiplicity'] = int(sum(m for f, m in cusp.factor() if f == x + q + 1))
    fac = cusp.factor()
    rec['cusp_charpoly_factor_degrees'] = sorted([[int(f.degree()), int(m)] for f, m in fac], reverse=True)
    # Ramanujan, rigorous root isolation
    bound2 = 4 * q
    worst = None; allreal = True; ok = True
    roots_all = []
    for f, m in fac:
        rts = realroots(f)
        if len(rts) != f.degree():
            allreal = False
        for r in rts:
            roots_all += [r] * int(m)
            if not (r * r < bound2):
                ok = False
            if worst is None or abs(r).upper() > abs(worst).upper():
                worst = r
    rec['cusp_all_real'] = allreal
    rec['ramanujan_ok'] = ok
    rec['max_abs_cusp'] = float(abs(worst).center()); rec['bound_2sqrtN'] = float(2 * sqrt(RealField(53)(q)))
    rec['max_abs_over_bound'] = rec['max_abs_cusp'] / rec['bound_2sqrtN']
    # base change prediction
    f0, half = bc_factor(n)
    bc = f0 * half
    rec['bc_factor_degree'] = int(bc.degree())
    qq, rr = cusp.quo_rem(bc)
    rec['bc_divides_cusp'] = bool(rr == 0)
    if rr == 0:
        rem = qq
        if n in inert:
            ok2 = all(m % 2 == 0 for f, m in rem.factor())
            rec['non_bc_part_is_square'] = bool(ok2)
        rec['non_bc_degree'] = int(rem.degree())
    if n in conj:
        rec['charpoly_equals_conjugate_prime'] = bool(cp == R(B[conj[n]].charpoly('x')))
    if n == '2':
        g = x ** 2 + 5 * x + 5
        mult = 0; c2 = cusp
        while c2 % g == 0:
            c2 = c2 // g; mult += 1
        rec['P2_mult_y2+5y+5'] = mult
        f0_2 = R((S0.hecke_matrix(2)).charpoly('x'))
        rec['T2_charpoly_S2_167_factored'] = str(f0_2.factor())
        rec['golden_factor_from_T2'] = str(R((S0.hecke_matrix(2) ** 2 - 4).charpoly('x')).factor())
        spec2 = sorted(float(r.center()) for r in roots_all)
        rec['cusp_factorisation'] = str(fac)
    else:
        rec['cusp_factorisation'] = str(fac)
    out['primes'][n] = rec
    print(n, {k: v for k, v in rec.items() if k not in ('cusp_factorisation', 'cusp_charpoly_factor_degrees')}, flush=True)

out['B2_cusp_eigenvalues_sorted'] = spec2
out['secs'] = round(time.time() - t0, 1)
json.dump(out, open(os.path.join(D, 'analysis.json'), 'w'), indent=1)
print('commute', out['commute_all_pairs'], out['commute_pairs_checked'], 'secs', out['secs'])
