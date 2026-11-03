"""u167_wick step 1-2 (registered: ../proposal.md). Sage: level-167 Brandt data, checks, magic angle.
Usage: sage -python s1_data.py <out_dir> ; reads repo B167 from ../scripts/repo_B167.json"""
import sys, json, itertools, time
import numpy as np
from sage.all import BrandtModule, ZZ, QQ, matrix, PolynomialRing, CuspForms, factor
OUT = sys.argv[1]; NMAX = 60; q = 167
t0 = time.time()
Br = BrandtModule(q); h = int(Br.dimension())
w = [int(x) for x in Br.monodromy_weights()]
Tn = {n: Br.hecke_matrix(n) for n in range(1, NMAX + 1)}
print('h', h, 'weights sorted', sorted(w), 'secs', round(time.time() - t0, 1))
Sw = sum(QQ(1) / x for x in w)
print('sum 1/w =', Sw, '(expect 83/6);  sum 1/|O^x| =', Sw / 2, '(expect 83/12)')
# sage convention: does T have row sums or column sums sigma?
T2 = Tn[2]
print('row sums T2', set(sum(T2.row(i)) for i in range(h)), 'col sums', set(sum(T2.column(i)) for i in range(h)))
repo = np.array(json.load(open('compute/receipts/2026-11-02_u167_wick/scripts/repo_B167.json'))['B'])
wrepo = json.load(open('compute/receipts/2026-11-02_u167_wick/scripts/repo_B167.json'))['w']
# isomorphisms Sage T2 -> repo B (possibly transposed): perm p with Sage[p[i],p[j]] = repo[i,j]
S2 = np.array([[int(x) for x in r] for r in T2.rows()])
def isos(S, R, wS, wR):
    n = len(R); res = []
    def rec(p, used):
        i = len(p)
        if i == n: res.append(list(p)); return
        for c in range(n):
            if c in used or wS[c] != wR[i]: continue
            if S[c, c] != R[i, i]: continue
            ok = all(S[c, p[j]] == R[i, j] and S[p[j], c] == R[j, i] for j in range(i))
            if ok: p.append(c); used.add(c); rec(p, used); p.pop(); used.discard(c)
    rec([], set()); return res
out = {}
found = isos(S2, repo, w, wrepo); tr = False
if not found:
    found = isos(S2.T, repo, w, wrepo); tr = True
print('isomorphisms Sage T2 (transposed=%s) -> repo B167: %d' % (tr, len(found)))
Tnp = {n: np.array([[int(x) for x in r] for r in Tn[n].rows()]) for n in Tn}
if tr: Tnp = {n: m.T for n, m in Tnp.items()}
# which isomorphisms are automorphisms-compatible with ALL B(n) (they define a consistent relabelling)? use first; report how many differ on B(3),B(5)
p0 = found[0]
perm = lambda m, p: m[np.ix_(p, p)]
Bn = {n: perm(Tnp[n], p0) for n in Tnp}   # B(n) in the repo class order
amb = 0
for p in found:
    if not all((perm(Tnp[n], p) == Bn[n]).all() for n in (3, 5, 7, 11, 13)): amb += 1
print('isomorphisms that disagree on B(3,5,7,11,13) with the first:', amb)
assert (Bn[2] == repo).all()
wv = np.array(wrepo, float); m = 6.0 / wv
# hecke checks
for n in range(1, NMAX + 1):
    sg = sum(d for d in range(1, n + 1) if n % d == 0)  # n < 167
    assert (Bn[n].sum(axis=1) == sg).all(), n    # row sums sigma^(q)(n)
    assert np.allclose((m[:, None] * Bn[n]), (m[:, None] * Bn[n]).T), n   # m_i B_ij symmetric
print('row sums = sigma^(167)(n) and m_i B_ij(n) symmetric for all n <= %d' % NMAX)
# charpoly check
R = PolynomialRing(QQ, 'x'); x = R.gens()[0]
cp = matrix(QQ, Bn[2].tolist()).charpoly()
S2f = CuspForms(q).hecke_polynomial(2)
print('charpoly B(2) == (x-3)*HeckePoly_S2(2):', cp == (x - 3) * S2f.change_ring(QQ)(x), '| factors', factor(cp))
# metric N = diag(w/6) on column vectors with T = B^T ; photon H = m ; <e_i,H> = 1
N = np.diag(wv / 6.0); H = m.copy()
cos2 = [(N[i, i] * 0 + (1.0)) ** 2 / (N[i, i] * (H @ N @ H)) for i in range(h)]  # <e_i,H>_N = N_ii*H_i = 1
print('<H,H>_N =', H @ N @ H, '(expect 83)')
print('cos^2(e_i,H):', sorted(set(round(c, 12) for c in cos2)), ' 6/(83 w):', [6 / (83 * k) for k in (1, 2, 3)])
print('sum cos^2 =', sum(cos2), ' (e_i are N-orthogonal => 1)  mean =', np.mean(cos2), ' 1/15 =', 1 / 15, ' 1/3 =', 1 / 3)
ang = [float(np.degrees(np.arccos(np.sqrt(c)))) for c in cos2]
print('angles (deg):', sorted(set(round(a, 6) for a in ang)), ' cubic magic angle', float(np.degrees(np.arccos(1 / np.sqrt(3)))))
# eigen-decomposition in the N metric: T = B^T self-adjoint -> use N^{1/2} T N^{-1/2} symmetric
Ns = np.sqrt(np.diag(N)); 
T2m = Bn[2].T.astype(float); S = (Ns[:, None] * T2m) / Ns[None, :]
print('N^{1/2} T2 N^{-1/2} symmetric err', abs(S - S.T).max())
ev, EV = np.linalg.eigh((S + S.T) / 2)
print('T2 eigenvalues', np.round(ev, 6))
assert abs(ev[-1] - 3) < 1e-9 and abs(ev[-2] - 3) > 0.1
print('distinct cusp T2 eigenvalues (min gap)', np.min(np.diff(ev[:-1])))
json.dump({'q': q, 'h': h, 'w': wrepo, 'perm_sage_to_repo': p0, 'transposed': tr, 'n_isos': len(found), 'amb': amb,
           'B': {str(n): Bn[n].tolist() for n in Bn}, 'cos2': cos2, 'angles_deg': ang,
           'T2_eigs': ev.tolist()}, open(OUT + '/brandt167_repo_order.json', 'w'))
print('secs', round(time.time() - t0, 1))
