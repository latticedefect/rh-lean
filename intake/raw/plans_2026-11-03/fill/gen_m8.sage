# gen_m8.sage -- data generator for FillM8.lean (receipt-style).  Run:  sage gen_m8.sage   (Sage 10.9, no network, no install)
#
# PROPOSAL (filled before the run): for every prime 11 <= q <= 300 produce the 2-isogeny graph of the supersingular
# j-invariants in GF(q^2) with Phi_2 (FLT's classical modular polynomial of level 2), the Eichler masses 12/|Aut|, the
# Frobenius j -> j^q (the Fricke / Atkin-Lehner involution), and, where the numbers stay small, an exact rational
# LDL^T certificate of  N = s M (8 - B^2) + m m^T,  s = sum m = (q-1)/2.   Verdict criteria: row sums 3, B(i,j)
# mass-self-adjoint, sum m = (q-1)/2, n = number of supersingular j, the charpoly (and the weighted digraph) agree with
# Sage's BrandtModule(q).hecke_matrix(2).  Nothing here is trusted: every row of the output is re-checked by Lean's kernel.
import json, sys
from sage.schemes.elliptic_curves.ell_finite_field import supersingular_j_polynomial

def nonresidue(q):
    for a in range(2, q):
        if pow(a, (q - 1) // 2, q) == q - 1:
            return a

def level(q, want_ldl=True):
    Fq = GF(q)
    R = PolynomialRing(Fq, 'x'); x = R.gen()
    nr = nonresidue(q)
    F = GF(q**2, 's', modulus=x**2 - nr)
    s = F.gen()
    def coords(e):
        c = e.polynomial().list()
        c = [int(t) for t in c] + [0] * (2 - len(c))
        return (int(c[1]), int(c[0]))            # (b, a) for e = a + b s : sort key puts GF(q) first
    P = supersingular_j_polynomial(q).change_ring(F)
    roots = set(P.roots(multiplicities=False))
    if q % 3 == 2: roots.add(F(0))
    if q % 4 == 3: roots.add(F(1728))
    js = sorted(roots, key=coords)
    n = len(js)
    idx = {j: i for i, j in enumerate(js)}
    RY = PolynomialRing(F, 'Y'); Y = RY.gen()
    def phi2(a):
        return (Y**3 + (-a**2 + 1488*a - 162000)*Y**2 + (1488*a**2 + 40773375*a + 8748000000)*Y
                + (a**3 - 162000*a**2 + 8748000000*a - 157464000000000))
    B = [[0]*n for _ in range(n)]
    for i, a in enumerate(js):
        ms = 0
        for r, m in phi2(a).roots():
            assert r in idx, ("Phi2 root not supersingular", q, a, r)
            B[i][idx[r]] += int(m); ms += int(m)
        assert ms == 3
    mass = [3 if j == F(1728) else (2 if j == F(0) else 6) for j in js]    # 12/|Aut|, q > 3
    fr = [idx[j**q] for j in js]
    # structural asserts (also re-checked by the kernel)
    assert sum(mass) == (q - 1)//2, (q, sum(mass))
    assert all(mass[i]*B[i][j] == mass[j]*B[j][i] for i in range(n) for j in range(n))
    assert all(fr[fr[i]] == i and mass[fr[i]] == mass[i] for i in range(n))
    assert all(B[fr[i]][fr[j]] == B[i][j] for i in range(n) for j in range(n))
    # cross-check against Sage's quaternionic Brandt matrix
    H = BrandtModule(q).hecke_matrix(2)
    Bm = matrix(ZZ, B)
    assert H.charpoly() == Bm.charpoly(), "charpoly mismatch"
    iso = False
    for M in (Bm, Bm.transpose()):
        G1 = DiGraph(matrix(ZZ, H), weighted=True, loops=True, multiedges=False)
        G2 = DiGraph(M, weighted=True, loops=True, multiedges=False)
        if G1.is_isomorphic(G2, edge_labels=True):
            iso = True; break
    out = dict(q=int(q), n=int(n), B=[[int(t) for t in row] for row in B], mass=[int(t) for t in mass], fr=[int(t) for t in fr],
               js=[list(coords(j)) for j in js], nonres=int(nr), brandt_iso=bool(iso),
               charpoly=str(Bm.charpoly()))
    # LDL^T of N = s M (8 - B^2) + m m^T
    S = (q - 1)//2
    Mm = diagonal_matrix(QQ, mass)
    Bq = matrix(QQ, B)
    N = S * Mm * (8*identity_matrix(QQ, n) - Bq*Bq) + matrix(QQ, [[mass[i]*mass[j] for j in range(n)] for i in range(n)])
    assert N == N.transpose()
    L = identity_matrix(QQ, n); D = [QQ(0)]*n
    ok = True
    for k in range(n):
        D[k] = N[k, k] - sum(L[k, t]**2 * D[t] for t in range(k))
        if D[k] < 0: ok = False; break
        if D[k] == 0:
            if k != n - 1: ok = False; break
            # last pivot zero: row k of L determined by elimination as usual; rows below do not exist
            for i in range(k + 1, n): pass
            continue
        for i in range(k + 1, n):
            L[i, k] = (N[i, k] - sum(L[i, t]*L[k, t]*D[t] for t in range(k))) / D[k]
    if ok:
        Dm = diagonal_matrix(QQ, D)
        ok = (L * Dm * L.transpose() == N) and all(d >= 0 for d in D)
    out['ldl_ok'] = bool(ok)
    if ok:
        out['L'] = [[[int(L[i, j].numerator()), int(L[i, j].denominator())] for j in range(n)] for i in range(n)]
        out['D'] = [[int(d.numerator()), int(d.denominator())] for d in D]
        out['ldl_digits'] = max(len(str(abs(int(L[i, j].numerator())))) + len(str(int(L[i, j].denominator())))
                                for i in range(n) for j in range(n))
        out['D_zero_count'] = sum(1 for d in D if d == 0)
    return out

if __name__ == '__main__':
    qs = [q for q in primes(11, 301)]
    res = []
    for q in qs:
        r = level(q)
        print(q, r['n'], 'iso' if r['brandt_iso'] else 'NOISO', 'ldl', r['ldl_ok'], r.get('ldl_digits'), r.get('D_zero_count'), flush=True)
        res.append(r)
    json.dump(res, open('m8_levels.json', 'w'), default=int)
