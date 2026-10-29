"""brandt_sos: compute and check the Brandt matrices B(n), n ≤ NMAX, of BrandtModule(p) (Sage), save to an npz.
Usage: sage -python bs_brandt.py p NMAX out.npz out_checks.json
Computes B(ℓ) for primes ℓ ≤ NMAX directly; B(ℓ^k) by the Hecke recursion; B(4), B(8), B(9), B(25) also directly
(recursion check). Checks: integer entries ≥ 0, row sums = σ₁(n), d-reversibility (d = 1/w), primitive counts
A_m = B(ℓ^m) − B(ℓ^{m−2}) ≥ 0, and (if p ≤ CHARPOLY_MAX) charpoly(B(ℓ)) = (x − ℓ − 1)·charpoly(T_ℓ | S₂(Γ₀(p)))."""
import sys, json, time
import numpy as np
from sage.all import BrandtModule, CuspForms, sigma, prime_range, QQ, PolynomialRing, matrix

CHARPOLY_MAX = 1100
p, NMAX, out, outj = int(sys.argv[1]), int(sys.argv[2]), sys.argv[3], sys.argv[4]
t0 = time.time()
BM = BrandtModule(p)
H = int(BM.dimension())
w = [int(x) for x in BM.monodromy_weights()]
chk = {'p': p, 'H': H, 'weights': w, 'NMAX': NMAX}
B = {}
Mx = {}
for l in prime_range(2, NMAX + 1):
    if l == p:
        continue
    t = time.time()
    M = BM.hecke_matrix(l)
    Mx[l] = M
    B[l] = np.array(M, dtype=np.int64)
    print(f"B({l}) {time.time() - t:.2f}s", flush=True)
# convention: rows or columns sum to σ(ℓ)?
l0 = 2 if p != 2 else 3
rows_ok = bool(np.all(B[l0].sum(axis=1) == l0 + 1))
cols_ok = bool(np.all(B[l0].sum(axis=0) == l0 + 1))
chk['row_sums_sigma'] = rows_ok
chk['col_sums_sigma'] = cols_ok
transpose = (not rows_ok) and cols_ok
chk['transposed'] = transpose
if transpose:
    B = {k: v.T.copy() for k, v in B.items()}
I = np.eye(H, dtype=np.int64)
for l in list(B):
    k = 1
    while l ** (k + 1) <= NMAX:
        prev = I if k == 1 else B[l ** (k - 1)]
        B[l ** (k + 1)] = B[l] @ B[l ** k] - l * prev
        k += 1
# recursion check vs direct
rec = {}
for n in (4, 8, 9, 25):
    if n in B and n % p:
        Dn = np.array(BM.hecke_matrix(n), dtype=np.int64)
        if transpose:
            Dn = Dn.T
        rec[n] = bool(np.array_equal(Dn, B[n]))
chk['recursion_equals_direct'] = rec
d = 1.0 / np.array(w, dtype=float)
nonneg, rowsum, rev = True, True, 0.0
for n, M in B.items():
    nonneg &= bool((M >= 0).all())
    rowsum &= bool(np.all(M.sum(axis=1) == int(sigma(n, 1))))
    GP = d[:, None] * M
    rev = max(rev, float(np.abs(GP - GP.T).max()))
chk['entries_nonneg_integer'] = nonneg
chk['row_sums_equal_sigma1'] = rowsum
chk['reversibility_max_defect'] = rev
prim = True
for l in prime_range(2, NMAX + 1):
    if l == p:
        continue
    m = 2
    while l ** m <= NMAX:
        Am = B[l ** m] - (I if m == 2 else B[l ** (m - 2)])
        prim &= bool((Am >= 0).all())
        m += 1
chk['primitive_counts_nonneg'] = prim
if p <= CHARPOLY_MAX:
    S = CuspForms(p, 2)
    R = PolynomialRing(QQ, 'x')
    x = R.gen()
    cp = {}
    for l in prime_range(2, min(NMAX, 50) + 1):
        if l == p:
            continue
        cb = Mx[l].charpoly('x')
        cs = R(S.hecke_polynomial(l, 'x')) * (x - (l + 1))
        cp[int(l)] = bool(R(cb) == cs)
    chk['charpoly_equals_eis_times_cusp'] = cp
chk['seconds'] = round(time.time() - t0, 1)
np.savez(out, p=p, w=np.array(w), **{f"B{n}": M for n, M in B.items()})
json.dump(chk, open(outj, 'w'), indent=1)
print(json.dumps(chk))
