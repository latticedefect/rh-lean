"""Quick test (not a receipt): the 2-isogeny walk at 23, where the window form's positivity is a theorem, set beside ζ's.

Tom, 2026-11-19: "okay do that" (look at the 23 walk, where the same positivity is proved, to see which ingredient forces it).
The walk: the Brandt matrix B₂(23) on the three supersingular curves mod 23 (Sage's BrandtModule(23); the YM session's
Level23.brandt23, the theta series of six lattices in its ThetaBrandt23). Each eigenvalue λ of B₂ has the local factor
1 − λu + 2u² = (1 − αu)(1 − βu), αβ = 2; λ = 3 is the photon (α, β = 2, 1), the golden pair λ² + λ − 1 = 0 the rest.

Explicit formula of the walk (the zero side against the walk side):
    closed walks of length k   N_k = Σ_λ (α_λ^k + β_λ^k) = tr P_k(B₂),  P_k = B₂ P_{k−1} − 2 P_{k−2},  P_0 = 2I, P_1 = B₂
    photon                     2^k + 1
    zero side                  c(k) = (N_k − 2^k − 1)/2^{k/2} = Σ_golden 2 cos(k θ),  α = √2 e^{iθ}  (iff λ² ≤ 8, Ramanujan)
The window form on lengths 0 … L: W(φ) = Σ_{m,n} φ(m) φ(n) c(m − n), a Toeplitz form. Its ladder: the minimum λ_min(L).
Then one golden eigenvalue replaced by λ' with λ'² > 8 (a zero off the circle): the first L at which the form goes negative.
Run (repo root): sage -python intake/raw/plans_2026-11-19/walk23/scratch/walk23.py
"""
from sage.all import BrandtModule, matrix, identity_matrix, RealField, QQ, sqrt, polygen, ZZ

R = RealField(300)
B = BrandtModule(23).hecke_matrix(2).change_ring(QQ)
print('B2(23) =', B.rows(), ' charpoly', B.charpoly().factor())
lam = sorted(B.charpoly().roots(ring=RealField(300), multiplicities=False))
print('eigenvalues:', [float(l) for l in lam], ' 2 sqrt 2 =', float(2 * R(2).sqrt()))

K = 30
P = [2 * identity_matrix(QQ, 3), B]
for k in range(2, K + 1):
    P.append(B * P[-1] - 2 * P[-2])
N = [ZZ(p.trace()) for p in P]
print('closed walks N_k (k = 0..12):', N[:13])
c_walk = [R(N[k] - 2 ** k - 1) / R(2) ** (R(k) / 2) for k in range(K + 1)]
gold = [l for l in lam if abs(l - 3) > R('1e-50')]
thetas = [(l / (2 * R(2).sqrt())).arccos() for l in gold]
c_zero = [sum(2 * (k * t).cos() for t in thetas) for k in range(K + 1)]
print('zero side = walk side:', max(abs(a - b) for a, b in zip(c_walk, c_zero)) < R('1e-80'),
      ' angles theta/pi =', [float(t / R.pi()) for t in thetas])


def ladder(c, Lmax):
    import mpmath as mp
    mp.mp.dps = 90
    cm = [mp.mpf(str(v)) for v in c]
    out = []
    for L in range(Lmax + 1):
        T = mp.matrix(L + 1, L + 1)
        for i in range(L + 1):
            for j in range(L + 1):
                T[i, j] = cm[abs(i - j)]
        out.append(R(str(min(mp.eigsy(T, eigvals_only=True)))))
    return out


lad = ladder(c_zero, 12)
print('walk ladder lambda_min(L), L = 0..12:', ['%.3e' % float(v) for v in lad])


def planted(lp, Lmax=40):
    lp = R(lp)
    a = (lp + (lp ** 2 - 8).sqrt()) / 2; b = 2 / a
    keep = [l for l in gold if l > 0]          # keep the 0.618, replace the -1.618
    c = []
    for k in range(Lmax + 1):
        s = sum(2 * (k * (l / (2 * R(2).sqrt())).arccos()).cos() for l in keep)
        s += (a ** k + b ** k) / R(2) ** (R(k) / 2)
        c.append(s)
    lad = ladder(c, Lmax)
    first = next((L for L, v in enumerate(lad) if v < -R('1e-60')), None)
    return first, lad


for lp in ('-2.9', '-2.85', '-2.83', '-2.8285', '3.5', '-4.0'):
    first, lad = planted(lp)
    r = (abs(R(lp)) + (R(lp) ** 2 - 8).sqrt()) / 2 / R(2).sqrt()
    print(f"planted lambda' = {lp} (r = |alpha|/sqrt2 = {float(r):.6f}): first negative window length L = {first};  "
          f"lambda_min at L = 0..8: {['%.2e' % float(v) for v in lad[:9]]}")
