"""
266_witness_plancherel_limit.sage (2026-09-02)

The p -> infinity limit of the Born-Krein witness of 231/252/254 by Serre's
equidistribution (uniform Brandt weights): x_l = a_f(l)/sqrt(l) ~ mu_l,
mu_l = (l+1)/((l^{1/2}+l^{-1/2})^2 - x^2) * (1/pi) sqrt(1 - x^2/4) dx on [-2,2],
independent across primes; a_f(l^r)/l^{r/2} = U_r(x_l/2).
Design c_m = Lambda(m)(1+1/m)/2 on prime powers m <= e^{L/2} (231).
  Q_E^inf = E[z^2], Q_J^inf = E[sgn(x_2) z^2], z = sum_l z_l, z_l = sum_r c_{l^r} U_r(x_l/2).
Gates: int dmu_l = 1; E[x^2] = 1 + 1/l; E[U_r] = [r even].
Prints the limits, the CLT scatter at dim = 111, and the 231/254 tower values.
Receipt: _out/266_witness_plancherel_limit.json
"""
import json, os
import mpmath as mp
from sage.all import factor, is_prime_power, prime_divisors, log as slog

HERE = os.path.dirname(os.path.abspath(__file__))
OUT = os.path.join(HERE, "_out", "266_witness_plancherel_limit.json")
mp.mp.dps = 25


def mu_density(l):
    l = mp.mpf(l)
    def f(x):
        return (l + 1) / ((mp.sqrt(l) + 1 / mp.sqrt(l)) ** 2 - x * x) * mp.sqrt(1 - x * x / 4) / mp.pi
    return f


def E(l, func):
    f = mu_density(l)
    return mp.quad(lambda x: f(x) * func(x), [-2, 0, 2])


def U(r, y):
    """Chebyshev U_r(y) by recurrence."""
    u0, u1 = mp.mpf(1), 2 * y
    if r == 0:
        return u0
    for _ in range(r - 1):
        u0, u1 = u1, 2 * y * u1 - u0
    return u1


def design(L):
    X = mp.e ** (mp.mpf(L) / 2)
    cm = {}
    m = 2
    while m <= X:
        if is_prime_power(m):
            l = prime_divisors(m)[0]
            cm[m] = mp.log(l) * (1 + mp.mpf(1) / m) / 2
        m += 1
    return cm


def limits(L):
    cm = design(L)
    primes = sorted({prime_divisors(m)[0] for m in cm})
    per = {}
    for l in primes:
        rs = [(r, cm[l ** r]) for r in range(1, 40) if (l ** r) in cm]
        z = lambda x, rs=rs: sum(c * U(r, x / 2) for r, c in rs)
        m1 = E(l, z)
        m2 = E(l, lambda x, z=z: z(x) ** 2)
        m4 = E(l, lambda x, z=z: z(x) ** 4)
        rec = dict(l=int(l), powers=[int(l ** r) for r, _ in rs], E_z=float(m1), E_z2=float(m2), Var_z=float(m2 - m1 ** 2), E_z4=float(m4))
        if l == 2:
            s1 = E(l, lambda x, z=z: mp.sign(x) * z(x))
            s2 = E(l, lambda x, z=z: mp.sign(x) * z(x) ** 2)
            s4 = E(l, lambda x, z=z: z(x) ** 4)
            rec.update(E_sgn_z=float(s1), E_sgn_z2=float(s2))
            per_s = (s1, s2)
        per[int(l)] = rec
    m1s = {l: mp.mpf(per[l]["E_z"]) for l in per}
    m2s = {l: mp.mpf(per[l]["E_z2"]) for l in per}
    QE = sum(m2s[l] - m1s[l] ** 2 for l in per) + sum(m1s.values()) ** 2
    s1, s2 = per_s
    QJ = s2 + 2 * s1 * sum(m1s[l] for l in per if l != 2)
    # CLT scatter of the family averages of z^2 and sgn*z^2 (independent-mode approximation)
    # Var(z^2) under the product measure via moments of the sum: compute by Monte-Carlo-free exact 4th moment is long; use E[(z^2)^2] by expansion over independent z_l is tedious -> sample.
    return cm, per, QE, QJ


def mc_scatter(L, per, n=200000, seed=1):
    """Monte-Carlo estimate of Var_mu(z^2) and Var_mu(sgn(x_2) z^2) (inverse-CDF sampling per prime)."""
    import random
    random.seed(seed)
    cm = design(L)
    primes = sorted(per)
    # tabulate inverse CDFs
    grids = {}
    for l in primes:
        f = mu_density(l)
        xs = [mp.mpf(-2) + mp.mpf(4) * k / 4000 for k in range(4001)]
        cdf = [mp.mpf(0)]
        for k in range(1, 4001):
            cdf.append(cdf[-1] + (f(xs[k]) + f(xs[k - 1])) / 2 * (xs[k] - xs[k - 1]))
        tot = cdf[-1]
        grids[l] = ([float(c / tot) for c in cdf], [float(x) for x in xs])
    import bisect
    rs = {l: [(r, float(cm[l ** r])) for r in range(1, 40) if (l ** r) in cm] for l in primes}
    def Uf(r, y):
        u0, u1 = 1.0, 2 * y
        if r == 0:
            return u0
        for _ in range(r - 1):
            u0, u1 = u1, 2 * y * u1 - u0
        return u1
    S = SS = T = TT = 0.0
    for _ in range(n):
        z = 0.0
        x2 = 0.0
        for l in primes:
            cdf, xs = grids[l]
            u = random.random()
            k = bisect.bisect_left(cdf, u)
            k = min(max(k, 1), 4000)
            x = xs[k - 1] + (xs[k] - xs[k - 1]) * (u - cdf[k - 1]) / max(cdf[k] - cdf[k - 1], 1e-300)
            if l == 2:
                x2 = x
            z += sum(c * Uf(r, x / 2) for r, c in rs[l])
        q = z * z
        s = (1.0 if x2 > 0 else -1.0) * q
        S += q; SS += q * q; T += s; TT += s * s
    mE, vE = S / n, SS / n - (S / n) ** 2
    mJ, vJ = T / n, TT / n - (T / n) ** 2
    return dict(mc_mean_QE=mE, mc_var_z2=vE, mc_mean_QJ=mJ, mc_var_sgn_z2=vJ, n=n)


gates = {}
for l in [2, 3, 5, 7, 11, 13, 17, 19]:
    tot = E(l, lambda x: 1)
    m2 = E(l, lambda x: x * x)
    u1 = E(l, lambda x: U(1, x / 2))
    u2 = E(l, lambda x: U(2, x / 2))
    u3 = E(l, lambda x: U(3, x / 2))
    gates[l] = dict(mass=float(tot), E_x2=float(m2), E_x2_expected=1 + 1.0 / l, E_U1=float(u1), E_U2=float(u2), E_U3=float(u3))
    print(f"gate l={l:2d}: mass={float(tot):.12f} E[x^2]={float(m2):.12f} (1+1/l={1+1.0/l:.12f}) E[U1]={float(u1):.2e} E[U2]={float(u2):.12f} E[U3]={float(u3):.2e}", flush=True)

TOWER = {4.0: dict(W=0.167631, QJ_large_p={1009: 0.3908, 1061: 0.1522, 1319: 0.6561, 2003: 0.4176},
                   QE_large_p={1009: 3.6941, 1061: 3.5432, 1319: 4.1641, 2003: 3.8487}),
         6.0: dict(W=0.539702, QJ_large_p={1009: 0.5913, 1061: 0.9982, 1319: 0.8781, 2003: 1.1971},
                   QE_large_p={1009: 12.1330, 1061: 13.5995, 1319: 15.3649, 2003: 14.2522})}
out = dict(gates=gates, levels={})
for L in [4.0, 6.0]:
    cm, per, QE, QJ, = limits(L)
    mc = mc_scatter(L, per)
    dim = 111
    sigE = (mc["mc_var_z2"] / (dim - 1)) ** 0.5
    sigJ = (mc["mc_var_sgn_z2"] / (dim - 1)) ** 0.5
    rec = dict(L=L, x=float(mp.e ** L), powers=sorted(int(m) for m in cm), c_m={int(m): float(c) for m, c in cm.items()},
               per_prime=per, QE_inf=float(QE), QJ_inf=float(QJ), W=TOWER[L]["W"],
               QE_inf_minus_W=float(QE) - TOWER[L]["W"], QJ_inf_minus_W=float(QJ) - TOWER[L]["W"],
               clt_sigma_QE_dim111=sigE, clt_sigma_QJ_dim111=sigJ, mc=mc,
               tower_QJ_large_p=TOWER[L]["QJ_large_p"], tower_QE_large_p=TOWER[L]["QE_large_p"])
    out["levels"][str(L)] = rec
    print(f"\nL={L:.0f} (x={float(mp.e**L):.1f}) powers={rec['powers']}")
    for l in sorted(per):
        r = per[l]
        extra = f" E[sgn z]={r['E_sgn_z']:+.5f} E[sgn z^2]={r['E_sgn_z2']:+.5f}" if l == 2 else ""
        print(f"  l={l:2d} powers={r['powers']} E[z]={r['E_z']:+.5f} E[z^2]={r['E_z2']:.5f} Var={r['Var_z']:.5f}{extra}")
    print(f"  Q_E^inf = {float(QE):.5f}   (MC {mc['mc_mean_QE']:.4f}; CLT sigma at dim 111: {sigE:.3f})   tower large p: {TOWER[L]['QE_large_p']}   W = {TOWER[L]['W']}")
    print(f"  Q_J^inf = {float(QJ):+.5f}  (MC {mc['mc_mean_QJ']:+.4f}; CLT sigma at dim 111: {sigJ:.3f})   tower large p: {TOWER[L]['QJ_large_p']}   W = {TOWER[L]['W']}")
    with open(OUT, "w") as f:
        json.dump(out, f, indent=1, default=float)
print("saved", OUT)
