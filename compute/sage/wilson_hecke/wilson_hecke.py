"""wilson_hecke: numerical check of Seth Schultz's 0 < W_k < H_k < W_1^k (receipt 2026-12-16_wilson_hecke).

W_k(beta) = I_{k+1}(2 beta)/I_1(2 beta) (one-link Wilson ratio at spin k/2, RH.ClassGaugeBridge.decayRatio).
H_k(eta)  = (k + 1)/B_k(eta) = (k + 1) sinh(eta)/sinh((k + 1) eta) (Hecke edge, RH.WilsonHecke.heckeEdge).
Matched at spin 1/2: W_1(beta) = sech(eta).
"""
import sys, time
from mpmath import mp, mpf, besseli, acosh, sinh, cosh, log, sqrt, inf, nstr
import sympy as sp

mp.dps = 50
t0 = time.time()
def W(k, b): return besseli(k + 1, 2 * b) / besseli(1, 2 * b)
def B(k, eta): return sum(cosh((k - 2 * j) * eta) for j in range(k + 1))
def H(k, eta): return (k + 1) / B(k, eta)

print("wilson_hecke  mp.dps =", mp.dps)

# (a), (b): the grid
print("\n(a)(b) grid: beta = 10^(e/20), e = -80..80; k = 2..60")
betas = [mpf(10) ** (mpf(e) / 20) for e in range(-80, 81)]
n = 0
fails = {'W_pos': [], 'W_lt_H': [], 'H_lt_W1k': [], 'step_W_lt_H': [], 'step_H_lt_W1': []}
worst = {key: (inf, None) for key in fails}
stop_sinh = mpf(0); stop_ge = 0
for b in betas:
    w1 = W(1, b); eta = acosh(1 / w1)
    Wprev, Hprev = w1, H(1, eta)
    for k in range(2, 61):
        wk, hk = W(k, b), H(k, eta)
        n += 1
        # Lean cross-checks
        stop_sinh = max(stop_sinh, abs(B(k, eta) * sinh(eta) - sinh((k + 1) * eta)) / sinh((k + 1) * eta))
        if (k + 1) * cosh(eta) ** k > B(k, eta): stop_ge += 1
        checks = {
            'W_pos': (wk, wk > 0),
            'W_lt_H': ((hk - wk) / hk, wk < hk),
            'H_lt_W1k': ((w1 ** k - hk) / w1 ** k, hk < w1 ** k),
            'step_W_lt_H': (((hk / Hprev) - (wk / Wprev)) / (hk / Hprev), wk / Wprev < hk / Hprev),
            'step_H_lt_W1': ((w1 - hk / Hprev) / w1, hk / Hprev < w1),
        }
        for key, (margin, ok) in checks.items():
            if not ok: fails[key].append((nstr(b, 8), k))
            if margin < worst[key][0]: worst[key] = (margin, (nstr(b, 8), k))
        Wprev, Hprev = wk, hk
print("  cases:", n)
for key in fails:
    what = 'min W_k (a value, not a margin)' if key == 'W_pos' else 'min relative margin'
    print(f"  {key:14s} failures {len(fails[key]):4d}   {what} {nstr(worst[key][0], 6):>12s} at (beta, k) = {worst[key][1]}")
print("  stop checks: max rel |B_k sinh - sinh((k+1)eta)| =", nstr(stop_sinh, 3), "; (k+1)cosh^k > B_k count =", stop_ge)
print("  sample rows (beta, k, W_k, H_k, W_1^k):")
for b in [mpf('0.01'), mpf('0.5'), mpf('2'), mpf('13'), mpf('100')]:
    w1 = W(1, b); eta = acosh(1 / w1)
    for k in (2, 3, 6, 20):
        print(f"    {nstr(b,4):>6s} {k:3d}  {nstr(W(k,b),12):>18s} {nstr(H(k,eta),12):>18s} {nstr(w1**k,12):>18s}")

# (c): the eta^4 coefficient, symbolic in k
print("\n(c) eta^4 coefficient of W_k - H_k as beta -> oo (t = 1/(2 beta)), from the asymptotic series of I_nu")
t, k, e = sp.symbols('t k eta', positive=True)
N = 5
def S(nu):
    s = 0
    for m in range(N):
        a = sp.Integer(1)
        for j in range(1, m + 1): a *= (4 * nu ** 2 - (2 * j - 1) ** 2)
        s += (-1) ** m * a / (sp.factorial(m) * 8 ** m) * t ** m
    return s
def ser(x, order=N - 1): return sp.expand(sp.series(x, t, 0, order).removeO())
W1s = ser(S(2) / S(1)); u = sp.expand(ser(1 / W1s) - 1)
eta2 = ser(2 * u - sp.Rational(1, 3) * u ** 2 + sp.Rational(8, 45) * u ** 3)
Wks = ser(S(k + 1) / S(1))
Hks_e = sp.expand(sp.series((k + 1) * sp.sinh(e) / sp.sinh((k + 1) * e), e, 0, 6).removeO())
Hks = ser(Hks_e.subs(e, sp.sqrt(eta2)))
d = ser(Wks - Hks)
c1, c2 = sp.simplify(d.coeff(t, 1)), sp.factor(sp.simplify(d.coeff(t, 2)))
coef = sp.factor(c2 / eta2.coeff(t, 1) ** 2)
target = -k * (k + 2) * (k - 1) * (k + 3) / 180
print("  eta^2 =", eta2)
print("  W_k - H_k: t^1 coefficient", c1, "; t^2 coefficient", c2)
print("  eta^4 coefficient:", coef, "; equals -k(k+2)(k-1)(k+3)/180:", sp.simplify(coef - target) == 0)
print("  values k = 2..8:", [str(coef.subs(k, kk)) for kk in range(2, 9)])

# (d): the earlier receipt's table
print("\n(d) q = 2, 3, 5, 7 at beta*(q), against receipt 2026-12-14_hecke_angle_law")
# the earlier receipt's table, 6 decimals; compared to within 5e-7
earlier = {(2,1):'0.942809',(2,2):'0.854758',(2,3):'0.745292',(2,4):'0.625129',(2,5):'0.504535',(2,6):'0.391954',
           (3,2):'0.682564',(3,4):'0.322808',(3,6):'0.108454',(5,2):'0.463799',(5,6):'0.015665',(7,2):'0.346177',(7,6):'0.004451'}
for q in (2, 3, 5, 7):
    eta = log(q) / 2; target = 1 / cosh(eta)
    lo, hi = mpf(0), mpf(100)
    for _ in range(200):
        mid = (lo + hi) / 2
        if W(1, mid) < target: lo = mid
        else: hi = mid
    bs = (lo + hi) / 2
    row = []
    for kk in range(1, 7):
        wv, hv = W(kk, bs), H(kk, eta)
        ok = '' if (q, kk) not in earlier else (' =' if abs(wv - mpf(earlier[(q, kk)])) < mpf('5e-7') else ' MISMATCH')
        row.append(f"k={kk}: W {nstr(wv,6)} H {nstr(hv,6)}{ok}")
    print(f"  q={q} beta*={nstr(bs,7)}: " + "; ".join(row))

print("\nwall time", round(time.time() - t0, 2), "s")
