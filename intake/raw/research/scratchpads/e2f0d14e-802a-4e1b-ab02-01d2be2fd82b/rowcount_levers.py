"""Which row-count input must improve, and by how much, for boundary 0.874?

Row count (paper Prop. detector-counts, eqs. selected-counts / long-count):
  inverse  A_I(r) = 1 - d[r + 2 cM x (1-r)]          cM = 1/2   (Lemma marked: z_M = cM(1-r))
  plain    S_t(r) = 1 - d[2m + 2 c x (1-2m)], m=t-r  c = 1/(6 kappa) = 2/9 at kappa=3/4 (Lemma plain)
  long     L(t)   = 1 - d + (alpha - d)(t - 1)        alpha = 5/6 (Lemma inverse-amplification)
  R(d,x) = min_{t in [1,3/2]} max( R_short(t), L(t) ),  R_short(t) = value of A_I, S_t at their crossing.
Certificate (Endpoint.balancedExponent, general geometry): E = C0 + cd d + ell x d - h (1 - R) <= 0
for d in [1/50, 5/6], x in [0, 1/2]  (x = 1/2 - y).  Geometry for sigma0 with b = 1/8:
  ell = 4(11/12 - sigma0), l_x = (1-ell-b)/2, h = 1+ell-l_x, C0 = -1 + l_x/2 - b/12 + h, cd = (3-4l_x-2b)/2.
"""
import numpy as np

def R_count(d, x, alpha=5/6, c=2/9, cM=0.5):
    if d >= alpha:
        return 1 - d
    # crossing of A_I (decreasing in r) and S_t (increasing in r) for each t
    ts = np.linspace(1.0, 1.5, 401)
    # A_I(r) = 1 - d*(2cM x + (1-2cM x) r) ; S_t(r) = 1 - d*(2 c x + (2-4 c x)(t - r))
    a1, a0 = (1 - 2 * cM * x), 2 * cM * x
    s1, s0 = (2 - 4 * c * x), 2 * c * x
    # equality: a0 + a1 r = s0 + s1 (t - r)  =>  r* = (s0 + s1 t - a0) / (a1 + s1)
    rstar = (s0 + s1 * ts - a0) / (a1 + s1)
    rstar = np.clip(rstar, 0.0, 1.0)
    rshort = 1 - d * (a0 + a1 * rstar)
    long_ = 1 - d + (alpha - d) * (ts - 1)
    return float(np.min(np.maximum(rshort, long_)))

def geometry(s0, b=1/8):
    ell = 4 * (11 / 12 - s0); lx = (1 - ell - b) / 2; h = 1 + ell - lx
    return ell, h, -1 + lx / 2 - b / 12 + h, (3 - 4 * lx - 2 * b) / 2

D = np.concatenate([np.linspace(1/50, 0.80, 80), [0.83]])
X = np.linspace(0, 0.5, 11)

def worst_E(s0, **kw):
    ell, h, C0, cd = geometry(s0)
    return max(C0 + cd * d + ell * x * d - h * (1 - R_count(d, x, **kw)) for d in D for x in X)

# 1. reproduce OpenAI's balancedRowCount and their geometry
def openai_R(d, y):
    den = (37 + 34*y) / 18; pw = (7 + 18*y + 8*y*y) / 9; J = (5/6 - d) * den + d * pw
    return 1 - 5/6 + (5/6 - d) * (1 + d * pw / (2 * J))
err = max(abs(R_count(d, 0.5 - y) - openai_R(d, y)) for d in D for y in X)
print(f"check: max |R rebuilt - OpenAI balancedRowCount| = {err:.2e}")
print(f"OpenAI geometry (7/8): worst E = {worst_E(7/8):+.6f}  (needs <= -49/440640 = -0.000111)")
print(f"0.874 geometry, OpenAI inputs: worst E = {worst_E(0.874):+.6f}")
k0 = 2 * 0.874 - 1
print(f"0.874 with the free kappa gain (c = 1/(6*{k0:.3f}) = {1/(6*k0):.5f}): worst E = {worst_E(0.874, c=1/(6*k0)):+.6f}")

def threshold(name, lo, hi, make, better_is_lower):
    # bisection for the smallest improvement making worst_E <= -49/440640
    target = -49 / 440640
    f = lambda v: worst_E(0.874, **make(v)) - target
    a, b = lo, hi
    if f(b) > 0:
        return None
    for _ in range(40):
        m = (a + b) / 2
        if f(m) <= 0: b = m
        else: a = m
    return b

print("\nsingle-lever thresholds for 0.874 (others at OpenAI's values):")
v = threshold("alpha", 5/6, 0.70, lambda a: dict(alpha=a), True)
print(f"  slope alpha:            5/6 = 0.83333 -> {v:.5f}  (change {v - 5/6:+.5f})" if v else "  alpha: not enough")
v = threshold("c", 2/9, 0.40, lambda c: dict(c=c), False)
print(f"  plain capacity c:       2/9 = 0.22222 -> {v:.5f}  (x{v/(2/9):.4f})" if v else "  c: not enough")
v = threshold("cM", 0.5, 0.95, lambda m: dict(cM=m), False)
print(f"  inverse capacity c_M:   1/2 = 0.50000 -> {v:.5f}  (x{v/0.5:.4f})" if v else "  c_M: not enough")
