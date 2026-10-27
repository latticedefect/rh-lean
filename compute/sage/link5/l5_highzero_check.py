# l5_highzero_check.py -- convergence of the scaled ghat at a high far zero (50021: w = 65.358 + 7730.79i) vs grid, and mpmath.
import math, numpy as np, mpmath as mp, json
from l5core import Span
d = json.load(open("/Users/tomblackburn/Developer/rh-lean/compute/receipts/2026-10-26_far_left_zeros/data/zeros_P3b_eta_50021.json"))
zs = sorted(d['zeros'], key=lambda z: -z['w_re'])
z0 = [z for z in zs if abs(z['w_im'] - 7730.79) < 1][0]; x, y = z0['w_re'], z0['w_im']; print("zero w =", x, y)
a = math.log(46) / 2; Y = x - 1.5; T = -y
for mc in (13, 14, 16, 18, 20):
    sp = Span(a, MC=2 ** mc)
    E = np.exp(1j * T * sp.w - Y * (sp.w + a)) * sp.wt
    v = sp.G[0] @ E
    print("MC=2^%d: scaled ghat_0 = %.6e  (log10|ghat_0| = %.3f)" % (mc, abs(v), Y * a / math.log(10) + math.log10(abs(v))))
mp.mp.dps = 30
A = mp.log(46) / 2; dl = min(A / 2, mp.mpf(1) / 4)
def S(t):
    if t <= 0: return mp.mpf(0)
    if t >= 1: return mp.mpf(1)
    e1 = mp.e ** (-1 / t); e2 = mp.e ** (-1 / (1 - t)); return e1 / (e1 + e2)
f = lambda w: S((A - abs(w)) / dl) * mp.e ** (1j * mp.mpf(T) * w - mp.mpf(Y) * (w + A))
v = mp.quad(f, mp.linspace(-A, -A + 2 * dl, 400) + [A])
print("mpmath (400 pieces on the left transition + rest): |scaled ghat_0| = %s ; log10|ghat_0| = %.3f" % (mp.nstr(abs(v), 8), float(mp.mpf(Y) * A / mp.log(10) + mp.log10(abs(v)))))
