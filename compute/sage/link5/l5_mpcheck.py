# l5_mpcheck.py -- floats against mpmath at one point: ghat_k at the dominant far zero (5003, a = L/2, k = 0, 5, 17),
# A0[0,0], A_{0,3}(log 7) and the arch108 kernel integrand at one t.
import math, mpmath as mp, numpy as np
from l5core import Span
mp.mp.dps = 40
a = math.log(46) / 2; sp = Span(a)
A = mp.log(46) / 2; dl = min(A / 2, mp.mpf(1) / 4)
def S(x):
    if x <= 0: return mp.mpf(0)
    if x >= 1: return mp.mpf(1)
    e1 = mp.e ** (-1 / x); e2 = mp.e ** (-1 / (1 - x)); return e1 / (e1 + e2)
def g(k, w):
    b = S((A - abs(w)) / dl)
    if k < 16: return mp.cos(2 * mp.pi * k * w / (2 * A)) * b
    if k == 17: return mp.cos(mp.mpf(0.9) * mp.pi * w / (2 * A)) * b
rho = mp.mpc(2 - 14.197638180403027, 145.58789386009929); z = -1j * (rho - mp.mpf(1) / 2)
pts = [-A, -A + dl, A - dl, A]
for k in (0, 5, 17):
    v = mp.quad(lambda w: g(k, w) * mp.e ** (1j * z * w), mp.linspace(-A, A, 60))
    f = sp.ghat(np.array([complex(z)]))[k, 0]
    print("ghat_%d at -12.198+145.588i: mp %s | float %s | rel %.2e" % (k, mp.nstr(v, 12), f, abs(complex(v) - f) / abs(complex(v))))
v = mp.quad(lambda w: g(0, w) ** 2, pts); print("A0[0,0]: mp %s float %.15g rel %.1e" % (mp.nstr(v, 15), sp.A0[0, 0], abs(float(v) - sp.A0[0, 0]) / float(v)))
t = mp.log(7); v = mp.quad(lambda w: g(0, w) * g(3, w + t), mp.linspace(-A, A - t, 30)); f = sp.corr(math.log(7))[0, 3]
print("A_03(log 7): mp %s float %.15g rel %.1e" % (mp.nstr(v, 15), f, abs(float(v) - f) / abs(float(v))))
