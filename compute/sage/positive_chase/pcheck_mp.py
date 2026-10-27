# pcheck_mp.py -- floats vs mpmath at one point per level: (i) G(X + i tau) = -(log(1+R))' at X = 3.5, tau = 39.0746 (the 5003 band
# zero height) from the exact integer row (mpmath dps 30, all terms) vs pcore.G_line (float, block trick, eps 1e-12);
# (ii) ghat_cos3(gamma) at gamma = 22.8222 - 2.74621 i (the 5003 L/4 band zero) vs Span.ghat (trapezoid), mpmath quad dps 30.
import sys, json, math, numpy as np, mpmath as mp
from pcore import *
mp.mp.dps = 30
out = {}
for p in (5003, 20021, 50021, 1013, 1049, 1187, 1889):
    S, D = load_rows(p); N1, lr, r = series_from_row(D)
    X, tau = 3.5, 39.0746
    taus = np.array([tau, tau + 0.01, tau + 0.02])
    Gf, info = G_line(lr, r, X, taus)
    w = mp.mpc(X, tau); nz = np.nonzero(D)[0]
    num = mp.mpf(0); den = mp.mpf(0)
    lN1 = mp.log(N1)
    for n in nz:
        t = mp.mpf(int(D[n])) / int(D[N1]) * mp.exp(-w * (mp.log(int(n)) - lN1))
        den += t; num += (mp.log(int(n)) - lN1) * t
    Gm = num / den
    out[p] = dict(G_float=[Gf[0].real, Gf[0].imag], G_mp=[float(Gm.real), float(Gm.imag)], rel=float(abs(Gm - complex(Gf[0])) / abs(Gm)), nterms_float=info['nterms'], nterms_mp=len(nz))
    print("p=%d: G(3.5+39.0746i) float %s mp %s rel diff %.2e (float terms %d of %d)" % (p, complex(Gf[0]), complex(Gm), out[p]['rel'], info['nterms'], len(nz)), flush=True)
a = math.log(46) / 4; sp = Span(a); gam = complex(22.8222, -2.74621)
gf = sp.ghat(np.array([gam]))[3, 0]
dl = min(a / 2, 0.25)
def Sx(x):
    if x <= 0: return mp.mpf(0)
    if x >= 1: return mp.mpf(1)
    e1 = mp.e ** (-1 / x); e2 = mp.e ** (-1 / (1 - x)); return e1 / (e1 + e2)
f = lambda w: mp.cos(2 * mp.pi * 3 * w / (2 * a)) * Sx((a - abs(w)) / dl) * mp.e ** (1j * mp.mpc(gam) * w)
gm = mp.quad(f, mp.linspace(-a, a, 41))
out['ghat'] = dict(float=[gf.real, gf.imag], mp=[float(gm.real), float(gm.imag)], rel=float(abs(gm - gf) / abs(gm)))
print("ghat_cos3 at %s (a = log46/4): float %s mp %s rel %.2e" % (gam, gf, complex(gm), out['ghat']['rel']))
json.dump(out, open("pcheck_mp.json", "w"), indent=1, default=str)
