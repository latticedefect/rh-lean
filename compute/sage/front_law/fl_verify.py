# fl_verify.py -- float64 results against mpmath at p = 5003 (and one new-level zero at 10007). -> verify.log
import sys, json, math; sys.dont_write_bytecode = True
import numpy as np, mpmath as mp
import fl_common as F, fz_common as fz
from fl_odd import g_mp
log = open("verify.log", "w")
def say(s): print(s); log.write(s + "\n")
d = F.load(5003)
for t in (0.4, 1.0, 2.5):
    gf = F.g_edge(d, np.array([t + 0j]))[0].real; gm = float(g_mp(d, t, dps=50))
    say("5003 g(%.1f): float %.12e  mpmath %.12e  rel %.1e" % (t, gf, gm, abs(gf / gm - 1)))
for t in (0.5, 6.0, 12.0, 25.0):
    ef = F.E_line(d, np.array([t]))[0]; em = F.lean_E_mp(d, 1 + 1j * t)
    say("5003 E(1+%.1fi): edge-Mellin float %.10e%+.10ej | Lean 3-piece mpmath %.10e%+.10ej | rel %.1e" % (t, ef.real, ef.imag, em.real, em.imag, abs(ef - em) / abs(em)))
M = json.load(open("main_5003.json"))
for name in ("plus", "minus"):
    z = M["sectors"][name]["zeros"][5]
    with mp.workdps(40):
        v = fz.lam_mp(d, 1 + 1j * z, dps=40)
    part = v.real if name == "plus" else v.imag
    say("5003 %s zero %.12f: mpmath Lambda_S there: Re %.2e Im %.2e (|Lambda_S| %.2e)" % (name, z, v.real, v.imag, abs(v)))
d2 = F.load(10007); M2 = json.load(open("main_10007.json"))
for name in ("plus", "minus"):
    z = M2["sectors"][name]["zeros"][10]
    v = fz.lam_mp(d2, 1 + 1j * z, dps=40)
    say("10007 %s zero %.12f: mpmath Lambda_S: Re %.2e Im %.2e (|Lambda_S| %.2e)" % (name, z, v.real, v.imag, abs(v)))
# K-Bessel closed form vs mpmath direct Mellin of C t^-1 e^{-X(t+1/t)} at one point
X = d["lam"] * d["Nr"]; C = M["C"]
with mp.workdps(30):
    s = mp.mpc(1, 3.7)
    direct = mp.quad(lambda u: C * mp.exp(-X * (u + 1 / u)) * u ** (s - 2), [0, 1, mp.inf])
    bes = 2 * C * mp.besselk(s - 1, 2 * X)
say("Mellin of C t^-1 e^{-X(t+1/t)} at 1+3.7i: quad %s, 2C K_{s-1}(2X) %s" % (mp.nstr(direct, 12), mp.nstr(bes, 12)))
