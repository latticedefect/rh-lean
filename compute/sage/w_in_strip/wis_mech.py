# wis_mech.py -- POST-HOC diagnostic (written after the off-line zeros were found): do the off-line zeros of E+ (outside or at the
# edge of the strip) come from the two-term shell model E+ ~ 2C K_{s-1}(2X) + 2 Sigma cosh((s-1) log 2) K_{s-1}(4X), Sigma = c14 + c41
# read from g+(2)?  Model zeros by mpmath findroot started at the measured zero.   -> mech.json/.log
import sys, json, math; sys.dont_write_bytecode = True
import numpy as np, mpmath as mp, fl_common as F, wis_common as W
LOG = open("mech.log", "w")
def say(s): print(s, flush=True); LOG.write(s + "\n"); LOG.flush()
out = {}
for p, zmeas in ((5003, complex(-0.42862435935949367, 18.403554281412816)), (20021, complex(-0.013578113265851366, 31.21128696927884))):
    d = F.load(p); X = 2 * math.pi * math.sqrt(p) / 108
    with mp.workdps(80):
        g1 = W.g_mp(d, 1, 80); g2 = W.g_mp(d, 2, 80); gh = W.g_mp(d, 0.5, 80)
        C = g1 * mp.exp(2 * X)
        gp2 = (g2 + gh / 4) / 2
        Sig = 4 * (gp2 - C / 2 * mp.exp(-2.5 * X)) * mp.exp(4 * X) / (1 + mp.exp(-4.5 * X))
    mp.mp.dps = 30
    f1 = lambda s: 2 * C * mp.besselk(s - 1, 2 * X)
    f2 = lambda s: 2 * C * mp.besselk(s - 1, 2 * X) + 2 * Sig * mp.cosh((s - 1) * mp.log(2)) * mp.besselk(s - 1, 4 * X)
    try:
        zm = complex(mp.findroot(f2, mp.mpc(zmeas.real, zmeas.imag)))
    except Exception as e:
        zm = None
    r = dict(C=float(C), Sigma=float(Sig), z_measured=[zmeas.real, zmeas.imag], z_model=None if zm is None else [zm.real, zm.imag],
             ratio_terms_at_zmeas=float(abs(2 * Sig * mp.cosh((zmeas - 1) * mp.log(2)) * mp.besselk(zmeas - 1, 4 * X)) / abs(f1(zmeas))))
    out[p] = r
    say("p=%d: C = %.6f, Sigma = c14+c41 (from g+(2)) = %.4f; measured off-line E+ zero %s; two-term model zero %s; |term2/term1| at the measured zero %.3f"
        % (p, float(C), float(Sig), zmeas, zm, r["ratio_terms_at_zmeas"]))
json.dump(out, open("mech.json", "w"), indent=1)
