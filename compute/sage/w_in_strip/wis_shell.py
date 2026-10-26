# wis_shell.py -- P2 / P3: E-(s) against 2 Delta sinh((s-1) log 2) K_{s-1}(4X) and E+(s) against 2 C K_{s-1}(2X) at
# sigma in {0.5, 0.75, 1, 1.25, 1.5}; C = g(1) e^{2X}, Delta = 4 g-(2) e^{4X}/(1 - e^{-4.5X}) (the receipt's reading, mpmath);
# cross-check: Delta read from E-(1+2i).  Pre-registered region: t in [0.1, turning point) (2X for E+, 4X for E-); reported also above.
# Usage: sage -python wis_shell.py p  -> shell_<p>.json/.log
import sys, json, math, time; sys.dont_write_bytecode = True
import numpy as np, mpmath as mp, fl_common as F, wis_common as W
p = int(sys.argv[1]); LOG = open("shell_%d.log" % p, "w"); T0 = time.time()
def say(s): s = "[p=%d %6.1fs] %s" % (p, time.time() - T0, s); print(s, flush=True); LOG.write(s + "\n"); LOG.flush()
d = F.load(p); Q = W.Epm("nodes_eta_%d.npz" % p); X = Q.X
with mp.workdps(60):
    g1 = W.g_mp(d, 1); g2 = W.g_mp(d, 2); gh = W.g_mp(d, 0.5)
    C = float(g1 * mp.exp(2 * X)); gm2 = (g2 - gh / 4) / 2
    Delta = float(4 * gm2 * mp.exp(4 * X) / (1 - mp.exp(-4.5 * X)))
mp.mp.dps = 25
def K(nu, x): return complex(mp.besselk(mp.mpc(nu), x))
P0, M0 = Q.at([1 + 2j])
Delta_line = (M0[0] / (2 * complex(mp.sinh(2j * math.log(2))) * K(2j, 4 * X)))
say("C = g(1)e^{2X} = %.6f ; Delta = 4 g-(2) e^{4X}/(1-e^{-4.5X}) = %.6f (g-(2) = %.4e); Delta read from E-(1+2i) = %s" % (C, Delta, float(gm2), Delta_line))
out = dict(p=p, X=X, C=C, Delta=Delta, Delta_line=[Delta_line.real, Delta_line.imag])
SIGS = (0.5, 0.75, 1.0, 1.25, 1.5); tt = np.arange(0.1, 40.0, 0.1)
res = {}
for sg in SIGS:
    s = sg + 1j * tt; P, M = Q.at(s)
    kp = np.array([2 * C * K(z - 1, 2 * X) for z in s]); km = np.array([2 * Delta * complex(mp.sinh((z - 1) * math.log(2))) * K(z - 1, 4 * X) for z in s])
    rp = np.abs(P - kp) / np.abs(kp); rm = np.abs(M - km) / np.abs(km)
    res[sg] = dict(t=tt.tolist(), rel_plus=rp.tolist(), rel_minus=rm.tolist(), absEp=np.abs(P).tolist(), absEm=np.abs(M).tolist())
    bp = tt < 2 * X; bm = tt < 4 * X
    say("sigma=%.2f: P3 E+ vs 2CK(2X), t<2X: max %.2e, 90%% %.2e, median %.2e | P2 E- vs 2D sinh K(4X), t<4X: max %.2e, 90%% %.2e, median %.2e"
        % (sg, rp[bp].max(), np.percentile(rp[bp], 90), np.median(rp[bp]), rm[bm].max(), np.percentile(rm[bm], 90), np.median(rm[bm])))
    for lo, hi in ((0, 5), (5, 10), (10, 15), (15, 20), (20, 25), (25, 30), (30, 35), (35, 40)):
        m = (tt >= lo) & (tt < hi)
        say("      t in [%2d,%2d): median rel E+ %.1e, E- %.1e" % (lo, hi, np.median(rp[m]), np.median(rm[m])))
out["res"] = {str(k): v for k, v in res.items()}
json.dump(out, open("shell_%d.json" % p, "w"))
