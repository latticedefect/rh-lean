# wis_confirm.py -- (1) boundary winding of E+- on the big rectangle [0.01,1.99] x [0.02,39.98] with a fine adaptive boundary
# (independent of the cell grid); (2) mpmath confirmation of an off-line zero: E- by the incomplete-Gamma closed form at the
# zero and on a circle of radius r around it (winding from 24 mpmath points).  Usage: sage -python wis_confirm.py tag p [re im]
import sys, json, math, time; sys.dont_write_bytecode = True
import numpy as np, mpmath as mp, fl_common as F, wis_common as W
tag = sys.argv[1]; p = int(sys.argv[2]); LOG = open("confirm_%s.log" % tag, "a"); T0 = time.time()
def say(s): s = "[%s %6.1fs] %s" % (tag, time.time() - T0, s); print(s, flush=True); LOG.write(s + "\n"); LOG.flush()
Q = W.Epm("nodes_%s.npz" % tag); out = {}
def bwind(which, s0, s1, t0, t1, h=0.002):
    c = [complex(s0, t0), complex(s1, t0), complex(s1, t1), complex(s0, t1), complex(s0, t0)]
    tot = 0.0; mx = 0.0
    for i in range(4):
        n = int(abs(c[i + 1] - c[i]) / h) + 1
        z = np.linspace(c[i], c[i + 1], n + 1)
        P, M = Q.at(z); f = P if which == "+" else M
        dph = np.angle(f[1:] / f[:-1]); tot += dph.sum(); mx = max(mx, np.abs(dph).max())
    return tot / (2 * math.pi), mx
for which in "+-":
    w, mx = bwind(which, 0.01, 1.99, 0.02, 39.98)
    out["boundary_" + which] = [w, mx]
    say("boundary winding E%s on [0.01,1.99]x[0.02,39.98], step 0.002: %.4f (max phase step %.3f)" % (which, w, mx))
if len(sys.argv) > 4:
    d = F.load(p); z0 = complex(float(sys.argv[3]), float(sys.argv[4]))
    r = 0.03
    E0 = W.mp_refs(d, z0)
    say("mpmath at z0 = %s: |E-(z0)| = %.3e (closed form), |E(z0)-E(2-z0)|/2 = %.3e, |E+(z0)| = %.3e" % (z0, abs(E0[3]), abs(E0[5]), abs(E0[2])))
    ang = 2 * math.pi * np.arange(25) / 24; vals = []
    for a in ang:
        z = z0 + r * complex(math.cos(a), math.sin(a)); vals.append(W.mp_refs(d, z)[3])
    vals = np.array(vals); wn = np.sum(np.angle(vals[1:] / vals[:-1])) / (2 * math.pi)
    say("mpmath circle r = %.2f around z0: winding of E- = %.3f, min/max |E-| on circle %.3e / %.3e, |E-(z0)|/min = %.2e"
        % (r, wn, np.abs(vals).min(), np.abs(vals).max(), abs(E0[3]) / np.abs(vals).min()))
    out["mp_confirm"] = dict(z0=[z0.real, z0.imag], absEm_z0=abs(E0[3]), winding=float(wn), circle_min=float(np.abs(vals).min()), circle_max=float(np.abs(vals).max()))
json.dump(out, open("confirm_%s.json" % tag, "w"), indent=1)
