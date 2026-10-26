# wis_polya.py -- P4: zeros of K_nu(x) in nu for x = 2X, 4X (p = 5003, 20021): argument principle on the rectangle
# 0.05 <= Re nu <= 40, 0 <= Im nu <= 40 (K real and positive on the real nu axis; conj symmetry gives the lower half; K_{-nu} = K_nu
# gives Re nu < 0), adaptive boundary (phase step <= 0.25), mpmath dps 25 (spot-checked at dps 50); and the zeros on Re nu = 0
# (sign changes of K_{it}(x), t <= 40).   -> polya.json/.log
import sys, json, math, time; sys.dont_write_bytecode = True
import numpy as np, mpmath as mp
LOG = open("polya.log", "w"); T0 = time.time()
def say(s): s = "[%6.1fs] %s" % (time.time() - T0, s); print(s, flush=True); LOG.write(s + "\n"); LOG.flush()
mp.mp.dps = 25
def K(nu, x): return complex(mp.besselk(mp.mpc(nu), x))
def seg_wind(x, a, b, h0=0.1):
    n = max(2, int(abs(b - a) / h0) + 1); zs = [a + (b - a) * k / n for k in range(n + 1)]
    vals = [K(z, x) for z in zs]; tot = 0.0; mx = 0.0; calls = len(zs)
    stack = [(zs[i], zs[i + 1], vals[i], vals[i + 1]) for i in range(n)]
    while stack:
        z0, z1, f0, f1 = stack.pop()
        d = math.atan2((f1 / f0).imag, (f1 / f0).real)
        if abs(d) > 0.25 and abs(z1 - z0) > 1e-7:
            zm = 0.5 * (z0 + z1); fm = K(zm, x); calls += 1
            stack.append((z0, zm, f0, fm)); stack.append((zm, z1, fm, f1))
        else:
            tot += d; mx = max(mx, abs(d))
    return tot, mx, calls
out = {}
for p in (5003, 20021):
    X = 2 * math.pi * math.sqrt(p) / 108
    for name, x in (("2X", 2 * X), ("4X", 4 * X)):
        c = [0.05 + 0j, 40 + 0j, 40 + 40j, 0.05 + 40j, 0.05 + 0j]
        tot = 0.0; mx = 0.0; calls = 0
        for i in range(4):
            w, m, nc = seg_wind(x, c[i], c[i + 1]); tot += w; mx = max(mx, m); calls += nc
        wind = tot / (2 * math.pi)
        tt = np.arange(0.01, 40.0, 0.01); kv = np.array([K(1j * t, x).real for t in tt])
        sc = tt[:-1][np.sign(kv[1:]) != np.sign(kv[:-1])]
        chk = [abs(complex(mp.besselk(mp.mpc(z), x)) - complex(mp.workdps(50)(mp.besselk)(mp.mpc(z), x))) / abs(complex(mp.workdps(50)(mp.besselk)(mp.mpc(z), x)))
               for z in (0.05 + 39j, 20 + 20j, 40 + 1j, 39 + 39j)]
        out["%d_%s" % (p, name)] = dict(x=x, winding_upper_rect=wind, max_phase_step=mx, calls=calls, imag_axis_zeros_t_le_40=len(sc),
                                       first_imag_axis_zeros=[float(v) for v in sc[:6]], dps25_vs_dps50_max_rel=float(max(chk)))
        say("p=%d x=%s=%.4f: winding on [0.05,40]x[0,40] = %.4f (max step %.3f, %d evaluations); zeros on Re nu = 0, 0 < t <= 40: %d (first %s); dps25 vs 50: %.1e"
            % (p, name, x, wind, mx, calls, len(sc), np.round(sc[:4], 3).tolist(), max(chk)))
json.dump(out, open("polya.json", "w"), indent=1)
