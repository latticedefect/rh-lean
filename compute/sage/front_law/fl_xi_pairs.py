# fl_xi_pairs.py TMAX [levels] -- P5: the register's collision condition on Xi_p.  Needs xi_grid_<p>.json and lstar_line.npz.
# Xi_p(1/2+it) = Lambda_*(1/2+it) + e(t) (both real); e from the step-0.05 mpmath grid (cubic spline), Lambda_* exact (step 0.0005).
# Clusters: Lambda_* zeros joined when consecutive gaps < 0.3 (close pairs/triples).  Window of a cluster: from the midpoint to the
# previous cluster to the midpoint to the next.  Measured: off-line zeros of the cluster = (#Lambda_* zeros) - (#Xi_p sign changes).
# Predicted per internal hump (adjacent pair t1 < t2 in a cluster, gap g, hump H = extremum of Lambda_* between them):
#   A   exact first-order collision with the computed error:  e(t_ext) sign(H) <= -|H|         (closes the hump, 2 zeros leave)
#   AK  the same with e replaced by the closed form e_K(t) = Re[Nr^{-s/2} 2 C_ph K_{s-1}(2X)]/6, C_ph read at t = 0.3
#   B   register: |e(t_mid)| / min|Lambda_*'(t1,t2)| >= g/2      B4: >= g/4
#   C   register literal: rate model |R - L_*| = A0 e^{-4 pi sqrt p/108 + pi t/2} (A0 from t = 0.5), displacement >= g/2
# A cluster's predicted off count = 2 x (number of closed humps), capped at its size (rounded down to even).
import sys, json, math; sys.dont_write_bytecode = True
import numpy as np, mpmath as mp
from scipy.interpolate import CubicSpline
from scipy.special import loggamma
Z = np.load("lstar_line.npz"); tl = Z["t"]; vl = Z["v"]; z0 = Z["zeros"]
TMAX = float(sys.argv[1]) if len(sys.argv) > 1 else 20.0
LEV = [int(x) for x in sys.argv[2].split(",")] if len(sys.argv) > 2 else (5003, 10007, 20021, 50021, 100019)
LOG = open("xi_pairs_%g.log" % TMAX, "w"); out = {}
def say(s): print(s, flush=True); LOG.write(s + "\n"); LOG.flush()
csL = CubicSpline(tl, vl)
Y = math.sqrt(108) / (2 * math.pi)
def absYG(tv): return np.abs(np.exp((0.5 + 1j * np.asarray(tv)) * math.log(Y) + loggamma(0.5 + 1j * np.asarray(tv))))
for p in LEV:
    try: G = json.load(open("xi_grid_%d.json" % p))
    except Exception: say("p=%d: no grid yet" % p); continue
    tg = np.array(G["t"]); e = np.array(G["e"]); ER = np.array(G["ER"])[:, 0] + 1j * np.array(G["ER"])[:, 1]
    X = 2 * math.pi * math.sqrt(p) / 108; Nr = p / 108
    cse = CubicSpline(tg, e)
    with mp.workdps(30):
        K = np.array([complex(mp.besselk(mp.mpc(-0.5, x), 2 * X)) for x in tg])
    j0 = int(np.argmin(np.abs(tg - 0.3))); Cph = (ER[j0] / (2 * K[j0])).real
    eK = np.real(np.exp(-(0.5 + 1j * tg) / 2 * math.log(Nr)) * 2 * Cph * K) / 6
    rel = np.abs(ER - 2 * Cph * K) / np.abs(ER)
    cseK = CubicSpline(tg, eK)
    absRL = np.abs(ER) / (6 * math.sqrt(math.sqrt(Nr))) / absYG(tg)
    i05 = int(np.argmin(np.abs(tg - 0.5))); A0 = absRL[i05] / math.exp(-2 * X + math.pi * 0.25)
    m = (tl >= 0.3) & (tl <= TMAX + 0.5); t = tl[m]; xi = vl[m] + cse(t)
    zx = t[:-1][np.sign(xi[:-1]) * np.sign(xi[1:]) < 0]
    zs = z0[(z0 >= 0.3) & (z0 <= TMAX)]
    cl = [[0]]
    for i in range(1, len(zs)):
        (cl[-1].append(i) if zs[i] - zs[i - 1] < 0.3 else cl.append([i]))
    rows = []; tot = {k: [0, 0, 0] for k in ("A", "AK", "B", "B4", "C")}
    for c in cl:
        lo = 0.3 if c[0] == 0 else 0.5 * (zs[c[0] - 1] + zs[c[0]])
        nxt = z0[z0 > zs[c[-1]] + 1e-9]
        hi = 0.5 * (zs[c[-1]] + nxt[0]) if len(nxt) else TMAX + 0.5
        nline = int(np.sum((zx > lo) & (zx <= hi))); off = len(c) - nline
        humps = []
        for i in c[:-1]:
            t1, t2 = zs[i], zs[i + 1]; g = t2 - t1
            ts = np.linspace(t1, t2, 401)[1:-1]; v = csL(ts); k = int(np.argmax(np.abs(v))); te = ts[k]; H = v[k]
            dmin = min(abs(csL(t1, 1)), abs(csL(t2, 1))); tm = 0.5 * (t1 + t2)
            em = float(cse(tm)); eh = float(cse(te)); ehK = float(cseK(te))
            disp = abs(em) / dmin
            model = A0 * math.exp(-2 * X + math.pi * tm / 2) / (dmin / absYG(tm))
            humps.append(dict(t1=float(t1), t2=float(t2), gap=float(g), hump=float(H), e=eh, eK=ehK, disp=float(disp), model=float(model),
                              A=bool(eh * np.sign(H) <= -abs(H)), AK=bool(ehK * np.sign(H) <= -abs(H)), B=bool(disp >= g / 2), B4=bool(disp >= g / 4), C=bool(model >= g / 2)))
        pred = {k: min(len(c) - len(c) % 2, 2 * sum(h[k] for h in humps)) for k in tot}
        for k in tot:
            tp = min(pred[k], off); tot[k][0] += tp; tot[k][1] += max(0, pred[k] - off); tot[k][2] += max(0, off - pred[k])
        rows.append(dict(zeros=[float(zs[i]) for i in c], n_line=nline, off_measured=off, humps=humps, pred=pred))
    say("p=%6d 2X=%.2f 8sqrt(p)/108=%.2f: Lambda_* zeros in [0.3,%g] %d, Xi_p line zeros %d; C_ph = %.5g (eta-row C = %s); Bessel |E_R - 2C_ph K|/|E_R| max t<X %.1e, X..2X %.1e"
        % (p, 2 * X, 8 * math.sqrt(p) / 108, TMAX, len(zs), int(np.sum((zx >= 0.3) & (zx <= TMAX))), Cph,
           json.load(open("main_%d.json" % p))["C"], rel[tg < X].max(), rel[(tg >= X) & (tg < 2 * X)].max() if np.any((tg >= X) & (tg < 2 * X)) else float("nan")))
    for k, v in tot.items(): say("    criterion %-2s: off-line zeros TP %d FP %d FN %d" % (k, *v))
    for r in rows:
        if len(r["zeros"]) > 1 or r["off_measured"] != 0:
            say("    cluster %s: on line %d, off %d; predicted off A %d AK %d B %d B4 %d C %d" % (np.round(r["zeros"], 3).tolist(), r["n_line"], r["off_measured"],
                r["pred"]["A"], r["pred"]["AK"], r["pred"]["B"], r["pred"]["B4"], r["pred"]["C"]))
            for h in r["humps"]:
                say("        hump %.3f/%.3f gap %.4f: H %+.2e, e %+.2e, e_K %+.2e, |e|/|L*'| %.2e vs g/2 %.3f, literal %.1e" % (h["t1"], h["t2"], h["gap"], h["hump"], h["e"], h["eK"], h["disp"], h["gap"] / 2, h["model"]))
    out[p] = dict(twoX=2 * X, C_ph=Cph, clusters=rows, totals=tot, bessel_rel=[float(rel[tg < X].max())], A0=float(A0))
json.dump(out, open("xi_pairs_%g.json" % TMAX, "w"), indent=1)
