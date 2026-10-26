# wis_zeros.py -- P1: zeros of E+ and E- in 0.01 <= Re s <= 1.99, 0.02 <= Im s <= 40 (cell winding numbers on a 0.02 grid,
# Newton refinement), against the on-line zeros (sign changes of Re E+(1+it) and Im E-(1+it), step 0.002).
# Usage: sage -python wis_zeros.py <tag>   (nodes_<tag>.npz)  -> zeros_<tag>.json/.log
import sys, json, math, time; sys.dont_write_bytecode = True
import numpy as np, wis_common as W
import os
tag = sys.argv[1]; otag = os.environ.get("WIS_OUT", tag); LOG = open("zeros_%s.log" % otag, "w"); T0 = time.time()
def say(s): s = "[%s %6.1fs] %s" % (tag, time.time() - T0, s); print(s, flush=True); LOG.write(s + "\n"); LOG.flush()
Q = W.Epm("nodes_%s.npz" % tag)
S0 = float(os.environ.get("WIS_S0", "0.01")); NS = int(os.environ.get("WIS_NS", "100")); TMAX = float(os.environ.get("WIS_TMAX", "39.98"))
SIG = S0 + 0.02 * np.arange(NS); TT = 0.02 + 0.02 * np.arange(int(round((TMAX - 0.02) / 0.02)) + 1)     # default: sigma 0.01..1.99, t 0.02..39.98
GP, GM = Q.grid(SIG, TT)
say("grid %d x %d done; X = %.4f, 2X = %.3f, 4X = %.3f" % (len(SIG), len(TT), Q.X, 2 * Q.X, 4 * Q.X))
def winding(G):
    dS = np.angle(G[1:, :] / G[:-1, :]); dT = np.angle(G[:, 1:] / G[:, :-1])
    Wr = np.rint((dS[:, :-1] + dT[1:, :] - dS[:, 1:] - dT[:-1, :]) / (2 * math.pi))
    total = (np.sum(dS[:, 0]) + np.sum(dT[-1, :]) - np.sum(dS[:, -1]) - np.sum(dT[0, :])) / (2 * math.pi)
    return Wr, float(total), float(max(np.max(np.abs(dS)), np.max(np.abs(dT))))
def newton(which, s):
    for it in range(80):
        P, M, dP, dM = Q.at([s], deriv=True)
        f, df = (P[0], dP[0]) if which == "+" else (M[0], dM[0])
        st = f / df
        if abs(st) > 0.05: st *= 0.05 / abs(st)
        s -= st
        if abs(st) < 1e-14: break
    P, M = Q.at([s]); f = P[0] if which == "+" else M[0]
    return s, it, abs(f)
def argp_rect(which, s, h=2e-3, n=400):
    """winding number of E+- around the square of half-side h centred at s."""
    c = [s + h * (-1 - 1j), s + h * (1 - 1j), s + h * (1 + 1j), s + h * (-1 + 1j), s + h * (-1 - 1j)]
    z = np.concatenate([np.linspace(c[i], c[i + 1], n, endpoint=False) for i in range(4)] + [np.array([c[0]])])
    P, M = Q.at(z); f = P if which == "+" else M
    return float(np.sum(np.angle(f[1:] / f[:-1])) / (2 * math.pi))
out = dict(tag=tag, X=Q.X, grid=dict(sig=[float(SIG[0]), float(SIG[-1])], t=[float(TT[0]), float(TT[-1])], step=0.02))
# on-line zeros
tl = 0.02 + 0.002 * np.arange(int((TT[-1] - 0.02) / 0.002))
P, M = Q.at(1 + 1j * tl)
for which, f in (("+", P.real), ("-", M.imag)):
    i = np.nonzero(np.sign(f[1:]) != np.sign(f[:-1]))[0]
    zl = tl[i] - f[i] * (tl[i + 1] - tl[i]) / (f[i + 1] - f[i])
    out["online_" + which] = [float(x) for x in zl]
for which, G in (("+", GP), ("-", GM)):
    Wr, tot, mx = winding(G)
    cells = np.argwhere(Wr != 0)
    zs = []
    for (a, b) in cells:
        s0 = complex(SIG[a] + 0.01, TT[b] + 0.01)
        s, it, res = newton(which, s0)
        zs.append(dict(cell=[float(SIG[a]), float(TT[b])], w=int(Wr[a, b]), z=[s.real, s.imag], res=float(res), it=it))
    # dedupe
    uniq = []
    for z in zs:
        if not any(abs(complex(*z["z"]) - complex(*u["z"])) < 1e-8 for u in uniq): uniq.append(z)
    off = [z for z in uniq if abs(z["z"][0] - 1) > 1e-6]
    for z in off:
        z["argp_small_rect"] = argp_rect(which, complex(*z["z"]))
    maxdev = max([abs(z["z"][0] - 1) for z in uniq] or [0])
    onl = out["online_" + which]
    out[which] = dict(total_winding=tot, cell_sum=int(np.sum(Wr)), n_cells=len(cells), n_zeros=len(uniq), n_online_signchanges=len(onl),
                      max_abs_re_minus_1=maxdev, max_phase_step=mx, offline=off, zeros=[z["z"] for z in uniq])
    say("E%s: total winding %.3f, cell sum %d, distinct zeros %d, on-line sign changes %d, max |Re s - 1| = %.2e, off-line (>1e-6): %d, max grid phase step %.2f"
        % (which, tot, int(np.sum(Wr)), len(uniq), len(onl), maxdev, len(off), mx))
    for z in off: say("   OFF-LINE E%s zero %s (res %.1e, small-rect winding %.2f)" % (which, z["z"], z["res"], z["argp_small_rect"]))
    say("   first on-line zeros: %s" % np.round(onl[:12], 4).tolist())
    # match on-line list with refined zeros
    zt = sorted(z[1] for z in out[which]["zeros"] if abs(z[0] - 1) <= 1e-6)
    out[which]["online_refined"] = zt
json.dump(out, open("zeros_%s.json" % otag, "w"), indent=1)
say("done")
