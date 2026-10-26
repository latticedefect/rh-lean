# ss_ctrl_zeros.py -- zeros / interlacing for the random control vectors of ss_control.sage (part D).
# Usage: PYTHONDONTWRITEBYTECODE=1 sage -python ss_ctrl_zeros.py p    -> ctrlz_<p>.json, ctrlz_<p>.log
# For each control (seed, raw|bal): Lambda_S (S, D) on the grid (AP, Newton), zeros with Re >= 1, min phase derivative on
# Re s = 1, interlacing of the zeros of Re and Im of Lambda_S(1+it) (= the W-sectors on the line); sector grids (S+-, +-S+-)
# for on/off-line counts.
import sys, os, json, math, time
sys.dont_write_bytecode = True
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import numpy as np
import fz_common as fz
p = int(sys.argv[1]); T0 = time.time()
LOG = open("ctrlz_%d.log" % p, "w")
def log(*a):
    s = "[p=%d %7.1fs] " % (p, time.time() - T0) + " ".join(str(x) for x in a)
    print(s, flush=True); LOG.write(s + "\n"); LOG.flush()
Z = np.load("ctrl_%d.npz" % p); meta = json.load(open("ctrl_%d.json" % p))
SIG = -0.993 + 0.02 * np.arange(200); TT = 0.011 + 0.02 * np.arange(2016)
BANDS = [(0.0, 5.0), (5.0, 10.0), (10.0, 15.0), (15.0, 20.0), (20.0, 25.0), (25.0, 30.0), (30.0, 35.0), (35.0, 40.32)]
def band_of(t):
    for k, (a, b) in enumerate(BANDS):
        if a <= t < b: return k
    return len(BANDS) - 1
def sc(f, t):
    i = np.nonzero(np.sign(f[1:]) != np.sign(f[:-1]))[0]
    return t[i] - f[i] * (t[i + 1] - t[i]) / (f[i + 1] - f[i])
def analyze(S, D, full=True):
    d = dict(p=p, row="c", S=S.copy(), D=D.copy())
    QRS = {}
    def qr(k):
        if k not in QRS: QRS[k] = fz.QR(d, fz.band_alpha(BANDS[k][1]))
        return QRS[k]
    G = np.full((len(SIG), len(TT)), np.nan + 0j)
    for k, (a, b) in enumerate(BANDS):
        idx = np.nonzero((TT >= a) & (TT < b))[0]; G[:, idx] = qr(k).lam_grid(SIG, TT[idx])
    dS = np.angle(G[1:, :] / G[:-1, :]); dT = np.angle(G[:, 1:] / G[:, :-1])
    Wr = np.rint((dS[:, :-1] + dT[1:, :] - dS[:, 1:] - dT[:-1, :]) / (2 * math.pi))
    zs = []
    for (a, b) in np.argwhere(Wr != 0):
        s = complex(SIG[a] + 0.01, TT[b] + 0.01)
        for it in range(60):
            L0, L1 = qr(band_of(max(s.imag, 0))).lam_d([s]); st = L0[0] / L1[0]
            if abs(st) > 0.05: st *= 0.05 / abs(st)
            s -= st
            if abs(st) < 1e-14: break
        zs.append(s)
    box = [z for z in zs if 0.001 < z.real < 1.999 and 0.001 < z.imag <= 40]
    r = dict(n_box=len(box), n_online=sum(1 for z in box if abs(z.real - 1) < 1e-8), re_ge_1=[(z.real, z.imag) for z in box if z.real >= 1 - 1e-9],
             re_quart=[float(np.quantile([z.real for z in box], q)) for q in (0, 0.25, 0.5, 0.75, 1)] if box else None)
    if full:
        tl = 0.001 + 0.002 * np.arange(20000)
        V = np.zeros(len(tl), complex); pd = np.zeros(len(tl))
        for k, (a, b) in enumerate(BANDS):
            m = (tl >= a) & (tl < b)
            if m.any():
                L0, L1 = qr(k).lam_d(1.0 + 1j * tl[m]); V[m] = L0; pd[m] = (L1 / L0).real
        A = sc(V.real, tl); B = sc(V.imag, tl)
        ev = sorted([(t, 0) for t in A] + [(t, 1) for t in B])
        fails = [ev[i + 1][0] for i in range(len(ev) - 1) if ev[i][1] == ev[i + 1][1]]
        r.update(nA=len(A), nB=len(B), n_fail=len(fails), fails=fails, pd_min=float(pd.min()), pd_min_at=float(tl[np.argmin(pd)]),
                 frac_pd_neg=float(np.mean(pd < 0)))
    return r
out = {}
for m in meta:
    s = m["seed"]
    for kind in ("raw", "bal"):
        S = Z["s%d_%s_S" % (s, kind)]; D = Z["s%d_%s_D" % (s, kind)]
        r = analyze(S, D)
        Sp = (S + D) / 2; Sm = (S - D) / 2
        rp = analyze(Sp, Sp, full=False); rm = analyze(Sm, -Sm, full=False)
        r["plus_box_online"] = (rp["n_box"], rp["n_online"]); r["minus_box_online"] = (rm["n_box"], rm["n_online"])
        r["D1_over_S1"] = float(D[1] / S[1]); r["meta"] = m
        out["s%d_%s" % (s, kind)] = r
        log("seed %d %-3s (D(1)/S(1) = %+.3f, W-fixed in support %d): Lambda_S zeros in box %d, Re quartiles %s, Re>=1: %d; line: Re-zeros %d, Im-zeros %d, "
            "interlacing failures %d (first %s); min d/dt arg %.3g (frac <0: %.3f); sectors in box (all/on line): + %s, - %s"
            % (s, kind, r["D1_over_S1"], m["nfixed"], r["n_box"], ["%.3f" % q for q in r["re_quart"]], len(r["re_ge_1"]), r["nA"], r["nB"], r["n_fail"],
               "%.2f" % r["fails"][0] if r["fails"] else None, r["pd_min"], r["frac_pd_neg"], r["plus_box_online"], r["minus_box_online"]))
        json.dump(out, open("ctrlz_%d.json" % p, "w"), indent=1, default=float)
log("done")
