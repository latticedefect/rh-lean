"""qi_six_budget: the level-6 Q(i) certificate search with the far-cosine budget raised and the tail start moved out.
Proposal: compute/receipts/2026-11-16_qi_six_budget/proposal.md (registered before the run).
Reuses compute/sage/qi_six_magicW/qi_six_magicW.py (kernel, tables, controls) by import.
Usage (repository root): sage -python compute/sage/qi_six_budget/qi_six_budget.py"""
import os, sys, time, json, random, importlib.util
import numpy as np
import mpmath as mp
from multiprocessing import Pool
from scipy.optimize import linprog

HERE = os.path.dirname(os.path.abspath(__file__))
spec = importlib.util.spec_from_file_location("q6", os.path.join(HERE, "..", "qi_six_magicW", "qi_six_magicW.py"))
q6 = importlib.util.module_from_spec(spec); spec.loader.exec_module(q6)
OUT = os.path.join("compute", "receipts", "2026-11-16_qi_six_budget")
NW = 8
TMAX = 400
H_LP, H_FINE = "0.005", "0.0005"
LOG6 = float(np.log(6))
PAIRS = [(0.5, 60), (1.5, 120), (2.5, 200), (4.0, 400)]
G = {}

def init(tau, K, Pi):
    G["tau"], G["K"], G["Pi"] = tau, K, Pi
    G["w"] = (tau ** 2 + 0.25) ** 2

def lp(cfg):
    J, delta, D, E, T, f, mt = cfg
    sel = G["tau"] <= T + 1e-12
    tau, K, Pi, w = G["tau"][sel], G["K"][sel], G["Pi"][sel], G["w"][sel]
    s = LOG6 + delta * np.arange(1, J + 1)
    C = np.cos(np.outer(tau, s)); Cn = C / w[:, None]
    if f is None:   # maximise m: -(Cn d + C (ep - em) + c Pi) + m <= K, sum(ep + em) <= E
        A = np.hstack([-Cn, -C, C, -Pi[:, None], np.ones((len(tau), 1))])
        row = np.concatenate([np.zeros(J), np.ones(2 * J), [0.0, 0.0]])[None, :]
        A = np.vstack([A, row]); b = np.concatenate([K, [E]])
        obj = np.zeros(3 * J + 2); obj[-1] = -1
        bounds = [(-D, D)] * J + [(0, None)] * (2 * J) + [(-20, 20), (None, None)]
        res = linprog(obj, A_ub=A, b_ub=b, bounds=bounds, method="highs")
        if not res.success: return dict(J=J, delta=delta, D=D, E=E, T=T, f=None, ok=False, msg=str(res.message))
        d = res.x[:J]; e = res.x[J:2 * J] - res.x[2 * J:3 * J]; c = res.x[3 * J]; m = res.x[3 * J + 1]
    else:           # sparse: minimise sum|d| + sum|e| at margin mt
        A = np.hstack([-Cn, Cn, -C, C, -Pi[:, None]])
        row = np.concatenate([np.zeros(2 * J), np.ones(2 * J), [0.0]])[None, :]
        A = np.vstack([A, row]); b = np.concatenate([K - mt, [E]])
        obj = np.concatenate([np.ones(4 * J), [0.0]])
        bounds = [(0, D)] * (2 * J) + [(0, None)] * (2 * J) + [(-20, 20)]
        res = linprog(obj, A_ub=A, b_ub=b, bounds=bounds, method="highs")
        if not res.success: return dict(J=J, delta=delta, D=D, E=E, T=T, f=f, ok=False, msg=str(res.message))
        d = res.x[:J] - res.x[J:2 * J]; e = res.x[2 * J:3 * J] - res.x[3 * J:4 * J]; c = res.x[-1]; m = mt
    return dict(J=J, delta=delta, D=D, E=E, T=T, f=f, ok=True, m=float(m), c=float(c), d=d.tolist(), e=e.tolist(),
                s=s.tolist(), sum_abs_d=float(np.abs(d).sum()), sum_abs_e=float(np.abs(e).sum()))

def recheck(r, tauF, KF, PiF):
    T = r["T"]; sel = tauF <= T + 1e-12
    t, K, Pi = tauF[sel], KF[sel], PiF[sel]
    s, d, e, c = np.array(r["s"]), np.array(r["d"]), np.array(r["e"]), r["c"]
    w = (t ** 2 + 0.25) ** 2; vals = np.empty_like(t)
    for a in range(0, len(t), 20000):
        sl = slice(a, a + 20000); Cs = np.cos(np.outer(t[sl], s))
        vals[sl] = K[sl] + c * Pi[sl] + Cs @ e + (Cs @ d) / w[sl]
    i = int(vals.argmin())
    Klow = (2 * (np.log(T / (2 * np.pi)) - 17 / T) + np.log(4) - np.sqrt(2) * np.log(2) - np.log(2) - 4 * np.log(5) / np.sqrt(5))
    Pib = 2 * (T * np.cosh(LOG6 / 2) + 0.5 * np.sinh(LOG6 / 2)) / (T ** 2 + 0.25)
    tail = Klow - abs(c) * Pib - np.abs(e).sum() - np.abs(d).sum() / (T ** 2 + 0.25) ** 2
    return float(vals[i]), float(t[i]), float(tail), float(Klow)

def main():
    os.makedirs(os.path.join(OUT, "data"), exist_ok=True)
    logf = open(os.path.join(OUT, "log.txt"), "w")
    def log(*a):
        s = " ".join(str(x) for x in a); print(s, flush=True); logf.write(s + "\n"); logf.flush()
    t0 = time.time(); mp.mp.dps = 30; L = mp.log(6); ctl = {}
    pts = [0, 0.7, 2.3, 5, 17, 150, 390]
    ctl["Pi_quad"] = float(max(abs(q6.kernel_at(t)[1] - mp.quad(lambda u: mp.cosh(u / 2) * mp.cos(mp.mpf(t) * u), [-L, 0, L]))
                               for t in pts[:5]))
    ctl["Pi_closed6"] = float(max(abs(q6.kernel_at(t)[1] - q6.pi_closed6(t)) for t in pts))
    k0 = mp.re(mp.digamma(mp.mpf(1) / 4)) - mp.log(mp.pi)
    ctl["k0_closed"] = float(abs(k0 - (-mp.euler - mp.pi / 2 - 3 * mp.log(2) - mp.log(mp.pi))))
    kk = lambda t, a: mp.re(mp.digamma(a + 1j * mp.mpf(t) / 2)) - mp.log(mp.pi)
    ctl["kernel_identity"] = float(max(abs((kk(t, mp.mpf(3) / 4) + mp.log(4)) - kk(t, mp.mpf(1) / 4)
                                           - (mp.pi / mp.cosh(mp.pi * t) + mp.log(4))) for t in [0, 0.5, 1, 3, 10]))
    rel, direct, spec_, a6 = q6.comb_spectral(); ctl["comb_spectral"] = rel
    nLP = int(round(TMAX / float(H_LP))); nF = int(round(TMAX / float(H_FINE)))
    with Pool(NW) as pool:
        KL, PiL = q6.table(nLP, H_LP, pool); log(f"LP table {nLP + 1} pts, {time.time() - t0:.0f}s")
        KF, PiF = q6.table(nF, H_FINE, pool); log(f"fine table {nF + 1} pts, {time.time() - t0:.0f}s")
    random.seed(20261116); idx = random.sample(range(nF + 1), 50)
    ctl["parallel_vs_serial"] = float(max(abs(mp.mpf(KF[i]) - q6.kernel_at(mp.mpf(i) * mp.mpf(H_FINE))[0]) for i in idx))
    ctl_pass = (ctl["Pi_quad"] < 1e-20 and ctl["Pi_closed6"] < 1e-25 and ctl["k0_closed"] < 1e-25 and ctl["kernel_identity"] < 1e-25
                and ctl["parallel_vs_serial"] < 1e-14 and ctl["comb_spectral"] < 1e-9 and a6 == 0.0)
    log("controls", ctl, "PASS" if ctl_pass else "FAIL")
    tauL = np.array([i * float(H_LP) for i in range(nLP + 1)]); tauF = np.array([i * float(H_FINE) for i in range(nF + 1)])
    # LP grid: step 0.005 on [0, 60] (the dip), 0.02 beyond (>= 9 points per period at the top frequency); the fine grid rechecks
    keep = (tauL <= 60 + 1e-12) | (np.abs(tauL / 0.02 - np.round(tauL / 0.02)) < 1e-9)
    tauL, KL, PiL = tauL[keep], KL[keep], PiL[keep]
    cfgs = [(160, 0.05, 1000, 0.25, 60, None, None)] + [(J, dl, 1000, E, T, None, None) for (E, T) in PAIRS
                                                        for J in [160, 320] for dl in [0.05, 0.1]]
    with Pool(4, initializer=init, initargs=(tauL, KL, PiL)) as pool:
        rows = pool.map(lp, cfgs, chunksize=1)
    for r in rows:
        if r["ok"]:
            fm, fa, tail, kl = recheck(r, tauF, KF, PiF); r.update(fine_min=fm, fine_argmin=fa, tail=tail, Klow=kl)
        log(json.dumps({k: r.get(k) for k in ["J", "delta", "E", "T", "ok", "m", "c", "sum_abs_d", "sum_abs_e", "fine_min",
                                              "fine_argmin", "tail", "msg"]}), f"{time.time() - t0:.0f}s")
    rep = rows[0]; ctl["C_rep"] = abs(rep["m"] - (-0.0816)) if rep["ok"] else None
    ctl_pass = ctl_pass and rep["ok"] and ctl["C_rep"] < 1e-3
    main_rows = rows[1:]
    sp_cfgs = [(r["J"], r["delta"], r["D"], r["E"], r["T"], f, f * r["m"]) for r in main_rows if r["ok"] and r["m"] > 0
               for f in [0.5, 0.75]]
    sparse = []
    if sp_cfgs:
        with Pool(min(4, len(sp_cfgs)), initializer=init, initargs=(tauL, KL, PiL)) as pool:
            sparse = pool.map(lp, sp_cfgs, chunksize=1)
        for r in sparse:
            if r["ok"]:
                fm, fa, tail, kl = recheck(r, tauF, KF, PiF); r.update(fine_min=fm, fine_argmin=fa, tail=tail, Klow=kl)
            log("sparse", json.dumps({k: r.get(k) for k in ["J", "delta", "E", "T", "f", "ok", "m", "c", "sum_abs_d", "sum_abs_e",
                                                             "fine_min", "fine_argmin", "tail"]}))
    allc = [r for r in main_rows + sparse if r["ok"]]
    H = any(r["fine_min"] > 0 and r["tail"] > 0 for r in allc)
    H_lean = any(r["fine_min"] >= 0.02 and r["tail"] > 0 and r["sum_abs_d"] <= 2000 for r in allc)
    R = all(r["ok"] for r in main_rows) and all(r["m"] < 0 for r in main_rows)
    verdict = "positive" if (H and ctl_pass) else ("negative" if (R and ctl_pass) else "inconclusive")
    json.dump({"controls": ctl, "rows": rows, "sparse": sparse, "H": H, "H_lean": H_lean, "R": R, "verdict": verdict},
              open(os.path.join(OUT, "data", "rows.json"), "w"))
    log("H", H, "H_lean", H_lean, "R", R, "controls", "PASS" if ctl_pass else "FAIL", "VERDICT", verdict, f"{time.time() - t0:.0f}s")

if __name__ == "__main__":
    main()
