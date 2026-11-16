"""qi_six_shrink: level-6 Q(i) certificates minimising the frequency-weighted coefficient mass, with a piece-count estimate.
Proposal: compute/receipts/2026-11-16_qi_six_shrink/proposal.md (registered before the run).
Reuses compute/sage/qi_six_budget/qi_six_budget.py and qi_six_magicW.py by import.
Usage (repository root): sage -python compute/sage/qi_six_shrink/qi_six_shrink.py"""
import os, sys, time, json
import numpy as np
import mpmath as mp
from multiprocessing import Pool
from scipy.optimize import linprog

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, "..", "qi_six_magicW")); sys.path.insert(0, os.path.join(HERE, "..", "qi_six_budget"))
import qi_six_magicW as q6
import qi_six_budget as qb
OUT = os.path.join("compute", "receipts", "2026-11-16_qi_six_shrink")
NW = 8; TMAX = 400; H_LP, H_FINE = "0.005", "0.0005"; LOG6 = float(np.log(6)); LOG5 = float(np.log(5))
G = {}

def init(tau, K, Pi):
    G["tau"], G["K"], G["Pi"] = tau, K, Pi; G["w"] = (tau ** 2 + 0.25) ** 2

def shrink(cfg):
    J, delta, E, T, mt, kap = cfg
    sel = G["tau"] <= T + 1e-12
    tau, K, Pi, w = G["tau"][sel], G["K"][sel], G["Pi"][sel], G["w"][sel]
    s = LOG6 + delta * np.arange(1, J + 1); s2 = s ** 2
    C = np.cos(np.outer(tau, s)); Cn = C / w[:, None]
    # variables dp, dm, ep, em (J each), c: -(Cn (dp-dm) + C (ep-em) + c Pi) <= K - mt; sum(ep+em) <= E
    A = np.hstack([-Cn, Cn, -C, C, -Pi[:, None]])
    row = np.concatenate([np.zeros(2 * J), np.ones(2 * J), [0.0]])[None, :]
    A = np.vstack([A, row]); b = np.concatenate([K - mt, [E]])
    obj = np.concatenate([s2, s2, kap * s2, kap * s2, [0.0]])
    bounds = [(0, 1000)] * (2 * J) + [(0, None)] * (2 * J) + [(-20, 20)]
    res = linprog(obj, A_ub=A, b_ub=b, bounds=bounds, method="highs")
    base = dict(J=J, delta=delta, E=E, T=T, m=mt, kappa=kap, D=1000)
    if not res.success: return dict(base, ok=False, msg=str(res.message))
    d = res.x[:J] - res.x[J:2 * J]; e = res.x[2 * J:3 * J] - res.x[3 * J:4 * J]
    return dict(base, ok=True, c=float(res.x[-1]), d=d.tolist(), e=e.tolist(), s=s.tolist(),
                sum_abs_d=float(np.abs(d).sum()), sum_abs_e=float(np.abs(e).sum()))

def pieces(tauF, KF, PiF, c, s, d, e, T):
    """second- and third-order piece-count estimates on [0, T] (fine grid)."""
    sel = tauF <= T + 1e-12; t, K, Pi = tauF[sel], KF[sel], PiF[sel]
    s, d, e = np.array(s), np.array(d), np.array(e); w = (t ** 2 + 0.25) ** 2; h = t[1] - t[0]
    base = K + c * Pi; Gv = np.empty_like(t)
    for a in range(0, len(t), 20000):
        sl = slice(a, a + 20000); Cs = np.cos(np.outer(t[sl], s)); Gv[sl] = base[sl] + Cs @ e + (Cs @ d) / w[sl]
    d2 = np.abs(np.gradient(np.gradient(base, h), h)); d3 = np.abs(np.gradient(np.gradient(np.gradient(base, h), h), h))
    B2 = np.abs(d) @ s ** 2 / w + np.abs(e) @ s ** 2 + d2
    B3 = np.abs(d) @ s ** 3 / w + np.abs(e) @ s ** 3 + d3
    Gp = np.maximum(Gv, 1e-12)
    N2 = float(np.sum(np.sqrt(B2 / (2 * Gp))) * h / 2)
    N3 = float(np.sum((B3 / (6 * Gp)) ** (1 / 3)) * h / 2)
    return N2, N3, float(Gv.min()), float(t[int(Gv.argmin())])

def main():
    os.makedirs(os.path.join(OUT, "data"), exist_ok=True)
    logf = open(os.path.join(OUT, "log.txt"), "w")
    def log(*a):
        s = " ".join(str(x) for x in a); print(s, flush=True); logf.write(s + "\n"); logf.flush()
    t0 = time.time(); mp.mp.dps = 30; L = mp.log(6); ctl = {}
    ctl["Pi_closed6"] = float(max(abs(q6.kernel_at(t)[1] - q6.pi_closed6(t)) for t in [0, 0.7, 2.3, 5, 17, 150, 390]))
    rel, _, _, a6 = q6.comb_spectral(); ctl["comb_spectral"] = rel
    nLP = int(round(TMAX / float(H_LP))); nF = int(round(TMAX / float(H_FINE)))
    with Pool(NW) as pool:
        KL, PiL = q6.table(nLP, H_LP, pool); KF, PiF = q6.table(nF, H_FINE, pool)
    log(f"tables {time.time() - t0:.0f}s")
    tauL = np.array([i * float(H_LP) for i in range(nLP + 1)]); tauF = np.array([i * float(H_FINE) for i in range(nF + 1)])
    keep = (tauL <= 60 + 1e-12) | (np.abs(tauL / 0.02 - np.round(tauL / 0.02)) < 1e-9)
    tauL, KL, PiL = tauL[keep], KL[keep], PiL[keep]
    # C_scale: level 5's certificate through the same estimate (kernel K5 = K6 + (4 log 5/sqrt 5) cos(tau log 5), photon at log 5)
    c5 = json.load(open("intake/raw/plans_2026-11-12/qi_level_five/certificate.json"))
    t5 = tauF[tauF <= 25 + 1e-12]
    K5 = KF[: len(t5)] + 4 * LOG5 / np.sqrt(5) * np.cos(t5 * LOG5)
    l5 = LOG5
    Pi5 = 2 * (np.sinh(l5 / 2) / 2 * np.cos(t5 * l5) + t5 * np.cosh(l5 / 2) * np.sin(t5 * l5)) / (t5 ** 2 + 0.25)
    N2_5, N3_5, g5, _ = pieces(t5, K5, Pi5, c5["c"], c5["s"], c5["d"], [0.0] * len(c5["s"]), 25)
    ctl["C_scale_N2"] = N2_5; ctl["C_scale_N3"] = N3_5; ctl["C_scale_min"] = g5
    scale_ok = (664 / 3 <= N2_5 <= 664 * 3) and g5 > 0
    ctl_pass = ctl["Pi_closed6"] < 1e-25 and ctl["comb_spectral"] < 1e-9 and a6 == 0.0 and scale_ok
    log("controls", ctl, "PASS" if ctl_pass else "FAIL")
    cfgs = [(J, dl, E, T, mt, kf * (T / np.pi) ** 2) for (E, T) in [(1.5, 120), (2.5, 200), (4.0, 400)] for J in [80, 160, 320]
            for dl in [0.025, 0.05] for mt in [0.005, 0.01, 0.02] for kf in [1.0, 0.1]]
    with Pool(4, initializer=init, initargs=(tauL, KL, PiL)) as pool:
        rows = pool.map(shrink, cfgs, chunksize=1)
    for r in rows:
        if r["ok"]:
            fm, fa, tail, kl = qb.recheck(r, tauF, KF, PiF)
            N2, N3, gmin, gat = pieces(tauF, KF, PiF, r["c"], r["s"], r["d"], r["e"], r["T"])
            r.update(fine_min=fm, fine_argmin=fa, tail=tail, N2=N2, N3=N3)
        log(json.dumps({k: r.get(k) for k in ["J", "delta", "E", "T", "m", "kappa", "ok", "sum_abs_d", "sum_abs_e", "c",
                                              "fine_min", "tail", "N2", "N3", "msg"]}))
    good = [r for r in rows if r["ok"] and r["fine_min"] > 0 and r["tail"] > 0]
    best2 = min(good, key=lambda r: r["N2"]) if good else None
    best3 = min(good, key=lambda r: r["N3"]) if good else None
    H = any(r["N2"] <= 5000 for r in good); NEGr = not any(r["N2"] <= 20000 for r in good)
    verdict = "positive" if (H and ctl_pass) else ("negative" if (NEGr and ctl_pass) else "inconclusive")
    json.dump({"controls": ctl, "rows": rows, "best_N2": best2, "best_N3": best3, "H": H, "verdict": verdict},
              open(os.path.join(OUT, "data", "rows.json"), "w"))
    for nm, b in [("best N2", best2), ("best N3", best3)]:
        if b: log(nm, json.dumps({k: b[k] for k in ["J", "delta", "E", "T", "m", "kappa", "sum_abs_d", "sum_abs_e", "c",
                                                   "fine_min", "tail", "N2", "N3"]}))
    log("H", H, "VERDICT", verdict, f"{time.time() - t0:.0f}s")

if __name__ == "__main__":
    main()
