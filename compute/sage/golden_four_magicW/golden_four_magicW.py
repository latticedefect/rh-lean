# compute/sage/golden_four_magicW/golden_four_magicW.py — the weighted dual certificate for the golden form at level 4.
# Proposal: compute/receipts/2026-11-17_golden_four_magicW/proposal.md (commit 5f6a241fe), registered before this file was run.
# Usage (repository root): sage -python compute/sage/golden_four_magicW/golden_four_magicW.py
# The method and the functions table, lp_config, lp_sparse and recheck are those of compute/sage/qi_four_magicW/qi_four_magicW.py
# (read end to end; not imported), with the golden kernel K_G = 2k + log 5 for the Q(i) kernel and log 5 in the tail bound.
# Parallel: kernel tables and the LPs over 14 worker processes (multiprocessing).
#
# ---- PROPOSAL (copied from proposal.md) ----
QUESTION = ("Is there a weighted dual certificate for the golden form at level 4 (kernel K_G = 2k + log 5, photon Pi_{log 4}, "
            "frequencies above log 4), (tau^2+1/4)^2 (K_G + c Pi) + sum_j d_j cos(tau s_j) >= 0 on tau > 0, with a positive "
            "normalised margin and coefficients small enough for a Lean check?")
HYPOTHESIS = ("Some configuration gives a certificate with fine-grid normalised minimum >= 0.05 on [0, 40], the tail bound "
              "positive, and sum|d_j| <= 1000.")
REFUTES = "The LP optimum m is < 0 for every one of the 72 configurations."
NODES = []
# ---------------------------------------------
import os, sys, time, json, subprocess, platform, random
import numpy as np
import mpmath as mp
from multiprocessing import Pool
from scipy.optimize import linprog

OUT = os.path.join("compute", "receipts", "2026-11-17_golden_four_magicW")
NW = 14
T_MAX = 40
H_LP = "0.005"
H_FINE = "0.0005"
MU_G4 = 1.30077          # control C4: the measured minimum of the golden form at level 4 (golden_comb, golden_ladder)
QI_M = 1.4153            # control C5: qi_four_magicW's LP margin at J = 160, delta = 0.025, D = 1000


def kernel_at(t, field="golden"):
    mp.mp.dps = 30
    t = mp.mpf(t)
    k = mp.re(mp.digamma(mp.mpf(1) / 4 + 1j * t / 2)) - mp.log(mp.pi)
    if field == "golden":
        K = 2 * k + mp.log(5)
    else:                # the Q(i) kernel of qi_four_magicW, for control C5
        kc = mp.re(mp.digamma(mp.mpf(3) / 4 + 1j * t / 2)) + mp.log(4) - mp.log(mp.pi)
        K = k + kc - mp.sqrt(2) * mp.log(2) * mp.cos(t * mp.log(2))
    L = mp.log(4)
    Pi = 2 * (mp.sinh(L / 2) / 2 * mp.cos(t * L) + t * mp.cosh(L / 2) * mp.sin(t * L)) / (t ** 2 + mp.mpf(1) / 4)
    return K, Pi


def kernel_idx(args):
    i, h, field = args
    K, Pi = kernel_at(mp.mpf(i) * mp.mpf(h), field)
    return float(K), float(Pi)


def table(n, h, pool, field="golden"):
    res = pool.map(kernel_idx, [(i, h, field) for i in range(n + 1)], chunksize=max(1, (n + 1) // (NW * 8)))
    arr = np.array(res)
    return arr[:, 0], arr[:, 1]


G = {}


def init(tau, K, Pi):
    G["tau"], G["K"], G["Pi"] = tau, K, Pi
    G["w"] = (tau ** 2 + 0.25) ** 2


def lp_config(cfg):
    J, delta, D = cfg
    tau, K, Pi, w = G["tau"], G["K"], G["Pi"], G["w"]
    s = np.log(4) + delta * np.arange(1, J + 1)
    Cn = np.cos(np.outer(tau, s)) / w[:, None]
    # variables d (J), c, m; maximise m: -(Cn d + c Pi) + m <= K
    A = np.hstack([-Cn, -Pi[:, None], np.ones((len(tau), 1))])
    obj = np.zeros(J + 2); obj[-1] = -1
    bounds = [(-D, D)] * J + [(-20, 20), (None, None)]
    res = linprog(obj, A_ub=A, b_ub=K, bounds=bounds, method="highs")
    if not res.success:
        return {"J": J, "delta": delta, "D": D, "ok": False, "msg": str(res.message)}
    d, c, m = res.x[:J], res.x[J], res.x[J + 1]
    return {"J": J, "delta": delta, "D": D, "ok": True, "m": float(m), "c": float(c), "d": d.tolist(), "s": s.tolist(),
            "sum_abs_d": float(np.abs(d).sum())}


def lp_sparse(cfg):
    J, delta, D, mt = cfg
    tau, K, Pi, w = G["tau"], G["K"], G["Pi"], G["w"]
    s = np.log(4) + delta * np.arange(1, J + 1)
    Cn = np.cos(np.outer(tau, s)) / w[:, None]
    # variables dp (J), dm (J), c; minimise sum(dp + dm): -(Cn (dp - dm) + c Pi) <= K - mt
    A = np.hstack([-Cn, Cn, -Pi[:, None]])
    obj = np.concatenate([np.ones(2 * J), [0.0]])
    bounds = [(0, D)] * (2 * J) + [(-20, 20)]
    res = linprog(obj, A_ub=A, b_ub=K - mt, bounds=bounds, method="highs")
    if not res.success:
        return {"J": J, "delta": delta, "D": D, "ok": False, "msg": str(res.message), "m_target": mt}
    d = res.x[:J] - res.x[J:2 * J]
    return {"J": J, "delta": delta, "D": D, "ok": True, "m_target": mt, "c": float(res.x[-1]), "d": d.tolist(),
            "s": s.tolist(), "sum_abs_d": float(np.abs(d).sum())}


def recheck(cert, tauF, KF, PiF):
    s = np.array(cert["s"]); d = np.array(cert["d"]); c = cert["c"]
    wF = (tauF ** 2 + 0.25) ** 2
    vals = np.empty_like(tauF)
    step = 20000
    for a in range(0, len(tauF), step):
        sl = slice(a, a + step)
        vals[sl] = KF[sl] + c * PiF[sl] + (np.cos(np.outer(tauF[sl], s)) @ d) / wF[sl]
    i = int(vals.argmin())
    T = float(T_MAX)
    Klow = 2 * (np.log(T / (2 * np.pi)) - 17 / T) + np.log(5)
    Pib = 2 * (T * np.cosh(np.log(4) / 2) + 0.5 * np.sinh(np.log(4) / 2)) / (T ** 2 + 0.25)
    tail = Klow - abs(c) * Pib - np.abs(d).sum() / (T ** 2 + 0.25) ** 2
    return float(vals[i]), float(tauF[i]), float(tail)


def main():
    os.makedirs(os.path.join(OUT, "data"), exist_ok=True)
    logf = open(os.path.join(OUT, "log.txt"), "w")

    def log(*a):
        s = " ".join(str(x) for x in a); print(s, flush=True); logf.write(s + "\n"); logf.flush()

    t0 = time.time()
    started = time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime())
    mp.mp.dps = 30
    L = mp.log(4)
    ctl = {}
    ctl["C1_Pi_quad"] = float(max(abs(kernel_at(t)[1] - mp.quad(lambda u: mp.cosh(u / 2) * mp.cos(mp.mpf(t) * u), [-L, L]))
                                  for t in [0, 0.7, 2.3, 5, 17]))
    k0 = mp.re(mp.digamma(mp.mpf(1) / 4)) - mp.log(mp.pi)
    ctl["C2_k0_closed"] = float(abs(k0 - (-mp.euler - mp.pi / 2 - 3 * mp.log(2) - mp.log(mp.pi))))
    nLP = int(round(T_MAX / float(H_LP))); nF = int(round(T_MAX / float(H_FINE)))
    with Pool(NW) as pool:
        KL, PiL = table(nLP, H_LP, pool)
        log(f"LP table: {nLP + 1} points, {time.time() - t0:.1f} s")
        KF, PiF = table(nF, H_FINE, pool)
        log(f"fine table: {nF + 1} points, {time.time() - t0:.1f} s")
        KQ, PiQ = table(nLP, H_LP, pool, "qi")
        log(f"Q(i) LP table (control C5): {nLP + 1} points, {time.time() - t0:.1f} s")
    random.seed(20261117)
    idx = random.sample(range(nF + 1), 50)
    ctl["C3_parallel_vs_serial"] = float(max(abs(mp.mpf(KF[i]) - kernel_at(mp.mpf(i) * mp.mpf(H_FINE))[0]) for i in idx))
    tauL = np.array([i * float(H_LP) for i in range(nLP + 1)])
    tauF = np.array([i * float(H_FINE) for i in range(nF + 1)])
    np.savez_compressed(os.path.join(OUT, "data", "tables.npz"), tauL=tauL, KL=KL, PiL=PiL)

    cfgs = [(J, dl, D) for J in [5, 10, 20, 40, 80, 160] for dl in [0.025, 0.05, 0.1, 0.2] for D in [10, 100, 1000]]
    with Pool(NW, initializer=init, initargs=(tauL, KL, PiL)) as pool:
        rows = pool.map(lp_config, cfgs, chunksize=1)
    log(f"72 LPs done, {time.time() - t0:.1f} s")
    # control C5: the same LP with the Q(i) kernel
    with Pool(1, initializer=init, initargs=(tauL, KQ, PiQ)) as pool:
        qi = pool.map(lp_config, [(160, 0.025, 1000)], chunksize=1)[0]
    ctl["C5_qi_margin_minus_1.4153"] = float(abs(qi["m"] - QI_M)) if qi["ok"] else float("inf")
    log(f"control C5: Q(i) LP m = {qi.get('m')}, {time.time() - t0:.1f} s")
    for r in rows:
        if r["ok"]:
            fmin, fat, tail = recheck(r, tauF, KF, PiF)
            r.update(fine_min=fmin, fine_argmin=fat, tail=tail)
            log(json.dumps({x: r[x] for x in ["J", "delta", "D", "m", "c", "sum_abs_d", "fine_min", "fine_argmin", "tail"]}))
        else:
            log(json.dumps({x: r[x] for x in ["J", "delta", "D", "msg"]}))
    ok = [r for r in rows if r["ok"]]
    best = max(ok, key=lambda r: r["m"]) if ok else None
    small = [r for r in ok if r["m"] >= 0.05]
    smallest = min(small, key=lambda r: (r["J"], r["D"], r["delta"])) if small else None
    sparse_cfgs = []
    for r in [best, smallest]:
        if r is not None and r["m"] > 0:
            sparse_cfgs.append((r["J"], r["delta"], r["D"], r["m"] / 2))
    sparse = []
    if sparse_cfgs:
        with Pool(min(NW, len(sparse_cfgs)), initializer=init, initargs=(tauL, KL, PiL)) as pool:
            sparse = pool.map(lp_sparse, sparse_cfgs, chunksize=1)
        K0, Pi0 = float(KL[0]), float(PiL[0])
        for n, r in enumerate(sparse):
            if r["ok"]:
                fmin, fat, tail = recheck(r, tauF, KF, PiF)
                d = np.array(r["d"])
                r.update(fine_min=fmin, fine_argmin=fat, tail=tail, n_active=int((np.abs(d) > 1e-9).sum()),
                         F0=float((K0 + r["c"] * Pi0) / 16 + d.sum()))
                log("sparse:", json.dumps({x: r[x] for x in ["J", "delta", "D", "m_target", "c", "sum_abs_d", "n_active",
                                                               "fine_min", "fine_argmin", "tail", "F0"]}))
                act = [(sj, dj) for sj, dj in zip(r["s"], r["d"]) if abs(dj) > 1e-9]
                json.dump({"kernel": "K_G = 2 archKernel + log 5", "photon": "Pi_{log 4}", "c": r["c"],
                           "s": [a for a, _ in act], "d": [b for _, b in act], "s_minus_log4": [a - float(np.log(4)) for a, _ in act],
                           "sum_abs_d": r["sum_abs_d"], "fine_min": fmin, "fine_argmin": fat, "tail": tail, "F0": r["F0"],
                           "config": {"J": r["J"], "delta": r["delta"], "D": r["D"], "m_target": r["m_target"]}},
                          open(os.path.join(OUT, "data", f"certificate_{n}.json"), "w"), indent=1)
            else:
                log("sparse failed:", r)
    allc = [r for r in rows + sparse if r.get("ok")]
    ctl["C4_max_fine_min_minus_1.30077"] = float(max(r["fine_min"] for r in allc) - MU_G4) if allc else float("inf")
    ctl_pass = (ctl["C1_Pi_quad"] < 1e-20 and ctl["C2_k0_closed"] < 1e-25 and ctl["C3_parallel_vs_serial"] < 1e-14
                and ctl["C4_max_fine_min_minus_1.30077"] <= 1e-3 and ctl["C5_qi_margin_minus_1.4153"] <= 1e-3)
    log("controls:", ctl, "PASS" if ctl_pass else "FAIL")
    json.dump({"controls": ctl, "rows": rows, "sparse": sparse, "qi_control": {x: qi.get(x) for x in ["J", "delta", "D", "m", "c", "sum_abs_d"]}},
              open(os.path.join(OUT, "data", "rows.json"), "w"))

    def qualifies(r):
        return r.get("ok") and r.get("fine_min", -1) >= 0.05 and r.get("tail", -1) > 0 and r["sum_abs_d"] <= 1000
    H = any(qualifies(r) for r in rows + sparse)
    R = len(ok) == len(cfgs) and all(r["m"] < 0 for r in ok)
    verdict = "positive" if (H and ctl_pass) else ("negative" if (R and ctl_pass) else "inconclusive")
    wall = time.time() - t0
    commit = subprocess.run(["git", "rev-parse", "HEAD"], capture_output=True, text=True).stdout.strip()
    with open(os.path.join(OUT, "RUN.md"), "w") as f:
        f.write("# golden_four_magicW — run\n\n")
        f.write("- QUESTION: is there a weighted dual certificate for the golden form at level 4 (kernel K_G = 2 archKernel + log 5, "
                "photon Π_{log 4}, frequencies above log 4), (τ² + ¼)²(K_G + cΠ) + Σ d_j cos(τ s_j) ≥ 0 on τ > 0, with a positive "
                "normalised margin and coefficients small enough for a Lean check?\n")
        f.write("- NODES: none (context: intake `RH.Bootstrap.GoldenChain.PFLevelG`; sealed `RH.ZQSwitch.GoldenRH.goldenWeilForm_le_four`)\n\n")
        f.write("## Proposal\nRegistered in `proposal.md` (commit 5f6a241fe) before any computation; the script was committed before "
                "its run (the repository commit below contains it).\n\n")
        f.write(f"## Run\n- command: `sage -python compute/sage/golden_four_magicW/golden_four_magicW.py` (Python {platform.python_version()}, "
                f"numpy {np.__version__}, mpmath {mp.__version__}; {platform.platform()}; {NW} worker processes)\n"
                f"- repo commit at the run: {commit}\n- started {started}; wall time: {wall:.1f} s\n"
                f"- data: `data/tables.npz` (LP-grid kernel tables), `data/rows.json` (every LP, its certificate, rechecks, the "
                f"Q(i) control), `data/certificate_<n>.json` (the sparse certificates: active frequencies and coefficients)\n")
    with open(os.path.join(OUT, "RESULTS.md"), "w") as f:
        f.write(f"# golden_four_magicW — results (2026-11-17)\n\nVERDICT: {verdict}\n\n")
        f.write("Controls: " + ", ".join(f"{a} {b:.1e}" for a, b in ctl.items()) + (" (PASS)" if ctl_pass else " (FAIL)") + "\n\n")
        f.write(f"Control C5 in detail: the Q(i) kernel at J = 160, δ = 0.025, D = 1000 gives LP m = {qi.get('m', float('nan')):.4f} "
                f"(`2026-11-11_qi_four_magicW`: {QI_M}).\n\n")
        f.write("Normalised margin `m = min F(τ)/(τ²+¼)²`; fine grid step 0.0005 on [0, 40]; tail = lower bound on τ ≥ 40. "
                f"The measured minimum of the form at level 4 is {MU_G4}; no certificate's margin can exceed it.\n\n")
        f.write("| J | δ | D | LP m | c | Σ|d| | fine min | at τ | tail |\n|---|---|---|---|---|---|---|---|---|\n")
        for r in sorted(ok, key=lambda r: (-r["m"]))[:30]:
            f.write(f"| {r['J']} | {r['delta']} | {r['D']} | {r['m']:.4f} | {r['c']:.4f} | {r['sum_abs_d']:.2f} | "
                    f"{r['fine_min']:.4f} | {r['fine_argmin']:.4f} | {r['tail']:.3f} |\n")
        fails = [r for r in rows if not r["ok"]]
        if fails:
            f.write(f"\n{len(fails)} LP(s) failed: " + "; ".join(f"J={r['J']} δ={r['delta']} D={r['D']}: {r['msg']}" for r in fails) + "\n")
        f.write(f"\n{sum(1 for r in ok if r['m'] > 0)} of {len(ok)} solved LPs have m > 0; "
                f"{sum(1 for r in rows + sparse if qualifies(r))} certificate(s) meet H.\n")
        f.write("\n## Sparse pass (minimise Σ|d| at half the optimal margin)\n\n")
        for n, r in enumerate(sparse):
            if r["ok"]:
                f.write(f"- `data/certificate_{n}.json`: J={r['J']}, δ={r['delta']}, D={r['D']}, target m={r['m_target']:.4f}: c={r['c']:.6f}, "
                        f"Σ|d|={r['sum_abs_d']:.4f}, {r['n_active']} active, fine min {r['fine_min']:.4f} at τ={r['fine_argmin']:.4f}, "
                        f"tail {r['tail']:.3f}, F(0) = {r['F0']:.4f}\n")
            else:
                f.write(f"- failed: {r}\n")
        f.write("\nWhat this does not show: the checks are floating-point on a grid and a tail bound, not a proof of the inequality; "
                "`PFLevelG 4` also needs the golden door from a certificate, which is not written; one level only.\n")
    log("VERDICT:", verdict, f"({wall:.1f} s)")


if __name__ == "__main__":
    main()
