# compute/sage/qi_six_magicW/qi_six_magicW.py — the weighted dual certificate for the Q(i) form at level 6.
# Proposal: compute/receipts/2026-11-12_qi_six_magicW/proposal.md, registered (committed) before this file was run.
# Usage (repository root): sage -python compute/sage/qi_six_magicW/qi_six_magicW.py
# Parallel: kernel tables and the 144 LPs over 4 worker processes (multiprocessing).
# Level 5's script (compute/sage/qi_five_magicW/qi_five_magicW.py) with the level-6 kernel
# K6 = K5 - (4 log 5/sqrt 5) cos(tau log 5), the photon length L = log 6, frequencies s_j > log 6, the range [0, 60],
# shape B (unweighted far cosines e_j, sum|e_j| <= 0.25), sparse passes at f = 1/2 and 3/4, and the control comb_spectral.
# Smoke test (code paths only, nothing kept): QI6_SMOKE=1 QI6_OUT=<scratch dir> sage -python <this file>
#
# ---- PROPOSAL (copied from proposal.md) ----
QUESTION = ("Is there a level-6 certificate of shape A or B with a positive normalised margin m = min F/(tau^2+1/4)^2, "
            "with coefficients small enough for a Lean check?")
HYPOTHESIS = ("Some configuration (either shape, LP or sparse) gives a certificate with fine-grid normalised minimum "
              ">= 0.05 on [0, 60], the tail bound positive, and sum|d_j| <= 2000.")
REFUTES = "The LP optimum m is < 0 for every one of the 144 configurations."
NODES = []
# ---------------------------------------------
import os, sys, time, json, subprocess, platform, random
import numpy as np
import mpmath as mp
import scipy
from multiprocessing import Pool
from scipy.optimize import linprog

SMOKE = os.environ.get("QI6_SMOKE") == "1"
OUT = os.environ.get("QI6_OUT", os.path.join("compute", "receipts", "2026-11-12_qi_six_magicW"))
PROPOSAL = os.path.join("compute", "receipts", "2026-11-12_qi_six_magicW", "proposal.md")
NW = 4
T_MAX = 5 if SMOKE else 60
H_LP = "0.005"
H_FINE = "0.0005"
LOG6 = float(np.log(6))
LOG5 = float(np.log(5))
E_TOT = 0.25
T_INNER = 10.0  # the reported minimum of the kernel part on [T_INNER, T_MAX]


def kernel_at(t):
    mp.mp.dps = 30
    t = mp.mpf(t)
    k = mp.re(mp.digamma(mp.mpf(1) / 4 + 1j * t / 2)) - mp.log(mp.pi)
    kc = mp.re(mp.digamma(mp.mpf(3) / 4 + 1j * t / 2)) + mp.log(4) - mp.log(mp.pi)
    K = (k + kc - mp.sqrt(2) * mp.log(2) * mp.cos(t * mp.log(2)) - mp.log(2) * mp.cos(t * mp.log(4))
         - 4 * mp.log(5) / mp.sqrt(5) * mp.cos(t * mp.log(5)))
    L = mp.log(6)
    Pi = 2 * (mp.sinh(L / 2) / 2 * mp.cos(t * L) + t * mp.cosh(L / 2) * mp.sin(t * L)) / (t ** 2 + mp.mpf(1) / 4)
    return K, Pi


def pi_closed6(t):
    mp.mp.dps = 30
    t = mp.mpf(t)
    L = mp.log(6)
    return (5 * mp.cos(t * L) + 14 * t * mp.sin(t * L)) / (2 * mp.sqrt(6) * (t ** 2 + mp.mpf(1) / 4))


def kernel_idx(args):
    i, h = args
    K, Pi = kernel_at(mp.mpf(i) * mp.mpf(h))
    return float(K), float(Pi)


def table(n, h, pool):
    res = pool.map(kernel_idx, [(i, h) for i in range(n + 1)], chunksize=max(1, (n + 1) // (NW * 8)))
    arr = np.array(res)
    return arr[:, 0], arr[:, 1]


G = {}


def init(tau, K, Pi):
    G["tau"], G["K"], G["Pi"] = tau, K, Pi
    G["w"] = (tau ** 2 + 0.25) ** 2


def lp_config(cfg):
    shape, J, delta, D = cfg
    tau, K, Pi, w = G["tau"], G["K"], G["Pi"], G["w"]
    s = LOG6 + delta * np.arange(1, J + 1)
    C = np.cos(np.outer(tau, s))
    Cn = C / w[:, None]
    n = len(tau)
    if shape == "A":
        # variables d (J), c, m; maximise m: -(Cn d + c Pi) + m <= K
        A = np.hstack([-Cn, -Pi[:, None], np.ones((n, 1))])
        obj = np.zeros(J + 2); obj[-1] = -1
        bounds = [(-D, D)] * J + [(-20, 20), (None, None)]
        res = linprog(obj, A_ub=A, b_ub=K, bounds=bounds, method="highs")
    else:
        # variables d (J), ep (J), em (J), c, m: -(Cn d + C (ep - em) + c Pi) + m <= K, sum(ep + em) <= E_TOT
        A = np.hstack([-Cn, -C, C, -Pi[:, None], np.ones((n, 1))])
        row = np.concatenate([np.zeros(J), np.ones(2 * J), [0.0, 0.0]])[None, :]
        A = np.vstack([A, row]); b = np.concatenate([K, [E_TOT]])
        obj = np.zeros(3 * J + 2); obj[-1] = -1
        bounds = [(-D, D)] * J + [(0, None)] * (2 * J) + [(-20, 20), (None, None)]
        res = linprog(obj, A_ub=A, b_ub=b, bounds=bounds, method="highs")
    if not res.success:
        return {"shape": shape, "J": J, "delta": delta, "D": D, "ok": False, "msg": str(res.message)}
    d = res.x[:J]
    if shape == "A":
        e = np.zeros(J); c, m = res.x[J], res.x[J + 1]
    else:
        e = res.x[J:2 * J] - res.x[2 * J:3 * J]; c, m = res.x[3 * J], res.x[3 * J + 1]
    return {"shape": shape, "J": J, "delta": delta, "D": D, "ok": True, "m": float(m), "c": float(c), "d": d.tolist(),
            "e": e.tolist(), "s": s.tolist(), "sum_abs_d": float(np.abs(d).sum()), "sum_abs_e": float(np.abs(e).sum())}


def lp_sparse(cfg):
    shape, J, delta, D, mt, f = cfg
    tau, K, Pi, w = G["tau"], G["K"], G["Pi"], G["w"]
    s = LOG6 + delta * np.arange(1, J + 1)
    C = np.cos(np.outer(tau, s))
    Cn = C / w[:, None]
    if shape == "A":
        # variables dp (J), dm (J), c; minimise sum(dp + dm): -(Cn (dp - dm) + c Pi) <= K - mt
        A = np.hstack([-Cn, Cn, -Pi[:, None]])
        obj = np.concatenate([np.ones(2 * J), [0.0]])
        bounds = [(0, D)] * (2 * J) + [(-20, 20)]
        res = linprog(obj, A_ub=A, b_ub=K - mt, bounds=bounds, method="highs")
    else:
        # variables dp, dm, ep, em (J each), c; minimise sum(dp + dm + ep + em), sum(ep + em) <= E_TOT
        A = np.hstack([-Cn, Cn, -C, C, -Pi[:, None]])
        row = np.concatenate([np.zeros(2 * J), np.ones(2 * J), [0.0]])[None, :]
        A = np.vstack([A, row]); b = np.concatenate([K - mt, [E_TOT]])
        obj = np.concatenate([np.ones(4 * J), [0.0]])
        bounds = [(0, D)] * (2 * J) + [(0, None)] * (2 * J) + [(-20, 20)]
        res = linprog(obj, A_ub=A, b_ub=b, bounds=bounds, method="highs")
    base = {"shape": shape, "J": J, "delta": delta, "D": D, "m_target": mt, "f": f}
    if not res.success:
        return dict(base, ok=False, msg=str(res.message))
    d = res.x[:J] - res.x[J:2 * J]
    e = np.zeros(J) if shape == "A" else res.x[2 * J:3 * J] - res.x[3 * J:4 * J]
    return dict(base, ok=True, c=float(res.x[-1]), d=d.tolist(), e=e.tolist(), s=s.tolist(),
                sum_abs_d=float(np.abs(d).sum()), sum_abs_e=float(np.abs(e).sum()))


def recheck(cert, tauF, KF, PiF):
    s = np.array(cert["s"]); d = np.array(cert["d"]); e = np.array(cert["e"]); c = cert["c"]
    wF = (tauF ** 2 + 0.25) ** 2
    vals = np.empty_like(tauF)
    kern = np.empty_like(tauF)
    step = 20000
    for a in range(0, len(tauF), step):
        sl = slice(a, a + step)
        Cs = np.cos(np.outer(tauF[sl], s))
        kern[sl] = KF[sl] + c * PiF[sl] + Cs @ e
        vals[sl] = kern[sl] + (Cs @ d) / wF[sl]
    i = int(vals.argmin())
    inner = tauF >= T_INNER
    ki = int(np.flatnonzero(inner)[kern[inner].argmin()]) if inner.any() else 0
    T = float(T_MAX)
    Klow = (2 * (np.log(T / (2 * np.pi)) - 17 / T) + np.log(4) - np.sqrt(2) * np.log(2) - np.log(2)
            - 4 * np.log(5) / np.sqrt(5))
    Pib = 2 * (T * np.cosh(LOG6 / 2) + 0.5 * np.sinh(LOG6 / 2)) / (T ** 2 + 0.25)
    tail = Klow - abs(c) * Pib - np.abs(e).sum() - np.abs(d).sum() / (T ** 2 + 0.25) ** 2
    return float(vals[i]), float(tauF[i]), float(tail), float(kern[ki]), float(tauF[ki])


def comb_spectral():
    """Direct level-6 comb against its spectral form for g(u) = (a^2 - u^2)^4 on [-a, a], a = log 6/2 (relative error)."""
    a = LOG6 / 2
    g = lambda u: np.where(np.abs(u) <= a, (a * a - u * u) ** 4, 0.0)
    xg, wg = np.polynomial.legendre.leggauss(64)

    def A(t):  # autocorrelation, t >= 0: integrand a polynomial of degree 16 on [-a, a - t]
        lo, hi = -a, a - t
        if hi <= lo:
            return 0.0
        u = (hi - lo) / 2 * xg + (hi + lo) / 2
        return float((hi - lo) / 2 * np.sum(wg * g(u) * g(u + t)))

    xi, wi = np.polynomial.legendre.leggauss(400)
    ui = a * xi

    def ghat(tau):  # cosTransform on a vector of tau
        return a * (np.cos(np.outer(tau, ui)) * g(ui)) @ wi

    lam = {2: np.log(2), 3: np.log(3), 4: np.log(2), 5: np.log(5), 6: 0.0}
    chi = lambda n: 0 if n % 2 == 0 else (1 if n % 4 == 1 else -1)
    direct = 2 * sum(lam[n] * (1 + chi(n)) / np.sqrt(n) * A(np.log(n)) for n in [2, 3, 4, 5, 6])
    xo, wo = np.polynomial.legendre.leggauss(16)
    edges = np.linspace(0, 200, 401)
    spec = 0.0
    for lo, hi in zip(edges[:-1], edges[1:]):
        tau = (hi - lo) / 2 * xo + (hi + lo) / 2
        gh = ghat(tau)
        wt = (np.sqrt(2) * np.log(2) * np.cos(tau * np.log(2)) + np.log(2) * np.cos(tau * np.log(4))
              + 4 * np.log(5) / np.sqrt(5) * np.cos(tau * np.log(5)))
        spec += (hi - lo) / 2 * np.sum(wo * gh ** 2 * wt)
    spec /= np.pi
    return float(abs(direct - spec) / abs(direct)), float(direct), float(spec), float(A(LOG6))


KEYS = ["shape", "J", "delta", "D", "m", "c", "sum_abs_d", "sum_abs_e", "fine_min", "fine_argmin", "tail",
        "kern_min", "kern_argmin"]
SKEYS = ["shape", "J", "delta", "D", "f", "m_target", "c", "sum_abs_d", "sum_abs_e", "n_active", "fine_min",
         "fine_argmin", "tail", "kern_min", "kern_argmin"]


def main():
    os.makedirs(os.path.join(OUT, "data"), exist_ok=True)
    logf = open(os.path.join(OUT, "log.txt"), "w")

    def log(*a):
        s = " ".join(str(x) for x in a); print(s, flush=True); logf.write(s + "\n"); logf.flush()

    t0 = time.time()
    mp.mp.dps = 30
    L = mp.log(6)
    ctl = {}
    pts = [0, 0.7, 2.3, 5, 17]
    ctl["Pi_quad"] = float(max(abs(kernel_at(t)[1] - mp.quad(lambda u: mp.cosh(u / 2) * mp.cos(mp.mpf(t) * u), [-L, L]))
                               for t in pts))
    ctl["Pi_closed6"] = float(max(abs(kernel_at(t)[1] - pi_closed6(t)) for t in pts))
    k0 = mp.re(mp.digamma(mp.mpf(1) / 4)) - mp.log(mp.pi)
    ctl["k0_closed"] = float(abs(k0 - (-mp.euler - mp.pi / 2 - 3 * mp.log(2) - mp.log(mp.pi))))

    def kk(t, a):
        return mp.re(mp.digamma(a + 1j * mp.mpf(t) / 2)) - mp.log(mp.pi)
    ctl["kernel_identity"] = float(max(abs((kk(t, mp.mpf(3) / 4) + mp.log(4)) - kk(t, mp.mpf(1) / 4)
                                           - (mp.pi / mp.cosh(mp.pi * t) + mp.log(4))) for t in [0, 0.5, 1, 3, 10]))
    rel, direct, spec, a6 = comb_spectral()
    ctl["comb_spectral"] = rel
    log(f"comb_spectral: direct {direct:.15e}, spectral {spec:.15e}, A_g(log 6) = {a6}")
    nLP = int(round(T_MAX / float(H_LP))); nF = int(round(T_MAX / float(H_FINE)))
    with Pool(NW) as pool:
        KL, PiL = table(nLP, H_LP, pool)
        log(f"LP table: {nLP + 1} points, {time.time() - t0:.1f} s")
        KF, PiF = table(nF, H_FINE, pool)
        log(f"fine table: {nF + 1} points, {time.time() - t0:.1f} s")
    random.seed(20261112)
    idx = random.sample(range(nF + 1), 50)
    ctl["parallel_vs_serial"] = float(max(abs(mp.mpf(KF[i]) - kernel_at(mp.mpf(i) * mp.mpf(H_FINE))[0]) for i in idx))
    ctl_pass = (ctl["Pi_quad"] < 1e-20 and ctl["Pi_closed6"] < 1e-25 and ctl["k0_closed"] < 1e-25
                and ctl["kernel_identity"] < 1e-25 and ctl["parallel_vs_serial"] < 1e-14
                and ctl["comb_spectral"] < 1e-9 and a6 == 0.0)
    log("controls:", ctl, "PASS" if ctl_pass else "FAIL",
        "(parallel_vs_serial compares float64 storage with dps 30; threshold 1e-14)")
    tauL = np.array([i * float(H_LP) for i in range(nLP + 1)])
    tauF = np.array([i * float(H_FINE) for i in range(nF + 1)])
    inner = tauF >= T_INNER
    k6min = (float(KF[inner].min()), float(tauF[np.flatnonzero(inner)[KF[inner].argmin()]])) if inner.any() else (None, None)
    log(f"reported: min K6 on [{T_INNER}, {T_MAX}] = {k6min[0]} at tau = {k6min[1]}")
    np.savez_compressed(os.path.join(OUT, "data", "tables.npz"), tauL=tauL, KL=KL, PiL=PiL)

    if SMOKE:
        cfgs = [(sh, 5, 0.05, 10) for sh in ["A", "B"]]
    else:
        cfgs = [(sh, J, dl, D) for sh in ["A", "B"] for J in [5, 10, 20, 40, 80, 160] for dl in [0.025, 0.05, 0.1, 0.2]
                for D in [10, 100, 1000]]
    with Pool(NW, initializer=init, initargs=(tauL, KL, PiL)) as pool:
        rows = pool.map(lp_config, cfgs, chunksize=1)
    log(f"{len(cfgs)} LPs done, {time.time() - t0:.1f} s")
    for r in rows:
        if r["ok"]:
            fmin, fat, tail, kmin, kat = recheck(r, tauF, KF, PiF)
            r.update(fine_min=fmin, fine_argmin=fat, tail=tail, kern_min=kmin, kern_argmin=kat)
            log(json.dumps({x: r[x] for x in KEYS}))
        else:
            log(json.dumps({x: r[x] for x in ["shape", "J", "delta", "D", "msg"]}))
    ok = [r for r in rows if r["ok"]]
    sparse_cfgs = []
    for sh in ["A", "B"]:
        oks = [r for r in ok if r["shape"] == sh]
        best = max(oks, key=lambda r: r["m"]) if oks else None
        small = [r for r in oks if r["m"] >= 0.05]
        smallest = min(small, key=lambda r: (r["J"], r["D"], r["delta"])) if small else None
        picks = []
        for r in [best, smallest]:
            if r is not None and r["m"] > 0 and (r["J"], r["delta"], r["D"]) not in [(p["J"], p["delta"], p["D"]) for p in picks]:
                picks.append(r)
        for r in picks:
            for f in [0.5, 0.75]:
                sparse_cfgs.append((sh, r["J"], r["delta"], r["D"], f * r["m"], f))
    sparse = []
    if sparse_cfgs:
        with Pool(min(NW, len(sparse_cfgs)), initializer=init, initargs=(tauL, KL, PiL)) as pool:
            sparse = pool.map(lp_sparse, sparse_cfgs, chunksize=1)
        for r in sparse:
            if r["ok"]:
                fmin, fat, tail, kmin, kat = recheck(r, tauF, KF, PiF)
                r.update(fine_min=fmin, fine_argmin=fat, tail=tail, kern_min=kmin, kern_argmin=kat,
                         n_active=int((np.abs(np.array(r["d"])) > 1e-9).sum() + (np.abs(np.array(r["e"])) > 1e-9).sum()))
                log("sparse:", json.dumps({x: r[x] for x in SKEYS}))
            else:
                log("sparse failed:", r)
    json.dump({"controls": ctl, "k6_min_inner": k6min, "rows": rows, "sparse": sparse},
              open(os.path.join(OUT, "data", "rows.json"), "w"))

    def qualifies(r):
        return r.get("ok") and r.get("fine_min", -1) >= 0.05 and r.get("tail", -1) > 0 and r["sum_abs_d"] <= 2000
    H = any(qualifies(r) for r in rows + sparse)
    R = len(ok) == len(cfgs) and all(r["m"] < 0 for r in ok)
    verdict = "positive" if (H and ctl_pass) else ("negative" if (R and ctl_pass) else "inconclusive")
    wall = time.time() - t0
    commit = subprocess.run(["git", "rev-parse", "HEAD"], capture_output=True, text=True).stdout.strip()
    pcommit = subprocess.run(["git", "log", "-1", "--format=%h", "--", PROPOSAL], capture_output=True, text=True).stdout.strip()
    with open(os.path.join(OUT, "RUN.md"), "w") as f:
        f.write("# qi_six_magicW — run\n\n")
        f.write("- QUESTION: is there a level-6 weighted dual certificate for the ℚ(i) form (kernel K₆ = K₅ − (4 log 5/√5) "
                "cos(τ log 5), photon Π_{log 6}, frequencies > log 6; shape A as level 5, shape B with unweighted far cosines) "
                "with a positive normalised margin and coefficients small enough for a Lean check?\n")
        f.write("- NODES: none (context: the intake ℚ(i) route `RH.QiCheck5.riemannHypothesis_of_pfLevelK_ge_six`; target a "
                "level-6 form of `RH.QiLevelFive.MagicKW5`)\n\n")
        f.write(f"## Proposal\nRegistered in `proposal.md` (commit {pcommit}) before any computation.\n\n")
        f.write(f"## Run\n- command: `sage -python compute/sage/qi_six_magicW/qi_six_magicW.py` (Python {platform.python_version()}, "
                f"numpy {np.__version__}, scipy {scipy.__version__}, mpmath {mp.__version__}; {platform.platform()}; "
                f"{NW} worker processes)\n"
                f"- repo commit at the run: {commit}\n- wall time: {wall:.1f} s\n"
                f"- data: `data/tables.npz` (LP-grid kernel tables), `data/rows.json` (every LP, its certificate, rechecks)\n")
    with open(os.path.join(OUT, "RESULTS.md"), "w") as f:
        f.write(f"# qi_six_magicW — results (2026-11-12)\n\nVERDICT: {verdict}\n\n")
        f.write("Controls: " + ", ".join(f"{a} {b:.1e}" for a, b in ctl.items()) + f", A_g(log 6) {a6}"
                + (" (PASS)" if ctl_pass else " (FAIL)") + "\n\n")
        f.write(f"Reported (no verdict): min K₆ on the fine grid of [{T_INNER}, {T_MAX}] = {k6min[0]} at τ = {k6min[1]}.\n\n")
        f.write(f"Normalised margin `m = min F(τ)/(τ²+¼)²`; fine grid step {H_FINE} on [0, {T_MAX}]; tail = lower bound on "
                f"τ ≥ {T_MAX}; kern min = min of K₆ + cΠ + Σ e_j cos(τ s_j) on [{T_INNER}, {T_MAX}].\n\n")
        for sh in ["A", "B"]:
            oks = [r for r in ok if r["shape"] == sh]
            f.write(f"## Shape {sh} (top 30 by LP margin)\n\n")
            f.write("| J | δ | D | LP m | c | Σ|d| | Σ|e| | fine min | at τ | tail | kern min | at τ |\n"
                    "|---|---|---|---|---|---|---|---|---|---|---|---|\n")
            for r in sorted(oks, key=lambda r: (-r["m"]))[:30]:
                f.write(f"| {r['J']} | {r['delta']} | {r['D']} | {r['m']:.4f} | {r['c']:.4f} | {r['sum_abs_d']:.2f} | "
                        f"{r['sum_abs_e']:.4f} | {r['fine_min']:.4f} | {r['fine_argmin']:.4f} | {r['tail']:.3f} | "
                        f"{r['kern_min']:.4f} | {r['kern_argmin']:.4f} |\n")
            f.write(f"\n{len(oks)} LPs solved; {sum(1 for r in oks if r['m'] > 0)} with m > 0.\n\n")
        fails = [r for r in rows if not r["ok"]]
        if fails:
            f.write(f"{len(fails)} LP(s) failed: " + "; ".join(f"{r['shape']} J={r['J']} δ={r['delta']} D={r['D']}: {r['msg']}"
                                                          for r in fails) + "\n\n")
        f.write("## Sparse passes (minimise Σ|d| (+ Σ|e|) at the fraction f of the optimal margin)\n\n")
        for r in sparse:
            if r["ok"]:
                f.write(f"- {r['shape']}: J={r['J']}, δ={r['delta']}, D={r['D']}, f={r['f']}, target m={r['m_target']:.4f}: "
                        f"c={r['c']:.6f}, Σ|d|={r['sum_abs_d']:.4f}, Σ|e|={r['sum_abs_e']:.4f}, {r['n_active']} active, "
                        f"fine min {r['fine_min']:.4f} at τ={r['fine_argmin']:.4f}, tail {r['tail']:.3f}, "
                        f"kern min {r['kern_min']:.4f} at τ={r['kern_argmin']:.4f}"
                        f"{' (qualifies)' if qualifies(r) else ''}\n")
            else:
                f.write(f"- failed: {r['shape']} J={r['J']} δ={r['delta']} D={r['D']} f={r['f']}: {r['msg']}\n")
        f.write(f"\nH (some certificate with fine min ≥ 0.05, tail > 0, Σ|d| ≤ 2000): {H}; R (every LP m < 0): {R}.\n")
    log("VERDICT:", verdict, f"({wall:.1f} s)")


if __name__ == "__main__":
    main()
