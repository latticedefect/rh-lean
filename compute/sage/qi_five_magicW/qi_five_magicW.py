# compute/sage/qi_five_magicW/qi_five_magicW.py — the weighted dual certificate (MagicKW) for the Q(i) form at level 5.
# Proposal: compute/receipts/2026-11-12_qi_five_magicW/proposal.md, registered (committed) before this file was run.
# Usage (repository root): sage -python compute/sage/qi_five_magicW/qi_five_magicW.py
# Parallel: kernel tables and the 72 LPs over 14 worker processes (multiprocessing).
# Level 4's script (compute/sage/qi_four_magicW/qi_four_magicW.py) with the level-5 kernel K5 = KQ - log 2 cos(tau log 4),
# the photon length L = log 5, frequencies s_j > log 5, and the control comb_spectral.
#
# ---- PROPOSAL (copied from proposal.md) ----
QUESTION = ("Is there a level-5 MagicKW certificate (tau^2+1/4)^2 (K5 + c Pi) + sum_j d_j cos(tau s_j) >= 0 (s_j > log 5) "
            "with a positive normalised margin and coefficients small enough for a Lean check?")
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

OUT = os.path.join("compute", "receipts", "2026-11-12_qi_five_magicW")
PROPOSAL = os.path.join(OUT, "proposal.md")
NW = 14
T_MAX = 40
H_LP = "0.005"
H_FINE = "0.0005"
LOG5 = float(np.log(5))


def kernel_at(t):
    mp.mp.dps = 30
    t = mp.mpf(t)
    k = mp.re(mp.digamma(mp.mpf(1) / 4 + 1j * t / 2)) - mp.log(mp.pi)
    kc = mp.re(mp.digamma(mp.mpf(3) / 4 + 1j * t / 2)) + mp.log(4) - mp.log(mp.pi)
    K = k + kc - mp.sqrt(2) * mp.log(2) * mp.cos(t * mp.log(2)) - mp.log(2) * mp.cos(t * mp.log(4))
    L = mp.log(5)
    Pi = 2 * (mp.sinh(L / 2) / 2 * mp.cos(t * L) + t * mp.cosh(L / 2) * mp.sin(t * L)) / (t ** 2 + mp.mpf(1) / 4)
    return K, Pi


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
    J, delta, D = cfg
    tau, K, Pi, w = G["tau"], G["K"], G["Pi"], G["w"]
    s = LOG5 + delta * np.arange(1, J + 1)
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
    s = LOG5 + delta * np.arange(1, J + 1)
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
    Klow = 2 * (np.log(T / (2 * np.pi)) - 17 / T) + np.log(4) - np.sqrt(2) * np.log(2) - np.log(2)
    Pib = 2 * (T * np.cosh(LOG5 / 2) + 0.5 * np.sinh(LOG5 / 2)) / (T ** 2 + 0.25)
    tail = Klow - abs(c) * Pib - np.abs(d).sum() / (T ** 2 + 0.25) ** 2
    return float(vals[i]), float(tauF[i]), float(tail)


def comb_spectral():
    """Direct level-5 comb against its spectral form for g(u) = (a^2 - u^2)^4 on [-a, a], a = log 5/2 (relative error)."""
    a = LOG5 / 2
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

    lam = {2: np.log(2), 3: np.log(3), 4: np.log(2), 5: np.log(5)}
    chi = lambda n: 0 if n % 2 == 0 else (1 if n % 4 == 1 else -1)
    direct = 2 * sum(lam[n] * (1 + chi(n)) / np.sqrt(n) * A(np.log(n)) for n in [2, 3, 4, 5])
    xo, wo = np.polynomial.legendre.leggauss(16)
    edges = np.linspace(0, 200, 401)
    spec = 0.0
    for lo, hi in zip(edges[:-1], edges[1:]):
        tau = (hi - lo) / 2 * xo + (hi + lo) / 2
        gh = ghat(tau)
        wt = np.sqrt(2) * np.log(2) * np.cos(tau * np.log(2)) + np.log(2) * np.cos(tau * np.log(4))
        spec += (hi - lo) / 2 * np.sum(wo * gh ** 2 * wt)
    spec /= np.pi
    return float(abs(direct - spec) / abs(direct)), float(direct), float(spec), float(A(LOG5))


def main():
    os.makedirs(os.path.join(OUT, "data"), exist_ok=True)
    logf = open(os.path.join(OUT, "log.txt"), "w")

    def log(*a):
        s = " ".join(str(x) for x in a); print(s, flush=True); logf.write(s + "\n"); logf.flush()

    t0 = time.time()
    mp.mp.dps = 30
    L = mp.log(5)
    ctl = {}
    ctl["Pi_quad"] = float(max(abs(kernel_at(t)[1] - mp.quad(lambda u: mp.cosh(u / 2) * mp.cos(mp.mpf(t) * u), [-L, L]))
                               for t in [0, 0.7, 2.3, 5, 17]))
    k0 = mp.re(mp.digamma(mp.mpf(1) / 4)) - mp.log(mp.pi)
    ctl["k0_closed"] = float(abs(k0 - (-mp.euler - mp.pi / 2 - 3 * mp.log(2) - mp.log(mp.pi))))

    def kk(t, a):
        return mp.re(mp.digamma(a + 1j * mp.mpf(t) / 2)) - mp.log(mp.pi)
    ctl["kernel_identity"] = float(max(abs((kk(t, mp.mpf(3) / 4) + mp.log(4)) - kk(t, mp.mpf(1) / 4)
                                           - (mp.pi / mp.cosh(mp.pi * t) + mp.log(4))) for t in [0, 0.5, 1, 3, 10]))
    rel, direct, spec, a5 = comb_spectral()
    ctl["comb_spectral"] = rel
    log(f"comb_spectral: direct {direct:.15e}, spectral {spec:.15e}, A_g(log 5) = {a5}")
    nLP = int(round(T_MAX / float(H_LP))); nF = int(round(T_MAX / float(H_FINE)))
    with Pool(NW) as pool:
        KL, PiL = table(nLP, H_LP, pool)
        log(f"LP table: {nLP + 1} points, {time.time() - t0:.1f} s")
        KF, PiF = table(nF, H_FINE, pool)
        log(f"fine table: {nF + 1} points, {time.time() - t0:.1f} s")
    random.seed(20261112)
    idx = random.sample(range(nF + 1), 50)
    ctl["parallel_vs_serial"] = float(max(abs(mp.mpf(KF[i]) - kernel_at(mp.mpf(i) * mp.mpf(H_FINE))[0]) for i in idx))
    ctl_pass = (ctl["Pi_quad"] < 1e-20 and ctl["k0_closed"] < 1e-25 and ctl["kernel_identity"] < 1e-25
                and ctl["parallel_vs_serial"] < 1e-14 and ctl["comb_spectral"] < 1e-9)
    log("controls:", ctl, "PASS" if ctl_pass else "FAIL",
        "(parallel_vs_serial compares float64 storage with dps 30; threshold 1e-14)")
    tauL = np.array([i * float(H_LP) for i in range(nLP + 1)])
    tauF = np.array([i * float(H_FINE) for i in range(nF + 1)])
    np.savez_compressed(os.path.join(OUT, "data", "tables.npz"), tauL=tauL, KL=KL, PiL=PiL)

    cfgs = [(J, dl, D) for J in [5, 10, 20, 40, 80, 160] for dl in [0.025, 0.05, 0.1, 0.2] for D in [10, 100, 1000]]
    with Pool(NW, initializer=init, initargs=(tauL, KL, PiL)) as pool:
        rows = pool.map(lp_config, cfgs, chunksize=1)
    log(f"72 LPs done, {time.time() - t0:.1f} s")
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
        for r in sparse:
            if r["ok"]:
                fmin, fat, tail = recheck(r, tauF, KF, PiF)
                r.update(fine_min=fmin, fine_argmin=fat, tail=tail, n_active=int((np.abs(np.array(r["d"])) > 1e-9).sum()))
                log("sparse:", json.dumps({x: r[x] for x in ["J", "delta", "D", "m_target", "c", "sum_abs_d", "n_active",
                                                               "fine_min", "fine_argmin", "tail"]}))
            else:
                log("sparse failed:", r)
    json.dump({"controls": ctl, "rows": rows, "sparse": sparse}, open(os.path.join(OUT, "data", "rows.json"), "w"))

    def qualifies(r):
        return r.get("ok") and r.get("fine_min", -1) >= 0.05 and r.get("tail", -1) > 0 and r["sum_abs_d"] <= 1000
    H = any(qualifies(r) for r in rows + sparse)
    R = len(ok) == len(cfgs) and all(r["m"] < 0 for r in ok)
    verdict = "positive" if (H and ctl_pass) else ("negative" if (R and ctl_pass) else "inconclusive")
    wall = time.time() - t0
    commit = subprocess.run(["git", "rev-parse", "HEAD"], capture_output=True, text=True).stdout.strip()
    pcommit = subprocess.run(["git", "log", "-1", "--format=%h", "--", PROPOSAL], capture_output=True, text=True).stdout.strip()
    with open(os.path.join(OUT, "RUN.md"), "w") as f:
        f.write(f"# qi_five_magicW — run\n\n## Proposal\nRegistered in `proposal.md` (commit {pcommit}) before any computation.\n\n")
        f.write(f"## Run\n- command: `sage -python compute/sage/qi_five_magicW/qi_five_magicW.py` (Python {platform.python_version()}, "
                f"numpy {np.__version__}, mpmath {mp.__version__}; {platform.platform()}; {NW} worker processes)\n"
                f"- repo commit at the run: {commit}\n- wall time: {wall:.1f} s\n"
                f"- data: `data/tables.npz` (LP-grid kernel tables), `data/rows.json` (every LP, its certificate, rechecks)\n")
    with open(os.path.join(OUT, "RESULTS.md"), "w") as f:
        f.write(f"# qi_five_magicW — results (2026-11-12)\n\nVERDICT: {verdict}\n\n")
        f.write("Controls: " + ", ".join(f"{a} {b:.1e}" for a, b in ctl.items()) + (" (PASS)" if ctl_pass else " (FAIL)") + "\n\n")
        f.write("Normalised margin `m = min F(τ)/(τ²+¼)²`; fine grid step 0.0005 on [0, 40]; tail = lower bound on τ ≥ 40.\n\n")
        f.write("| J | δ | D | LP m | c | Σ|d| | fine min | at τ | tail |\n|---|---|---|---|---|---|---|---|---|\n")
        for r in sorted(ok, key=lambda r: (-r["m"]))[:30]:
            f.write(f"| {r['J']} | {r['delta']} | {r['D']} | {r['m']:.4f} | {r['c']:.4f} | {r['sum_abs_d']:.2f} | "
                    f"{r['fine_min']:.4f} | {r['fine_argmin']:.4f} | {r['tail']:.3f} |\n")
        fails = [r for r in rows if not r["ok"]]
        if fails:
            f.write(f"\n{len(fails)} LP(s) failed: " + "; ".join(f"J={r['J']} δ={r['delta']} D={r['D']}: {r['msg']}" for r in fails) + "\n")
        f.write("\n## Sparse pass (minimise Σ|d| at half the optimal margin)\n\n")
        for r in sparse:
            if r["ok"]:
                f.write(f"- J={r['J']}, δ={r['delta']}, D={r['D']}, target m={r['m_target']:.4f}: c={r['c']:.6f}, Σ|d|={r['sum_abs_d']:.4f}, "
                        f"{r['n_active']} active, fine min {r['fine_min']:.4f} at τ={r['fine_argmin']:.4f}, tail {r['tail']:.3f}\n")
            else:
                f.write(f"- failed: {r}\n")
    log("VERDICT:", verdict, f"({wall:.1f} s)")


if __name__ == "__main__":
    main()
