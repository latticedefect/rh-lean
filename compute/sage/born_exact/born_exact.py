# compute/sage/born_exact/born_exact.py — the fixed Born witness (RH.BornPhoton.bornWitnessExact) against the Weil form.
# Proposal: compute/receipts/2026-11-12_born_exact/proposal.md (commit 65e26984), registered before this file was run.
# Usage (repository root): sage -python compute/sage/born_exact/born_exact.py
# Parallel: Brandt eigenvalues per level, then the witnesses per (level, window), over 14 worker processes.
#
# ---- PROPOSAL (copied from proposal.md) ----
QUESTION = ("With every Hecke-2 eigenvalue at its exact Satake angle, does the Born witness of Brandt levels approach the "
            "Weil form on pole-free windows, as the thesis's scaffold_born_tower_transfer asks?")
HYPOTHESIS = ("At every window x, for B_exact or for B_per, |B(p)/W(x) - 1| <= 0.1 at each of the three largest levels.")
REFUTES = ("At some window x, both B_exact(p)/W(x) and B_per(p)/W(x) lie outside [1/2, 2] at each of the three largest "
           "levels.")
NODES = []
# ---------------------------------------------
import os, sys, time, json, subprocess, platform
import numpy as np
from multiprocessing import Pool
from scipy.special import psi
import mpmath as mp

OUT = os.path.join("compute", "receipts", "2026-11-12_born_exact")
NW = 14
XS = [2.0, 3.0, 5.0, 11.0]
LEVELS = [101, 167, 263, 389, 503, 701, 1009, 1511, 2003, 3001]
T1, T2 = 3000.0, 6000.0
NQ = 9000                      # Gauss-Legendre nodes on [-L, L] (resolves cos(tau w) up to tau = T2)
LOG2 = np.log(2.0)


def nodes(L, n=NQ):
    x, w = np.polynomial.legendre.leggauss(n)
    return L * x, L * w


def bump(w, L):
    u = w / L
    out = np.zeros_like(w)
    m = np.abs(u) < 1
    um = u[m]
    out[m] = np.exp(1 - 1 / (1 - um ** 2))
    return out


def qbump(w, L):
    """g = h/4 - h'' for the bump h, from phi(u) = 1 - 1/(1 - u^2): h' = h phi'/L, h'' = h (phi'^2 + phi'')/L^2."""
    u = w / L
    out = np.zeros_like(w)
    m = np.abs(u) < 1
    um = u[m]
    s = 1 - um ** 2
    h = np.exp(1 - 1 / s)
    p1 = -2 * um / s ** 2
    p2 = -2 / s ** 2 - 8 * um ** 2 / s ** 3
    out[m] = h / 4 - h * (p1 ** 2 + p2) / L ** 2
    return out


def cos_transform(fvals, wn, wt, taus, chunk=1500):
    taus = np.asarray(taus, dtype=float)
    out = np.empty(len(taus))
    fw = fvals * wt
    for a in range(0, len(taus), chunk):
        t = taus[a:a + chunk]
        out[a:a + chunk] = np.cos(np.outer(t, wn)) @ fw
    return out


def tau_grid(T, panel=1.0, k=16):
    x, w = np.polynomial.legendre.leggauss(k)
    edges = np.arange(0.0, T + panel / 2, panel)
    lo, hi = edges[:-1], edges[1:]
    taus = ((hi - lo)[:, None] / 2 * x[None, :] + (hi + lo)[:, None] / 2).ravel()
    wts = ((hi - lo)[:, None] / 2 * w[None, :]).ravel()
    return taus, wts


def archK(t):
    return psi(0.25 + 0.5j * np.asarray(t)).real - np.log(np.pi)


def vonmangoldt(n):
    for p in range(2, n + 1):
        if n % p == 0:
            m = n
            while m % p == 0:
                m //= p
            return np.log(p) if m == 1 else 0.0
    return 0.0


def weil_parts(fvals, wn, wt, x, T, with_pole=False, L=None):
    """W = 2 M0^2 (if with_pole) + (1/pi) int_0^T fhat^2 k - 2 sum Lambda(n) n^{-1/2} A(log n), A spectral."""
    taus, tw = tau_grid(T)
    fh = cos_transform(fvals, wn, wt, taus)
    f2 = fh ** 2 * tw
    arch = (1 / np.pi) * np.sum(f2 * archK(taus))
    comb = 0.0
    for n in range(2, int(np.floor(x)) + 1):
        lam = vonmangoldt(n)
        if lam:
            A = (1 / np.pi) * np.sum(f2 * np.cos(taus * np.log(n)))
            comb += lam / np.sqrt(n) * A
    pole = 2 * np.sum(fvals * np.exp(-wn / 2) * wt) ** 2 if with_pole else 0.0
    return pole + arch - 2 * comb, arch, comb


def autocorr_direct(fun, L, t, n=4000):
    lo, hi = max(-L, -L - t), min(L, L - t)
    if hi <= lo:
        return 0.0
    xg, wg = np.polynomial.legendre.leggauss(n)
    w = (hi - lo) / 2 * xg + (hi + lo) / 2
    return float((hi - lo) / 2 * np.sum(wg * fun(w, L) * fun(w + t, L)))


def brandt_eigs(p):
    from sage.all import BrandtModule, QQ
    M = BrandtModule(p).hecke_matrix(2)
    A = np.array([[float(M[i, j]) for j in range(M.ncols())] for i in range(M.nrows())])
    ev = np.linalg.eigvals(A)
    return {"p": p, "dim": int(A.shape[0]), "trace": float(np.trace(A)), "re": ev.real.tolist(), "im_max": float(np.max(np.abs(ev.imag)))}


G = {}


def init(win):
    G.update(win)


def witnesses(task):
    p, x, eig = task
    W = G[x]
    wn, wt, gv = np.array(W["wn"]), np.array(W["wt"]), np.array(W["gv"])
    t = np.array(eig["re"])
    iph = int(np.argmin(np.abs(t - 3.0)))
    cusp = np.delete(t, iph)
    u_all = np.clip(t / (2 * np.sqrt(2.0)), -1, 1)
    th_all = np.arccos(u_all)
    B_old = 2 * np.sum(cos_transform(gv, wn, wt, th_all) ** 2)
    th = np.arccos(np.clip(cusp / (2 * np.sqrt(2.0)), -1, 1))
    B_exact = 2 * np.sum(cos_transform(gv, wn, wt, th / LOG2) ** 2) + 2 * W["M0"] ** 2
    K = int(T1 * LOG2 / (2 * np.pi)) + 2
    ks = np.arange(-K, K + 1)
    freqs = np.concatenate([((s * th)[:, None] + 2 * np.pi * ks[None, :]).ravel() / LOG2 for s in (1, -1)])
    freqs = freqs[np.abs(freqs) <= T1]
    B_per = np.sum(cos_transform(gv, wn, wt, np.abs(freqs)) ** 2) + 2 * W["M0"] ** 2
    return {"p": p, "x": x, "dim": eig["dim"], "B_old": float(B_old), "B_exact": float(B_exact), "B_per": float(B_per),
            "photon_old": float(2 * cos_transform(gv, wn, wt, [0.0])[0] ** 2), "photon_exact": float(2 * W["M0"] ** 2),
            "W": W["W"]}


def main():
    os.makedirs(os.path.join(OUT, "data"), exist_ok=True)
    logf = open(os.path.join(OUT, "log.txt"), "w")

    def log(*a):
        s = " ".join(str(v) for v in a); print(s, flush=True); logf.write(s + "\n"); logf.flush()

    t0 = time.time()
    ctl = {}
    # C7: scipy k against mpmath
    mp.mp.dps = 30
    ctl["C7_archK"] = float(max(abs(archK(tt) - (float(mp.re(mp.digamma(mp.mpf(1) / 4 + 1j * mp.mpf(tt) / 2))) - float(mp.log(mp.pi))))
                                for tt in [0.0, 0.5, 3.0, 40.0, 900.0]))
    wins, c1 = {}, {}
    ref = {2.0: (0.003322, 0.3499), 11.0: (0.00020988, 4.188)}
    for x in XS:
        L = np.log(x) / 2
        wn, wt = nodes(L)
        hv, gv = bump(wn, L), qbump(wn, L)
        M0 = float(np.sum(gv * np.exp(-wn / 2) * wt))
        W1, arch1, comb1 = weil_parts(gv, wn, wt, x, T1)
        W2, _, _ = weil_parts(gv, wn, wt, x, T2)
        wins[x] = {"wn": wn.tolist(), "wt": wt.tolist(), "gv": gv.tolist(), "M0": M0, "W": float(W1), "W_T2": float(W2),
                   "L1": float(np.sum(np.abs(gv) * wt))}
        ctl[f"C2_M0_rel_x{x:g}"] = abs(M0) / wins[x]["L1"]
        ctl[f"C6_T_rel_x{x:g}"] = abs(W1 - W2) / abs(W1)
        # C3: ghat = (tau^2 + 1/4) hhat
        tv = np.array([0.0, 1.0, 5.0, 20.0])
        gh = cos_transform(gv, wn, wt, tv); hh = cos_transform(hv, wn, wt, tv)
        ctl[f"C3_Q_rel_x{x:g}"] = float(np.max(np.abs(gh - (tv ** 2 + 0.25) * hh) / np.maximum(np.abs(gh), 1e-300)))
        if x in ref:   # C1: the bump itself, with its pole term, against 307b
            Wb, _, _ = weil_parts(hv, wn, wt, x, T1, with_pole=True)
            fl = 2 * cos_transform(hv, wn, wt, [0.0])[0] ** 2
            c1[x] = (float(Wb), float(fl))
            ctl[f"C1_weil_rel_x{x:g}"] = abs(Wb - ref[x][0]) / ref[x][0]
            ctl[f"C1_floor_rel_x{x:g}"] = abs(fl - ref[x][1]) / ref[x][1]
        log(f"window x={x:g}: L={L:.6f}, M0={M0:.3e}, W(T1)={W1:.10e}, W(T2)={W2:.10e}, arch={arch1:.6e}, comb={comb1:.6e}, "
            f"{time.time() - t0:.0f} s")
    # C5: A_g spectral vs direct at x = 5
    x = 5.0; L = np.log(x) / 2
    wn, wt = np.array(wins[x]["wn"]), np.array(wins[x]["wt"]); gv = np.array(wins[x]["gv"])
    taus, tw = tau_grid(T1); f2 = cos_transform(gv, wn, wt, taus) ** 2 * tw
    arch = (1 / np.pi) * np.sum(f2 * archK(taus))
    comb_d = sum(vonmangoldt(n) / np.sqrt(n) * autocorr_direct(qbump, L, np.log(n)) for n in range(2, 6) if vonmangoldt(n))
    W5_direct = arch - 2 * comb_d
    ctl["C5_direct_rel"] = abs(W5_direct - wins[x]["W"]) / abs(wins[x]["W"])
    log("C1 (307b reproduction):", c1)
    # Brandt eigenvalues
    with Pool(NW) as pool:
        eigs = pool.map(brandt_eigs, LEVELS, chunksize=1)
    log(f"Brandt eigenvalues: {[(e['p'], e['dim']) for e in eigs]}, {time.time() - t0:.0f} s")
    c4 = []
    for e in eigs:
        t = np.array(e["re"])
        n3 = int(np.sum(np.abs(t - 3) < 1e-6))
        oth = np.delete(t, int(np.argmin(np.abs(t - 3))))
        c4.append({"p": e["p"], "n_photon": n3, "max_abs_cusp_minus_bound": float(np.max(np.abs(oth)) - 2 * np.sqrt(2)),
                   "trace_err": abs(float(np.sum(t)) - e["trace"]), "im_max": e["im_max"]})
    ctl["C4_ok"] = all(r["n_photon"] == 1 and r["max_abs_cusp_minus_bound"] <= 1e-9 and r["trace_err"] <= 1e-8
                       and r["im_max"] <= 1e-9 for r in c4)
    json.dump({"eigs": eigs, "c4": c4}, open(os.path.join(OUT, "data", "eigs.json"), "w"))
    # witnesses
    tasks = [(e["p"], x, e) for e in eigs for x in XS]
    with Pool(NW, initializer=init, initargs=(wins,)) as pool:
        rows = pool.map(witnesses, tasks, chunksize=1)
    log(f"witnesses done, {time.time() - t0:.0f} s")
    for r in rows:
        r["old_over_W"] = r["B_old"] / r["W"]; r["exact_over_W"] = r["B_exact"] / r["W"]; r["per_over_W"] = r["B_per"] / r["W"]
    ctl_pass = (all(v <= 0.01 for k, v in ctl.items() if k.startswith("C1")) and
                all(v <= 1e-10 for k, v in ctl.items() if k.startswith("C2")) and
                all(v <= 1e-8 for k, v in ctl.items() if k.startswith("C3")) and ctl["C4_ok"] and
                ctl["C5_direct_rel"] <= 1e-6 and all(v <= 1e-8 for k, v in ctl.items() if k.startswith("C6")) and
                ctl["C7_archK"] <= 1e-12)
    top = LEVELS[-3:]
    def ok_H(x):
        rr = [r for r in rows if r["x"] == x and r["p"] in top]
        return any(all(abs(r[k] - 1) <= 0.1 for r in rr) for k in ("exact_over_W", "per_over_W"))
    def ok_R(x):
        rr = [r for r in rows if r["x"] == x and r["p"] in top]
        return all(not (0.5 <= r[k] <= 2) for r in rr for k in ("exact_over_W", "per_over_W"))
    H = all(ok_H(x) for x in XS); R = any(ok_R(x) for x in XS)
    verdict = "positive" if (H and ctl_pass) else ("negative" if (R and ctl_pass) else "inconclusive")
    json.dump({"controls": {k: (bool(v) if isinstance(v, (bool, np.bool_)) else float(v)) for k, v in ctl.items()},
               "c1": {str(k): v for k, v in c1.items()}, "windows": {str(x): {k: v for k, v in wins[x].items() if k not in ("wn", "wt", "gv")} for x in XS},
               "rows": rows}, open(os.path.join(OUT, "data", "rows.json"), "w"), indent=1)
    wall = time.time() - t0
    commit = subprocess.run(["git", "rev-parse", "HEAD"], capture_output=True, text=True).stdout.strip()
    with open(os.path.join(OUT, "RUN.md"), "w") as f:
        f.write("# born_exact — run\n\n## Proposal\nRegistered in `proposal.md` (commit 65e26984) before any computation.\n\n")
        f.write(f"## Run\n- command: `sage -python compute/sage/born_exact/born_exact.py` (Python {platform.python_version()}, "
                f"numpy {np.__version__}; {platform.platform()}; {NW} worker processes)\n- repo commit at the run: {commit}\n"
                f"- wall time: {wall:.0f} s\n- data: `data/eigs.json` (Hecke-2 eigenvalues per level, control C4), "
                f"`data/rows.json` (controls, windows, every witness)\n")
    with open(os.path.join(OUT, "RESULTS.md"), "w") as f:
        f.write(f"# born_exact — results (2026-11-12)\n\nVERDICT: {verdict}\n\n")
        f.write("Controls: " + ", ".join(f"{k} {(v if isinstance(v, bool) else f'{v:.1e}')}" for k, v in ctl.items())
                + (" (PASS)" if ctl_pass else " (FAIL)") + "\n\n")
        f.write(f"H (|B/W − 1| ≤ 0.1 at levels {top} for B_exact or B_per, every window): {H}. "
                f"R (both outside [1/2, 2] at those levels, some window): {R}.\n\n")
        f.write("| x | W(x) | photon term old 2ĝ(0)² | photon term exact 2M₀² |\n|---|---|---|---|\n")
        for x in XS:
            r0 = next(r for r in rows if r["x"] == x)
            f.write(f"| {x:g} | {wins[x]['W']:.6e} | {r0['photon_old']:.6e} | {r0['photon_exact']:.1e} |\n")
        f.write("\n| x | p | dim | B_old/W | B_exact/W | B_per/W | B_exact/dim | B_per/dim |\n|---|---|---|---|---|---|---|---|\n")
        for x in XS:
            for r in sorted((r for r in rows if r["x"] == x), key=lambda r: r["p"]):
                f.write(f"| {x:g} | {r['p']} | {r['dim']} | {r['old_over_W']:.4g} | {r['exact_over_W']:.4g} | {r['per_over_W']:.4g} | "
                        f"{r['B_exact'] / r['dim']:.4e} | {r['B_per'] / r['dim']:.4e} |\n")
    log("VERDICT:", verdict, f"({wall:.0f} s)")


if __name__ == "__main__":
    main()
