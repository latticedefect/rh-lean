"""level_three_block (registered: compute/receipts/2026-11-08_level_three_block/proposal.md).
Two-block certificate feasibility for PFLevel 3 (widen_core at n = 2): Q_kappa = A + kappa c c^T on even Legendre modes,
V_N = first N orthonormal modes, H = complement; gamma = ||Q_V^{-1/2} B_VH||^2 against the Fourier complement bound mu_F(N).

Matrices: widen_budget.py's `level(mp, data, nodes, 3, J, comb)` unchanged (exact w-space archimedean term, prime 2, pole vector),
from widen_budget's exact autocorrelation cache (`widen_budget.py polys 80 <cache>`).

Usage (from the repository root, `sage -python`):
  level_three_block.py mats <cache.json> <dps> <comb> <out.json>      matrices at J' = 80 in orthonormal coordinates
  level_three_block.py analyse <mats.json> <out.json>                  lambda, gamma, beta0, mu_fin, mu_F per (N, J', kappa)
  level_three_block.py report <zeta.json> <control.json> <zeta_hi.json> <RESULTS-table.md>   verdict by the registered rule
"""
import sys, os, json, time
from fractions import Fraction

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..', 'widen_budget'))
import widen_budget as wb   # read end to end; used unchanged: _load, gl_nodes, level, msum

JMAT = 80
NGL = 300
NS = [6, 8, 10, 12, 16, 20, 24, 30, 40]
JPS = [60, 80]
KAPPAS = [1e2, 1e3, 1e4, 1e5]
TMAX = 400

# ---------------------------------------------------------------- stage 1: matrices (mpmath)
def stage_mats(cache, dps, comb, out):
    import mpmath as mp
    mp.mp.dps = dps
    t0 = time.time()
    data = wb._load(cache, mp, JMAT)
    nodes = wb.gl_nodes(mp, NGL)
    L = wb.level(mp, data, nodes, 3, JMAT, mp.mpf(Fraction(comb)))
    assert sorted(L["Pr"].keys()) == [2]
    A = L["Ar"] + wb.msum(mp, JMAT, L["Pr"].values())
    G, c, a = L["G"], L["c"], L["a"]
    offdiag = max(abs(G[i, j]) for i in range(JMAT) for j in range(JMAT) if i != j)
    d = [1 / mp.sqrt(G[i, i]) for i in range(JMAT)]
    B = [[mp.nstr(A[i, j] * d[i] * d[j], 45) for j in range(JMAT)] for i in range(JMAT)]
    b = [mp.nstr(c[i] * d[i], 45) for i in range(JMAT)]
    json.dump({"dps": dps, "comb": comb, "J": JMAT, "NGL": NGL, "a": mp.nstr(a, 45), "gram_offdiag_max": mp.nstr(offdiag, 5),
               "B": B, "b": b, "wall_s": round(time.time() - t0, 1)}, open(out, "w"))
    print(f"mats dps={dps} comb={comb}: gram offdiag {mp.nstr(offdiag, 3)}, {time.time() - t0:.0f}s", flush=True)

# ---------------------------------------------------------------- stage 2: analysis (numpy / scipy)
def constrained_min(np, M, cvec):
    n = len(cvec)
    Z, _ = np.linalg.qr(np.column_stack([cvec, np.eye(n)]))
    Z = Z[:, 1:n]
    return float(np.linalg.eigvalsh(Z.T @ M @ Z)[0])

def fourier_bound(np, a, c2):
    """mu_F(N) for N in NS: max over integer T in [5, TMAX] of k(T) - c2 - (k(T) - k(0)) eps_N(T)."""
    import mpmath as mp
    from scipy.special import spherical_jn
    mp.mp.dps = 30
    k = lambda T: float(mp.re(mp.digamma(mp.mpf(1) / 4 + 1j * mp.mpf(T) / 2)) - mp.log(mp.pi))
    k0 = k(0)
    xs, ws = np.polynomial.legendre.leggauss(8)
    def tN(N, tau):
        x = a * tau
        jmax = max(N, int((x + 80) / 2) + 1)
        js = np.arange(N, jmax + 1)
        return float(np.sum(2 * a * (4 * js + 1) * spherical_jn(2 * js, x) ** 2))
    checks = {}
    # identity check: sum_{j>=0} = a + sin(2 a tau)/(2 tau)
    pts = [0.37 + 19.9 * i for i in range(20)]
    checks["total_identity_maxrel"] = max(abs(tN(0, t) - (a + np.sin(2 * a * t) / (2 * t))) / (a + np.sin(2 * a * t) / (2 * t))
                                          for t in pts)
    # mpmath recheck of t_N at 20 points
    def tN_mp(N, tau):
        x = mp.mpf(a) * tau
        jmax = max(N, int((float(x) + 80) / 2) + 1)
        s = mp.mpf(0)
        for j in range(N, jmax + 1):
            n = 2 * j
            jn = mp.sqrt(mp.pi / (2 * x)) * mp.besselj(n + mp.mpf(1) / 2, x)
            s += 2 * mp.mpf(a) * (4 * j + 1) * jn ** 2
        return float(s)
    rel = []
    for i, t in enumerate(pts):
        N = NS[i % len(NS)]
        v, w = tN(N, t), tN_mp(N, t)
        rel.append(abs(v - w) / max(abs(w), 1e-300))
    checks["tN_mpmath_maxrel"] = max(rel)
    eps = {N: [0.0] * (TMAX + 1) for N in NS}
    for N in NS:
        acc = 0.0
        for T in range(1, TMAX + 1):
            acc += sum(wq * tN(N, T - 0.5 + xq / 2) / 2 for xq, wq in zip(xs, ws)) / np.pi
            eps[N][T] = acc
    kT = {T: k(T) for T in range(5, TMAX + 1)}
    muF = {}
    for N in NS:
        best = max(((kT[T] - c2 - (kT[T] - k0) * eps[N][T]), T) for T in range(5, TMAX + 1))
        muF[N] = {"mu_F": best[0], "T": best[1], "eps_at_T": eps[N][best[1]], "k_T": kT[best[1]]}
    return muF, k0, checks

def stage_analyse(mats, out):
    import numpy as np
    D = json.load(open(mats))
    from mpmath import mpf
    Bf = np.array([[float(mpf(x)) for x in row] for row in D["B"]])
    bf = np.array([float(mpf(x)) for x in D["b"]])
    a = float(mpf(D["a"]))
    asym = float(np.max(np.abs(Bf - Bf.T)))
    Bf = (Bf + Bf.T) / 2
    comb = float(Fraction(D["comb"]))
    c2 = comb * np.sqrt(2) * np.log(2)
    muF, k0, checks = fourier_bound(np, a, c2)
    rows = []
    for Jp in JPS:
        A = Bf[:Jp, :Jp]; cv = bf[:Jp]
        lam_c_full = constrained_min(np, A, cv)
        for N in NS:
            if N >= Jp: continue
            AH = A[N:, N:]
            mu_fin = float(np.linalg.eigvalsh(AH)[0])
            lam_c = constrained_min(np, A[:N, :N], cv[:N])
            for kap in KAPPAS:
                Q = A + kap * np.outer(cv, cv)
                QV, QVH = Q[:N, :N], Q[:N, N:]
                ev, U = np.linalg.eigh(QV)
                r = {"Jp": Jp, "N": N, "kappa": kap, "lam0": float(ev[0]), "lam1": float(ev[1]), "lam_c_V": lam_c,
                     "lam_c_full": lam_c_full, "mu_fin": mu_fin, "mu_F": muF[N]["mu_F"], "T_F": muF[N]["T"]}
                if ev[0] > 0:
                    M = (U @ np.diag(ev ** -0.5) @ U.T) @ QVH
                    r["gamma"] = float(np.linalg.norm(M, 2) ** 2)
                    phi0 = U[:, 0]
                    r["beta0"] = float(np.linalg.norm(QVH.T @ phi0))
                    r["beta0sq_over_lam0"] = r["beta0"] ** 2 / float(ev[0])
                    S = Q[N:, N:] - QVH.T @ np.linalg.solve(QV, QVH)
                    r["schur_min"] = float(np.linalg.eigvalsh((S + S.T) / 2)[0])
                else:
                    r["gamma"] = None; r["beta0"] = None; r["beta0sq_over_lam0"] = None; r["schur_min"] = None
                rows.append(r)
    json.dump({"source": mats, "dps": D["dps"], "comb": D["comb"], "a": a, "asym": asym, "k0": k0, "checks": checks,
               "muF": {str(k): v for k, v in muF.items()}, "rows": rows}, open(out, "w"), indent=1)
    print(f"analyse {mats}: asym {asym:.1e}, checks {checks}", flush=True)

# ---------------------------------------------------------------- stage 3: report and registered verdict
def passes(R, N):
    """best registered kappa at N: Q_V > 0, gamma80 <= mu_F/2, |gamma80 - gamma60| <= 0.1 gamma80."""
    best = None
    for kap in KAPPAS:
        r80 = [r for r in R if r["Jp"] == 80 and r["N"] == N and r["kappa"] == kap][0]
        r60 = [r for r in R if r["Jp"] == 60 and r["N"] == N and r["kappa"] == kap][0]
        if r80["gamma"] is None or r60["gamma"] is None: continue
        ok = (r80["gamma"] <= r80["mu_F"] / 2) and abs(r80["gamma"] - r60["gamma"]) <= 0.1 * r80["gamma"]
        cand = (r80["gamma"] / r80["mu_F"] if r80["mu_F"] > 0 else float("inf"), kap, ok, r80, r60)
        if best is None or cand[0] < best[0]: best = cand
    return best

def stage_report(zf, cf, hf, md):
    Z, C, Hh = json.load(open(zf)), json.load(open(cf)), json.load(open(hf))
    out = []
    zpass = {}; cpass = {}; zneg = True
    for N in NS:
        bz, bc = passes(Z["rows"], N), passes(C["rows"], N)
        zpass[N] = bool(bz and bz[2]); cpass[N] = bool(bc and bc[2])
        for kap in KAPPAS:
            r = [r for r in Z["rows"] if r["Jp"] == 80 and r["N"] == N and r["kappa"] == kap][0]
            if r["gamma"] is not None and r["gamma"] <= r["mu_F"]: zneg = False
    # precision: dps 100 vs 150 on gamma, mu_fin, lam0
    prec = 0.0
    for r in Z["rows"]:
        h = [s for s in Hh["rows"] if s["Jp"] == r["Jp"] and s["N"] == r["N"] and s["kappa"] == r["kappa"]][0]
        for k in ("gamma", "mu_fin", "lam0"):
            if r[k] is not None and h[k] is not None:
                prec = max(prec, abs(r[k] - h[k]) / max(abs(h[k]), 1e-30))
    if any(cpass.values()): verdict = "inconclusive (control meets the criterion: computation suspect)"
    elif prec > 1e-6: verdict = "inconclusive (dps 100 vs 150 disagree)"
    elif any(zpass.values()): verdict = "positive"
    elif zneg: verdict = "negative"
    else: verdict = "inconclusive"
    out.append(f"VERDICT-RULE: {verdict}")
    out.append(f"precision dps 100 vs 150 (max rel over gamma, mu_fin, lam0): {prec:.2e}; checks zeta {Z['checks']}, "
               f"control {C['checks']}; B asymmetry {Z['asym']:.1e}; k(0) = {Z['k0']:.10f}")
    lc = [r for r in Z["rows"] if r["Jp"] == 80][0]["lam_c_full"]
    lcc = [r for r in C["rows"] if r["Jp"] == 80][0]["lam_c_full"]
    out.append(f"constrained min on V_80: zeta {lc:.6e} (widen_budget 9.451e-4), control {lcc:.6e} (widen_budget -5.4e-4)")
    out.append("")
    for tag, D, P in (("zeta", Z, zpass), ("control x1.01", C, cpass)):
        out.append(f"### {tag}")
        out.append("| N | best κ | λ₀ | λ₁ | λ_c(V_N) | γ(80) | γ(60) | β₀²/λ₀ | μ_fin(80) | μ_F (T) | γ/μ_F | Schur min (80) | pass |")
        out.append("|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---|")
        for N in NS:
            b = passes(D["rows"], N)
            if b is None:
                out.append(f"| {N} | — | Q_V not > 0 at any κ | | | | | | | | | | no |"); continue
            ratio, kap, ok, r80, r60 = b
            out.append(f"| {N} | {kap:.0e} | {r80['lam0']:.4e} | {r80['lam1']:.4e} | {r80['lam_c_V']:.4e} | {r80['gamma']:.4e} | "
                       f"{r60['gamma']:.4e} | {r80['beta0sq_over_lam0']:.4e} | {r80['mu_fin']:.4f} | {r80['mu_F']:.4f} ({r80['T_F']}) | "
                       f"{ratio:.3e} | {r80['schur_min']:.4e} | {'yes' if ok else 'no'} |")
        out.append("")
    open(md, "w").write("\n".join(out) + "\n")
    print("\n".join(out))

if __name__ == "__main__":
    cmd = sys.argv[1]
    if cmd == "mats": stage_mats(sys.argv[2], int(sys.argv[3]), sys.argv[4], sys.argv[5])
    elif cmd == "analyse": stage_analyse(sys.argv[2], sys.argv[3])
    elif cmd == "report": stage_report(sys.argv[2], sys.argv[3], sys.argv[4], sys.argv[5])
