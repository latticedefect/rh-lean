"""odd_prime_two_cert (registered: compute/receipts/2026-11-12_odd_prime_two_cert/proposal.md, commit 53bb4d09).
LP search for the dual certificate G(tau) = tau^2 (K2(tau) - lam) + sum_j (d_j + e_j tau^2) cos(tau s_j) >= 0 on tau > 0,
K2 = k - sqrt2 log2 cos(tau log 2), s_j = log(11/5) + delta j; controls C1 (the kernel), C2 (the reduction on an explicit odd window).

Usage (repository root, `sage -python`): odd_prime_two_cert.py <receipt dir>
"""
import sys, os, json, time, math, itertools
import numpy as np
import mpmath as mp
from scipy.optimize import linprog
from scipy.integrate import quad

X0 = 11 / 5
LX = math.log(X0)
A = LX / 2
SQ2L2 = math.sqrt(2) * math.log(2)
mp.mp.dps = 30

def k_mp(t):
    return mp.re(mp.digamma(mp.mpf(1) / 4 + 1j * mp.mpf(t) / 2)) - mp.log(mp.pi)

def grid():
    g = list(np.arange(0.005, 2.0 + 1e-12, 0.005)) + list(np.arange(2.01, 10.0 + 1e-12, 0.01)) + list(np.arange(10.05, 60.0 + 1e-12, 0.05))
    return np.array(g)

def solve(T, K, J, delta, D, De):
    s = LX + delta * np.arange(1, J + 1)
    n = 1 + 4 * J                      # lam, d(J), e(J), u(J) >= |d|, v(J) >= |e|
    c = np.zeros(n); c[0] = -1.0
    C = np.cos(np.outer(T, s))
    w = 1.0 / np.maximum(1.0, T ** 2)
    rows = np.zeros((len(T), n))
    rows[:, 0] = T ** 2
    rows[:, 1:1 + J] = -C
    rows[:, 1 + J:1 + 2 * J] = -(T ** 2)[:, None] * C
    b = (T ** 2) * (K - SQ2L2 * np.cos(T * math.log(2)))
    A_ub = [rows * w[:, None]]; b_ub = [b * w]
    for j in range(J):                 # |d_j| <= u_j, |e_j| <= v_j
        for col, aux in ((1 + j, 1 + 2 * J + j), (1 + J + j, 1 + 3 * J + j)):
            r1 = np.zeros(n); r1[col] = 1; r1[aux] = -1
            r2 = np.zeros(n); r2[col] = -1; r2[aux] = -1
            A_ub += [r1[None, :], r2[None, :]]; b_ub += [np.array([0.0]), np.array([0.0])]
    k60 = float(k_mp(60))
    r = np.zeros(n); r[0] = 3600.0; r[1 + 2 * J:1 + 3 * J] = 1.0; r[1 + 3 * J:1 + 4 * J] = 3600.0
    A_ub.append(r[None, :]); b_ub.append(np.array([3600.0 * (k60 - SQ2L2)]))
    bounds = [(None, None)] + [(-D, D)] * J + [(-De, De)] * J + [(0, D)] * J + [(0, max(De, 0.0))] * J
    res = linprog(c, A_ub=np.vstack(A_ub), b_ub=np.concatenate(b_ub), bounds=bounds, method="highs")
    if res.status != 0:
        return {"J": J, "delta": delta, "D": D, "De": De, "status": int(res.status), "lam": None}
    xv = res.x
    return {"J": J, "delta": delta, "D": D, "De": De, "status": 0, "lam": float(xv[0]), "s": s.tolist(),
            "d": xv[1:1 + J].tolist(), "e": xv[1 + J:1 + 2 * J].tolist()}

def Gfun(t, lam, s, d, e, kt):
    t = np.asarray(t)
    C = np.cos(np.outer(t, s))
    return t ** 2 * (kt - SQ2L2 * np.cos(t * math.log(2)) - lam) + C @ np.asarray(d) + (t ** 2) * (C @ np.asarray(e))

def control_c1():
    errs = {}
    errs["k0_vs_psi_quarter"] = float(abs(k_mp(0) - (mp.re(mp.digamma(mp.mpf(1) / 4)) - mp.log(mp.pi))))
    for t in (1, 5, 20):
        direct = mp.re(mp.digamma(mp.mpf(1) / 4 + 0.5j * t)) - mp.log(mp.pi)
        errs[f"k{t}"] = float(abs(k_mp(t) - direct))
    return errs

def control_c2():
    """explicit odd window g(w) = w (a^2 - w^2)^3; h its antiderivative from -a (even, support [-a, a])."""
    a = A
    g = lambda w: w * (a * a - w * w) ** 3 if abs(w) <= a else 0.0
    h = lambda w: -((a * a - w * w) ** 4) / 8 if abs(w) <= a else 0.0      # h' = g, h(+-a) = 0
    Ch = lambda t: 2 * quad(lambda w: h(w) * math.cos(t * w), 0, a, limit=400, epsabs=0, epsrel=1e-13)[0]
    norm_g = 2 * quad(lambda w: g(w) ** 2, 0, a, epsabs=0, epsrel=1e-13)[0]
    TT = np.linspace(0.0, 400, 40001)
    ch = np.array([Ch(t) for t in TT])
    trap = lambda y: float(np.trapezoid(y, TT))
    sfar = LX + 0.05
    base = trap(ch ** 2)
    inv0 = trap(ch ** 2 * np.cos(TT * sfar)) / base
    inv2 = trap(TT ** 2 * ch ** 2 * np.cos(TT * sfar)) / trap(TT ** 2 * ch ** 2)
    kt = np.array([float(k_mp(t)) for t in TT])
    spec = trap(ch ** 2 * TT ** 2 * (kt - SQ2L2 * np.cos(TT * math.log(2)))) / math.pi
    plan = trap(TT ** 2 * ch ** 2) / math.pi
    f = lambda y: quad(lambda w: g(w) * g(w + y), -a, a - y, limit=400, epsabs=0, epsrel=1e-13)[0] if y < 2 * a else 0.0
    f0 = norm_g
    euler = float(mp.euler)
    C0 = -(euler + math.log(math.pi) + math.log(1 - math.exp(-4 * a)))
    integrand = lambda y: (f0 * math.exp(-2 * y) - math.exp(-y / 2) * f(y)) / (1 - math.exp(-2 * y))
    arch = C0 * f0 + 2 * quad(integrand, 1e-12, 2 * a, limit=400, epsabs=0, epsrel=1e-12)[0]
    direct = arch - 2 * (math.log(2) / math.sqrt(2)) * f(math.log(2))
    return {"invisible_C2": abs(inv0), "invisible_tau2C2": abs(inv2), "plancherel_rel": abs(plan - norm_g) / norm_g,
            "M_spectral": spec, "M_direct": direct, "reduction_rel": abs(spec - direct) / abs(direct)}

def main(rdir):
    t0 = time.time()
    os.makedirs(os.path.join(rdir, "data"), exist_ok=True)
    T = grid()
    K = np.array([float(k_mp(t)) for t in T])
    runs = []
    for J, delta, D, De in itertools.product([4, 8, 16, 32], [0.02, 0.05, 0.1, 0.2], [10, 100, 1000], [0, 1]):
        r = solve(T, K, J, delta, D, De)
        runs.append(r)
        print(f"J={J} delta={delta} D={D} De={De}: status {r['status']} lam {r['lam']}", flush=True)
    ok = [r for r in runs if r["lam"] is not None]
    best = max(ok, key=lambda r: r["lam"]) if ok else None
    out = {"runs": runs, "best": best}
    verdict_H = verdict_R = False
    if best and best["lam"] > 0:
        J = best["J"]; s = np.array(best["s"]); d = np.array(best["d"]); e = np.array(best["e"])
        D = max(1e-300, max(np.abs(d).max(), np.abs(e).max()))
        keep = [j for j in range(J) if abs(d[j]) >= 1e-6 * D or abs(e[j]) >= 1e-6 * D]
        # re-solve on the kept frequencies
        s2 = s[keep]
        J2 = len(keep)
        sres = solve_fixed(T, K, s2, best["D"], best["De"])
        rs = [round(float(v), 6) for v in sres["s"]]; rd = [round(float(v), 6) for v in sres["d"]]; re_ = [round(float(v), 6) for v in sres["e"]]
        lam_r = sres["lam"]
        TF = np.arange(0.0005, 20.0 + 1e-12, 0.0005)
        KF = np.array([float(k_mp(t)) for t in TF[::20]]); KF = np.interp(TF, TF[::20], KF)
        # exact kernel at the fine points nearest the minimum
        Gf = Gfun(TF, lam_r / 2, rs, rd, re_, KF)
        ratio = Gf / TF ** 2
        imin = int(np.argmin(ratio)); tmin = float(TF[imin])
        lo, hi = max(0.0005, tmin - 0.01), tmin + 0.01
        TE = np.linspace(lo, hi, 201); KE = np.array([float(k_mp(t)) for t in TE])
        GE = Gfun(TE, lam_r / 2, rs, rd, re_, KE) / TE ** 2
        minr = float(min(ratio.min(), GE.min()))
        out["certificate"] = {"lam_lp": best["lam"], "lam_sparse": lam_r, "s": rs, "d": rd, "e": re_, "J": J2,
                              "sum_d": float(sum(rd)), "sum_abs_d": float(sum(abs(v) for v in rd)), "sum_abs_e": float(sum(abs(v) for v in re_)),
                              "fine_min_G_over_tau2_at_lam_half": minr, "at": tmin}
        verdict_H = (lam_r > 0) and (minr >= 0) and (sum(rd) >= 0)
    verdict_R = all((r["lam"] is not None and r["lam"] <= 0) for r in runs)
    c1 = control_c1(); c2 = control_c2()
    out["C1"] = c1; out["C2"] = c2
    c1ok = all(v <= 1e-20 for v in c1.values())
    c2ok = c2["invisible_C2"] <= 1e-8 and c2["invisible_tau2C2"] <= 1e-8 and c2["reduction_rel"] <= 1e-6
    fail = ([] if c1ok else ["C1"]) + ([] if c2ok else ["C2"])
    verdict = ("inconclusive (control failed: " + ", ".join(fail) + ")") if fail else ("positive" if verdict_H else ("negative" if verdict_R else "inconclusive"))
    out["verdict"] = verdict
    json.dump(out, open(os.path.join(rdir, "data", "search.json"), "w"), indent=1)
    if "certificate" in out:
        json.dump(out["certificate"], open(os.path.join(rdir, "data", "certificate.json"), "w"), indent=1)
    L = ["# odd_prime_two_cert — results (2026-11-12)", "", f"VERDICT: {verdict}", "",
         f"C1: {c1}", "", f"C2: {c2}", "",
         f"Best LP: {({k: best[k] for k in ('J', 'delta', 'D', 'De', 'lam')} if best else None)}", ""]
    if "certificate" in out:
        cc = out["certificate"]
        L += [f"Sparse certificate: J = {cc['J']}, λ (sparse LP) = {cc['lam_sparse']:.6g}; checked at λ/2: fine-grid min G/τ² on (0, 20] = "
              f"{cc['fine_min_G_over_tau2_at_lam_half']:.6g} at τ = {cc['at']:.4f}; Σd = {cc['sum_d']:.6g}, Σ|d| = {cc['sum_abs_d']:.6g}, "
              f"Σ|e| = {cc['sum_abs_e']:.6g}", "", f"s = {cc['s']}", "", f"d = {cc['d']}", "", f"e = {cc['e']}", ""]
    L += ["| J | δ | D | D_e | status | λ |", "|---|---|---|---|---|---|"] + [
        f"| {r['J']} | {r['delta']} | {r['D']} | {r['De']} | {r['status']} | {r['lam'] if r['lam'] is None else round(r['lam'], 6)} |" for r in runs]
    open(os.path.join(rdir, "RESULTS.md"), "w").write("\n".join(L) + "\n")
    print(f"VERDICT: {verdict} ({time.time() - t0:.0f}s)", flush=True)

def solve_fixed(T, K, s, D, De):
    J = len(s)
    n = 1 + 4 * J
    c = np.zeros(n); c[0] = -1.0
    C = np.cos(np.outer(T, s))
    w = 1.0 / np.maximum(1.0, T ** 2)
    rows = np.zeros((len(T), n)); rows[:, 0] = T ** 2; rows[:, 1:1 + J] = -C; rows[:, 1 + J:1 + 2 * J] = -(T ** 2)[:, None] * C
    b = (T ** 2) * (K - SQ2L2 * np.cos(T * math.log(2)))
    A_ub = [rows * w[:, None]]; b_ub = [b * w]
    for j in range(J):
        for col, aux in ((1 + j, 1 + 2 * J + j), (1 + J + j, 1 + 3 * J + j)):
            r1 = np.zeros(n); r1[col] = 1; r1[aux] = -1
            r2 = np.zeros(n); r2[col] = -1; r2[aux] = -1
            A_ub += [r1[None, :], r2[None, :]]; b_ub += [np.array([0.0]), np.array([0.0])]
    k60 = float(k_mp(60))
    r = np.zeros(n); r[0] = 3600.0; r[1 + 2 * J:1 + 3 * J] = 1.0; r[1 + 3 * J:1 + 4 * J] = 3600.0
    A_ub.append(r[None, :]); b_ub.append(np.array([3600.0 * (k60 - SQ2L2)]))
    bounds = [(None, None)] + [(-D, D)] * J + [(-De, De)] * J + [(0, D)] * J + [(0, max(De, 0.0))] * J
    res = linprog(c, A_ub=np.vstack(A_ub), b_ub=np.concatenate(b_ub), bounds=bounds, method="highs")
    xv = res.x
    return {"lam": float(xv[0]), "s": list(s), "d": xv[1:1 + J].tolist(), "e": xv[1 + J:1 + 2 * J].tolist()}

if __name__ == "__main__":
    main(sys.argv[1])
