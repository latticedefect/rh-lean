"""additive_overdraft (registered: compute/receipts/2026-11-17_additive_overdraft/proposal.md).
The thesis's receipt 033 (per-prime-power squares d_n, residual R = A - sum d_n^dag d_n) on rh-lean's exact form, both
parities, and the same with each prime as its whole Euler factor; the photon weight a completion of Ex can carry.
Method: compute/sage/widen_budget/widen_budget.py (read end to end; its formulas for the archimedean term, the prime
matrices and the Gauss-Legendre nodes are reproduced here for both parities, and checked against its `level` in C1).
Scratch version (not registered): intake/raw/plans_2026-11-17/additive_overdraft/scratch/.

Usage (repository root, `sage -python`):
  additive_overdraft.py polys <J> <parity> <cache.json>
  additive_overdraft.py run <even.json> <odd.json> <out.jsonl> <J,..> <x,..> <dps>
  additive_overdraft.py kappa <even.json> <odd.json> <out.jsonl> <J,..> <x,..> <dps>
  additive_overdraft.py thresh <even.json> <odd.json> <out.jsonl> <J> <dps>
  additive_overdraft.py control <even.json> <odd.json> <widen_budget.jsonl> <out.json>
  additive_overdraft.py report <run.jsonl> <kappa.jsonl> <thresh.jsonl> <control.json> <tables.md> <results.json>
"""
import sys, os, json, time, importlib.util
from fractions import Fraction
from multiprocessing import get_context

NPROC = 4
HERE = os.path.dirname(os.path.abspath(__file__))

# ---------------------------------------------------------------- exact data (Sage), both parities
_S = {}
def _init(jmax):
    from sage.all import QQ, PolynomialRing
    R = PolynomialRing(QQ, 'u'); u = R.gen()
    B = PolynomialRing(QQ, ['U', 'V']); U, V = B.gens()
    T = PolynomialRing(QQ, 's'); s = T.gen()
    P = [R(1), u]
    for n in range(2, 4 * jmax + 6): P.append(((2 * n - 1) * u * P[-1] - (n - 1) * P[-2]) / n)
    _S.update(U=U, V=V, T=T, s=s, P=P, PT=[p(s) for p in P])

def _legser(poly):
    PT = _S['PT']
    if poly == 0: return [0]
    leg = [0] * (poly.degree() + 1); rem = poly
    while rem != 0:
        d = rem.degree(); c = rem.leading_coefficient() / PT[d].leading_coefficient()
        leg[d] = c; rem = rem - c * PT[d]
    assert sum(c * PT[k] for k, c in enumerate(leg)) == poly
    return leg

def _pair(task):
    jmax, par, i, j = task
    if not _S: _init(jmax)
    U, V, T, s, P = _S['U'], _S['V'], _S['T'], _S['s'], _S['P']
    A, B = P[2 * i + par], P[2 * j + par]
    h = A(U) * B(U + V); H = h.integral(U)
    r = H.subs(U=1 - V) - H.subs(U=-1)
    F = r.univariate_polynomial()(s) if r != 0 else T(0)        # F(v) = int_{-1}^{1-v} A(U) B(U+v) dU
    f0 = F(0); q = (F - f0) // s
    assert q * s + f0 == F and F(2) == 0
    AB = (A * B).integral()
    E = AB(1 - s) - AB(-1)                                       # E(v) = int_{-1}^{1-v} A B
    assert E(0) == f0 and E(2) == 0
    return (i, j, str(f0), [str(c) for c in _legser(q(s + 1))], [str(c) for c in _legser(E(s + 1))])

def stage_polys(jmax, par, out):
    tasks = sorted([(jmax, par, i, j) for i in range(jmax) for j in range(i, jmax)], key=lambda t: -(t[2] + t[3]))
    res = {}; t0 = time.time()
    with get_context('spawn').Pool(NPROC) as pool:
        for k, (i, j, f0, q, E) in enumerate(pool.imap_unordered(_pair, tasks, chunksize=2)):
            res[f"{i},{j}"] = [f0, q, E]
            if k % 300 == 0: print(f"polys par={par} {k}/{len(tasks)} {time.time() - t0:.0f}s", flush=True)
    json.dump({"jmax": jmax, "parity": par, "repr": "F = f0 + v sum q_k P_k(v-1); E = sum E_k P_k(v-1)", "pairs": res},
              open(out, "w"), sort_keys=True)
    print(f"polys par={par} done: {len(res)} pairs, {time.time() - t0:.0f}s", flush=True)

# ---------------------------------------------------------------- level matrices (mpmath)
def mangoldt(n):
    for p in range(2, n + 1):
        if n % p == 0:
            m = n
            while m % p == 0: m //= p
            return p if m == 1 else 0
    return 0

def gl_nodes(mp, n):
    out = []
    for r in range(1, n + 1):
        x = mp.cos(mp.pi * (r - mp.mpf(1) / 4) / (n + mp.mpf(1) / 2))
        for _ in range(200):
            p0, p1 = mp.mpf(1), x
            for kk in range(2, n + 1): p0, p1 = p1, ((2 * kk - 1) * x * p1 - (kk - 1) * p0) / kk
            dp = n * (x * p1 - p0) / (x ** 2 - 1); dx = p1 / dp; x -= dx
            if abs(dx) < mp.mpf(10) ** (-mp.mp.dps + 3): break
        p0, p1 = mp.mpf(1), x
        for kk in range(2, n + 1): p0, p1 = p1, ((2 * kk - 1) * x * p1 - (kk - 1) * p0) / kk
        dp = n * (x * p1 - p0) / (x ** 2 - 1)
        out.append((x, 2 / ((1 - x ** 2) * dp ** 2)))
    return out

def legendre_vals(mp, u, nmax):
    P = [mp.mpf(1), u]
    for n in range(2, nmax + 1): P.append(((2 * n - 1) * u * P[-1] - (n - 1) * P[-2]) / n)
    return P

_RAW = {}
def load(mp, path, J):
    if path not in _RAW: _RAW[path] = json.load(open(path))
    raw = _RAW[path]; pairs = raw['pairs']
    d = {}
    for i in range(J):
        for j in range(i, J):
            f0, q, E = pairs[f"{i},{j}"]
            d[(i, j)] = (mp.mpf(Fraction(f0)), [mp.mpf(Fraction(c)) for c in q], [mp.mpf(Fraction(c)) for c in E])
    return raw['parity'], d

def level(mp, par, data, nodes, x, J):
    a = mp.log(x) / 2
    K = 4 * J + 4
    mu0 = mp.mpf(0); nu = [mp.mpf(0)] * K
    for s, w in nodes:
        vv = s + 1; den = -mp.expm1(-2 * a * vv)
        mu0 += w * (mp.expm1(-2 * a * vv) - mp.expm1(-a * vv / 2)) / den
        k1 = w * mp.exp(-a * vv / 2) * vv / den
        Pk = legendre_vals(mp, s, K - 1)
        for k in range(K): nu[k] += k1 * Pk[k]
    mu0 *= 2 * a; nu = [-2 * a * t for t in nu]
    C0 = -(mp.euler + mp.log(mp.pi) + mp.log(-mp.expm1(-4 * a)))
    ms = [m for m in range(2, int(mp.ceil(x))) if mangoldt(m) and m < x]
    pv = {}
    for m in ms:
        vm = mp.log(m) / a
        pv[m] = (mp.log(mangoldt(m)) / mp.sqrt(m), vm, legendre_vals(mp, vm - 1, K - 1))
    G = mp.matrix(J, J); Ar = mp.matrix(J, J)
    Pr = {m: mp.matrix(J, J) for m in ms}; D = {m: mp.matrix(J, J) for m in ms}
    P15 = legendre_vals(mp, mp.mpf(1) / 2, K - 1); Edge = mp.matrix(J, J)
    for i in range(J):
        for j in range(i, J):
            f0, q, E = data[(i, j)]
            G[i, j] = G[j, i] = a * f0
            Ar[i, j] = Ar[j, i] = a * (f0 * (mu0 + C0) + mp.fsum(q[k] * nu[k] for k in range(len(q))))
            Edge[i, j] = Edge[j, i] = 2 * a * mp.fsum(E[k] * P15[k] for k in range(len(E)))
            for m in ms:
                cm, vm, Pm = pv[m]
                Pr[m][i, j] = Pr[m][j, i] = -2 * a * cm * (f0 + vm * mp.fsum(q[k] * Pm[k] for k in range(len(q))))
                D[m][i, j] = D[m][j, i] = 2 * a * cm * mp.fsum(E[k] * Pm[k] for k in range(len(E)))
    p = [mp.mpf(0)] * J
    for u, w in nodes:
        P = legendre_vals(mp, u, 2 * J + 1)
        h = mp.cosh(a * u / 2) if par == 0 else mp.sinh(a * u / 2)
        for i in range(J): p[i] += w * P[2 * i + par] * h
    p = mp.matrix([a * t for t in p])
    return {"a": a, "G": G, "Ar": Ar, "Pr": Pr, "D": D, "p": p, "sig": 2 if par == 0 else -2, "Edge": Edge, "ms": ms}

# ---------------------------------------------------------------- spectra of the O(1) quantities (double precision)
def tonp(M):
    import numpy as np
    return np.array([[float(M[i, j]) for j in range(M.cols)] for i in range(M.rows)])

def gen_eig(M, G):
    import numpy as np
    L = np.linalg.cholesky(G); Li = np.linalg.inv(L)
    B = Li @ M @ Li.T; e, V = np.linalg.eigh((B + B.T) / 2)
    return e, Li.T @ V

def perp_eig(M, G, p):
    from scipy.linalg import null_space
    N = null_space(p.reshape(1, -1))
    e, V = gen_eig(N.T @ M @ N, N.T @ G @ N)
    return e, N @ V

def on_rep(M, G, p):
    import numpy as np
    r = np.linalg.solve(G, p)
    return float(r @ M @ r / (r @ G @ r))

def analyse(L, J):
    import numpy as np
    G = tonp(L["G"]); Ar = tonp(L["Ar"]); p = np.array([float(t) for t in L["p"]]); sig = L["sig"]
    Pr = {m: tonp(M) for m, M in L["Pr"].items()}; D = {m: tonp(M) for m, M in L["D"].items()}
    Edge = tonp(L["Edge"]); Z = np.zeros((J, J))
    PP = sig * np.outer(p, p)
    Psum = sum(Pr.values()) if Pr else Z; Dsum = sum(D.values()) if D else Z
    A0 = Ar + Psum; A = A0 + PP; R = Ar - Dsum + PP; S = Ar + PP
    eR, VR = gen_eig(R, G); v = VR[:, 0]
    primes = sorted({mangoldt(m) for m in Pr})
    dp = {str(q): float(gen_eig(-sum(Pr[m] for m in Pr if mangoldt(m) == q), G)[0][-1]) for q in primes}
    dJ = float(gen_eig(-Psum, G)[0][-1]) if Pr else 0.0
    nR = int(sum(1 for t in eR if t < -1e-9))
    o = {"botA": float(gen_eig(A, G)[0][0]), "botA0_perp": float(perp_eig(A0, G, p)[0][0]),
         "botR": float(eR[0]), "nneg_R": nR, "botR_perp": float(perp_eig(R, G, p)[0][0]), "R_pole": on_rep(R, G, p),
         "pole_frac": float((p @ v) ** 2 / ((v @ G @ v) * (p @ np.linalg.solve(G, p)))),
         "edge_frac": float(v @ Edge @ v / (v @ G @ v)), "occ_of_bottom": float(v @ Dsum @ v / (v @ G @ v)),
         "delta_p": dp, "delta_sum": float(sum(dp.values())), "delta_joint": dJ,
         "botS": float(gen_eig(S, G)[0][0]), "botAr_perp": float(perp_eig(Ar, G, p)[0][0]), "S_pole": on_rep(S, G, p)}
    o["RE_bot"] = o["botS"] - o["delta_sum"]; o["RE_perp"] = o["botAr_perp"] - o["delta_sum"]; o["RE_pole"] = o["S_pole"] - o["delta_sum"]
    o["RJ_bot"] = o["botS"] - dJ; o["RJ_perp"] = o["botAr_perp"] - dJ; o["RJ_pole"] = o["S_pole"] - dJ
    return o

def _run_task(task):
    import mpmath as mp
    even, odd, J, xs_, dps = task
    mp.mp.dps = dps
    nodes = gl_nodes(mp, 300)
    x = mp.mpf(Fraction(xs_)); out = []
    for par, path in ((0, even), (1, odd)):
        t0 = time.time()
        L = level(mp, par, load(mp, path, J)[1], nodes, x, J)
        o = analyse(L, J)
        o.update(J=J, dps=dps, x=xs_, parity=par, sqrtx=float(mp.sqrt(x)),
                 psi_half=float(sum(mp.log(mangoldt(m)) / mp.sqrt(m) for m in L["ms"])),
                 euler_nat=float(sum(2 * mp.log(q) / (mp.sqrt(q) - 1) for q in range(2, int(mp.floor(x)) + 1)
                                     if mangoldt(q) == q)), wall=round(time.time() - t0, 1))
        out.append(o)
    return out

def stage_run(even, odd, outp, Js, xs, dps):
    tasks = [(even, odd, J, x, dps) for J in Js for x in xs]
    t0 = time.time()
    with get_context('spawn').Pool(NPROC) as pool, open(outp, "a") as f:
        for res in pool.imap_unordered(_run_task, tasks):
            for o in res:
                f.write(json.dumps(o) + "\n"); f.flush()
                print(f"[{time.time() - t0:5.0f}s] J={o['J']} dps={o['dps']} x={o['x']} par={o['parity']} botR {o['botR']:+.4f} "
                      f"Rperp {o['botR_perp']:+.4f} Rpole {o['R_pole']:+.4f} psi½ {o['psi_half']:.3f} dsum {o['delta_sum']:.3f} "
                      f"dJ {o['delta_joint']:.3f} RJperp {o['RJ_perp']:+.3f}", flush=True)

# ---------------------------------------------------------------- photon weight (mpmath)
def _kappa_task(task):
    import mpmath as mp
    even, odd, J, xs_, dps = task
    mp.mp.dps = dps
    nodes = gl_nodes(mp, 300); x = mp.mpf(Fraction(xs_))
    Le = level(mp, 0, load(mp, even, J)[1], nodes, x, J); Lo = level(mp, 1, load(mp, odd, J)[1], nodes, x, J)
    def eig(M, G):
        Lc = mp.cholesky(G); Li = mp.inverse(Lc); B = Li * M * Li.T
        return sorted(mp.eigsy((B + B.T) / 2, eigvals_only=True))
    A0e = Le["Ar"].copy(); A0o = Lo["Ar"].copy()
    for M in Le["Pr"].values(): A0e += M
    for M in Lo["Pr"].values(): A0o += M
    ee, eo = eig(A0e, Le["G"]), eig(A0o, Lo["G"])
    c, s = Le["p"], Lo["p"]
    Re = (c.T * mp.lu_solve(A0e, c))[0]; Ro = (s.T * mp.lu_solve(A0o, s))[0]
    ok_e = ee[0] < 0 < ee[1] and Re < 0; ok_o = eo[0] > 0
    fe = eig(A0e + 2 * (c * c.T), Le["G"])[0]; fo = eig(A0o - 2 * (s * s.T), Lo["G"])[0]
    n = lambda t: mp.nstr(t, 25)
    return {"J": J, "dps": dps, "x": xs_, "A0e_nneg": int(sum(1 for t in ee if t < 0)), "A0o_min": n(eo[0]),
            "kappa_min": n(-1 / Re) if ok_e else None, "kappa_max": n(1 / Ro) if ok_o else None,
            "two_minus_kmin": n(2 + 1 / Re) if ok_e else None, "kmax_minus_two": n(1 / Ro - 2) if ok_o else None,
            "full_even_bottom": n(fe), "full_odd_bottom": n(fo)}

def stage_kappa(even, odd, outp, Js, xs, dps):
    tasks = [(even, odd, J, x, dps) for J in Js for x in xs]
    with get_context('spawn').Pool(NPROC) as pool, open(outp, "a") as f:
        for r in pool.imap_unordered(_kappa_task, tasks):
            f.write(json.dumps(r) + "\n"); f.flush(); print(json.dumps(r), flush=True)

# ---------------------------------------------------------------- one-prime threshold
def _thresh_task(task):
    import mpmath as mp, numpy as np
    path, par, J, dps = task
    mp.mp.dps = dps; nodes = gl_nodes(mp, 300); data = load(mp, path, J)[1]
    def rperp(x):
        L = level(mp, par, data, nodes, x, J)
        R = L["Ar"].copy()
        for M in L["D"].values(): R -= M
        return perp_eig(tonp(R), tonp(L["G"]), np.array([float(t) for t in L["p"]]))[0][0]
    lo, hi = mp.mpf(5) / 2, mp.mpf(3); vlo, vhi = rperp(lo), rperp(hi)
    for _ in range(40):
        if hi - lo < mp.mpf(10) ** -7: break
        mid = (lo + hi) / 2
        if rperp(mid) >= 0: lo = mid
        else: hi = mid
    return {"J": J, "dps": dps, "parity": par, "Rperp_5/2": vlo, "Rperp_3": vhi, "xstar": float(lo)}

def stage_thresh(even, odd, outp, J, dps):
    with open(outp, "a") as f:                       # serial: two bisections
        for r in map(_thresh_task, [(even, 0, J, dps), (odd, 1, J, dps)]):
            f.write(json.dumps(r) + "\n"); f.flush(); print(json.dumps(r), flush=True)

# ---------------------------------------------------------------- amendment: the joint prime operator off the photon
def _offpole_task(task):
    import mpmath as mp, numpy as np
    even, odd, J, xs_, dps = task
    mp.mp.dps = dps; nodes = gl_nodes(mp, 300); x = mp.mpf(Fraction(xs_)); out = []
    for par, path in ((0, even), (1, odd)):
        L = level(mp, par, load(mp, path, J)[1], nodes, x, J)
        G = tonp(L["G"]); p = np.array([float(t) for t in L["p"]]); Ar = tonp(L["Ar"])
        T = -sum(tonp(M) for M in L["Pr"].values())
        e, V = gen_eig(T, G); v = V[:, -1]; r = np.linalg.solve(G, p)
        tTp = float(perp_eig(T, G, p)[0][-1]); bA = float(perp_eig(Ar, G, p)[0][0])
        out.append({"J": J, "dps": dps, "x": xs_, "parity": par, "top_T": float(e[-1]), "top_T_perp": tTp,
                    "botAr_perp": bA, "resid_perp": bA - tTp,
                    "overlap2_top_rep": float((v @ G @ r) ** 2 / ((v @ G @ v) * (r @ G @ r))),
                    "T_on_rep": float(r @ T @ r / (r @ G @ r)),
                    "psi_half": float(sum(mp.log(mangoldt(m)) / mp.sqrt(m) for m in L["ms"]))})
    return out

def stage_offpole(even, odd, outp, Js, xs, dps):
    tasks = [(even, odd, J, x, dps) for J in Js for x in xs]
    with get_context('spawn').Pool(NPROC) as pool, open(outp, "a") as f:
        for res in pool.imap_unordered(_offpole_task, tasks):
            for o in res: f.write(json.dumps(o) + "\n"); f.flush(); print(json.dumps(o), flush=True)

# ---------------------------------------------------------------- controls
def stage_control(even, odd, wbjsonl, outp):
    import mpmath as mp
    spec = importlib.util.spec_from_file_location("wb", os.path.join(HERE, "..", "widen_budget", "widen_budget.py"))
    wb = importlib.util.module_from_spec(spec); spec.loader.exec_module(wb)
    res = {}
    mp.mp.dps = 60; nodes = gl_nodes(mp, 300)
    J = 20; de = load(mp, even, J)[1]; wbd = wb._load(even, mp, J)
    dif = mp.mpf(0)
    for x in (3, 5, 10):
        L = level(mp, 0, de, nodes, mp.mpf(x), J); W = wb.level(mp, wbd, nodes, x, J, mp.mpf(1))
        assert sorted(W["Pr"]) == L["ms"]
        for i in range(J):
            dif = max(dif, abs(L["p"][i] - W["c"][i]))
            for j in range(J):
                dif = max(dif, abs(L["G"][i, j] - W["G"][i, j]), abs(L["Ar"][i, j] - W["Ar"][i, j]))
                for m in W["Pr"]: dif = max(dif, abs(L["Pr"][m][i, j] - W["Pr"][m][i, j]))
    res["C1_maxdiff"] = mp.nstr(dif, 3); res["C1"] = bool(dif < mp.mpf(10) ** -50)
    J = 60; de = load(mp, even, J)[1]; do = load(mp, odd, J)[1]
    rec = {json.loads(l)["n"]: json.loads(l) for l in open(wbjsonl)
           if json.loads(l)["J"] == 80 and json.loads(l)["dps"] == 150}
    c2 = []
    for x in (3, 4):
        L = level(mp, 0, de, nodes, mp.mpf(x), J)
        A0 = L["Ar"].copy()
        for M in L["Pr"].values(): A0 += M
        lam = wb.cmin(mp, A0, L["G"], L["p"])[0]; ref = mp.mpf(rec[x - 1]["lam_m"])
        c2.append((x, mp.nstr(lam, 10), mp.nstr(ref, 10), float(abs(lam - ref) / ref)))
    res["C2"] = c2; res["C2_pass"] = all(t[3] < 1e-3 for t in c2)
    def eig(M, G):
        Lc = mp.cholesky(G); Li = mp.inverse(Lc); B = Li * M * Li.T
        return sorted(mp.eigsy((B + B.T) / 2, eigvals_only=True))
    c3 = []
    for x, bnd in ((2, Fraction(15267, 312500)), (3, Fraction(1, 200000))):
        L = level(mp, 1, do, nodes, mp.mpf(x), J)
        A = L["Ar"].copy()
        for M in L["Pr"].values(): A += M
        A += -2 * (L["p"] * L["p"].T)
        b = eig(A, L["G"])[0]; c3.append((x, mp.nstr(b, 8), float(bnd), bool(b >= mp.mpf(bnd.numerator) / bnd.denominator)))
    res["C3"] = c3; res["C3_pass"] = all(t[3] for t in c3)
    c4 = mp.inf
    for par, d in ((0, de), (1, do)):
        for x in (10, 36):
            L = level(mp, par, d, nodes, mp.mpf(x), J)
            for m in L["ms"]: c4 = min(c4, eig(L["D"][m] + L["Pr"][m], L["G"])[0])
    res["C4_min"] = mp.nstr(c4, 3); res["C4_pass"] = bool(c4 >= -mp.mpf(10) ** -45)
    json.dump(res, open(outp, "w"), indent=1); print(json.dumps(res, indent=1))

# ---------------------------------------------------------------- report and the registered rule
def stage_report(runp, kapp, thrp, ctlp, md, resp):
    rows = [json.loads(l) for l in open(runp)]
    K = [json.loads(l) for l in open(kapp)]; T = [json.loads(l) for l in open(thrp)]; C = json.load(open(ctlp))
    fx = lambda s: float(Fraction(s))
    R = {(r["x"], r["parity"], r["J"], r["dps"]): r for r in rows}
    xs = sorted({r["x"] for r in rows}, key=fx)
    Js = sorted({r["J"] for r in rows}); Dp = sorted({r["dps"] for r in rows})
    Jh, Jl, Dh, Dl = Js[-1], Js[-2], Dp[-1], Dp[0]                    # registered: 60, 40, 60 digits, 40 digits
    hi = lambda x, p: R[(x, p, Jh, Dh)]; lo = lambda x, p: R[(x, p, Jl, Dh)]; d40 = lambda x, p: R[(x, p, Jl, Dl)]
    KJ = sorted({k["J"] for k in K}); KJh, KJl = KJ[-1], KJ[-2]
    def res_(x, p, k): return abs(hi(x, p)[k] - lo(x, p)[k]) <= 1e-3
    C5 = max(abs(lo(x, p)[k] - d40(x, p)[k]) for x in xs for p in (0, 1)
             for k in ("botR", "botR_perp", "R_pole", "delta_joint", "botS", "botAr_perp", "S_pole"))
    ctrl = C["C1"] and C["C2_pass"] and C["C3_pass"] and C["C4_pass"] and C5 < 1e-12
    out = {"controls": {"C1": C["C1"], "C2": C["C2_pass"], "C3": C["C3_pass"], "C4": C["C4_pass"], "C5_maxdiff": C5,
                        "all": ctrl}}
    H1 = all(res_("5/2", p, "botR_perp") and hi("5/2", p)["botR_perp"] > 1e-3 for p in (0, 1))
    big = [x for x in xs if fx(x) >= 4]
    rho = {(x, p): -hi(x, p)["botR_perp"] / hi(x, p)["sqrtx"] for x in big for p in (0, 1)}
    occ = {(x, p): -hi(x, p)["botR_perp"] / hi(x, p)["psi_half"] for x in big for p in (0, 1)}
    resolved = [(x, p) for x in big for p in (0, 1) if res_(x, p, "botR_perp")]
    H2 = all(1.6 <= rho[k] <= 2.0 for k in resolved)
    H2p = all(0.8 <= occ[k] <= 1.0 for k in resolved)
    H3a = all(hi(x, 0)["delta_sum"] >= 0.9 * hi(x, 0)["psi_half"] for x in big)
    H3b = all(hi(x, p)["RE_perp"] < -1e-3 and hi(x, p)["RJ_perp"] < -1e-3 for x in xs if fx(x) >= 3 for p in (0, 1))
    H3 = H3a and H3b
    H4 = all(hi(x, 1)["R_pole"] < -1e-3 and hi(x, 1)["RJ_pole"] < -1e-3 for x in xs)
    kr = {(k["x"], k["J"]): k for k in K}
    H5rows = []
    for x in sorted({k["x"] for k in K}, key=fx):
        a, b = kr.get((x, KJh)), kr.get((x, KJl))
        if not a or not b or a["two_minus_kmin"] is None or a["kmax_minus_two"] is None: H5rows.append((x, None)); continue
        dm, dM = float(a["two_minus_kmin"]), float(a["kmax_minus_two"])
        rv = (abs(dm - float(b["two_minus_kmin"])) <= 0.1 * abs(dm)) and (abs(dM - float(b["kmax_minus_two"])) <= 0.1 * abs(dM))
        ok = dm >= 0 and dM >= 0 and (fx(x) < 4 or (dm < 1e-6 and dM < 1e-6))
        H5rows.append((x, {"resolved": rv, "holds": ok, "2-kmin": dm, "kmax-2": dM}))
    H5 = all(r[1]["holds"] for r in H5rows if r[1] and r[1]["resolved"])
    if not ctrl: verdict = "INCONCLUSIVE"
    elif H3 and not H2: verdict = "NEG"
    elif H2 and not H3: verdict = "POS"
    else: verdict = "MIXED"
    out.update(verdict=verdict, H1=H1, H2=H2, H2prime=H2p, H3=H3, H3a=H3a, H3b=H3b, H4=H4, H5=H5,
               rho={f"{k[0]}|{k[1]}": v for k, v in rho.items()}, occ={f"{k[0]}|{k[1]}": v for k, v in occ.items()},
               unresolved=[f"{x}|{p}" for x in big for p in (0, 1) if (x, p) not in resolved], H5rows=H5rows, thresh=T)
    json.dump(out, open(resp, "w"), indent=1)
    L = [f"VERDICT-RULE: {verdict}", "", f"controls: {out['controls']}", f"H1 {H1}  H2 {H2}  H2' {H2p}  H3 {H3} (a {H3a}, b {H3b})  H4 {H4}  H5 {H5}", ""]
    L += ["## A. Additive: R = A − Σ d_n†d_n (J = 60, 60 digits; [|J60 − J40|])", "",
          "| x | √x | ψ½(x) | sector | bottom(A) | bottom(R) | neg. dirs of R | R⊥ (off pole) | −R⊥/√x | −R⊥/ψ½ | R on pole rep. | pole frac | edge frac | occupancy |",
          "|---|---|---|---|---|---|---|---|---|---|---|---|---|---|"]
    for x in xs:
        for p in (0, 1):
            r = hi(x, p); dd = lambda k: abs(r[k] - lo(x, p)[k])
            L.append(f"| {x} | {r['sqrtx']:.3f} | {r['psi_half']:.3f} | {'even' if p == 0 else 'odd'} | {r['botA']:+.1e} | "
                     f"{r['botR']:+.4f} [{dd('botR'):.0e}] | {r['nneg_R']} | {r['botR_perp']:+.4f} [{dd('botR_perp'):.0e}] | "
                     f"{-r['botR_perp']/r['sqrtx']:.3f} | {-r['botR_perp']/r['psi_half'] if r['psi_half'] else float('nan'):.3f} | "
                     f"{r['R_pole']:+.4f} [{dd('R_pole'):.0e}] | {r['pole_frac']:.2f} | {r['edge_frac']:.2f} | {r['occ_of_bottom']:.3f} |")
    L += ["", "## B. Whole Euler factor (J = 60, 60 digits)", "",
          "| x | sector | ψ½ | natural Σ 2log p/(√p−1) | Σ δ_p | δ_P | R_E⊥ | R_J⊥ | R_J bottom | R_E pole | R_J pole |",
          "|---|---|---|---|---|---|---|---|---|---|---|"]
    for x in xs:
        for p in (0, 1):
            r = hi(x, p)
            L.append(f"| {x} | {'even' if p == 0 else 'odd'} | {r['psi_half']:.3f} | {r['euler_nat']:.3f} | {r['delta_sum']:.3f} | "
                     f"{r['delta_joint']:.3f} | {r['RE_perp']:+.3f} | {r['RJ_perp']:+.3f} | {r['RJ_bot']:+.3f} | {r['RE_pole']:+.3f} | {r['RJ_pole']:+.3f} |")
    L += ["", "## C. Photon weight of a completion (80 digits)", "",
          "| x | J | κ_min | κ_max | 2 − κ_min | κ_max − 2 | full even bottom | full odd bottom |", "|---|---|---|---|---|---|---|---|"]
    for k in sorted(K, key=lambda k: (fx(k["x"]), k["J"])):
        L.append(f"| {k['x']} | {k['J']} | {k['kappa_min']} | {k['kappa_max']} | {k['two_minus_kmin']} | {k['kmax_minus_two']} | "
                 f"{k['full_even_bottom']} | {k['full_odd_bottom']} |")
    L += ["", "## D. One-prime threshold", ""] + [f"- {json.dumps(t)}" for t in T]
    open(md, "w").write("\n".join(L) + "\n"); print("\n".join(L))

if __name__ == "__main__":
    c = sys.argv[1]; a = sys.argv[2:]
    if c == "polys": stage_polys(int(a[0]), int(a[1]), a[2])
    elif c == "run": stage_run(a[0], a[1], a[2], [int(t) for t in a[3].split(",")], a[4].split(","), int(a[5]))
    elif c == "kappa": stage_kappa(a[0], a[1], a[2], [int(t) for t in a[3].split(",")], a[4].split(","), int(a[5]))
    elif c == "thresh": stage_thresh(a[0], a[1], a[2], int(a[3]), int(a[4]))
    elif c == "offpole": stage_offpole(a[0], a[1], a[2], [int(t) for t in a[3].split(",")], a[4].split(","), int(a[5]))
    elif c == "control": stage_control(a[0], a[1], a[2], a[3])
    elif c == "report": stage_report(*a[:6])
