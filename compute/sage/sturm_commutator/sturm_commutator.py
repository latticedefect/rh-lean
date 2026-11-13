"""sturm_commutator (registered: compute/receipts/2026-11-12_sturm_commutator/proposal.md, commit 5963df33; amendment c6953f62).
Does the door's Weil form (door_ground_states' F_even = M + 2cc^T, F_odd = M - 2ss^T) nearly commute with the prolate operator
P_c = -d/dw((a^2 - w^2) d/dw) + (c/a)^2 w^2 on [-a, a], c fitted per level?  Relative commutator on the leading Legendre block,
against a spectrum-kept random control R and a scrambled-comb control S; overlaps of the low eigenvectors with P_c's.

Uses unchanged (read end to end): door_ground_states' load, level_par, eig_low (the form is rebuilt with them; form_M's body is
repeated below as `forms` so that the archimedean part and the comb are also available separately, in the same order of
additions); widen_budget's gl_nodes, legendre_vals, mangoldt; dedekind_gaussian's arch_chi_mats, chi4. The comb matrix of a list
of positions (`comb_mat`) repeats level_par's prime loop (control C5 checks it against level_par at the true positions).

Usage (repository root, `sage -python`):
  sturm_commutator.py run <cache_even> <cache_odd> <door ladder.jsonl> <out.jsonl> <J> <dps> <N> <rung> <x,..>   one row per x
  sturm_commutator.py checks <out.json>                                     C3 (band-limiting pair), C4 (pro_cv)
  sturm_commutator.py analyze <out.jsonl> <conv.jsonl> <checks.json> <prolate.json> <receipt dir>
"""
import sys, os, json, time
from multiprocessing import get_context
import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
for d in ('door_ground_states', 'widen_budget', 'dedekind_gaussian', 'breathing_ladder'):
    sys.path.insert(0, os.path.join(HERE, '..', d))
import door_ground_states as dgs
import widen_budget as wb
import dedekind_gaussian as dg

NPROC = 4
NLOW = 4
GAMMA1 = {1: 14.134725141734695, 2: 6.020948904697597}
BREG = 16
CMAX, CSTEP = 40.0, 0.05
NR, NS = 4, 3
CGRID = np.round(np.arange(0.0, CMAX + CSTEP / 2, CSTEP), 10)
CCOARSE = np.round(np.arange(0.0, CMAX + 0.25, 0.5), 10)
C5_LEVELS = {1: "3.0000", 2: "10.000"}

# ---------------------------------------------------------------- the prolate operator in the orthonormal Legendre basis
def ns(J, p):
    return np.array([2 * i + p for i in range(J)], dtype=float)

def prolate_parts(J, p):
    """(diag n(n+1), U = compression of u^2) on e_n, n = 2i + p."""
    n = ns(J, p)
    Ld = np.diag(n * (n + 1))
    U = np.diag((2 * n * n + 2 * n - 1) / ((2 * n - 1) * (2 * n + 3)))
    for i in range(J - 1):
        k = n[i]
        U[i, i + 1] = U[i + 1, i] = (k + 1) * (k + 2) / ((2 * k + 3) * np.sqrt((2 * k + 1) * (2 * k + 5)))
    return Ld, U

def quad(X, Ld, U, B):
    """coefficients of num(s) = ||[X, Ld + sU]_{<B}||^2 and den(s) = ||X_{<B}°||^2 ||(Ld + sU)_{<B}°||^2, s = c^2."""
    A0 = (X @ Ld - Ld @ X)[:B, :B]; A1 = (X @ U - U @ X)[:B, :B]
    I = np.eye(B)
    XB = X[:B, :B]; XB0 = XB - np.trace(XB) / B * I
    L0 = Ld[:B, :B] - np.trace(Ld[:B, :B]) / B * I; U0 = U[:B, :B] - np.trace(U[:B, :B]) / B * I
    return (float(np.sum(A0 * A0)), float(np.sum(A0 * A1)), float(np.sum(A1 * A1)), float(np.sum(XB0 * XB0)),
            float(np.sum(L0 * L0)), float(np.sum(L0 * U0)), float(np.sum(U0 * U0)))

def rho(q, c):
    al, be, ga, nx, de, ep, ze = q
    s = np.asarray(c, dtype=float) ** 2
    num = np.maximum(al + 2 * be * s + ga * s * s, 0.0)
    den = nx * (de + 2 * ep * s + ze * s * s)
    return np.sqrt(num / den)

def fit_min(f):
    """argmin of f on CGRID, refined (bounded) in the neighbouring cells."""
    from scipy.optimize import minimize_scalar
    vals = np.array([f(c) for c in CGRID]); k = int(np.argmin(vals))
    lo, hi = CGRID[max(k - 1, 0)], CGRID[min(k + 1, len(CGRID) - 1)]
    if hi > lo:
        r = minimize_scalar(f, bounds=(lo, hi), method='bounded', options={'xatol': 1e-9})
        if r.fun <= vals[k]: return float(r.x), float(r.fun)
    return float(CGRID[k]), float(vals[k])

def commutator_fit(Xs, parts):
    """Xs = {0: X_even, 1: X_odd} (orthonormal basis). The joint c*, the per-sector minimisers and the rho's."""
    q = {p: {B: quad(Xs[p], parts[p][0], parts[p][1], B) for B in (8, BREG, Xs[p].shape[0] - 1)} for p in (0, 1)}
    f = lambda c: float(rho(q[0][BREG], c) ** 2 + rho(q[1][BREG], c) ** 2)
    cs, _ = fit_min(f)
    per = {p: fit_min(lambda c, p=p: float(rho(q[p][BREG], c)))[0] for p in (0, 1)}
    out = {"c_star": cs, "c_sector": [per[0], per[1]]}
    for p, sec in ((0, "even"), (1, "odd")):
        Bs = sorted(q[p])
        out[sec] = {f"rho{B if B in (8, BREG) else 'J1'}": float(rho(q[p][B], cs)) for B in Bs}
        out[sec]["rho16_at0"] = float(rho(q[p][BREG], 0.0))
        out[sec]["rho16_coarse"] = [float(t) for t in rho(q[p][BREG], CCOARSE)]
    return out, q

# ---------------------------------------------------------------- overlaps
_PV = {}
def prolate_vecs(parts, p, c, k):
    key = (parts[p][0].shape[0], p, float(c))
    if key not in _PV:
        if len(_PV) > 20000: _PV.clear()
        E, V = np.linalg.eigh(parts[p][0] + c * c * parts[p][1])
        _PV[key] = V[:, :NLOW]
    return _PV[key][:, :k]

def overlaps(phis, parts, c):
    """o_k(c), k < 4, per sector, and sigma_min(Phi_2^T Psi_2)."""
    out = {}
    for p, sec in ((0, "even"), (1, "odd")):
        Psi = prolate_vecs(parts, p, c, NLOW)
        Phi = phis[p]
        o = [float(abs(Phi[:, k] @ Psi[:, k])) for k in range(NLOW)]
        smin = float(np.linalg.svd(Phi[:, :2].T @ Psi[:, :2], compute_uv=False).min())
        out[sec] = {"o": o, "smin2": smin}
    return out

def overlap_fit(phis, parts):
    def f(c):
        s = 0.0
        for p in (0, 1):
            Psi = prolate_vecs(parts, p, c, 2)
            s += (phis[p][:, 0] @ Psi[:, 0]) ** 2 + (phis[p][:, 1] @ Psi[:, 1]) ** 2
        return -float(s)
    co, _ = fit_min(f)
    return co

# ---------------------------------------------------------------- the forms (mpmath)
def comb_items(mp, xs, rung, a, draw=None):
    """[(w, c_m, v_m)] for the comb terms with nonzero weight; positions log m, or U log x (U uniform, seeded) for a draw."""
    x = mp.mpf(xs)
    ms = [m for m in range(2, int(mp.floor(x)) + 1) if wb.mangoldt(m) and m < x]
    rng = None
    if draw is not None:
        rng = np.random.default_rng(rung * 10 ** 7 + int(round(float(xs) * 10 ** 4)) * 10 + draw)
    out = []
    for m in ms:
        w = 1 if rung == 1 else 1 + dg.chi4(m)
        if w == 0: continue
        ell = mp.log(m) if rng is None else mp.mpf(float(rng.uniform())) * mp.log(x)
        out.append((w, mp.log(wb.mangoldt(m)) / mp.sqrt(m), ell / a))
    return out

def comb_mat(mp, data, a, J, items):
    K = 4 * J + 2
    pre = [(w, cm, vm, wb.legendre_vals(mp, vm - 1, K - 1)) for (w, cm, vm) in items]
    Mc = mp.matrix(J, J)
    for i in range(J):
        for j in range(i, J):
            f0, leg = data[(i, j)]
            s = mp.mpf(0)
            for w, cm, vm, Pm in pre:
                Fv = f0 + vm * mp.fsum(leg[k] * Pm[k] for k in range(len(leg)))
                s += w * (-2 * a * cm * Fv)
            Mc[i, j] = Mc[j, i] = s
    return Mc

def forms(mp, data, nodes, xs, J, L, rung):
    """form_M's body: the archimedean part `arch` and M = arch + comb, in form_M's order of additions."""
    G, Ar, Pr = L["G"], L["Ar"], L["Pr"]
    arch = Ar.copy()
    if rung == 2:
        A1, A2 = dg.arch_chi_mats(mp, data, nodes, xs, J, G, Ar)
        arch += A1
    M = arch.copy()
    for m, P in Pr.items():
        w = 1 if rung == 1 else 1 + dg.chi4(m)
        if w: M += w * P
    return arch, M

def tofloat(A):
    return np.array([[float(A[i, j]) for j in range(A.cols)] for i in range(A.rows)])

_DOOR = {}
def door_row(path, rung, xs):
    if path not in _DOOR:
        _DOOR[path] = {(r["rung"], r["x"]): r for r in (json.loads(l) for l in open(path) if l.strip())}
    return _DOOR[path].get((rung, xs))

def haar(rng, J):
    Z = rng.standard_normal((J, J)); Q, R = np.linalg.qr(Z)
    return Q * np.sign(np.diag(R))

def _task(task):
    import mpmath as mp
    ce, co, door, xs, J, dps, N, rung = task
    mp.mp.dps = dps
    t0 = time.time()
    nodes = wb.gl_nodes(mp, N)
    row = {"rung": rung, "x": xs, "J": J, "dps": dps, "N": N}
    a_mp = None
    Ft, St, At, phis, parts, spec = {}, {d: {} for d in range(NS)}, {}, {}, {}, {}
    c1_mu, c1_vec = 0.0, 0.0
    dr = door_row(door, rung, xs) if J == 64 else None
    for p, cache in ((0, ce), (1, co)):
        sec = "even" if p == 0 else "odd"
        data = dgs.load(cache, mp, J)
        L = dgs.level_par(mp, data, nodes, xs, J, p)
        a_mp = L["a"]
        arch, M = forms(mp, data, nodes, xs, J, L, rung)
        c = L["c"]; sign = 2 if p == 0 else -2
        pole = sign * (c * c.T)
        F = M + pole
        vals, vecs = dgs.eig_low(mp, F, L["G"], NLOW)
        row.setdefault("mu", {})[sec] = [mp.nstr(t, 40) for t in vals]
        g = np.array([float(L["G"][i, i]) for i in range(J)])
        Dm = 1 / np.sqrt(g)
        phis[p] = np.array([[float(v[i]) * np.sqrt(g[i]) for i in range(J)] for v in vecs]).T
        Ft[p] = Dm[:, None] * tofloat(F) * Dm[None, :]
        At[p] = Dm[:, None] * tofloat(arch + pole) * Dm[None, :]
        for d in range(NS):
            Mc = comb_mat(mp, data, a_mp, J, comb_items(mp, xs, rung, a_mp, draw=d))
            St[d][p] = Dm[:, None] * tofloat(arch + Mc + pole) * Dm[None, :]
        if xs == C5_LEVELS.get(rung) and J == 64:
            Mt = comb_mat(mp, data, a_mp, J, comb_items(mp, xs, rung, a_mp))
            Dif = (M - arch) - Mt
            sc = max(abs(Mt[i, j]) for i in range(J) for j in range(J))
            row.setdefault("C5", {})[sec] = float(max(abs(Dif[i, j]) for i in range(J) for j in range(J)) / sc) if sc else 0.0
        parts[p] = prolate_parts(J, p)
        spec[p] = np.linalg.eigvalsh((Ft[p] + Ft[p].T) / 2)
        if dr is not None:
            for k in range(NLOW):
                s0 = mp.mpf(dr[sec]["mu"][k])
                c1_mu = max(c1_mu, float(abs(vals[k] - s0) / abs(s0)))
                sv = np.array(dr[sec]["vec"][k]); mv = np.array([float(t) for t in vecs[k]])
                c1_vec = max(c1_vec, float(min(np.max(np.abs(sv - mv)), np.max(np.abs(sv + mv)))))
    a = float(a_mp)
    row["a"] = a; row["c1"] = a * GAMMA1[rung]
    row["C1"] = {"mu_rel": c1_mu, "vec_abs": c1_vec, "found": dr is not None}
    # F
    fitF, qF = commutator_fit(Ft, parts)
    for p, sec in ((0, "even"), (1, "odd")):
        fitF[sec]["rho16_at_ag1"] = float(rho(qF[p][BREG], row["c1"]))
    row["F"] = fitF
    co_ = overlap_fit(phis, parts)
    row["F"]["c_o"] = co_
    row["F"]["ov_co"] = overlaps(phis, parts, co_)
    row["F"]["ov_cstar"] = overlaps(phis, parts, fitF["c_star"])
    row["F"]["ov_ag1"] = overlaps(phis, parts, row["c1"])
    # A
    fitA, _ = commutator_fit(At, parts)
    phA = {p: np.linalg.eigh((At[p] + At[p].T) / 2)[1][:, :NLOW] for p in (0, 1)}
    fitA["c_o"] = overlap_fit(phA, parts); fitA["ov_co"] = overlaps(phA, parts, fitA["c_o"])
    row["A"] = fitA
    # S
    row["S"] = []
    for d in range(NS):
        fS, _ = commutator_fit(St[d], parts)
        phS = {p: np.linalg.eigh((St[d][p] + St[d][p].T) / 2)[1][:, :NLOW] for p in (0, 1)}
        fS["c_o"] = overlap_fit(phS, parts); fS["ov_co"] = overlaps(phS, parts, fS["c_o"])
        fS["low_eigs"] = {sec: [float(t) for t in np.linalg.eigvalsh((St[d][p] + St[d][p].T) / 2)[:NLOW]]
                          for p, sec in ((0, "even"), (1, "odd"))}
        for k in ("even", "odd"): fS[k].pop("rho16_coarse")
        row["S"].append(fS)
    # R
    row["R"] = []
    for d in range(NR):
        Rt = {}
        for p in (0, 1):
            rng = np.random.default_rng(rung * 10 ** 7 + int(round(float(xs) * 10 ** 4)) * 10 + d + 100 * p + 5000)
            Q = haar(rng, J)
            Rt[p] = (Q * spec[p][None, :]) @ Q.T
        fR, _ = commutator_fit(Rt, parts)
        for k in ("even", "odd"): fR[k].pop("rho16_coarse")
        row["R"].append(fR)
    row["wall_s"] = round(time.time() - t0, 1)
    return row

def stage_run(ce, co, door, out, J, dps, N, rung, xs):
    done = set()
    if os.path.exists(out):
        done = {(r["rung"], r["x"], r["J"]) for r in (json.loads(l) for l in open(out) if l.strip())}
    xs = [x for x in xs if (rung, x, J) not in done]
    xs.sort(key=lambda t: -float(t))
    tasks = [(ce, co, door, x, J, dps, N, rung) for x in xs]
    t0 = time.time()
    if not tasks: print("nothing to do", flush=True); return
    with get_context('spawn').Pool(min(NPROC, len(tasks))) as pool, open(out, "a") as f:
        for k, r in enumerate(pool.imap_unordered(_task, tasks, chunksize=1)):
            f.write(json.dumps(r) + "\n"); f.flush()
            print(f"rung {rung} x={r['x']} J={J}: c* {r['F']['c_star']:.3f} (a g1 {r['c1']:.3f}) rho16 F "
                  f"{r['F']['even']['rho16']:.3e}/{r['F']['odd']['rho16']:.3e} S {r['S'][0]['even']['rho16']:.3e} "
                  f"R {r['R'][0]['even']['rho16']:.3e}; o {r['F']['ov_co']['even']['o'][:2]} c_o {r['F']['c_o']:.3f} "
                  f"({r['wall_s']}s; {k + 1}/{len(tasks)}, {time.time() - t0:.0f}s)", flush=True)

# ---------------------------------------------------------------- checks C3, C4
def band_matrix(a, Om, J, p, nq=300):
    from numpy.polynomial import legendre as Lg
    from scipy.special import spherical_jn
    t, w = Lg.leggauss(nq); tau = Om * t; wt = Om * w
    n = ns(J, p).astype(int)
    Jm = np.array([spherical_jn(k, a * tau) for k in n])           # (J, nq)
    I = (Jm * wt[None, :]) @ Jm.T
    sgn = np.array([[1.0 - 2.0 * ((int(n[i] - n[j]) // 2) % 2) for j in range(J)] for i in range(J)])
    nrm = np.sqrt((2 * n + 1)[:, None] * (2 * n + 1)[None, :])
    return (1 / (2 * np.pi)) * 2 * a * nrm * sgn * I

def stage_checks(out):
    from scipy.special import pro_cv
    res = {"C3": [], "C4": 0.0}
    for rung, xs in ((1, 3.0), (2, 10.0)):
        a = np.log(xs) / 2; Om = GAMMA1[rung]; J = 64
        parts = {p: prolate_parts(J, p) for p in (0, 1)}
        Bs = {p: band_matrix(a, Om, J, p) for p in (0, 1)}
        fit, q = commutator_fit(Bs, parts)
        r = {"rung": rung, "x": xs, "a_g1": a * Om, "c_star": fit["c_star"],
             "c_rel": abs(fit["c_star"] - a * Om) / (a * Om)}
        for p, sec in ((0, "even"), (1, "odd")):
            r[sec] = {"rho16_at_ag1": float(rho(q[p][BREG], a * Om)), "rhoJ1_at_ag1": float(rho(q[p][J - 1], a * Om)),
                      "rho16_at_0": float(rho(q[p][BREG], 0.0))}
        res["C3"].append(r)
    worst = 0.0
    for c in (3.0, 6.0, 9.0):
        for p in (0, 1):
            Ld, U = prolate_parts(64, p)
            E = np.linalg.eigvalsh(Ld + c * c * U)
            for j in range(3):
                n = p + 2 * j
                if n > 5: continue
                worst = max(worst, abs(E[j] - pro_cv(0, n, c)) / abs(pro_cv(0, n, c)))
    res["C4"] = float(worst)
    json.dump(res, open(out, "w"), indent=1)
    print(json.dumps(res, indent=1), flush=True)

# ---------------------------------------------------------------- analysis
def stage_analyze(out, conv, checks, prolate, rdir):
    R = [json.loads(l) for l in open(out) if l.strip()]
    C = [json.loads(l) for l in open(conv) if l.strip()]
    K = json.load(open(checks))
    PH = {(r["rung"], round(r["x"], 6)): r for r in json.load(open(prolate))["rows"] if r["src"] == "J64"}
    ctl, fail = {}, []
    find = lambda S, rung, x: next((r for r in S if r["rung"] == rung and abs(float(r["x"]) - float(x)) < 1e-9), None)
    # C1
    nf = sum(1 for r in R if not r["C1"]["found"])
    c1m = max(r["C1"]["mu_rel"] for r in R); c1v = max(r["C1"]["vec_abs"] for r in R)
    ctl["C1_mu_rel"] = c1m; ctl["C1_vec_abs"] = c1v; ctl["C1_missing"] = nf
    if nf or c1m > 1e-30 or c1v > 1e-10: fail.append(f"C1 mu {c1m:.1e} vec {c1v:.1e} missing {nf}")
    # C2
    c2r, c2o, c2c = 0.0, 0.0, 0.0
    for c in C:
        b = find(R, c["rung"], c["x"])
        if b is None: fail.append(f"C2 missing {c['rung']} {c['x']}"); continue
        for sec in ("even", "odd"):
            c2r = max(c2r, max(abs(u - v) / abs(v) for u, v in zip(c["F"][sec]["rho16_coarse"], b["F"][sec]["rho16_coarse"])))
            for j in range(2):
                c2o = max(c2o, abs(c["F"]["ov_co"][sec]["o"][j] - b["F"]["ov_co"][sec]["o"][j]))
        c2c = max(c2c, abs(c["F"]["c_o"] - b["F"]["c_o"]) / abs(b["F"]["c_o"]))
    ctl["C2_rho16_rel"] = c2r; ctl["C2_o_abs"] = c2o; ctl["C2_co_rel"] = c2c; ctl["C2_levels"] = len(C)
    if c2r > 1e-8: fail.append(f"C2 rho16 {c2r:.1e}")
    if c2o > 1e-3: fail.append(f"C2 o {c2o:.1e}")
    if c2c > 2e-2: fail.append(f"C2 c_o {c2c:.1e}")
    if len(C) < 7: fail.append(f"C2 only {len(C)} levels")
    # C3, C4
    c3r = max(max(r[s]["rho16_at_ag1"], r[s]["rhoJ1_at_ag1"]) for r in K["C3"] for s in ("even", "odd"))
    c3c = max(r["c_rel"] for r in K["C3"])
    ctl["C3_rho"] = c3r; ctl["C3_c_rel"] = c3c; ctl["C4_procv_rel"] = K["C4"]
    if c3r > 1e-8 or c3c > 1e-4: fail.append(f"C3 rho {c3r:.1e} c {c3c:.1e}")
    if K["C4"] > 1e-8: fail.append(f"C4 {K['C4']:.1e}")
    # C5
    c5 = [v for r in R if "C5" in r for v in r["C5"].values()]
    ctl["C5_comb_rel"] = max(c5) if c5 else float("inf")
    if not c5 or len(c5) < 4 or max(c5) > 1e-50: fail.append(f"C5 {ctl['C5_comb_rel']:.1e} ({len(c5)})")
    med = lambda v: float(np.median(v))
    parts = {}
    for rung in (1, 2):
        rows = sorted([r for r in R if r["rung"] == rung], key=lambda r: float(r["x"]))
        Lr = [r for r in rows if r["c1"] >= 4]
        tab = []
        for r in rows:
            e = {"x": float(r["x"]), "c1": r["c1"], "inL": r["c1"] >= 4, "c_star": r["F"]["c_star"], "c_o": r["F"]["c_o"],
                 "c_sector": r["F"]["c_sector"], "c_star_S": med([s["c_star"] for s in r["S"]]),
                 "c_star_R": med([s["c_star"] for s in r["R"]]), "c_star_A": r["A"]["c_star"]}
            for sec in ("even", "odd"):
                e[sec] = {"F16": r["F"][sec]["rho16"], "F8": r["F"][sec]["rho8"], "FJ1": r["F"][sec]["rhoJ1"],
                          "F16_0": r["F"][sec]["rho16_at0"], "F16_ag1": r["F"][sec]["rho16_at_ag1"],
                          "R16": med([s[sec]["rho16"] for s in r["R"]]), "R8": med([s[sec]["rho8"] for s in r["R"]]),
                          "RJ1": med([s[sec]["rhoJ1"] for s in r["R"]]),
                          "S16": med([s[sec]["rho16"] for s in r["S"]]), "S8": med([s[sec]["rho8"] for s in r["S"]]),
                          "SJ1": med([s[sec]["rhoJ1"] for s in r["S"]]),
                          "etaF": r["F"][sec]["rho16"] / r["F"][sec]["rho16_at0"],
                          "etaR": med([s[sec]["rho16"] / s[sec]["rho16_at0"] for s in r["R"]]),
                          "etaS": med([s[sec]["rho16"] / s[sec]["rho16_at0"] for s in r["S"]]),
                          "etaA": r["A"][sec]["rho16"] / r["A"][sec]["rho16_at0"],
                          "A16": r["A"][sec]["rho16"], "A8": r["A"][sec]["rho8"], "AJ1": r["A"][sec]["rhoJ1"],
                          "o": r["F"]["ov_co"][sec]["o"], "smin2": r["F"]["ov_co"][sec]["smin2"],
                          "o_cstar": r["F"]["ov_cstar"][sec]["o"], "o_ag1": r["F"]["ov_ag1"][sec]["o"],
                          "oA": r["A"]["ov_co"][sec]["o"], "oS": [med([s["ov_co"][sec]["o"][k] for s in r["S"]]) for k in range(NLOW)]}
            ph = PH.get((rung, round(float(r["x"]), 6)))
            e["prolate_Omega0"] = ph["scan"]["0"]["best"] if ph else None
            tab.append(e)
        TL = [e for e in tab if e["inL"]]; n = len(TL)
        fr = lambda cond: (sum(1 for e in TL if cond(e)) / n) if n else 0.0
        hc = fr(lambda e: all(e[s]["F16"] <= 0.1 and e[s]["F16"] <= 0.25 * e[s]["R16"] for s in ("even", "odd")))
        rc = {s: fr(lambda e, s=s: e[s]["F16"] > 0.3 or e[s]["F16"] >= 0.5 * e[s]["R16"]) for s in ("even", "odd")}
        hs = fr(lambda e: all(e[s]["F16"] <= 0.5 * e[s]["S16"] for s in ("even", "odd")))
        rs = {s: fr(lambda e, s=s: e[s]["F16"] >= e[s]["S16"]) for s in ("even", "odd")}
        hg = fr(lambda e: all(e[s]["etaF"] <= 0.1 for s in ("even", "odd")))
        rg = {s: fr(lambda e, s=s: e[s]["etaF"] >= 0.5) for s in ("even", "odd")}
        ho = fr(lambda e: all(e[s]["o"][0] >= 0.99 and e[s]["o"][1] >= 0.99 for s in ("even", "odd")))
        ro = fr(lambda e: any(e[s]["o"][0] < 0.9 or e[s]["o"][1] < 0.9 for s in ("even", "odd")))
        parts[rung] = {"n_L": n, "HC_frac": hc, "RC_frac": rc, "HS_frac": hs, "RS_frac": rs, "HO_frac": ho, "RO_frac": ro,
                       "HG_frac": hg, "RG_frac": rg, "HG": hg >= 0.9, "RG": any(v >= 0.5 for v in rg.values()),
                       "HC": hc >= 0.9, "RC": any(v >= 0.5 for v in rc.values()), "HS": hs >= 0.9,
                       "RS": any(v >= 0.5 for v in rs.values()), "HO": ho >= 0.9, "RO": ro >= 0.1, "table": tab}
    def part(h, r):
        if fail: return "inconclusive"
        return "positive" if all(parts[k][h] for k in (1, 2)) else ("negative" if any(parts[k][r] for k in (1, 2)) else "inconclusive")
    vC, vS, vO, vG = part("HC", "RC"), part("HS", "RS"), part("HO", "RO"), part("HG", "RG")
    verdict = f"C {vC}; S {vS}; O {vO}; G {vG}" + (f" (controls failed: {'; '.join(fail)})" if fail else "")
    json.dump({"controls": ctl, "fail": fail, "verdict": verdict, "parts": parts, "checks": K},
              open(os.path.join(rdir, "data", "analysis.json"), "w"), indent=1)
    Lx = [f"# sturm_commutator — results (2026-11-12)", "", f"VERDICT: {verdict}", "",
          "Controls: " + ", ".join(f"{k} {v:.1e}" if isinstance(v, float) else f"{k} {v}" for k, v in ctl.items())
          + (" (PASS)" if not fail else " (FAIL)"), "",
          "| rung | levels in L | HC frac | RC frac (even, odd) | HS frac | RS frac (even, odd) | HO frac | RO frac | HG frac | RG frac (even, odd) |",
          "|---|---|---|---|---|---|---|---|---|---|"]
    for rung in (1, 2):
        P = parts[rung]
        Lx.append(f"| {rung} | {P['n_L']} | {P['HC_frac']:.3f} | {P['RC_frac']['even']:.3f}, {P['RC_frac']['odd']:.3f} | "
                  f"{P['HS_frac']:.3f} | {P['RS_frac']['even']:.3f}, {P['RS_frac']['odd']:.3f} | {P['HO_frac']:.3f} | "
                  f"{P['RO_frac']:.3f} | {P['HG_frac']:.3f} | {P['RG_frac']['even']:.3f}, {P['RG_frac']['odd']:.3f} |")
    Lx.append("")
    for rung in (1, 2):
        Lx += [f"## Rung {rung} ({'ζ' if rung == 1 else 'ℚ(i)'}): commutators (ρ₁₆ at each form's own c*; R, S medians)", "",
               "| x | aγ₁ | c* | c*/aγ₁ | ρ₁₆ F e/o | ρ₁₆ R e/o | ρ₁₆ S e/o | ρ₁₆ A e/o | ρ₁₆ F(c=0) e/o | ρ₁₆ F(aγ₁) e/o | η F e/o | η R e/o | η S e/o | η A e/o | ρ₈ F e/o | ρ₆₃ F e/o | ρ₆₃ R e/o | ρ₆₃ S e/o |",
               "|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|"]
        for e in parts[rung]["table"]:
            E, O = e["even"], e["odd"]
            f2 = lambda k: f"{E[k]:.3g} / {O[k]:.3g}"
            Lx.append(f"| {e['x']:.4f}{'' if e['inL'] else ' (not in L)'} | {e['c1']:.3f} | {e['c_star']:.3f} | "
                      f"{e['c_star'] / e['c1']:.3f} | {f2('F16')} | {f2('R16')} | {f2('S16')} | {f2('A16')} | {f2('F16_0')} | "
                      f"{f2('F16_ag1')} | {f2('etaF')} | {f2('etaR')} | {f2('etaS')} | {f2('etaA')} | {f2('F8')} | {f2('FJ1')} | {f2('RJ1')} | {f2('SJ1')} |")
        Lx += ["", f"## Rung {rung}: overlaps and bands", "",
               "| x | c_o | c_o/aγ₁ | c*/aγ₁ | per-sector c* e/o (/aγ₁) | prolate_harmonics Ω*₀/γ₁ | o₀ o₁ o₂ o₃ even | o₀ o₁ o₂ o₃ odd | σ_min e/o | o₀ o₁ at aγ₁ e/o | o₀ o₁ A e/o | o₀ o₁ S e/o |",
               "|---|---|---|---|---|---|---|---|---|---|---|---|"]
        for e in parts[rung]["table"]:
            E, O = e["even"], e["odd"]
            g4 = lambda v: " ".join(f"{t:.4f}" for t in v)
            pom = f"{e['prolate_Omega0']:.2f}" if e["prolate_Omega0"] is not None else "—"
            Lx.append(f"| {e['x']:.4f}{'' if e['inL'] else ' (not in L)'} | {e['c_o']:.3f} | {e['c_o'] / e['c1']:.3f} | "
                      f"{e['c_star'] / e['c1']:.3f} | {e['c_sector'][0] / e['c1']:.3f} / {e['c_sector'][1] / e['c1']:.3f} | {pom} | "
                      f"{g4(E['o'])} | {g4(O['o'])} | {E['smin2']:.4f} / {O['smin2']:.4f} | {g4(E['o_ag1'][:2])} / {g4(O['o_ag1'][:2])} | "
                      f"{g4(E['oA'][:2])} / {g4(O['oA'][:2])} | {g4(E['oS'][:2])} / {g4(O['oS'][:2])} |")
        Lx.append("")
    Lx += ["## C3 (the band-limiting operator B_γ₁, an exactly commuting pair)", ""]
    for r in K["C3"]:
        Lx.append(f"- rung {r['rung']} x = {r['x']}: c* = {r['c_star']:.6f} against aγ₁ = {r['a_g1']:.6f}; ρ₁₆, ρ₆₃ at aγ₁: even "
                  f"{r['even']['rho16_at_ag1']:.2e}, {r['even']['rhoJ1_at_ag1']:.2e}; odd {r['odd']['rho16_at_ag1']:.2e}, "
                  f"{r['odd']['rhoJ1_at_ag1']:.2e}; ρ₁₆ at c = 0: {r['even']['rho16_at_0']:.3g}, {r['odd']['rho16_at_0']:.3g}")
    open(os.path.join(rdir, "RESULTS.md"), "w").write("\n".join(Lx) + "\n")
    print(f"VERDICT: {verdict}", flush=True)

if __name__ == "__main__":
    cmd = sys.argv[1]
    if cmd == "run":
        stage_run(sys.argv[2], sys.argv[3], sys.argv[4], sys.argv[5], int(sys.argv[6]), int(sys.argv[7]), int(sys.argv[8]),
                  int(sys.argv[9]), sys.argv[10].split(","))
    elif cmd == "checks": stage_checks(sys.argv[2])
    elif cmd == "analyze": stage_analyze(sys.argv[2], sys.argv[3], sys.argv[4], sys.argv[5], sys.argv[6])
