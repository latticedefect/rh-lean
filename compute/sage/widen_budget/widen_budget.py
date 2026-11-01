"""widen_budget (registered: compute/receipts/2026-11-01_widen_budget/proposal.md, commit f5d4d196).
Energy budget of one widening step n -> n+1 of the photon-free (pole-free, M = 0) Weil form on even windows
[-a, a], a = log(x)/2, plain Legendre basis P_{2k}(w/a) (parity_gap's addendum P5 basis, same exact w-space
archimedean term).

Archimedean part (parity_gap): with f = g * g (autocorrelation; f(a v) = a F(v), F a polynomial on [0, 2]),
  (1/pi) int_0^inf |ghat|^2 (Re psi(1/4+it/2) - log pi) dt
     = -(gamma + log pi + log(1 - e^{-4a})) f(0) + 2 int_0^{2a} (f(0) e^{-2y} - e^{-y/2} f(y)) / (1 - e^{-2y}) dy,
primes: -2 sum_{m < x} Lambda(m) m^{-1/2} f(log m)  (the m = x term is 0: F(2) = 0 exactly, checked in `polys`).
F_ij(v) = int_{-1}^{1-v} P_{2i}(u) P_{2j}(u+v) du = F_ij(0) + v q_ij(v); q_ij is stored (exactly, over QQ) as a
Legendre series in s = v - 1 (no monomial cancellation; this is the one change from parity_gap's cache).

Usage (from the repository root, `sage -python`):
  widen_budget.py polys <JMAX> <cache.json>                         exact autocorrelation data (Sage, parallel)
  widen_budget.py run <cache.json> <out.jsonl> <J,..> <dps,..> <N> <comb> [n,..]   one row per (n, J, dps)
  widen_budget.py report <out.jsonl> <control.jsonl> <tables.md>   tables, candidates, registered verdict rule
"""
import sys, os, json, time
from fractions import Fraction
from multiprocessing import get_context

NGRID = list(range(2, 41))          # widening steps n -> n+1, levels 2 .. 41
NPROC = 14

# ---------------------------------------------------------------- stage 1: exact autocorrelation data (Sage)
_S = {}
def _sage_init(jmax):
    from sage.all import QQ, PolynomialRing
    R = PolynomialRing(QQ, 'u'); u = R.gen()
    B = PolynomialRing(QQ, ['U', 'V']); U, V = B.gens()
    T = PolynomialRing(QQ, 's'); s = T.gen()
    P = [R(1), u]
    for n in range(2, 4 * jmax + 4): P.append(((2 * n - 1) * u * P[-1] - (n - 1) * P[-2]) / n)
    PT = [p(s) for p in P]
    _S.update(U=U, V=V, T=T, s=s, P=P, PT=PT)

def _pair(task):
    jmax, i, j = task
    if not _S: _sage_init(jmax)
    U, V, T, s, P, PT = _S['U'], _S['V'], _S['T'], _S['s'], _S['P'], _S['PT']
    h = P[2 * i](U) * P[2 * j](U + V)
    H = h.integral(U)
    r = H.subs(U=1 - V) - H.subs(U=-1)
    F = r.univariate_polynomial()(s) if r != 0 else T(0)    # F(v), variable named s here but meaning v
    f0 = F(0)
    q = (F - f0) // s
    assert q * s + f0 == F
    assert F(2) == 0                                          # endpoint: autocorrelation vanishes at 2a (exact)
    qc = q(s + 1)                                             # q as a polynomial in s = v - 1
    leg = [0] * (qc.degree() + 1) if qc != 0 else [0]
    rem = qc
    while rem != 0:                                           # exact Legendre series of qc
        d = rem.degree(); c = rem.leading_coefficient() / PT[d].leading_coefficient()
        leg[d] = c; rem = rem - c * PT[d]
    assert sum(c * PT[k] for k, c in enumerate(leg)) == qc
    return (i, j, str(f0), [str(c) for c in leg])

def stage_polys(jmax, cache):
    tasks = [(jmax, i, j) for i in range(jmax) for j in range(i, jmax)]
    tasks.sort(key=lambda t: -(t[1] + t[2]))
    out = {}; t0 = time.time()
    with get_context('spawn').Pool(NPROC) as pool:
        for k, (i, j, f0, leg) in enumerate(pool.imap_unordered(_pair, tasks, chunksize=1)):
            out[f"{i},{j}"] = [f0, leg]
            if k % 200 == 0: print(f"polys {k}/{len(tasks)} {time.time() - t0:.0f}s", flush=True)
    json.dump({"jmax": jmax, "basis": "legendre_even", "repr": "f0 + v * sum leg_k P_k(v-1)", "pairs": out},
              open(cache, "w"))
    print(f"polys done: {len(out)} pairs, {time.time() - t0:.0f}s", flush=True)

# ---------------------------------------------------------------- stage 2: budget (mpmath)
_C = {}
def _load(cache, mp, J):
    key = (mp.mp.dps, J)
    if key not in _C:
        if 'raw' not in _C:
            _C['raw'] = json.load(open(cache))['pairs']
        raw = _C['raw']
        _C[key] = {(i, j): (mp.mpf(Fraction(raw[f"{i},{j}"][0])),
                            [mp.mpf(Fraction(c)) for c in raw[f"{i},{j}"][1]])
                   for i in range(J) for j in range(i, J)}
    return _C[key]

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

def level(mp, data, nodes, xint, J, comb, lit=None):
    """Matrices at the integer level x = xint: G, Arch, {m: Pr_m} for prime powers m < x, the pole vector c.
    `lit`: also return the matrix of the m = lit term (the brief's literal new term; must vanish when lit = x)."""
    x = mp.mpf(xint); a = mp.log(x) / 2
    K = 4 * J + 2
    mu0 = mp.mpf(0); nu = [mp.mpf(0)] * K
    for s, w in nodes:
        vv = s + 1; den = -mp.expm1(-2 * a * vv)
        mu0 += w * (mp.expm1(-2 * a * vv) - mp.expm1(-a * vv / 2)) / den
        k1 = w * mp.exp(-a * vv / 2) * vv / den
        Pk = legendre_vals(mp, s, K - 1)
        for k in range(K): nu[k] += k1 * Pk[k]
    mu0 *= 2 * a; nu = [-2 * a * t for t in nu]
    C0 = -(mp.euler + mp.log(mp.pi) + mp.log(-mp.expm1(-4 * a)))
    ms = [m for m in range(2, xint) if mangoldt(m)]
    if lit is not None and lit not in ms: ms_eval = ms + [lit]
    else: ms_eval = ms
    pv = {}
    for m in ms_eval:
        vm = mp.log(m) / a
        pv[m] = (comb * mp.log(mangoldt(m)) / mp.sqrt(m), vm, legendre_vals(mp, vm - 1, K - 1))
    G = mp.matrix(J, J); Ar = mp.matrix(J, J); Pr = {m: mp.matrix(J, J) for m in ms_eval}
    for i in range(J):
        for j in range(i, J):
            f0, leg = data[(i, j)]
            G[i, j] = G[j, i] = a * f0
            arch = f0 * (mu0 + C0) + mp.fsum(leg[k] * nu[k] for k in range(len(leg)))
            Ar[i, j] = Ar[j, i] = a * arch
            for m in ms_eval:
                cm, vm, Pm = pv[m]
                Fv = f0 + vm * mp.fsum(leg[k] * Pm[k] for k in range(len(leg)))
                Pr[m][i, j] = Pr[m][j, i] = -2 * a * cm * Fv
    c = [mp.mpf(0)] * J
    for u, w in nodes:
        P = legendre_vals(mp, u, 2 * J); h = mp.cosh(a * u / 2)
        for i in range(J): c[i] += w * P[2 * i] * h
    c = mp.matrix([a * t for t in c])
    litM = Pr.pop(lit) if (lit is not None and lit not in ms) else None
    return {"a": a, "G": G, "Ar": Ar, "Pr": Pr, "c": c, "lit": litM}

def msum(mp, J, mats):
    S = mp.matrix(J, J)
    for M in mats: S += M
    return S

def qf(u, M, v):
    return (u.T * M * v)[0]

def cmin(mp, M, G, c, vec=False):
    """min of v^T M v / v^T G v on {c^T v = 0}: eigenvalues (ascending) and, if vec, the minimiser (v^T G v = 1)."""
    J = M.rows
    L = mp.cholesky(G); Li = mp.inverse(L)
    B = Li * M * Li.T; B = (B + B.T) / 2
    b = Li * c; nb2 = mp.fsum(b[i] ** 2 for i in range(J))
    hv = b.copy(); hv[0] += mp.sign(b[0]) * mp.sqrt(nb2)
    H = mp.eye(J) - 2 * (hv * hv.T) / mp.fsum(hv[i] ** 2 for i in range(J))
    C = H * B * H
    Cs = mp.matrix(J - 1, J - 1)
    for i in range(1, J):
        for j in range(1, J): Cs[i - 1, j - 1] = C[i, j]
    Cs = (Cs + Cs.T) / 2
    if not vec:
        return sorted(mp.eigsy(Cs, eigvals_only=True))
    E, Q = mp.eigsy(Cs)
    order = sorted(range(J - 1), key=lambda k: E[k])
    y = mp.matrix(J, 1)
    for i in range(1, J): y[i] = Q[i - 1, order[0]]
    v = Li.T * (H * y)
    return [E[k] for k in order], v

def a0_spec(mp, A0, G, c):
    J = A0.rows
    L = mp.cholesky(G); Li = mp.inverse(L)
    B = Li * A0 * Li.T; B = (B + B.T) / 2
    mu = sorted(mp.eigsy(B, eigvals_only=True))
    R = (c.T * mp.lu_solve(A0, c))[0]
    return mu, R

def _task(task):
    import mpmath
    mp = mpmath
    cache, n, J, dps, N, comb = task
    mp.mp.dps = dps
    t0 = time.time()
    data = _load(cache, mp, J)
    nodes = gl_nodes(mp, N)
    combm = mp.mpf(Fraction(comb))
    Ln = level(mp, data, nodes, n, J, combm)
    Lm = level(mp, data, nodes, n + 1, J, combm, lit=n + 1)
    nf = lambda t: mp.nstr(t, 30)
    res = {"n": n, "J": J, "dps": dps, "N": N, "comb": comb, "new_is_pp": bool(mangoldt(n))}
    A0n = Ln["Ar"] + msum(mp, J, Ln["Pr"].values())
    A0m = Lm["Ar"] + msum(mp, J, Lm["Pr"].values())
    # 1. lambda at both levels
    En = cmin(mp, A0n, Ln["G"], Ln["c"])
    Em, v = cmin(mp, A0m, Lm["G"], Lm["c"], vec=True)
    lam_n, lam_m = En[0], Em[0]
    res.update(lam_n=nf(lam_n), lam_n1=nf(En[1]), lam_m=nf(lam_m), lam_m1=nf(Em[1]))
    # 2. budget of g0 (level n+1 minimiser)
    old_m = msum(mp, J, [M for m, M in Lm["Pr"].items() if m < n])
    new_m = Lm["Pr"].get(n)
    E_arch = qf(v, Lm["Ar"], v); E_old = qf(v, old_m, v)
    E_new = qf(v, new_m, v) if new_m is not None else mp.mpf(0)
    E_lit = qf(v, Lm["lit"], v)
    norm = qf(v, Lm["G"], v); cpole = (Lm["c"].T * v)[0]
    # projection Pi_n: level n+1 coefficients -> level n coefficients in V_n (L2-best)
    an, am = Ln["a"], Lm["a"]
    X = mp.matrix(J, J)
    for u, w in nodes:
        Pu = legendre_vals(mp, u, 2 * J); Pv = legendre_vals(mp, u * an / am, 2 * J)
        for i in range(J):
            wi = w * Pu[2 * i]
            for k in range(J): X[i, k] += wi * Pv[2 * k]
    X = an * X
    Gn = Ln["G"]; cn = Ln["c"]
    Gi = mp.inverse(Gn)
    Gic = Gi * cn; den = (cn.T * Gic)[0]
    GiX = Gi * X
    corr = Gic * (cn.T * GiX) / den
    Pm = GiX - corr
    hcoef = Pm * v
    old_n = msum(mp, J, list(Ln["Pr"].values()))       # level n: all m < n
    Arch_h = qf(hcoef, Ln["Ar"], hcoef); Old_h = qf(hcoef, old_n, hcoef); Wn_h = qf(hcoef, A0n, hcoef)
    h2 = qf(hcoef, Gn, hcoef); hpole = (cn.T * hcoef)[0]
    d_arch = E_arch - Arch_h; d_old = E_old - Old_h
    ident = lam_m - (Wn_h + d_arch + d_old + E_new)
    res.update(E_arch=nf(E_arch), E_old=nf(E_old), E_new=nf(E_new), E_lit=nf(E_lit), g0_norm=nf(norm),
               g0_pole=nf(cpole), split_resid=nf(lam_m - (E_arch + E_old + E_new)),
               h_norm2=nf(h2), h_pole=nf(hpole), Arch_h=nf(Arch_h), Old_h=nf(Old_h), Wn_h=nf(Wn_h),
               d_arch=nf(d_arch), d_old=nf(d_old), identity_resid=nf(ident),
               rho=nf(-E_new / d_arch) if new_m is not None else None,
               kappa=nf(max(mp.mpf(0), -E_new) / lam_n) if new_m is not None else None,
               cancel=nf(abs(lam_m) / max(abs(d_arch), abs(d_old), abs(E_new))))
    # K2, K3
    D = A0m - Pm.T * A0n * Pm; D = (D + D.T) / 2
    K3 = A0m - Pm.T * (A0n - lam_n * Gn) * Pm; K3 = (K3 + K3.T) / 2
    eD = cmin(mp, D, Lm["G"], Lm["c"]); e3 = cmin(mp, K3, Lm["G"], Lm["c"])
    res.update(K2_min=nf(eD[0]), K2_max=nf(eD[-1]), K3_min=nf(e3[0]))
    # 3. resolvent and A0 spectra at both levels
    for tag, A0, L in (("n", A0n, Ln), ("m", A0m, Lm)):
        mu, R = a0_spec(mp, A0, L["G"], L["c"])
        res.update({f"mu0_{tag}": nf(mu[0]), f"mu1_{tag}": nf(mu[1]), f"nneg_{tag}": sum(1 for t in mu if t < 0),
                    f"R_{tag}": nf(R), f"onep2R_{tag}": nf(1 + 2 * R)})
    res["wall_s"] = round(time.time() - t0, 1)
    return res

def stage_run(cache, out, Js, dpss, N, comb, ns):
    tasks = [(cache, n, J, d, N, comb) for d in dpss for J in Js for n in ns]
    tasks.sort(key=lambda t: -(t[2] ** 3 * t[3] * (1 + t[1] / 20)))
    t0 = time.time()
    with get_context('spawn').Pool(NPROC) as pool, open(out, "a") as f:
        for r in pool.imap_unordered(_task, tasks):
            f.write(json.dumps(r) + "\n"); f.flush()
            print(f"[{time.time() - t0:6.0f}s] n={r['n']:>2} J={r['J']} dps={r['dps']} comb={r['comb']} "
                  f"lam_n {float(r['lam_n']):+.4e} lam_n+1 {float(r['lam_m']):+.4e} E_new {float(r['E_new']):+.3e} "
                  f"d_arch {float(r['d_arch']):+.3e} rho {r['rho'] and float(r['rho'])} K2 {float(r['K2_min']):+.3e} "
                  f"K3 {float(r['K3_min']):+.3e} 1+2R {float(r['onep2R_m']):+.3e} lit {float(r['E_lit']):.1e} "
                  f"({r['wall_s']}s)", flush=True)

# ---------------------------------------------------------------- stage 3: report
TRACK = ["lam_n", "lam_m", "E_arch", "E_old", "E_new", "Wn_h", "h_norm2", "d_arch", "d_old", "rho", "kappa", "K2_min",
         "K3_min", "R_m", "onep2R_m", "mu1_m", "cancel"]

def stage_report(out, ctrl, md):
    import mpmath as mp
    mp.mp.dps = 60
    rows = [json.loads(l) for l in open(out)]
    crow = [json.loads(l) for l in open(ctrl)] if os.path.exists(ctrl) else []
    def get(R, n, J, d):
        c = [r for r in R if r["n"] == n and r["J"] == J and r["dps"] == d]
        return c[-1] if c else None
    Js = sorted({r["J"] for r in rows}); ds = sorted({r["dps"] for r in rows})
    Jhi, Jlo, dhi, dlo = Js[-1], Js[-2], ds[-1], ds[-2]
    F = lambda r, k: mp.mpf(r[k]) if r.get(k) is not None else None
    def stat(n, k):
        H, LJ, LD = get(rows, n, Jhi, dhi), get(rows, n, Jlo, dhi), get(rows, n, Jhi, dlo)
        if not (H and LJ and LD) or H.get(k) is None: return None
        h, lj, ld = F(H, k), F(LJ, k), F(LD, k)
        dis = max(abs(h - lj), abs(h - ld))
        rel = dis / abs(h) if h != 0 else (mp.mpf(0) if dis == 0 else mp.inf)
        return {"v": h, "dis": dis, "rel": rel, "conv": rel < 5e-4, "sign": (abs(h) > 10 * dis)}
    ns = sorted({r["n"] for r in rows if get(rows, r["n"], Jhi, dhi) and get(rows, r["n"], Jlo, dhi)
                 and get(rows, r["n"], Jhi, dlo)})
    f = lambda v, k=4: mp.nstr(v, k) if v is not None else "—"
    T = ["| n | new pp | λ(n) | λ(n+1) | E_arch | E_old | E_new | W_n(h) | ‖h‖² | Δ_arch | Δ_old | ρ_n | κ_n | "
         "λmin K2 | λmin K3 | R(n+1) | 1+2R(n+1) | μ₁(A₀)/λ(n+1) | λ(n+1)/max|Δ| | rel(J) λ(n), λ(n+1) | conv λ(n), λ(n+1) |",
         "|" + "---|" * 21]
    K = {"K1": [], "K2": [], "K3": [], "K4": [], "E1": [], "E3": []}
    ctl = []
    for n in ns:
        S = {k: stat(n, k) for k in TRACK}
        H = get(rows, n, Jhi, dhi)
        v = lambda k: S[k]["v"] if S[k] else None
        cv = lambda k: bool(S[k] and S[k]["conv"])
        sg = lambda k: bool(S[k] and S[k]["sign"])
        relJ = lambda k: abs(F(H, k) - F(get(rows, n, Jlo, dhi), k)) / abs(F(H, k))
        T.append(f"| {n} | {'yes' if H['new_is_pp'] else 'no'} | {f(v('lam_n'))} | {f(v('lam_m'))} | {f(v('E_arch'))} | "
                 f"{f(v('E_old'))} | {f(v('E_new'))} | {f(v('Wn_h'))} | {f(v('h_norm2'))} | {f(v('d_arch'))} | "
                 f"{f(v('d_old'))} | {f(v('rho'))} | {f(v('kappa'))} | {f(v('K2_min'))} | {f(v('K3_min'))} | "
                 f"{f(v('R_m'), 6)} | {f(v('onep2R_m'))} | {f(v('mu1_m') / v('lam_m'), 5)} | {f(v('cancel'))} | "
                 f"{f(relJ('lam_n'), 2)}, {f(relJ('lam_m'), 2)} | {'y' if cv('lam_n') else 'n'}, {'y' if cv('lam_m') else 'n'} |")
        if H["new_is_pp"] and cv("d_arch") and cv("E_new") and cv("rho"):
            ref = (sg("d_arch") and v("d_arch") <= 0) or (v("rho") >= 1 and abs(v("rho") - 1) > 10 * S["rho"]["dis"])
            ok = sg("d_arch") and v("d_arch") > 0 and v("rho") < 1 and abs(v("rho") - 1) > 10 * S["rho"]["dis"]
            K["K1"].append((n, "refuted" if ref else ("holds" if ok else "undecided"), v("rho")))
        for kk, q in (("K2", "K2_min"), ("K3", "K3_min")):
            if cv(q) or sg(q):
                K[kk].append((n, "refuted" if (sg(q) and v(q) < 0) else ("holds" if (sg(q) and v(q) >= 0) else "undecided"), v(q)))
        if cv("R_m") and cv("mu1_m") and cv("lam_m"):
            K["K4"].append((n, "holds" if (v("R_m") <= -0.4 and H["nneg_m"] == 1) else "fails", v("mu1_m") / v("lam_m")))
        if cv("lam_n") and cv("lam_m"):
            K["E1"].append((n, "holds" if v("lam_n") >= v("lam_m") > 0 else "fails", None))
        if n >= 3 and cv("lam_m") and cv("cancel"):
            K["E3"].append((n, "holds" if v("cancel") < 1e-2 else "fails", v("cancel")))
        C = get(crow, n, Jhi, dhi); CL = get(crow, n, Jlo, dhi)
        if C and CL:
            lm, lml = F(C, "lam_m"), F(CL, "lam_m")
            rr = F(C, "rho")
            ctl.append(f"| {n} | {'yes' if C['new_is_pp'] else 'no'} | {f(F(C, 'lam_n'))} | {f(lm)} | {f(lml)} | "
                       f"{f(abs(lm - lml) / abs(lm), 2)} | {f(F(C, 'd_arch'))} | {f(F(C, 'E_new'))} | {f(rr)} | "
                       f"{f(F(C, 'K2_min'))} | {f(F(C, 'K3_min'))} |")
    def summ(k):
        L = K[k]
        return (f"{k}: tested at n = {[t[0] for t in L]}; holds {[t[0] for t in L if t[1] == 'holds']}; "
                f"refuted/fails {[t[0] for t in L if t[1] in ('refuted', 'fails')]}; undecided {[t[0] for t in L if t[1] == 'undecided']}")
    def consec_hold(k):
        L = K[k]
        if not L or any(t[1] != "holds" for t in L): return False
        nn = [t[0] for t in L]
        best = run = 1
        for a, b in zip(nn, nn[1:]):
            run = run + 1 if b == a + 1 else 1; best = max(best, run)
        return best >= 3
    k1_ref = any(t[1] == "refuted" for t in K["K1"])
    k1_clean = K["K1"] and all(t[1] == "holds" for t in K["K1"]) and max(t[2] for t in K["K1"]) <= 0.95
    k23_ref = any(t[1] == "refuted" for t in K["K2"]) and any(t[1] == "refuted" for t in K["K3"])
    if consec_hold("K2") or consec_hold("K3"): verdict = "positive"
    elif k23_ref and (k1_ref or not k1_clean): verdict = "negative"
    else: verdict = "mixed"
    head = [f"VERDICT-RULE: {verdict}",
            f"convergence: J = {Jlo} vs {Jhi} at dps {dhi}; dps {dlo} vs {dhi} at J = {Jhi}; 3 significant digits (rel < 5e-4); "
            f"sign decisions at |value| > 10x the larger disagreement.", ""] + [summ(k) for k in K] + [""]
    detail = []
    for k in K:
        detail.append(f"- {k}: " + "; ".join(f"n={t[0]} {t[1]}" + (f" ({mp.nstr(t[2], 5)})" if t[2] is not None else "") for t in K[k]))
    trend = ["", "λ(n+1) at every J (dps 150): basis convergence trend", "", "| n | " + " | ".join(f"J={J}" for J in Js) + " |",
             "|---|" + "---|" * len(Js)]
    for n in ns:
        trend.append(f"| {n} | " + " | ".join(f(F(get(rows, n, J, dhi), 'lam_m')) if get(rows, n, J, dhi) else "—" for J in Js) + " |")
    checks = []
    for r in rows:   # E_lit is nan when n+1 is not a prime power (log Lambda = log 0; the term is 0 by Lambda = 0)
        lit = mp.mpf(r["E_lit"]); lit = mp.mpf(0) if mp.isnan(lit) else abs(lit)
        checks.append(max(lit, abs(mp.mpf(r["split_resid"])), abs(mp.mpf(r["identity_resid"])),
                          abs(mp.mpf(r["g0_pole"])), abs(mp.mpf(r["h_pole"])), abs(mp.mpf(r["g0_norm"]) - 1)))
    chk = [f"Controls in every zeta row ({len(rows)} rows): max over rows of |E_lit|, split and identity residuals, "
           f"pole moments of g0 and h, |‖g0‖² − 1| = {mp.nstr(max(checks), 3)}."]
    ctab = ["", "Control C (comb ×1.01), J = " + f"{Jhi} vs {Jlo} at dps {dhi}", "",
            "| n | new pp | λ(n) | λ(n+1) | λ(n+1) J" + f"{Jlo}" + " | rel ΔJ | Δ_arch | E_new | ρ_n | λmin K2 | λmin K3 |",
            "|---|---|---|---|---|---|---|---|---|---|---|"] + ctl
    txt = head + chk + [""] + T + ["", "Candidate tests (inputs converged):"] + detail + trend + ctab
    open(md, "w").write("\n".join(txt) + "\n")
    print("\n".join(txt))

if __name__ == "__main__":
    cmd = sys.argv[1]
    if cmd == "polys": stage_polys(int(sys.argv[2]), sys.argv[3])
    elif cmd == "run":
        ns = [int(t) for t in sys.argv[8].split(",")] if len(sys.argv) > 8 else NGRID
        stage_run(sys.argv[2], sys.argv[3], [int(t) for t in sys.argv[4].split(",")],
                  [int(t) for t in sys.argv[5].split(",")], int(sys.argv[6]), sys.argv[7], ns)
    elif cmd == "report": stage_report(sys.argv[2], sys.argv[3], sys.argv[4])
