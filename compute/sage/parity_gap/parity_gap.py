"""parity_gap (registered: compute/receipts/2026-11-01_parity_gap/proposal.md, commit 0935a954).
Even vs odd ground state of zeta's Weil form on windows [-a, a], a = log(x)/2, basis (1-(w/a)^2)^2 P_n(w/a), and the
rank-one decomposition A = A0 + pole (A0 = archimedean + primes; pole = +2|M><M| even, -2|S><S| odd).

Archimedean part in w-space (exact, no t-tail): with f = g * g (autocorrelation, polynomial on [0, 2a] for this basis),
  (1/pi) int_0^inf |ghat|^2 (Re psi(1/4+it/2) - log pi) dt
     = -(gamma + log pi + log(1 - e^{-4a})) f(0) + 2 int_0^{2a} (f(0) e^{-2y} - e^{-y/2} f(y)) / (1 - e^{-2y}) dy,
primes: -2 sum_{n<=x} Lambda(n) n^{-1/2} f(log n).  In u = w/a, v = y/a: f_ij(av) = a * F_ij(v),
  F_ij(v) = int_{-1}^{1-v} p_i(u) p_j(u+v) du  (exact over QQ; F_ij(v) = F_ij(0) + v q_ij(v), q stored centred in s = v-1).

Usage (from the repository root, `sage -python`):
  parity_gap.py polys <JMAX> <cache.json>                     exact autocorrelation polynomials (Sage, parallel)
  parity_gap.py run <cache.json> <out.jsonl> <J,..> <dps,..> <N> [x,..]   high-precision eigen-data (mpmath, parallel)
  parity_gap.py report <out.jsonl> <RESULTS_tables.md>       tables + registered verdict rule
"""
import sys, os, json, time
from fractions import Fraction
from multiprocessing import get_context

XGRID = ["1.05", "1.5", "1.99", "2", "2.01", "2.5", "2.99", "3", "3.01", "3.5", "3.99", "4", "4.01", "4.5", "4.99", "5",
         "5.01", "6", "6.99", "7", "7.01", "7.5", "7.99", "8", "8.01", "8.5", "8.99", "9", "9.01", "9.5", "10"]
NPROC = 14

# ---------------------------------------------------------------- stage 1: exact polynomials (Sage)
_SAGE = {}
def _sage_init(jmax):
    from sage.all import QQ, PolynomialRing
    R = PolynomialRing(QQ, 'u'); u = R.gen()
    B = PolynomialRing(QQ, ['U', 'V']); U, V = B.gens()
    T = PolynomialRing(QQ, 's'); s = T.gen()
    P = [R(1), u]
    for n in range(2, 2 * jmax + 2): P.append(((2 * n - 1) * u * P[-1] - (n - 1) * P[-2]) / n)
    p = [(1 - u ** 2) ** 2 * P[n] for n in range(2 * jmax + 2)]
    _SAGE.update(U=U, V=V, T=T, s=s, p=p)

def _pair(task):
    jmax, n_i, n_j = task
    if not _SAGE: _sage_init(jmax)
    U, V, T, s, p = _SAGE['U'], _SAGE['V'], _SAGE['T'], _SAGE['s'], _SAGE['p']
    h = p[n_i](U) * p[n_j](U + V)
    H = h.integral(U)
    r = H.subs(U=1 - V) - H.subs(U=-1)
    F = r.univariate_polynomial()(s) if r != 0 else T(0)   # F(v); the variable is named s here but means v
    f0 = F(0)
    q = (F - f0) // s                                        # exact: F(v) = f0 + v q(v)
    assert q * s + f0 == F
    qc = q(s + 1)                                            # centred: q as a polynomial in s = v - 1
    return (n_i, n_j, str(f0), [str(c) for c in qc.list()])

def stage_polys(jmax, cache):
    tasks = [(jmax, 2 * i + par, 2 * j + par) for par in (0, 1) for i in range(jmax) for j in range(i, jmax)]
    tasks.sort(key=lambda t: -(t[1] + t[2]))
    out = {}
    t0 = time.time()
    with get_context('spawn').Pool(NPROC) as pool:
        for k, (ni, nj, f0, qc) in enumerate(pool.imap_unordered(_pair, tasks, chunksize=2)):
            out[f"{ni},{nj}"] = [f0, qc]
            if k % 200 == 0: print(f"polys {k}/{len(tasks)} {time.time() - t0:.0f}s", flush=True)
    json.dump({"jmax": jmax, "pairs": out}, open(cache, "w"))
    print(f"polys done: {len(out)} pairs, {time.time() - t0:.0f}s", flush=True)

# ---------------------------------------------------------------- stage 2: eigen-data (mpmath)
_CACHE = {}
def _load(cache):
    if 'pairs' not in _CACHE:
        d = json.load(open(cache))
        _CACHE['pairs'] = {k: (Fraction(v[0]), [Fraction(c) for c in v[1]]) for k, v in d['pairs'].items()}
    return _CACHE['pairs']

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

def frac(mp, q): return mp.mpf(q.numerator) / q.denominator

def _point(task):
    import mpmath
    mp = mpmath
    cache, xs, J, dps, N = task
    pairs = _load(cache)
    mp.mp.dps = dps
    t0 = time.time()
    xq = Fraction(xs); x = mp.mpf(xq.numerator) / xq.denominator
    a = mp.log(x) / 2
    nodes = gl_nodes(mp, N)
    # moments on v in [0,2] (s = v - 1 = Gauss node)
    K = max(len(v[1]) for v in pairs.values())
    mu0 = mp.mpf(0); nu = [mp.mpf(0)] * K
    for s, w in nodes:
        vv = s + 1
        den = -mp.expm1(-2 * a * vv)
        mu0 += w * (mp.expm1(-2 * a * vv) - mp.expm1(-a * vv / 2)) / den
        k1 = w * mp.exp(-a * vv / 2) * vv / den
        sp = mp.mpf(1)
        for k in range(K):
            nu[k] += k1 * sp; sp *= s
    mu0 *= 2 * a; nu = [-2 * a * t for t in nu]
    C0 = -(mp.euler + mp.log(mp.pi) + mp.log(-mp.expm1(-4 * a)))
    primes = [(n, mangoldt(n)) for n in range(2, int(xq) + 1) if mangoldt(n)]
    pv = [(mp.log(L) / mp.sqrt(n), mp.log(n) / a) for n, L in primes]   # (Lambda(n)/sqrt n, v_n)
    res = {"x": xs, "J": J, "dps": dps, "N": N, "a": mp.nstr(a, 20), "primes": [n for n, _ in primes]}
    for par in (0, 1):
        ns = [2 * i + par for i in range(J)]
        G = mp.matrix(J, J); A0 = mp.matrix(J, J)
        for i in range(J):
            for j in range(i, J):
                f0q, qc = pairs[f"{ns[i]},{ns[j]}"]
                f0 = frac(mp, f0q); d = [frac(mp, c) for c in qc]
                arch = f0 * (mu0 + C0) + mp.fsum(d[k] * nu[k] for k in range(len(d)))
                pr = mp.mpf(0)
                for c, vn in pv:
                    sn = vn - 1; qv = mp.mpf(0)
                    for dk in reversed(d): qv = qv * sn + dk
                    pr += c * (f0 + vn * qv)
                G[i, j] = G[j, i] = a * f0
                A0[i, j] = A0[j, i] = a * (arch - 2 * pr)
        # pole moments: a * int_{-1}^{1} p_n(u) cosh/sinh(a u / 2) du
        mom = [mp.mpf(0)] * J
        for u, w in nodes:
            P = legendre_vals(mp, u, ns[-1]); e = (1 - u ** 2) ** 2
            h = mp.cosh(a * u / 2) if par == 0 else mp.sinh(a * u / 2)
            for i in range(J): mom[i] += w * e * P[ns[i]] * h
        mom = [a * t for t in mom]
        sgn = 2 if par == 0 else -2
        A = A0.copy()
        for i in range(J):
            for j in range(J): A[i, j] += sgn * mom[i] * mom[j]
        L = mp.cholesky(G); Li = mp.inverse(L)
        def spec(M):
            B = Li * M * Li.T
            B = (B + B.T) / 2
            E, Q = mp.eigsy(B)
            order = sorted(range(J), key=lambda k: E[k])
            Es = [E[k] for k in order]
            c0 = Li.T * Q[:, order[0]]
            return Es, [c0[i] for i in range(J)]
        EA, cA = spec(A); E0, c0 = spec(A0)
        mv = mp.matrix(mom); rk = 2 * (mv.T * mp.lu_solve(G, mv))[0]   # 2 <M|G^-1|M> (or S)
        tag = "even" if par == 0 else "odd"
        res[tag] = [mp.nstr(t, 30) for t in EA[:4]]
        res[tag + "_A0"] = [mp.nstr(t, 30) for t in E0[:4]]
        res[tag + "_rank1_norm"] = mp.nstr(rk, 30)
        if par == 0:
            res["sign_A0_even0"] = sign_test(mp, c0, ns)
            res["sign_A_even0"] = sign_test(mp, cA, ns)
    res["wall_s"] = round(time.time() - t0, 1)
    return res

def sign_test(mp, c, ns, npts=4001):
    """g(w)/(1-u^2)^2 = sum c_i P_{n_i}(u) on a 4001-point grid of [-1,1]: sign changes and min/max ratio."""
    with mp.workdps(40):
        vals = []
        for k in range(npts):
            u = mp.mpf(-1) + mp.mpf(2) * k / (npts - 1)
            P = legendre_vals(mp, u, ns[-1])
            vals.append(mp.fsum(ci * P[n] for ci, n in zip(c, ns)))
        big = max(vals, key=abs)
        vals = [v / big for v in vals]
        ch = sum(1 for k in range(npts - 1) if vals[k] * vals[k + 1] < 0)
        return {"sign_changes": ch, "min_over_max": mp.nstr(min(vals), 12), "at_u0": mp.nstr(vals[npts // 2], 12),
                "at_u1": mp.nstr(vals[-1], 12)}

def stage_run(cache, out, Js, dpss, N, xs):
    tasks = [(cache, x, J, d, N) for d in dpss for J in Js for x in xs]
    tasks.sort(key=lambda t: -(t[2] ** 2 * t[3]))
    t0 = time.time()
    with get_context('spawn').Pool(NPROC) as pool, open(out, "a") as f:
        for r in pool.imap_unordered(_point, tasks):
            f.write(json.dumps(r) + "\n"); f.flush()
            print(f"[{time.time() - t0:6.0f}s] x={r['x']:>5} J={r['J']} dps={r['dps']} N={r['N']} "
                  f"even {float(r['even'][0]):+.4e} {float(r['even'][1]):+.4e} | odd {float(r['odd'][0]):+.4e} "
                  f"{float(r['odd'][1]):+.4e} | A0 e {float(r['even_A0'][0]):+.4e} o {float(r['odd_A0'][0]):+.4e} "
                  f"| signA0 {r['sign_A0_even0']['sign_changes']} ({r['wall_s']}s)", flush=True)

# ---------------------------------------------------------------- stage 3: report
def stage_report(out, md):
    import mpmath as mp
    mp.mp.dps = 60
    rows = [json.loads(l) for l in open(out)]
    by = {}
    for r in rows: by[(r["x"], r["J"], r["dps"], r["N"])] = r
    Js = sorted({r["J"] for r in rows}); ds = sorted({r["dps"] for r in rows})
    Jhi, Jlo = Js[-1], Js[-2]; dhi, dlo = ds[-1], ds[-2]
    def get(x, J, d):
        c = [r for k, r in by.items() if k[0] == x and k[1] == J and k[2] == d]
        return c[0] if c else None
    def q(r):   # the quantities tracked for convergence
        e = [mp.mpf(t) for t in r["even"]]; o = [mp.mpf(t) for t in r["odd"]]
        e0 = [mp.mpf(t) for t in r["even_A0"]]; o0 = [mp.mpf(t) for t in r["odd_A0"]]
        return {"e0": e[0], "o0": o[0], "e1": e[1], "o1": o[1], "A0e0": e0[0], "A0e1": e0[1], "A0o0": o0[0],
                "gain": e[0] - e0[0], "loss": o0[0] - o[0]}
    xs = [x for x in XGRID if get(x, Jhi, dhi) and get(x, Jlo, dhi) and get(x, Jhi, dlo)]
    lines = [f"Convergence: J = {Jlo} vs {Jhi} at dps {dhi}; dps {dlo} vs {dhi} at J = {Jhi}. "
             f"rel = max relative disagreement over the tracked quantities; 'conv' = every tracked quantity agrees to 3 "
             f"significant digits (rel < 5e-4) and every ordering gap > 10x the largest absolute disagreement.", "",
             "| x | even₀ | odd₀ | even₁ | odd₁ | odd₀/even₀ | A₀ even₀ | A₀ even₁ | A₀ odd₀ | gain (even) | loss (odd) | "
             "A₀ g₀ sign changes, min/max | rel(J) | rel(dps) | conv |", "|" + "---|" * 16]
    verdict_rows = []; allruns = []; p3 = []
    for x in xs:
        H = q(get(x, Jhi, dhi)); LJ = q(get(x, Jlo, dhi)); LD = q(get(x, Jhi, dlo))
        absJ = max(abs(H[k] - LJ[k]) for k in H); absD = max(abs(H[k] - LD[k]) for k in H)
        relJ = max(abs(H[k] - LJ[k]) / abs(H[k]) for k in H); relD = max(abs(H[k] - LD[k]) / abs(H[k]) for k in H)
        delta = max(absJ, absD)
        gaps = {"o0-e0": H["o0"] - H["e0"], "e1-o0": H["e1"] - H["o0"], "o1-e1": H["o1"] - H["e1"],
                "A0o0-A0e0": H["A0o0"] - H["A0e0"], "A0e1-A0e0": H["A0e1"] - H["A0e0"]}
        conv = relJ < 5e-4 and relD < 5e-4 and all(abs(g) > 10 * delta for g in gaps.values())
        sA0 = get(x, Jhi, dhi)["sign_A0_even0"]; sA0lo = get(x, Jlo, dhi)["sign_A0_even0"]
        p1 = all(g > 0 for k, g in gaps.items() if not k.startswith("A0"))
        p2 = gaps["A0o0-A0e0"] > 0 and gaps["A0e1-A0e0"] > 0 and sA0["sign_changes"] == 0
        verdict_rows.append((x, conv, p1, p2))
        # the same predicates at every (J, dps) run of this x (qualitative stability)
        runs = [r for k, r in by.items() if k[0] == x]
        def ok(r):
            Q = q(r); s0 = r["sign_A0_even0"]["sign_changes"]
            return (Q["e0"] < Q["o0"] < Q["e1"] < Q["o1"], Q["A0e0"] < min(Q["A0o0"], Q["A0e1"]) and s0 == 0,
                    r["sign_A_even0"]["sign_changes"])
        oks = [ok(r) for r in runs]
        allruns.append(f"| {x} | {len(runs)} | {sum(o[0] for o in oks)} | {sum(o[1] for o in oks)} | "
                       f"{sorted(set(o[2] for o in oks))} | {mp.nstr(abs(H['e0'] - LJ['e0']) / H['e0'], 2)} | "
                       f"{mp.nstr(abs(H['o0'] - LJ['o0']) / H['o0'], 2)} | {mp.nstr(absD, 2)} |")
        p3.append(f"| {x} | {mp.nstr(gaps['o0-e0'], 4)} | {mp.nstr(gaps['A0o0-A0e0'], 4)} | {mp.nstr(H['gain'], 4)} | "
                  f"{mp.nstr(H['loss'], 4)} | {mp.nstr(H['loss'] / H['A0o0'], 8)} | "
                  f"{mp.nstr(mp.mpf(get(x, Jhi, dhi)['even_rank1_norm']), 4)} | "
                  f"{mp.nstr(mp.mpf(get(x, Jhi, dhi)['odd_rank1_norm']), 4)} |")
        f = lambda v: mp.nstr(v, 4)
        lines.append(f"| {x} | {f(H['e0'])} | {f(H['o0'])} | {f(H['e1'])} | {f(H['o1'])} | {f(H['o0'] / H['e0'])} | "
                     f"{f(H['A0e0'])} | {f(H['A0e1'])} | {f(H['A0o0'])} | {f(H['gain'])} | {f(H['loss'])} | "
                     f"{sA0['sign_changes']} (J{Jlo}: {sA0lo['sign_changes']}), {sA0['min_over_max']} | "
                     f"{mp.nstr(relJ, 2)} | {mp.nstr(relD, 2)} | {'yes' if conv else 'no'} |")
    conv_x = [x for x, c, _, _ in verdict_rows if c]
    refuted = [x for x, c, p1, p2 in verdict_rows if c and not (p1 and p2)]
    anyfail = [x for x, c, p1, p2 in verdict_rows if not (p1 and p2)]
    if refuted: v = "negative"
    elif conv_x and all(c for _, c, _, _ in verdict_rows) and xs[-1] == "10": v = "positive"
    else: v = "mixed"
    head = [f"VERDICT-RULE: {v}", f"converged x: {', '.join(conv_x) if conv_x else '(none)'}",
            f"refuted at a converged x: {', '.join(refuted) if refuted else '(none)'}",
            f"P1 or P2 fails (converged or not): {', '.join(anyfail) if anyfail else '(none)'}", ""]
    lines += ["", f"Every run of each x (all J, dps): P1 = strict interlacing e0 < o0 < e1 < o1; P2 = A0 ground state even, "
              f"simple, no sign change; last columns: A ground state (even0) sign changes, rel. change J{Jlo}->J{Jhi} of "
              f"e0 and o0, max abs dps disagreement at J{Jhi}.", "",
              "| x | runs | P1 holds | P2 holds | A even₀ sign changes | rel ΔJ even₀ | rel ΔJ odd₀ | abs Δdps |",
              "|---|---|---|---|---|---|---|---|"] + allruns
    lines += ["", f"P3 (J = {Jhi}, dps {dhi}): margin = odd0 - even0 = (A0 gap) - gain - loss, exactly; "
              f"loss/A0odd0 = fraction of A0's odd ground energy removed by -2|S><S|; 2<M|G^-1|M>, 2<S|G^-1|S> = rank-one strengths.", "",
              "| x | margin odd₀ − even₀ | A₀ gap odd₀ − even₀ | gain | loss | loss / A₀odd₀ | 2‖M‖² | 2‖S‖² |",
              "|---|---|---|---|---|---|---|---|"] + p3
    open(md, "w").write("\n".join(head + lines) + "\n")
    print("\n".join(head + lines))

if __name__ == "__main__":
    cmd = sys.argv[1]
    if cmd == "polys": stage_polys(int(sys.argv[2]), sys.argv[3])
    elif cmd == "run":
        xs = sys.argv[7].split(",") if len(sys.argv) > 7 else XGRID
        stage_run(sys.argv[2], sys.argv[3], [int(t) for t in sys.argv[4].split(",")],
                  [int(t) for t in sys.argv[5].split(",")], int(sys.argv[6]), xs)
    elif cmd == "report": stage_report(sys.argv[2], sys.argv[3])
