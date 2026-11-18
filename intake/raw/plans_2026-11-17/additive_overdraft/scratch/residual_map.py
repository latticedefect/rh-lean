"""Quick test (scratch, not a receipt) for hint H105: the thesis's receipt 033 ("the supercharge residual map",
new-physics thesis_final/experiments/sage/ch14_number_theory/033_supercharge_residual_map.sage) re-measured on
rh-lean's own exact form, the Legendre basis of compute/sage/widen_budget/widen_budget.py.

Windows g on [-a, a], a = log(x)/2, in the basis P_k(w/a) with k of one parity (even: P_{2i}, odd: P_{2i+1}); every
operator below commutes with w -> -w, so the two sectors are separate. The full Weil form of a real window is rh-lean's
`weilS` (RH.LevinsonStep): 2 M+ M- + arch - 2 sum Lambda(n) n^{-1/2} f(log n), M± = int g e^{±w/2}, f the
autocorrelation. On even g, 2 M+ M- = +2 c^2 (c = int g cosh(w/2), the sealed pole moment); on odd g it is -2 s^2
(s = int g sinh(w/2)). So 033's rank-2 boundary B = |v0><v1| + |v1><v0| is +2cc^T on the even sector and -2ss^T on
the odd sector, and its "pole-plane 2x2 block" is the pair (even sector on the representer of cosh(w/2), odd sector on
the representer of sinh(w/2)).

Archimedean term and prime terms exactly as widen_budget.level (the same formulas; parity-free, they act on f).
033's per-prime-power square, split s = 1/2 (a_n = b_n = n^{-1/4}):
   d_n g(y) = sqrt(Lambda(n)) n^{-1/4} [g(y) - g(y + log n)],  y in [-a, a - log n],
   |d_n g|^2 = 2 Lambda(n) n^{-1/2} [ int_{-a}^{a-u} g^2 - f(u) ],  u = log n   (both parities: P_iP_j is even)
so  d_n^dag d_n = D_n + Pr_n  with the occupancy D_n = 2 Lambda(n) n^{-1/2} int_{-a}^{a-u} g_i g_j  and the prime
matrix Pr_n = -2 Lambda(n) n^{-1/2} f_ij(u)  of widen_budget.  Hence   A = R + sum_n d_n^dag d_n,
R = Ar - sum_n D_n + (pole term)  exactly.  Within one sector the split s only scales D_n by (n^{-s} + n^{s-1})/2n^{-1/2}
>= 1, so s = 1/2 is optimal for every vector at once.

Usage (repository root):
  sage -python residual_map.py polys <J> <parity> <out.json>        exact data over QQ (4 processes)
  sage -python residual_map.py run <even.json> <odd.json> <out.jsonl> <J,..> <x,..> [dps]
"""
import sys, json, time
from fractions import Fraction
from multiprocessing import get_context

NPROC = 4

# ------------------------------------------------------------------ exact data (Sage), both parities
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
    """exact Legendre series of a polynomial in s (leading-coefficient elimination, as widen_budget)."""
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
    # autocorrelation F(v) = int_{-1}^{1-v} A(U) B(U+V) dU
    h = A(U) * B(U + V); H = h.integral(U)
    r = H.subs(U=1 - V) - H.subs(U=-1)
    F = r.univariate_polynomial()(s) if r != 0 else T(0)        # variable s here means v
    f0 = F(0); q = (F - f0) // s
    assert q * s + f0 == F and F(2) == 0
    # occupancy E(v) = int_{-1}^{1-v} A(U) B(U) dU
    AB = (A * B).integral()
    E = AB(1 - s) - AB(-1)                                       # polynomial in v (named s)
    assert E(0) == f0 and E(2) == 0
    return (i, j, str(f0), [str(c) for c in _legser(q(s + 1))], [str(c) for c in _legser(E(s + 1))])

def stage_polys(jmax, par, out):
    tasks = [(jmax, par, i, j) for i in range(jmax) for j in range(i, jmax)]
    tasks.sort(key=lambda t: -(t[2] + t[3]))
    res = {}; t0 = time.time()
    with get_context('spawn').Pool(NPROC) as pool:
        for k, (i, j, f0, q, E) in enumerate(pool.imap_unordered(_pair, tasks, chunksize=2)):
            res[f"{i},{j}"] = [f0, q, E]
            if k % 200 == 0: print(f"polys par={par} {k}/{len(tasks)} {time.time() - t0:.0f}s", flush=True)
    json.dump({"jmax": jmax, "parity": par, "repr": "F = f0 + v sum q_k P_k(v-1); E = sum E_k P_k(v-1)",
               "pairs": res}, open(out, "w"))
    print(f"polys par={par} done: {len(res)} pairs, {time.time() - t0:.0f}s", flush=True)

# ------------------------------------------------------------------ the level matrices (mpmath)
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

def load(mp, path, J):
    raw = json.load(open(path))
    pairs = raw['pairs']; par = raw['parity']
    d = {}
    for i in range(J):
        for j in range(i, J):
            f0, q, E = pairs[f"{i},{j}"]
            d[(i, j)] = (mp.mpf(Fraction(f0)), [mp.mpf(Fraction(c)) for c in q], [mp.mpf(Fraction(c)) for c in E])
    return par, d

def level(mp, par, data, nodes, x, J):
    """G, Ar, {m: Pr_m}, {m: D_m}, pole vector p, pole sign (even +2, odd -2), at level x (an mpf)."""
    a = mp.log(x) / 2
    K = 4 * J + 4
    mu0 = mp.mpf(0); nu = [mp.mpf(0)] * K
    for s, w in nodes:                                   # widen_budget's arch moments, unchanged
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
    for i in range(J):
        for j in range(i, J):
            f0, q, E = data[(i, j)]
            G[i, j] = G[j, i] = a * f0
            arch = f0 * (mu0 + C0) + mp.fsum(q[k] * nu[k] for k in range(len(q)))
            Ar[i, j] = Ar[j, i] = a * arch
            for m in ms:
                cm, vm, Pm = pv[m]
                Fv = f0 + vm * mp.fsum(q[k] * Pm[k] for k in range(len(q)))
                Ev = mp.fsum(E[k] * Pm[k] for k in range(len(E)))
                Pr[m][i, j] = Pr[m][j, i] = -2 * a * cm * Fv
                D[m][i, j] = D[m][j, i] = 2 * a * cm * Ev
    p = [mp.mpf(0)] * J
    for u, w in nodes:
        P = legendre_vals(mp, u, 2 * J + 1)
        h = mp.cosh(a * u / 2) if par == 0 else mp.sinh(a * u / 2)
        for i in range(J): p[i] += w * P[2 * i + par] * h
    p = mp.matrix([a * t for t in p])
    # edge mass matrix: int_{|y| > a/2} g_i g_j = 2 a E_ij(3/2)
    P15 = legendre_vals(mp, mp.mpf(1) / 2, K - 1)
    Edge = mp.matrix(J, J)
    for i in range(J):
        for j in range(i, J):
            E = data[(i, j)][2]
            Edge[i, j] = Edge[j, i] = 2 * a * mp.fsum(E[k] * P15[k] for k in range(len(E)))
    return {"a": a, "G": G, "Ar": Ar, "Pr": Pr, "D": D, "p": p, "sig": 2 if par == 0 else -2, "Edge": Edge, "ms": ms}

# ------------------------------------------------------------------ spectra (float64: every quantity here is O(1))
def tonp(M):
    import numpy as np
    return np.array([[float(M[i, j]) for j in range(M.cols)] for i in range(M.rows)])

def gen_eig(M, G):
    import numpy as np
    L = np.linalg.cholesky(G); Li = np.linalg.inv(L)
    B = Li @ M @ Li.T; B = (B + B.T) / 2
    e, V = np.linalg.eigh(B)
    return e, Li.T @ V                                # columns: G-orthonormal eigenvectors in raw coefficients

def perp_eig(M, G, p):
    """eigenvalues of v^T M v / v^T G v on {p^T v = 0}, and the minimiser."""
    import numpy as np
    from scipy.linalg import null_space
    N = null_space(p.reshape(1, -1))
    e, V = gen_eig(N.T @ M @ N, N.T @ G @ N)
    return e, N @ V

def on_rep(M, G, p):
    """M on the G-representer of the functional p (the class's best copy of the pole function)."""
    import numpy as np
    r = np.linalg.solve(G, p)
    return float(r @ M @ r / (r @ G @ r))

def analyse(L, J):
    import numpy as np
    G = tonp(L["G"]); Ar = tonp(L["Ar"]); p = np.array([float(t) for t in L["p"]]); sig = L["sig"]
    Pr = {m: tonp(M) for m, M in L["Pr"].items()}; D = {m: tonp(M) for m, M in L["D"].items()}
    Edge = tonp(L["Edge"])
    PP = sig * np.outer(p, p)
    Psum = sum(Pr.values()) if Pr else np.zeros((J, J)); Dsum = sum(D.values()) if D else np.zeros((J, J))
    A0 = Ar + Psum; A = A0 + PP
    R = Ar - Dsum + PP                                 # = A - sum_n d_n^dag d_n
    sq_min = min((gen_eig(D[m] + Pr[m], G)[0][0] for m in D), default=0.0)   # each square PSD?
    ident = float(np.max(np.abs(A - (R + sum(D[m] + Pr[m] for m in D))))) if D else 0.0
    out = {}
    eA = gen_eig(A, G)[0]; out["botA"] = eA[0]
    out["botA0_perp"] = perp_eig(A0, G, p)[0][0]
    eR, VR = gen_eig(R, G); v = VR[:, 0]
    out["botR"] = eR[0]
    out["botR_perp"] = perp_eig(R, G, p)[0][0]
    out["R_pole"] = on_rep(R, G, p)
    out["pole_frac"] = float((p @ v) ** 2 / ((v @ G @ v) * (p @ np.linalg.solve(G, p))))
    out["edge_frac"] = float(v @ Edge @ v / (v @ G @ v))
    out["occ_of_bottom"] = float(v @ Dsum @ v / (v @ G @ v))
    out["sq_min"] = sq_min; out["ident"] = ident
    # the occupancy operator's own top (its largest value the class can reach)
    out["occ_top"] = gen_eig(Dsum, G)[0][-1] if D else 0.0
    # Euler factor, far tail free: per prime and joint minimal constant diagonal (top eigenvalue of T = -Pr)
    primes = sorted({mangoldt(m) for m in Pr})
    out["delta_p"] = {str(q): gen_eig(-sum(Pr[m] for m in Pr if mangoldt(m) == q), G)[0][-1] for q in primes}
    out["delta_joint"] = gen_eig(-Psum, G)[0][-1] if Pr else 0.0
    S = Ar + PP                                        # arch + pole: what the diagonal must be paid from
    out["botS"] = gen_eig(S, G)[0][0]
    out["botAr_perp"] = perp_eig(Ar, G, p)[0][0]
    out["S_pole"] = on_rep(S, G, p)
    return out

def stage_run(even, odd, outp, Js, xs, dps):
    import mpmath as mp
    mp.mp.dps = dps
    nodes = gl_nodes(mp, 300)
    caches = {0: even, 1: odd}
    with open(outp, "a") as f:
        for J in Js:
            loaded = {par: load(mp, caches[par], J)[1] for par in (0, 1)}
            for xs_ in xs:
                x = mp.mpf(Fraction(xs_))
                for par in (0, 1):
                    t0 = time.time()
                    L = level(mp, par, loaded[par], nodes, x, J)
                    o = analyse(L, J)
                    psi_half = sum(mp.log(mangoldt(m)) / mp.sqrt(m) for m in L["ms"])
                    o.update(J=J, x=xs_, parity=par, a=float(L["a"]), sqrtx=float(mp.sqrt(x)),
                             psi_half=float(psi_half), two_sinh_a=float(2 * mp.sinh(L["a"])),
                             euler_nat=float(sum(2 * mp.log(q) / (mp.sqrt(q) - 1) for q in
                                                 range(2, int(mp.floor(x)) + 1) if mangoldt(q) == q)),
                             wall=round(time.time() - t0, 1))
                    f.write(json.dumps(o) + "\n"); f.flush()
                    print(f"J={J} x={xs_} par={par} botA {o['botA']:+.3e} A0perp {o['botA0_perp']:+.3e} "
                          f"botR {o['botR']:+.4f} Rperp {o['botR_perp']:+.4f} Rpole {o['R_pole']:+.4f} "
                          f"pf {o['pole_frac']:.2f} edge {o['edge_frac']:.2f} occ {o['occ_of_bottom']:.3f} "
                          f"psi½ {o['psi_half']:.3f} dJ {o['delta_joint']:.3f} sqmin {o['sq_min']:+.1e} "
                          f"({o['wall']}s)", flush=True)

if __name__ == "__main__":
    cmd = sys.argv[1]
    if cmd == "polys": stage_polys(int(sys.argv[2]), int(sys.argv[3]), sys.argv[4])
    elif cmd == "run":
        stage_run(sys.argv[2], sys.argv[3], sys.argv[4], [int(t) for t in sys.argv[5].split(",")],
                  sys.argv[6].split(","), int(sys.argv[7]) if len(sys.argv) > 7 else 40)
