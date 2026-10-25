"""
275_translate_pencil_arb.sage (2026-09-02) — the exterior pencil on TRANSLATES T_b = Phi(u-b)+Phi(u+b), b_j = j a/(K-1), in arb (RealBallField), fixed Gauss-Legendre nodes,
@parallel over the pairings. Usage: sage -python 274_exterior_gram_pencil_arb.sage x M prec [smoke]
e_m = Phi^{(2m)} 1_I, t_m = Phi^{(2m)} 1_{I^c}; G_{mn} = B(t_m,t_n) (u-side Weil polarization), N_{mn} = <e_m,e_n>_{L2(I)}.
Pencil eigenvalues (ball midpoints, mpmath eigsy at 40 digits) vs the full form's lambdas. Receipt: appended to _out/274_*.json
"""
import json, os, sys, time
import mpmath as mp
import sympy as sp
from sage.all import RealBallField, ComplexBallField, parallel
from mpmath.calculus.quadrature import GaussLegendre
HERE = os.path.dirname(os.path.abspath(__file__))
OUT = os.path.join(HERE, "_out", "275_translate_pencil_arb.json")
X = float(sys.argv[1]) if len(sys.argv) > 1 else 5.0
M = int(sys.argv[2]) if len(sys.argv) > 2 else 4
PREC = int(sys.argv[3]) if len(sys.argv) > 3 else 90
SMOKE = len(sys.argv) > 4 and sys.argv[4] == "smoke"
RBF = RealBallField(PREC); CBF = ComplexBallField(PREC)
PI = RBF.pi()
A = RBF(X).log() / 2
RPHI = A + 1
mp.mp.dps = 40
NW = [(RBF(str(x)), RBF(str(w))) for x, w in GaussLegendre(mp.mp).calc_nodes(6, mp.mp.prec)]   # 96 nodes


def gl(f, a, b):
    if (b - a).mid() <= 0: return RBF(0)
    h = (b - a) / 2; c = (a + b) / 2
    return h * sum(wt * f(c + h * x) for x, wt in NW)


_y, _n = sp.symbols("y n", positive=True)
_Q = [sp.expand(2 * sp.pi ** 2 * _n ** 4 * _y ** 2 - 3 * sp.pi * _n ** 2 * _y)]
for _k in range(2 * M + 2):
    _Q.append(sp.expand(_Q[-1] / 2 + 2 * _y * sp.diff(_Q[-1], _y) - 2 * sp.pi * _n ** 2 * _y * _Q[-1]))
QCOEF = []
for q in _Q:
    terms = {}
    for term in sp.Add.make_args(q):
        c, rest = term.as_coeff_Mul()
        pw = rest.as_powers_dict()
        terms[(int(pw.get(_y, 0)), int(pw.get(_n, 0)), int(pw.get(sp.pi, 0)))] = (int(c.p), int(c.q))
    QCOEF.append(terms)
PIPOW = [PI ** i for i in range(2 * M + 8)]


def dPhi(u, k):
    """Phi^(k)(u) in RBF, closed form; the n-sum is truncated by |u| (terms e^{-pi n^2 e^{2u}})."""
    sgn = 1
    if u.mid() < 0:
        u = -u; sgn = (-1) ** k
    y = (2 * u).exp(); pref = (u / 2).exp()
    N = 40 if u.mid() < 0.5 else (8 if u.mid() < 0.8 else 4)
    ypow = [y ** i for i in range(2 * M + 8)]
    tot = RBF(0)
    for n in range(1, N + 1):
        npow = [RBF(n) ** i for i in range(4 * M + 16)]
        q = RBF(0)
        for (py, pn, ppi), (cp, cq) in QCOEF[k].items():
            q += RBF(cp) / cq * ypow[py] * npow[pn] * PIPOW[ppi]
        tot += q * (-PI * n * n * y).exp()
    return sgn * pref * tot


def rho(u):
    return 2 * (-u / 2).exp() / (1 - (-2 * u).exp())


def prime_powers(nmax):
    out = []
    for n in range(2, nmax + 1):
        m, q = n, 2; pp = None
        while q * q <= m:
            if m % q == 0:
                k = m
                while k % q == 0: k //= q
                pp = q if k == 1 else None; break
            q += 1
        if pp is None and all(n % q for q in range(2, int(n ** 0.5) + 1)): pp = n
        if pp: out.append((n, pp))
    return out


PP = prime_powers(60)
K0 = CBF(RBF(1) / 4).psi().real() - PI.log()
KS = [-RPHI, -A - RBF("0.3"), -A - RBF("0.08"), -A, A, A + RBF("0.08"), A + RBF("0.3"), RPHI]
UB = sorted(set([0.0, (2 * RPHI).mid()] + [abs(KS[i].mid() - KS[j].mid()) for i in range(len(KS)) for j in range(i)]))
UB = [RBF(v) for v in UB]
RHO_TAIL = gl(rho, 2 * RPHI, 2 * RPHI + 20) + gl(rho, 2 * RPHI + 20, 2 * RPHI + 80)


BS = [A * j / (M - 1) for j in range(M)]


def Tb(u, j):
    b = BS[j]
    return dPhi(u - b, 0) + dPhi(u + b, 0) if j > 0 else 2 * dPhi(u, 0)


def tail(m):
    return lambda u: Tb(u, m) if abs(u.mid()) >= A.mid() else RBF(0)


def integ(f, pts):
    return sum(gl(f, pts[i], pts[i + 1]) for i in range(len(pts) - 1))


def W_pieces(h):
    lo, hi = KS[0], KS[-1]
    norm2 = integ(lambda w: h(w) ** 2, KS)
    M0 = integ(lambda w: h(w) * (-w / 2).exp(), KS)
    def Acorr(u):
        um = u.mid()
        if um >= (hi - lo).mid(): return RBF(0)
        pts = sorted(set([lo.mid(), hi.mid() - um] + [k.mid() for k in KS if lo.mid() < k.mid() < hi.mid() - um] + [k.mid() - um for k in KS if lo.mid() < k.mid() - um < hi.mid() - um]))
        return integ(lambda w: h(w) * h(w + u), [RBF(p) for p in pts])
    levy = integ(lambda u: rho(u) * (norm2 - Acorr(u)), UB) + norm2 * RHO_TAIL
    comb = RBF(0)
    for n, p in PP:
        ln = RBF(n).log()
        if ln.mid() < (hi - lo).mid():
            comb += 2 * RBF(p).log() / RBF(n).sqrt() * Acorr(ln)
    return 2 * M0 ** 2 + K0 * norm2 + levy - comb


@parallel(ncpus=5)
def pairing(job):
    m, n = job
    if m == n:
        return str(W_pieces(tail(m)))
    return str(W_pieces(lambda u, m=m, n=n: tail(m)(u) + tail(n)(u)))


if __name__ == "__main__":
    t0 = time.time()
    if SMOKE:
        w0 = W_pieces(tail(0))
        print(f"smoke: W(t_0) = {w0}   ({time.time()-t0:.0f}s for ONE pairing; full run = {M*(M+1)//2} pairings on 5 cores)", flush=True)
        sys.exit(0)
    jobs = [(m, n) for m in range(M) for n in range(m, M)]
    Wd = {}
    # per-pairing receipt (appended the moment each value exists) + resume from it
    JSONL = OUT.replace(".json", ".jsonl")
    if os.path.exists(JSONL):
        for line in open(JSONL):
            r = json.loads(line)
            if r["x"] == X and r["M"] == M and r["prec"] == PREC:
                Wd[(r["m"], r["n"])] = RBF(r["W"])
        print(f"resumed {len(Wd)} pairings from {JSONL}", flush=True)
    todo = [j for j in jobs if j not in Wd]
    for (args, kw), res in pairing([(j,) for j in todo]):
        Wd[args[0]] = RBF(res)
        with open(JSONL, "a") as fh:
            fh.write(json.dumps({"x": float(X), "M": int(M), "prec": int(PREC), "m": int(args[0][0]),
                                 "n": int(args[0][1]), "W": str(res), "t_s": float(time.time() - t0)}) + "\n")
        print(f"pairing {args[0]} = {res}   {time.time()-t0:.0f}s", flush=True)
    G = [[None] * M for _ in range(M)]
    for m in range(M):
        G[m][m] = Wd[(m, m)]
        for n in range(m + 1, M):
            G[m][n] = (Wd[(m, n)] - Wd[(m, m)] - Wd[(n, n)]) / 2; G[n][m] = G[m][n]
    Nm = [[None] * M for _ in range(M)]
    for m in range(M):
        for n in range(m, M):
            Nm[m][n] = integ(lambda w: Tb(w, m) * Tb(w, n), [-A, -A / 2, RBF(0), A / 2, A]); Nm[n][m] = Nm[m][n]
    Gm = mp.matrix([[mp.mpf(str(G[i][j].mid())) for j in range(M)] for i in range(M)])
    Nmm = mp.matrix([[mp.mpf(str(Nm[i][j].mid())) for j in range(M)] for i in range(M)])
    Lc = mp.cholesky(Nmm); Li = mp.inverse(Lc)
    Mp = Li * Gm * Li.T; Mp = (Mp + Mp.T) / 2
    ev = sorted(mp.eigsy(Mp, eigvals_only=True))
    evG = sorted(mp.eigsy((Gm + Gm.T) / 2, eigvals_only=True))
    nested = {}
    for K in range(2, M + 1):
        GK = Gm[:K, :K]; NK = Nmm[:K, :K]
        LK = mp.cholesky(NK); LKi = mp.inverse(LK)
        MK = LKi * GK * LKi.T; MK = (MK + MK.T) / 2
        nested[K] = [mp.nstr(e, 8) for e in sorted(mp.eigsy(MK, eigvals_only=True))[:3]]
    tp = 2 * mp.pi * X
    rec = dict(x=X, M=M, prec=PREC, G=[[str(G[i][j]) for j in range(M)] for i in range(M)], N=[[str(Nm[i][j]) for j in range(M)] for i in range(M)],
               G_max_rad=max(float(G[i][j].rad()) for i in range(M) for j in range(M)),
               pencil_eigs=[mp.nstr(e, 12) for e in ev], G_eigs=[mp.nstr(e, 8) for e in evG], nested_bottom3=nested,
               shifts=[str(b.mid()) for b in BS],
               diag_scaling=[mp.nstr(mp.mpf(str(G[m][m].mid())) / mp.mpf(str(G[0][0].mid())) / tp ** (4 * m), 6) for m in range(M)],
               elapsed_s=time.time() - t0)
    out = json.load(open(OUT)) if os.path.exists(OUT) else {"runs": []}
    out["runs"].append(rec); json.dump(out, open(OUT, "w"), indent=1)
    print("pencil eigenvalues:", rec["pencil_eigs"])
    for K in sorted(nested): print(f"nested K={K}: bottom three {nested[K]}")
    print("G diag / G00 / (2pi x)^{4m}:", rec["diag_scaling"], "| G eigs:", rec["G_eigs"], "| max entry radius:", rec["G_max_rad"])
    print(f"saved {time.time()-t0:.0f}s")
