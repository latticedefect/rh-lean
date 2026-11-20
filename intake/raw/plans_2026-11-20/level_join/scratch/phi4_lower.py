"""Quick test (not a receipt): the thesis's phi^4 witness, at one level and summed over the levels, as a LOWER BOUND for
zeta's Hecke-2 deficit D_zeta(v) = 8 W_y(v) - W_4y(T_2 v) (RH.BrandtLatch.zetaDeficit at q = 2; T_2 = RH.NaturalHodge.heckeW 2).
Objects (read from the sources):
  D_zeta  as in heat_step/scratch/born_deficit.py and latch_battery/scratch/battery.py (prime side, pole-free windows):
          (1/pi) int ghat^2 [8 sin^2(tau L2) k - 2 (8 comb_y - 8 cos^2(tau L2) comb_4y)].
  witness (thesis Phi4Scalar.lean, BrandtTowerWitness.lean): c_m = Lambda(m) m^{-1/2} g(log m) (POINT VALUES of the window g,
          g supported in |w| <= log(y)/2, so only m <= sqrt(y) enter), Z = sum_{m<=y} c_m T_m, e = sum c_m sigma_1(m)/sqrt(m),
          QE = 12/(p-1) (Tr Z^2 - e^2), Q5 = 12/(p-1) (Tr(sgn(T_2) Z^2) - e^2), G = 12/(p-1) Tr((P Z P)^2),
          P = spectral projection of T_2 on the roots phi^-1, -phi of T^2 + T - 1, phi4 = Q5 + 3/4 QE + 2 G.
  Normalisation N (main): T_m = B_p(m)/sqrt(m) symmetrised (Brandt matrix of Sage, conjugated by the square roots of the
          Eichler weights), so the photon eigenvalue of Z is e: the hypothesis of the thesis's QE_nonneg holds, QE >= 0.
          Normalisation U (side line): T_m = B_p(m) symmetrised (the 167 instance's S_2), e as written.
          P is taken from the eigenvalues of B_p(2) itself (as Lean's goldenSector on the 167 instance's S_2).
  difference version of a form F: 8 F_y(v) - F_4y(T_2 v), (T_2 v)(w) = sqrt 2 (v(w + log 2) + v(w - log 2)) (born_deficit's).
  level sums: Tr(T_m T_n) = sum_{d | (m,n)} d Tr B_p(mn/d^2), Tr B_p(k) by Eichler's trace formula (trace_coins.py, checked
          here again against Sage), weights log p (X/p - 1) (Riesz) and 1, primes 11 <= p <= X.
Run (repository root): sage -python intake/raw/plans_2026-11-20/level_join/scratch/phi4_lower.py
"""
import os, sys, json, time, importlib.util, subprocess
import numpy as np
from multiprocessing import Pool
from numpy.polynomial import chebyshev as C

spec = importlib.util.spec_from_file_location('be', os.path.join('compute', 'sage', 'born_exact', 'born_exact.py'))
be = importlib.util.module_from_spec(spec); sys.modules['be'] = be; spec.loader.exec_module(be)
HERE = os.path.dirname(os.path.abspath(__file__))
XS = [2.0, 2.5, 3.0, 4.0, 5.0, 7.0, 11.0, 17.0]          # the battery's windows
LEVELS = [101, 263, 503, 1009, 2003]                     # the battery's levels
YS = [5.0, 11.0, 17.0]                                   # T2 levels (y <= 4: every one-level form is 0)
NB = [4, 8, 16, 32]
T1 = 3000.0
L2 = np.log(2.0)
PP = [2, 3, 4, 5, 7, 8, 9, 11] if os.environ.get('P4_PP') == '12' else [2, 3, 4, 5, 7, 8]   # prime powers m <= 2 sqrt(y_max)
LAM = {m: be.vonmangoldt(m) for m in PP}
SIG = {m: sum(d for d in range(1, m + 1) if m % d == 0) for m in range(1, 200)}
GOLD = [(np.sqrt(5) - 1) / 2, -(np.sqrt(5) + 1) / 2]


# ---------------- windows ----------------
def hb(w, L, j):
    """g = h/4 - h'' for h = bump(w/L) T_{2j}(w/L): pole-free (int g e^{-w/2} = 0), even, supported in |w| < L."""
    u = np.asarray(w, dtype=float) / L
    out = np.zeros_like(u)
    m = np.abs(u) < 1
    um = u[m]; s = 1 - um ** 2
    B = np.exp(1 - 1 / s)
    p1 = -2 * um / s ** 2
    p2 = -2 / s ** 2 - 8 * um ** 2 / s ** 3
    c = np.zeros(2 * j + 1); c[2 * j] = 1
    P = C.chebval(um, c); P1 = C.chebval(um, C.chebder(c)); P2 = C.chebval(um, C.chebder(c, 2))
    h = B * P
    h2 = (B * (p1 ** 2 + p2) * P + 2 * B * p1 * P1 + B * P2) / L ** 2
    out[m] = h / 4 - h2
    return out


def avec(fun):
    """a_m = Lambda(m) v(log m) and a_m(T_2 v) = Lambda(m) sqrt2 (v(log 2m) + v(log m - log 2)), m in PP"""
    ev = lambda t: float(fun(np.array([t], dtype=float))[0])
    a = np.array([LAM[m] * ev(np.log(m)) for m in PP])
    a2 = np.array([LAM[m] * np.sqrt(2) * (ev(np.log(2 * m)) + ev(np.log(m) - L2)) for m in PP])
    return a, a2


def dzeta_kernel(y, taus):
    k = be.archK(taus)
    s2 = np.sin(taus * L2) ** 2; c2 = np.cos(taus * L2) ** 2
    comb_y = sum(be.vonmangoldt(n) / np.sqrt(n) * np.cos(taus * np.log(n)) for n in range(2, int(y) + 1))
    comb_4y = sum(be.vonmangoldt(n) / np.sqrt(n) * np.cos(taus * np.log(n)) for n in range(2, int(4 * y) + 1))
    return (1 / np.pi) * (8 * s2 * k - 2 * (8 * comb_y - 8 * c2 * comb_4y))


def w_kernel(y, taus):
    """weilForm at level y on pole-free windows: (1/pi) [k - 2 comb_y]"""
    comb_y = sum(be.vonmangoldt(n) / np.sqrt(n) * np.cos(taus * np.log(n)) for n in range(2, int(y) + 1))
    return (1 / np.pi) * (be.archK(taus) - 2 * comb_y)


def space(y, funs, T=T1, nq=be.NQ):
    """D_zeta and W Gram matrices, the L^2 Gram, on the functions funs (callables) at level y, and their a-vectors"""
    L = np.log(y) / 2
    wn, wt = be.nodes(L, nq)
    F = np.array([f(wn) for f in funs]).T * wt[:, None]
    taus, tw = be.tau_grid(T)
    Kz = dzeta_kernel(y, taus) * tw; Kw = w_kernel(y, taus) * tw
    D = np.zeros((len(funs), len(funs))); Wm = np.zeros_like(D)
    for a0 in range(0, len(taus), 1500):
        t = taus[a0:a0 + 1500]
        gh = np.cos(np.outer(t, wn)) @ F
        D += gh.T @ (gh * Kz[a0:a0 + 1500, None]); Wm += gh.T @ (gh * Kw[a0:a0 + 1500, None])
    A = np.array([avec(f)[0] for f in funs]); A2 = np.array([avec(f)[1] for f in funs])
    L2 = (F.T / wt) @ F
    return dict(D=D, W=Wm, L2=L2, A=A, A2=A2, wn=wn, wt=wt, F=F)


def loc_space(y, N, T=T1, nq=be.NQ):
    """N even pole-free windows at level y: b((w - c_j)/r) + b((w + c_j)/r), c_j = j L/N, r = 0.9 L/N (b the bump), minus
    the multiple of bump(w/L) that kills the pole moment; then orthonormalised in L^2 (QR on the quadrature samples)."""
    L = np.log(y) / 2; r = 0.9 * L / N
    wide = lambda w: be.bump(np.asarray(w, dtype=float), L)
    wn, wt = be.nodes(L, nq)
    M0w = np.sum(wide(wn) * np.exp(-wn / 2) * wt)
    base = []
    for j in range(N):
        c = j * L / N
        f = (lambda c: (lambda w: be.bump(np.asarray(w, dtype=float) - c, r) + be.bump(np.asarray(w, dtype=float) + c, r)))(c)
        k = np.sum(f(wn) * np.exp(-wn / 2) * wt) / M0w
        base.append((lambda f, k: (lambda w: f(w) - k * wide(w)))(f, k))
    S = np.array([f(wn) for f in base]).T
    Q, R = np.linalg.qr(S * np.sqrt(wt)[:, None])
    Ti = np.linalg.inv(R)
    funs = [(lambda col: (lambda w: sum(col[i] * base[i](w) for i in range(N) if col[i] != 0)))(Ti[:, k]) for k in range(N)]
    sp = space(y, funs, T, nq)
    sp['condR'] = float(np.linalg.cond(R)); sp['condD'] = float(np.linalg.cond(sp['D']))
    sp['pole'] = float(np.max(np.abs(np.array([f(wn) for f in funs]) @ (np.exp(-wn / 2) * wt))))
    return sp


# ---------------- Brandt levels ----------------
def brandt(p):
    from sage.all import BrandtModule
    M = BrandtModule(p)
    Bs = {m: np.array(M.hecke_matrix(m).numpy(dtype=float)) for m in PP}
    B2 = Bs[2]; n = B2.shape[0]
    # Eichler weights from B_ij w_j = w_i B_ji, along the T_2 graph
    w = np.full(n, np.nan); w[0] = 1.0; stack = [0]
    while stack:
        i = stack.pop()
        for j in range(n):
            if np.isnan(w[j]) and B2[i, j] != 0:
                w[j] = w[i] * B2[j, i] / B2[i, j]; stack.append(j)
    S = {m: (Bs[m] * np.sqrt(w)[None, :]) / np.sqrt(w)[:, None] for m in PP}
    asym = max(float(np.max(np.abs(S[m] - S[m].T))) for m in PP)
    ev, V = np.linalg.eigh((S[2] + S[2].T) / 2)
    sgn = V @ np.diag(np.where(ev >= -1e-9, 1.0, -1.0)) @ V.T
    gold = np.zeros(n, dtype=bool)
    for r in GOLD:
        gold |= np.abs(ev - r) < 1e-7
    goldN = np.zeros(n, dtype=bool)                           # normalised T_2 = B/sqrt 2 at the golden roots
    for r in GOLD:
        goldN |= np.abs(ev / np.sqrt(2) - r) < 1e-7
    P = V[:, gold] @ V[:, gold].T
    n6 = len(PP); TQ = np.zeros((n6, n6)); TS = np.zeros((n6, n6)); TG = np.zeros((n6, n6))
    for i, m in enumerate(PP):
        for j, k in enumerate(PP):
            TQ[i, j] = np.trace(S[m] @ S[k]); TS[i, j] = np.trace(sgn @ S[m] @ S[k]); TG[i, j] = np.trace(P @ S[m] @ P @ S[k])
    return dict(p=p, dim=n, asym=asym, ngold=int(gold.sum()), ngoldN=int(goldN.sum()), TQ=TQ, TS=TS, TG=TG,
                photon=float(ev.max()))


def forms(b):
    """the candidate quadratic forms in a = (a_m)_{m in PP}: F(v) = a^T K a"""
    p = b['p']; f = 12.0 / (p - 1)
    mm = np.array(PP, dtype=float)
    sig = np.array([SIG[m] for m in PP], dtype=float)
    ss = np.outer(sig, sig) / np.outer(mm, mm)
    nN = np.outer(mm, mm); nU = np.sqrt(np.outer(mm, mm))
    out = {}
    out['QE'] = f * (b['TQ'] / nN - ss)
    out['Q5'] = f * (b['TS'] / nN - ss)
    out['G'] = f * b['TG'] / nN
    out['QE+G'] = 0.75 * out['QE'] + 2 * out['G']
    out['phi4'] = out['Q5'] + out['QE+G']
    out['QE_U'] = f * (b['TQ'] / nU - ss)
    out['phi4_U'] = f * (b['TS'] / nU - ss) + 0.75 * out['QE_U'] + 2 * f * b['TG'] / nU
    return out


def evalform(K, sp):
    """matrices of F and of its difference version 8 F(v) - F(T_2 v) on the space"""
    A, A2 = sp['A'], sp['A2']
    return A @ K @ A.T, 8 * A @ K @ A.T - A2 @ K @ A2.T


# ---------------- trace formula ----------------
def coin_tables(kmax=64):
    from sage.all import pari, kronecker_symbol, fundamental_discriminant, isqrt, QQ
    def orders(N):
        out = []; f = 1
        while f * f <= N:
            if N % (f * f) == 0 and (-N // (f * f)) % 4 in (0, 1):
                out.append((-N // (f * f), f))
            f += 1
        return out
    u = lambda d: 3 if d == -3 else (2 if d == -4 else 1)
    Ck = {}
    for k in range(1, kmax + 1):
        c = {}; s = 0
        while s * s < 4 * k:
            for d, _f in orders(4 * k - s * s):
                c[d] = c.get(d, 0) + (1 if s == 0 else 2) * float(int(pari(d).qfbclassno())) / u(d)
            s += 1
        Ck[k] = c
    return Ck


def coin(d, p):
    from sage.all import kronecker_symbol, fundamental_discriminant, isqrt
    d0 = int(fundamental_discriminant(d)); cond = int(isqrt(d // d0))
    return 1 if cond % p == 0 else int(kronecker_symbol(d, p))


def trace_tf(Ck, p, k):
    sq = int(round(np.sqrt(k))) ** 2 == k
    return (p - 1) / 12 * sq + sum(c * (1 - coin(d, p)) / 2 for d, c in Ck[k].items())


def pairs():
    """Tr(T_m T_n) = sum_{d | (m, n)} d Tr(T_{mn/d^2}) for p not dividing mn"""
    out = {}
    for i, m in enumerate(PP):
        for j, n in enumerate(PP):
            out[(i, j)] = [(d, m * n // d ** 2) for d in range(1, min(m, n) + 1) if m % d == 0 and n % d == 0]
    return out


def gen_eig(F, D):
    from scipy.linalg import eigh
    ev = eigh(F, D, eigvals_only=True)
    return float(ev.min()), float(ev.max())


def zeros_upto(T):
    r = subprocess.run(['/opt/homebrew/bin/gp', '-q', '-D', 'parisize=200000000'], input=f'z=lfunzeros(lfuncreate(1),{T});for(i=1,#z,print(z[i]))\n',
                       capture_output=True, text=True)
    return np.array([float(s) for s in r.stdout.split()])


def ghat_complex(sp, z):
    """ghat(z) = int g(w) cos(z w) dw for the space's functions, z complex"""
    return (np.cos(z * sp['wn'])[None, :] @ sp['F'])[0]


def extra():
    """second pass (sage -python ... phi4_lower.py extra > phi4_lower.extra.out): (a) windows concentrating at log 2 and log 3,
    to see whether c_max is finite on the whole pole-free space; (b) G at levels where the golden sector is not empty."""
    t0 = time.time()
    y = 17.0; L = np.log(y) / 2
    wn, wt = be.nodes(L)
    wide = lambda w: be.bump(np.asarray(w, dtype=float), L)
    M0w = np.sum(wide(wn) * np.exp(-wn / 2) * wt)
    with Pool(6) as pool:
        BRx = {b['p']: b for b in pool.map(brandt, [101, 2003, 167, 1319, 2039])}
    print("golden dims: " + ", ".join(f"{p}: {BRx[p]['ngold']}" for p in BRx))
    print("(a) v_r = b((w - c)/r) + b((w + c)/r) - k bump(w/L) (pole-free), y = 17, ratio F(v_r)/D_zeta(v_r)")
    for c in (np.log(2.0), np.log(3.0)):
        for r in (0.4, 0.2, 0.1, 0.05, 0.025, 0.0125):
            f = (lambda c, r: (lambda w: be.bump(np.asarray(w, dtype=float) - c, r) + be.bump(np.asarray(w, dtype=float) + c, r)))(c, r)
            k = np.sum(f(wn) * np.exp(-wn / 2) * wt) / M0w
            g = (lambda f, k: (lambda w: f(w) - k * wide(w)))(f, k)
            sp = space(y, [g], T=6000.0 if r < 0.03 else T1)
            D = sp['D'][0, 0]
            line = f"   c = log {np.exp(c):.0f}, r = {r:7.4f}: D_zeta = {D:10.4g}"
            for p in (101, 2003):
                K = forms(BRx[p])
                for cn in ('QE', 'phi4'):
                    Fv, Fd = evalform(K[cn], sp)
                    line += f" | p {p} {cn} F/D {Fv[0, 0] / D:9.4g} diff/D {Fd[0, 0] / D:9.4g}"
            print(line, flush=True)
    print("(b) golden levels: T1 ratios on the battery windows and T2 [c_min, c_max] (y = 5, 11, 17; N = 8, 32), F and diff")
    WIN = {}
    for x in XS:
        Lx = np.log(x) / 2
        WIN[x] = space(x, [(lambda Lx: (lambda w: be.qbump(np.asarray(w, dtype=float), Lx)))(Lx)])
    Dz = np.array([WIN[x]['D'][0, 0] for x in XS])
    SPN = {(yy, N): loc_space(yy, N) for yy in YS for N in (8, 32)}
    for p in (167, 1319, 2039):
        K = forms(BRx[p])
        for cn in ('G', 'QE+G', 'phi4'):
            R = np.array([evalform(K[cn], WIN[x])[0][0, 0] for x in XS]) / Dz
            Rd = np.array([evalform(K[cn], WIN[x])[1][0, 0] for x in XS]) / Dz
            ge = [gen_eig(evalform(K[cn], SPN[(yy, N)])[kind], SPN[(yy, N)]['D']) for yy in YS for kind in (0, 1) for N in (8, 32)]
            print(f"   p {p:5d} {cn:5s} F: " + " ".join(f"{v:8.3g}" for v in R) + " | diff: " + " ".join(f"{v:8.3g}" for v in Rd), flush=True)
            print("        " + " ".join(f"[{a:8.3g},{b:8.3g}]" for a, b in ge), flush=True)
    print(f"elapsed {time.time() - t0:.0f} s")


def rung2(D):
    """rungTemp(D)^2 at q = 2, rungTemp D = 2^(D/4) + 2^(1 - D/4) (HorizonWindow.lean)"""
    return (2 ** (D / 4) + 2 ** (1 - D / 4)) ** 2


def summed_QE(X, Ck):
    """level-summed normalised QE (Riesz weight, primes 11 <= p <= X), trace formula, a-coordinates on PP"""
    from sage.all import kronecker_symbol
    sieve = np.ones(X + 1, dtype=bool); sieve[:2] = False
    for i in range(2, int(X ** 0.5) + 1):
        if sieve[i]:
            sieve[i * i::i] = False
    primes = np.nonzero(sieve)[0].astype(np.int64); primes = primes[primes >= 11]
    pf = primes.astype(float); lp = np.log(pf)
    PR = pairs(); KS = set(k for lst in PR.values() for _d, k in lst)
    Rv = {k: np.zeros(len(primes)) for k in KS}
    for d in sorted(set(d for k in KS for d in Ck[k])):
        tab = np.array([int(kronecker_symbol(d, r)) for r in range(abs(d))], dtype=float)
        ch = tab[primes % abs(d)]
        for i in np.nonzero(primes < 23)[0]:
            ch[i] = coin(d, int(primes[i]))
        for k in KS:
            if d in Ck[k]:
                Rv[k] += Ck[k][d] * (1 - ch) / 2
    w = lp * (X / pf - 1); W0 = w.sum(); fac = 12 / (pf - 1)
    sig = np.array([SIG[m] for m in PP], dtype=float); n = len(PP)
    sqk = lambda k: int(round(np.sqrt(k))) ** 2 == k
    K = np.zeros((n, n))
    for (i, j), lst in PR.items():
        rem = sum(d * Rv[k] for d, k in lst) - sig[i] * sig[j]
        K[i, j] = (np.sum(w * fac * rem) / W0 + sum(d for d, k in lst if sqk(k))) / (PP[i] * PP[j])
    return K


def t5():
    """T5 (sage -python ... phi4_lower.py t5 with P4_PP=12): the sweep over the rung D, D_zeta^(D) = D_zeta + (rungTemp(D)^2 - 8) W.
    Grids: nq = 3000 nodes, tau <= 1500 (checked against T2's nq = 9000, tau <= 3000 through c_max at D = 2)."""
    t0 = time.time(); NQ5, T5 = 3000, 1500.0
    with Pool(2) as pool:
        BRx = {b['p']: b for b in pool.map(brandt, [101, 2003])}
    K = {p: forms(BRx[p]) for p in BRx}
    Ck = coin_tables(kmax=121)
    K['sum'] = {'QE': summed_QE(10 ** 7, Ck)}
    print(f"== T5: the rung sweep, D_zeta^(D) = D_zeta + (rungTemp(D)^2 - 8) W; PP = {PP}; summed QE: Riesz, 11 <= p <= 10^7 "
          f"({time.time() - t0:.0f} s) ==", flush=True)
    DL = [0, 1, 2, 2.1, 2.25, 2.5, 3, 3.5, 4, 6, 8]
    print("rungTemp^2: " + ", ".join(f"D={D:g}: {rung2(D):.4f}" for D in DL))
    CAND = [(2003, 'QE+G'), (2003, 'QE'), (2003, 'phi4'), (101, 'QE+G'), (101, 'QE'), (101, 'phi4'), ('sum', 'QE')]
    # (a) battery windows
    WIN = {}
    for x in XS:
        Lx = np.log(x) / 2
        WIN[x] = space(x, [(lambda Lx: (lambda w: be.qbump(np.asarray(w, dtype=float), Lx)))(Lx)], T5, NQ5)
    print("(a) battery windows x = " + str(XS))
    print("   D_zeta: " + " ".join(f"{WIN[x]['D'][0, 0]:.5g}" for x in XS) + "   W: " + " ".join(f"{WIN[x]['W'][0, 0]:.5g}" for x in XS)
          + "   int v^2: " + " ".join(f"{WIN[x]['L2'][0, 0]:.4g}" for x in XS))
    for D in DL:
        Dd = np.array([WIN[x]['D'][0, 0] + (rung2(D) - 8) * WIN[x]['W'][0, 0] for x in XS])
        print(f"   D = {D:4g}: D^(D) = " + " ".join(f"{v:9.4g}" for v in Dd), flush=True)
        for p, c in CAND:
            R = np.array([evalform(K[p][c], WIN[x])[0][0, 0] for x in XS]) / Dd
            sp_ = (R.max() / R.min()) if R.min() > 0 else float('inf')
            print(f"      {str(p):5s} {c:5s} F/D^(D): " + " ".join(f"{v:8.3g}" for v in R) + f" | max {R.max():.3g} spread {sp_:.3g}")
    # (b), (c), (e)
    print("\n(b) T2 spaces (loc_space): least eigenvalue of W's Gram; generalized eigenvalues of (D^(D), int v^2); [c_min, c_max] of (candidate, D^(D))",
          flush=True)
    SPN = {(y, N): loc_space(y, N, T5, NQ5) for y in YS for N in NB}
    DF = np.round(np.arange(0.0, 8.0001, 0.02), 4)
    for y in YS:
        for N in NB:
            sp = SPN[(y, N)]
            lw = gen_eig(sp['W'], sp['L2'])[0]
            print(f"  y {y:g} N {N:2d}: W/L2 least {lw:.4g}; D_zeta/L2 [{gen_eig(sp['D'], sp['L2'])[0]:.4g}, {gen_eig(sp['D'], sp['L2'])[1]:.4g}]", flush=True)
            for D in DL:
                Dd = sp['D'] + (rung2(D) - 8) * sp['W']
                lo, hi = gen_eig(Dd, sp['L2'])
                line = f"     D {D:4g}: D^(D)/L2 [{lo:9.4g},{hi:9.4g}]"
                if lo > 0:
                    for p, c in CAND:
                        a, b = gen_eig(evalform(K[p][c], sp)[0], Dd)
                        line += f" | {p} {c} [{a:7.3g},{b:7.3g}]"
                print(line)
            # (c), (e): fine grid
            for p, c in [(2003, 'QE+G'), (2003, 'QE'), (2003, 'phi4'), ('sum', 'QE')]:
                Fm = evalform(K[p][c], sp)[0]
                cm = []
                for D in DF:
                    Dd = sp['D'] + (rung2(D) - 8) * sp['W']
                    cm.append(gen_eig(Fm, Dd)[1] if gen_eig(Dd, sp['L2'])[0] > 0 else np.nan)
                cm = np.array(cm)
                up = DF[DF >= 2]; cu = cm[DF >= 2]
                ok = up[cu <= 1]
                mono = bool(np.all(np.diff(cu) <= 1e-12 * np.abs(cu[:-1])))
                sym = float(np.nanmax(np.abs(cm[DF <= 2][::-1] - cm[(DF >= 2) & (DF <= 4)])))
                print(f"     (c,e) {p} {c}: c_max(D=2) {cu[0]:.4g}, (D=3) {cm[DF == 3][0]:.4g}, (D=4) {cm[DF == 4][0]:.4g}, (D=6) {cm[DF == 6][0]:.4g}, "
                      f"(D=8) {cm[DF == 8][0]:.4g}; smallest D in [2, 8] with c_max <= 1: {ok.min() if len(ok) else 'none'}; "
                      f"non-increasing on [2, 8]: {mono}; |c_max(D) - c_max(4 - D)| max {sym:.1e}", flush=True)
    # (d) control at D = 3
    print("\n(d) control at D = 3, y = 17, N = 16: planted quadruple 1/2 +- delta + i gamma0, Delta = 4 Re[(rungTemp^2 - 8 cos^2(z log 2)) ghat(z)^2]")
    sp = SPN[(17.0, 16)]
    for D in (2.0, 3.0):
        Dd = sp['D'] + (rung2(D) - 8) * sp['W']
        for delta in (0.1, 0.2, 0.24, 0.26, 0.3, 0.4):
            best = (np.inf, None)
            for g0 in np.arange(1.0, 60.01, 0.25):
                z = g0 + 1j * delta
                u = ghat_complex(sp, z)
                Delta = 4 * np.real((rung2(D) - 8 * np.cos(z * L2) ** 2) * np.outer(u, u))
                e = gen_eig(Dd + Delta, Dd)[0]
                if e < best[0]:
                    best = (e, g0)
            print(f"   D {D:g} delta {delta:4.2f}: min over gamma0 in [1, 60] of the least generalized eigenvalue of (D^(D) + Delta, D^(D)) = "
                  f"{best[0]:.4g} at gamma0 {best[1]:g} ({'negative' if best[0] < 0 else 'positive'})", flush=True)
    # (f) window level sweep
    print("\n(f) c_max of (3/4 QE + 2 G at p = 2003, D_zeta) on loc_space(y, N), y from 4.2 to 40, 48 points even in log y", flush=True)
    YF = np.exp(np.linspace(np.log(4.2), np.log(40.0), 48))
    for N in (8, 16):
        vals = []
        for y in YF:
            spy = loc_space(float(y), N, T5, NQ5)
            vals.append(gen_eig(evalform(K[2003]['QE+G'], spy)[0], spy['D'])[1])
        vals = np.array(vals); ly = np.log(YF)
        peaks = [i for i in range(1, len(vals) - 1) if vals[i] > vals[i - 1] and vals[i] > vals[i + 1]]
        print(f"   N {N}: " + " ".join(f"{y:.3g}:{v:.3g}" for y, v in zip(YF, vals)), flush=True)
        print(f"   N {N}: local maxima at y = {[round(float(YF[i]), 2) for i in peaks]}, spacings in log y {np.round(np.diff(ly[peaks]), 3).tolist()} "
              f"(log 2 = 0.693, 2 log 2 = 1.386, log 3 = 1.099)", flush=True)
    # (g) height bands
    print("\n(g) windows v = bump(w/L) cos(tau0 w) - k bump(w/L) (pole-free), ratio (3/4 QE + 2 G at p = 2003)/D_zeta, tau0 = 0..40", flush=True)
    for y in (17.0, 40.0):
        L = np.log(y) / 2; wn, wt = be.nodes(L, NQ5)
        wide = lambda w, L=L: be.bump(np.asarray(w, dtype=float), L)
        M0w = np.sum(wide(wn) * np.exp(-wn / 2) * wt)
        funs = []
        for t0_ in np.arange(0.0, 40.01, 1.0):
            f = (lambda t0_, L=L: (lambda w: be.bump(np.asarray(w, dtype=float), L) * np.cos(t0_ * np.asarray(w, dtype=float))))(t0_)
            k = np.sum(f(wn) * np.exp(-wn / 2) * wt) / M0w
            funs.append((lambda f, k: (lambda w: f(w) - k * wide(w)))(f, k))
        spg = space(y, funs, T5, NQ5)
        Fm = evalform(K[2003]['QE+G'], spg)[0]
        R = np.diag(Fm) / np.diag(spg['D'])
        taus0 = np.arange(0.0, 40.01, 1.0)
        peaks = [i for i in range(1, len(R) - 1) if R[i] > R[i - 1] and R[i] > R[i + 1]]
        print(f"   y {y:g}: D_zeta per tau0: " + " ".join(f"{v:.3g}" for v in np.diag(spg['D'])))
        print(f"   y {y:g}: ratio per tau0: " + " ".join(f"{v:.3g}" for v in R))
        print(f"   y {y:g}: local maxima of the ratio at tau0 = {[float(taus0[i]) for i in peaks]}, spacings {np.diff(taus0[peaks]).tolist()} "
              f"(2 pi/log 2 = {2 * np.pi / L2:.3f})", flush=True)
    print(f"T5 elapsed {time.time() - t0:.0f} s")


if __name__ == '__main__' and len(sys.argv) > 1 and sys.argv[1] == 't5':
    t5()
elif __name__ == '__main__' and len(sys.argv) > 1 and sys.argv[1] == 'extra':
    extra()
elif __name__ == '__main__':
    t0 = time.time()
    np.set_printoptions(linewidth=200)
    out = {}
    from sage.all import prime_range
    BRLEV = sorted(set([int(p) for p in prime_range(11, 3002)]) | set(LEVELS))
    with Pool(14) as pool:
        BR = {b['p']: b for b in pool.map(brandt, BRLEV)}
    print(f"Brandt modules at {len(BR)} prime levels 11..{max(BR)} ({time.time() - t0:.0f} s); max asymmetry after "
          f"symmetrising {max(b['asym'] for b in BR.values()):.1e}", flush=True)
    print("golden sector dimension (B_p(2) eigenvalue phi^-1 or -phi) at the battery levels: " +
          ", ".join(f"{p}: {BR[p]['ngold']}" for p in LEVELS) +
          f"; levels <= 3001 with a golden sector: {sum(1 for b in BR.values() if b['ngold'])} of {len(BR)}; "
          f"with B/sqrt2 at a golden root: {sum(1 for b in BR.values() if b['ngoldN'])}", flush=True)
    gl = [(b['p'], b['ngold']) for b in BR.values() if b['ngold']]
    print(f"   golden levels (p, dim): {gl[:40]}{' ...' if len(gl) > 40 else ''}", flush=True)

    # ---- trace formula check against Sage ----
    Ck = coin_tables()
    PR = pairs()
    bad = 0; tot = 0
    for p in [11, 13, 17, 101, 503, 2003]:
        for (i, j), lst in PR.items():
            tf = sum(d * trace_tf(Ck, p, k) for d, k in lst)
            tot += 1; bad += abs(tf - BR[p]['TQ'][i, j]) > 1e-6 * max(1, abs(tf))
    print(f"trace formula: Tr(B(m)B(n)), m, n in {PP}, at p = 11, 13, 17, 101, 503, 2003 against Sage: {tot - bad} of {tot} agree",
          flush=True)

    # ---- T1: battery windows ----
    print("\n== T1: one level, the battery's eight windows ==", flush=True)
    WIN = {}
    for x in XS:
        L = np.log(x) / 2
        f = (lambda L: (lambda w: be.qbump(np.asarray(w, dtype=float), L)))(L)
        WIN[x] = space(x, [f])
    Dz = np.array([WIN[x]['D'][0, 0] for x in XS])
    print("D_zeta: " + " ".join(f"{v:.5g}" for v in Dz), " (battery.out: 1.35e+04 5386 2540 1181 386.6 216.9 81.77 27.22)", flush=True)
    print("a-vectors a_m = Lambda(m) v(log m), m = " + str(PP) + ":")
    for x in XS:
        print(f"   x = {x:5g}: a(v) = {np.array2string(WIN[x]['A'][0], precision=4)}  a(T2 v) = {np.array2string(WIN[x]['A2'][0], precision=4)}")
    CANDS = ['QE+G', 'QE', 'G', 'Q5', 'phi4', 'QE_U', 'phi4_U']
    T1res = {}
    for p in LEVELS:
        K = forms(BR[p])
        for c in CANDS:
            for kind in (0, 1):
                vals = np.array([evalform(K[c], WIN[x])[kind][0, 0] for x in XS])
                T1res[(p, c, kind)] = (vals / Dz).tolist()
    for kind, name in ((0, 'F(v)'), (1, '8F(v) - F(T2 v)')):
        print(f"\n-- {name}: ratio F/D_zeta per window (x = {XS}) --")
        for c in CANDS:
            for p in LEVELS:
                R = np.array(T1res[(p, c, kind)])
                pos = R[R > 1e-14]
                spread = (R.max() / R.min()) if R.min() > 0 else float('inf')
                print(f"   {c:7s} p {p:5d}: " + " ".join(f"{v:9.3g}" for v in R) +
                      f" | min {R.min():9.3g} max {R.max():9.3g} spread {spread:7.3g}", flush=True)
    out['T1'] = {f"{p}|{c}|{k}": v for (p, c, k), v in T1res.items()}

    # ---- T2: generalized eigenvalues on a basis ----
    print("\n== T2: c_min, c_max of (candidate, D_zeta) on N localized pole-free windows at level y (loc_space: even pairs of "
          "bumps of radius 0.9 L/N at c_j = j L/N, L = log(y)/2, L^2-orthonormalised) ==", flush=True)
    SPN = {}
    for y in YS:
        for N in NB:
            SPN[(y, N)] = loc_space(y, N)
            sp_ = SPN[(y, N)]
            ev = np.linalg.eigvalsh(sp_['D'])
            print(f"y = {y:g} N = {N:2d}: cond(R) {sp_['condR']:.2e}, D_zeta Gram eigenvalues min {ev.min():.4g} max {ev.max():.4g} "
                  f"(cond {sp_['condD']:.2e}), max |pole moment| {sp_['pole']:.1e}", flush=True)
        chk = loc_space(y, 8, T=2000.0)
        print(f"   y = {y:g}, N = 8: T = 2000 vs 3000, max rel diff of the Gram {np.max(np.abs(chk['D'] - SPN[(y, 8)]['D'])) / np.max(np.abs(SPN[(y, 8)]['D'])):.1e}", flush=True)
    T2res = {}
    for y in YS:
        for p in [101, 503, 2003]:
            K = forms(BR[p])
            for c in ['QE+G', 'QE', 'G', 'Q5', 'phi4']:
                line = f"   y {y:4g} p {p:5d} {c:6s}:"
                for kind in (0, 1):
                    for N in NB:
                        Fm = evalform(K[c], SPN[(y, N)])[kind]
                        lo, hi = gen_eig(Fm, SPN[(y, N)]['D'])
                        T2res[(y, p, c, kind, N)] = (lo, hi)
                        line += f" [{lo:9.3g},{hi:9.3g}]"
                    line += "  |" if kind == 0 else ""
                print(line, flush=True)
    print("   (columns: F(v) for N = 4, 8, 16, 32, then the difference version for N = 4, 8, 16, 32)")
    out['T2'] = {f"{k}": v for k, v in T2res.items()}

    # ---- T3: summed over the levels ----
    print("\n== T3: summed over the prime levels 11 <= p <= X ==", flush=True)
    PMAX = 10 ** 7
    sieve = np.ones(PMAX + 1, dtype=bool); sieve[:2] = False
    for i in range(2, int(PMAX ** 0.5) + 1):
        if sieve[i]:
            sieve[i * i::i] = False
    primes = np.nonzero(sieve)[0].astype(np.int64); primes = primes[primes >= 11]
    pf = primes.astype(float); lp = np.log(pf)
    allds = sorted(set(d for k in Ck for d in Ck[k]))
    from sage.all import kronecker_symbol
    mm = np.array(PP, dtype=float); sig = np.array([SIG[m] for m in PP], dtype=float)
    KS = set(k for lst in PR.values() for _d, k in lst)
    Rv = {k: np.zeros(len(primes)) for k in KS}
    for d in allds:
        if not any(d in Ck[k] for k in KS):
            continue
        tab = np.array([int(kronecker_symbol(d, r)) for r in range(abs(d))], dtype=float)
        ch = tab[primes % abs(d)]
        for i in np.nonzero(primes < 17)[0]:
            ch[i] = coin(d, int(primes[i]))
        for k in KS:
            if d in Ck[k]:
                Rv[k] += Ck[k][d] * (1 - ch) / 2
    sqk = lambda k: int(round(np.sqrt(k))) ** 2 == k
    MASS = np.zeros((6, 6))
    for (i, j), lst in PR.items():
        MASS[i, j] = sum(d for d, k in lst if sqk(k)) / (PP[i] * PP[j])
    print(f"mass form (the (p-1)/24 terms of the trace formula, per unit of (p-1)/12), in a = (a_m), m = {PP}:\n{np.array2string(MASS, precision=4)}")
    XL = [100, 300, 1000, 3001, 10 ** 4, 10 ** 5, 10 ** 6, 10 ** 7]
    SUM = {}
    for wname in ('riesz', 'equal'):
        for X in XL:
            sel = pf <= X
            w = (lp * (X / pf - 1) if wname == 'riesz' else np.ones_like(pf)) * sel
            W0 = w.sum(); fac = 12 / (pf - 1)
            A_ = np.zeros((6, 6)); B_ = np.zeros((6, 6))
            for (i, j), lst in PR.items():
                rem = sum(d * Rv[k] for d, k in lst) - sig[i] * sig[j]          # trace minus mass minus photon, per level
                A_[i, j] = (np.sum(w * fac * rem) / W0 + np.sum(w * fac * (pf - 1) / 12) / W0 * MASS[i, j] * (PP[i] * PP[j])) / (PP[i] * PP[j])
                B_[i, j] = np.sum(w * rem) / W0 / (PP[i] * PP[j])
            SUM[(wname, X)] = dict(A=A_, B=B_)
    # check the trace-formula QE against the Brandt-module QE at p = 2003
    b = BR[2003]; K = forms(b)['QE']
    Ktf = np.zeros((6, 6))
    for (i, j), lst in PR.items():
        Ktf[i, j] = 12 / 2002 * (sum(d * trace_tf(Ck, 2003, k) for d, k in lst) - sig[i] * sig[j]) / (PP[i] * PP[j])
    print(f"QE form at p = 2003, trace formula vs Brandt module: max diff {np.max(np.abs(Ktf - K)):.1e}", flush=True)
    # Brandt-module sums of 3/4 QE + 2 G and of G, levels 11..X <= 3001
    BRS = {}
    for wname in ('riesz', 'equal'):
        for X in [100, 300, 1000, 3001]:
            ps = [p for p in BR if p <= X]
            ws = np.array([np.log(p) * (X / p - 1) if wname == 'riesz' else 1.0 for p in ps])
            QG = sum(wi * forms(BR[p])['QE+G'] for wi, p in zip(ws, ps)) / ws.sum()
            Gn = sum(wi * forms(BR[p])['G'] for wi, p in zip(ws, ps)) / ws.sum()
            Gt = sum(wi * forms(BR[p])['G'] * (p - 1) / 12 for wi, p in zip(ws, ps)) / ws.sum()
            QEb = sum(wi * forms(BR[p])['QE'] for wi, p in zip(ws, ps)) / ws.sum()
            BRS[(wname, X)] = dict(QG=QG, Gn=Gn, Gt=Gt, QEb=QEb)
            print(f"   Brandt sums {wname:5s} X {X:5d}: |QE(Brandt) - QE(trace formula)| {np.max(np.abs(QEb - SUM[(wname, X)]['A'])):.1e}; "
                  f"max |G| entry, normalised {np.max(np.abs(Gn)):.3g}, unnormalised (p-1)/12 G {np.max(np.abs(Gt)):.3g}", flush=True)

    def report(label, K):
        R = np.array([evalform(K, WIN[x])[0][0, 0] for x in XS]) / Dz
        Rd = np.array([evalform(K, WIN[x])[1][0, 0] for x in XS]) / Dz
        sp = lambda R: (R.max() / R.min()) if R.min() > 0 else float('inf')
        s = f"   {label:28s} F: " + " ".join(f"{v:8.3g}" for v in R) + f" spread {sp(R):7.3g} | diff: " + \
            " ".join(f"{v:8.3g}" for v in Rd) + f" spread {sp(Rd):7.3g}"
        ge = []
        for y in YS:
            for kind in (0, 1):
                for N in (8, 32):
                    Fm = evalform(K, SPN[(y, N)])[kind]
                    ge.append(gen_eig(Fm, SPN[(y, N)]['D']))
        return s, R.tolist(), Rd.tolist(), ge
    print("\n-- summed forms: ratio to D_zeta on the battery windows, F and difference version --", flush=True)
    T3res = {}
    rows = [('MASS (limit of QE, A)', MASS)]
    for wname in ('riesz', 'equal'):
        for X in XL:
            rows.append((f"QE A {wname} X={X}", SUM[(wname, X)]['A']))
        for X in XL:
            rows.append((f"QE B {wname} X={X}", SUM[(wname, X)]['B']))
        for X in [100, 300, 1000, 3001]:
            rows.append((f"QE+G A {wname} X={X}", BRS[(wname, X)]['QG']))
        for X in [100, 300, 1000, 3001]:
            rows.append((f"G B {wname} X={X}", BRS[(wname, X)]['Gt']))
    for label, K in rows:
        s, R, Rd, ge = report(label, K)
        T3res[label] = dict(R=R, Rd=Rd, ge=ge)
        print(s, flush=True)
    print("\n-- summed forms: [c_min, c_max] at y = 5, 11, 17; per y: F N=8, F N=32, diff N=8, diff N=32 --", flush=True)
    for label, _K in rows:
        ge = T3res[label]['ge']
        print(f"   {label:28s} " + " ".join(f"[{a:8.3g},{b:8.3g}]" for a, b in ge), flush=True)
    out['T3'] = T3res

    # ---- T4: control, a planted off-line pair ----
    print("\n== T4: control ==", flush=True)
    Z = zeros_upto(1200)
    print(f"{len(Z)} zeros of zeta up to 1200 (PARI lfunzeros)")
    for x in [5.0, 7.0, 11.0, 17.0]:
        sp = WIN[x]
        gz = np.array([ghat_complex(sp, g)[0] for g in Z])
        Dzero = np.sum(16 * np.sin(Z * L2) ** 2 * gz ** 2)
        print(f"   x = {x:4g}: D_zeta prime side {sp['D'][0, 0]:.6g}, zero side (gamma <= 1200) {Dzero:.6g}", flush=True)
    y = 17.0; N = 16
    sp = SPN[(y, N)]
    best = None
    for delta in (0.1, 0.25, 0.4):
        for g0 in np.arange(2.0, 60.01, 0.5):
            z = g0 + 1j * delta
            u = ghat_complex(sp, z); s2 = np.sin(z * L2) ** 2
            v = np.sqrt(16 * s2) * u
            Delta = 2 * np.real(np.outer(v, v))
            from scipy.linalg import eigh
            ev, V = eigh(sp['D'] + Delta, sp['D'])
            if best is None or ev[0] < best[0]:
                best = (ev[0], g0, delta, V[:, 0], Delta)
            if g0 in (14.0, 30.0) and delta == 0.25:
                print(f"   planted 1/2 +- {delta} + i {g0}: min generalized eigenvalue of (D_zeta + Delta, D_zeta) on y = 17, N = 16: {ev[0]:.4g}")
    ev0, g0, delta, vstar, Delta = best
    Dp = float(vstar @ (sp['D'] + Delta) @ vstar); D0 = float(vstar @ sp['D'] @ vstar)
    print(f"   most negative: pair 1/2 +- {delta} + i {g0}: on the window v* (its eigenvector) D_zeta = {D0:.4g}, planted D' = {Dp:.4g}",
          flush=True)
    for p in [101, 2003]:
        K = forms(BR[p])
        for c in ['QE+G', 'QE', 'phi4']:
            Fv = float(vstar @ evalform(K[c], sp)[0] @ vstar); Fd = float(vstar @ evalform(K[c], sp)[1] @ vstar)
            lo, hi = T2res[(y, p, c, 0, N)]
            print(f"   p {p:5d} {c:5s}: F(v*) = {Fv:.4g}, F(v*)/c_max = {Fv / hi if hi > 0 else float('nan'):.4g} vs D'(v*) = {Dp:.4g}"
                  f" -> lower bound {'violated' if (hi > 0 and Fv / hi > Dp) or Fv > Dp else 'holds'}; diff version {Fd:.4g}", flush=True)
    for label in ['MASS (limit of QE, A)', 'QE B riesz X=10000000']:
        K = dict(rows)[label]
        Fv = float(vstar @ evalform(K, sp)[0] @ vstar)
        print(f"   {label}: F(v*) = {Fv:.4g} vs D'(v*) = {Dp:.4g}", flush=True)
    for x in XS[4:]:
        spx = WIN[x]
        u = ghat_complex(spx, g0 + 1j * delta)[0]
        Dx = spx['D'][0, 0] + 2 * np.real(16 * np.sin((g0 + 1j * delta) * L2) ** 2 * u ** 2)
        print(f"   battery window x = {x:g}: D' = {Dx:.4g} (D_zeta {spx['D'][0, 0]:.4g})")
    json.dump(out, open(os.path.join(HERE, 'phi4_lower.json'), 'w'), indent=0, default=float)
    print(f"elapsed {time.time() - t0:.0f} s")
