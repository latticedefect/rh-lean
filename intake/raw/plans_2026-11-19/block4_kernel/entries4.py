"""Phase B of the Block4 port (feasibility, not a receipt): the level-4 block (x = 4, T = 130, J = 150, a = log 2, teeth 2, 3, 4)
the way the kernel will compute it. A parameterized copy of compute/sage/kernel_block/entries.py (read end to end); X is computed
row-parallel. Original docstring:
kernel_block entries (registered: compute/receipts/2026-11-08_kernel_block_entries/proposal.md).

The level-3 block (x = 7/2, T = 70, J = 70) recomputed the way the kernel will compute it: no quadrature and no digamma
value inside the block. A minorant l <= m - mu on (0, 70] that is a polynomial on each piece is built from
  m - mu = -E(t) + 2 sum_{p=2,3} w_p (1 - cos(t log p)),   E(t) = k(70) - k(t) = sum_n eTerm(35^2, t^2/4, n)   (hasSum_termK),
  E <= sum_{n<N} eTerm + tailHi(N - 19/4, 35^2, t^2/4)                                                    (tail_enclosure),
  on a piece [t0, t1], centre c, half-width w, h = t - c:  4b/(4b^2 + t^2) = 2 Im 1/(z + h),  z = c - 2bi,
     1/(z + h) = sum_{m<M} (-h)^m z^(-m-1) + (-h)^M z^(-M)/(z + h),   |2 Im rem| <= w^M/(b |z|^M),
  1 - cos x >= 1 - sum_{n<=D} (-1)^n x^(2n)/(2n)! - x^(2D+2)/(2D+2)!,
and the block in the scaled Legendre basis q_i(u) = P_{2i}(u), u = w/a:
  B = 2a m m^T + (mu_lo - lam) G' + (a/pi) X,   X = (K A) H (K A)^T,   A = diag(a^(2n)),   H_{nm} = mu_{n+m} = int_0^70 t^(2(n+m)) l,
  K_{in} = sum_j Lam_{ij} 2(-1)^n/((2n)!(2j+2n+1)),   m_i = sum_j Lam_{ij} sum_n (a/2)^(2n) 2/((2n)!(2j+2n+1)),   G' = Lam H0 Lam^T.
Reports lambda_min(G'^(-1/2) B G'^(-1/2)), the minorant's defect on a grid against mpmath's digamma, and whether a rounded
L D L^T + Gershgorin certificate (exact Fractions) closes for B with an assumed entry radius.

Usage (repository root): sage -python compute/sage/kernel_block/entries.py <out_dir>
"""
import sys, os, json, time
from fractions import Fraction
from math import comb, factorial
import mpmath as mp
from multiprocessing import Pool

DPS = int(os.environ.get('E4_DPS', 200))
J = int(os.environ.get('E4_J', 150))
T = 130
U = 65 ** 2
NHEAD = int(os.environ.get('E4_NHEAD', 8000))
KAPPA = mp.mpf(3) / 10
MDEG = 30
DPRIME = int(os.environ.get('E4_DPRIME', 300))
NSER = int(os.environ.get('E4_NSER', 320))
LAM = Fraction(1, 10 ** 40)
RADIUS = Fraction(1, 10 ** int(os.environ.get('E4_RADEXP', 24)))
PBITS = int(os.environ.get('E4_PBITS', 320))
GRID = 3000
REC_LAMBDA = mp.mpf('3.293805989311407e-13')   # receipt 2026-11-18_band_level_four_t130, lambda_cert (arb)
NPROC = int(os.environ.get('E4_NPROC', 15))


def mpq(q):
    return mp.mpf(q.numerator) / q.denominator


def legendre_even(J):
    """Lam[i][j]: coefficient of u^(2j) in P_{2i}(u)."""
    L = [[Fraction(0)] * J for _ in range(J)]
    for i in range(J):
        for j in range(i + 1):
            L[i][j] = Fraction((-1) ** (i - j) * comb(2 * i, i - j) * comb(2 * i + 2 * j, 2 * i), 2 ** (2 * i))
    return L


def make_pieces():
    ts = [Fraction(0)]
    while ts[-1] < T:
        t0 = mpq(ts[-1])
        k = KAPPA
        A_ = 1 - k * k
        B_ = -2 * k * k * t0
        C_ = -k * k * (t0 * t0 + mp.mpf(1) / 4)
        w = (-B_ + mp.sqrt(B_ * B_ - 4 * A_ * C_)) / (2 * A_)
        t1 = Fraction(int(mp.floor((t0 + 2 * w) * 64)), 64)
        if t1 >= T:
            t1 = Fraction(T)
        ts.append(t1)
    return ts


_XG = {}


def _xinit(dps, KA, mom):
    mp.mp.dps = dps
    _XG['KA'] = KA; _XG['mom'] = mom


def _xrow(i):
    KA, mom = _XG['KA'], _XG['mom']
    nser = len(KA[i])
    Yi = [mp.fsum(KA[i][n] * mom[n + m] for n in range(nser)) for m in range(nser)]
    return [mp.fsum(Yi[m] * KA[k][m] for m in range(nser)) for k in range(len(KA))]


def tailhi_poly(s0, u):
    """tailHi(s0, u, v) as {power of t: coeff}, v = t^2/4."""
    Q1 = 1 / ((4 + s0) * (5 + s0))
    Q2 = 1 / ((3 + s0) * (4 + s0) * (5 + s0) * (6 + s0))
    Q3 = 1 / ((2 + s0) * (3 + s0) * (4 + s0) * (5 + s0) * (6 + s0) * (7 + s0))
    Q4 = 1 / ((1 + s0) * (2 + s0) * (3 + s0) * (4 + s0) * (5 + s0) * (6 + s0) * (7 + s0) * (8 + s0))
    c1 = Q1 / 2 - Q2 / 4 + 5 * (Q3 / 6)
    c2 = Q2 / 4 - 5 * (Q3 / 6)
    c3 = Q3 / 6
    c4 = Q4 / 8
    # (u - v) c1 - (u^2 - v^2) c2 + (u^3 - v^3) c3 + v^4 c4, v = t^2/4
    p = {0: u * c1 - u ** 2 * c2 + u ** 3 * c3}
    p[2] = -c1 / 4
    p[4] = c2 / 16
    p[6] = -c3 / 64
    p[8] = c4 / 256
    return p


def main(out_dir):
    mp.mp.dps = DPS
    os.makedirs(out_dir, exist_ok=True)
    t_start = time.time()
    rep = dict(params=dict(J=J, T=T, NHEAD=NHEAD, KAPPA=str(KAPPA), MDEG=MDEG, DPRIME=DPRIME, NSER=NSER, LAM=str(LAM),
                           RADIUS=str(RADIUS), PBITS=PBITS, DPS=DPS))
    a = mp.log(mp.mpf(4)) / 2
    PI = mp.pi
    l2, l3, l4 = mp.log(2), mp.log(3), mp.log(4)
    w2, w3, w4 = l2 / mp.sqrt(2), l3 / mp.sqrt(3), l2 / 2

    # ---- the minorant l
    ts = make_pieces()
    rep["pieces"] = [str(t) for t in ts]
    pieces = []
    for q in range(len(ts) - 1):
        t0, t1 = mpq(ts[q]), mpq(ts[q + 1])
        c, w = (t0 + t1) / 2, (t1 - t0) / 2
        coef = [mp.mpf(0)] * MDEG
        rem = mp.mpf(0)
        ratio_max = mp.mpf(0)
        for n in range(NHEAD):
            b = n + mp.mpf(1) / 4
            z = mp.mpc(c, -2 * b)
            zi = 1 / z
            pw = zi
            for m in range(MDEG):
                coef[m] += 2 * (-1) ** m * pw.imag
                pw *= zi
            az = abs(z)
            rem += w ** MDEG / (b * az ** MDEG)
            ratio_max = max(ratio_max, w / az)
        pieces.append(dict(t0=t0, t1=t1, c=c, w=w, coef=coef, rem=rem, ratio=ratio_max))
    rep["piece_ratio_max"] = float(max(p["ratio"] for p in pieces))
    rep["piece_rem_max"] = float(max(p["rem"] for p in pieces))
    CU = mp.fsum((n + mp.mpf(1) / 4) / ((n + mp.mpf(1) / 4) ** 2 + U) for n in range(NHEAD))
    s0 = mp.mpf(NHEAD) - mp.mpf(19) / 4
    th = tailhi_poly(s0, mp.mpf(U))
    g = {}   # global part: C_U - tailHi + 2 sum_p w_p L_p
    g[0] = CU
    for k_, v_ in th.items():
        g[k_] = g.get(k_, 0) - v_
    for wp, lp in ((w2, l2), (w3, l3), (w4, l4)):
        for n in range(1, DPRIME + 1):
            g[2 * n] = g.get(2 * n, 0) - 2 * wp * (-1) ** n * lp ** (2 * n) / mp.factorial(2 * n)
        g[2 * DPRIME + 2] = g.get(2 * DPRIME + 2, 0) - 2 * wp * lp ** (2 * DPRIME + 2) / mp.factorial(2 * DPRIME + 2)

    def ell(t):
        val = mp.fsum(cf * t ** k_ for k_, cf in g.items())
        for p in pieces:
            if p["t0"] <= t <= p["t1"]:
                h = t - p["c"]
                return val - (mp.fsum(p["coef"][m] * h ** m for m in range(MDEG)) + p["rem"])
        raise ValueError(t)

    # ---- defect against the true m - mu (mpmath digamma)
    mp.mp.dps = 260
    k70 = mp.digamma(mp.mpf(1) / 4 + 1j * mp.mpf(T) / 2).real
    def true_f(t):
        kt = mp.digamma(mp.mpf(1) / 4 + 1j * t / 2).real
        return -(k70 - kt) + 2 * (w2 * (1 - mp.cos(t * l2)) + w3 * (1 - mp.cos(t * l3)) + w4 * (1 - mp.cos(t * l4)))
    mp.mp.dps = DPS
    dmin, dmax, tmin, tmax = None, None, None, None
    grid = [mp.mpf(T) * (i + 1) / GRID for i in range(GRID)] + [p["t0"] for p in pieces[1:]] + [mp.mpf(10) ** -6]
    for t in grid:
        d = true_f(t) - ell(t)
        if dmin is None or d < dmin:
            dmin, tmin = d, t
        if dmax is None or d > dmax:
            dmax, tmax = d, t
    rep["defect_min"] = float(dmin)
    rep["defect_min_at"] = float(tmin)
    rep["defect_max"] = float(dmax)
    rep["defect_max_at"] = float(tmax)
    rep["elapsed_minorant_s"] = time.time() - t_start
    print("minorant: pieces", len(pieces), "defect min/max", float(dmin), float(dmax), flush=True)

    # ---- moments mu_s = int_0^70 t^(2s) l, s < 2 NSER - 1
    S = 2 * NSER - 1
    mom = [mp.mpf(0)] * S
    Tm = mp.mpf(T)
    for s in range(S):
        mom[s] = mp.fsum(cf * Tm ** (2 * s + k_ + 1) / (2 * s + k_ + 1) for k_, cf in g.items())
    for p in pieces:
        t0, t1, c = p["t0"], p["t1"], p["c"]
        nmax = 2 * S + MDEG + 2
        I0 = [(t1 ** (n + 1) - t0 ** (n + 1)) / (n + 1) for n in range(nmax + 1)]
        Icur = I0
        tab = [I0]
        for m in range(1, MDEG):
            Inew = [Icur[n + 1] - c * Icur[n] for n in range(nmax - m + 1)]
            tab.append(Inew)
            Icur = Inew
        for s in range(S):
            mom[s] -= mp.fsum(p["coef"][m] * tab[m][2 * s] for m in range(MDEG)) + p["rem"] * tab[0][2 * s]
    if os.environ.get('E4_DEBUG'):
        for sdbg in (0, 1, 5, 40, 200):
            q = mp.quad(lambda t: t ** (2 * sdbg) * ell(t), [mpq(x) for x in ts])
            print(f"debug mom[{sdbg}] formula {mp.nstr(mom[sdbg], 12)}  quad {mp.nstr(q, 12)}", flush=True)
    rep["elapsed_moments_s"] = time.time() - t_start
    print("moments done", flush=True)

    # ---- Legendre data
    Lam = legendre_even(J)
    H0 = [[Fraction(2, 2 * j + 2 * k + 1) for k in range(J)] for j in range(J)]
    LH = [[sum(Lam[i][j] * H0[j][k] for j in range(i + 1)) for k in range(J)] for i in range(J)]
    Gp = [[sum(LH[i][k] * Lam[l][k] for k in range(l + 1)) for l in range(J)] for i in range(J)]
    diag_ok = all(Gp[i][l] == (Fraction(2, 4 * i + 1) if i == l else 0) for i in range(J) for l in range(J))
    rep["Gprime_is_diag_2_over_4i_plus_1"] = diag_ok
    Lmp = [[mpq(Lam[i][j]) for j in range(J)] for i in range(J)]
    K = [[mp.fsum(Lmp[i][j] * 2 * (-1) ** n / (mp.factorial(2 * n) * (2 * j + 2 * n + 1)) for j in range(i + 1))
          for n in range(NSER)] for i in range(J)]
    M = [mp.fsum((a / 2) ** (2 * n) * 2 / (mp.factorial(2 * n) * (2 * j + 2 * n + 1)) for n in range(80)) for j in range(J)]
    mvec = [mp.fsum(Lmp[i][j] * M[j] for j in range(i + 1)) for i in range(J)]

    # ---- X = (K A) H (K A)^T
    KA = [[K[i][n] * a ** (2 * n) for n in range(NSER)] for i in range(J)]
    # X = KA H KA^T with H_nm = mom[n + m], in Sage's MPFR matrices (the row-parallel mpmath version lost precision in its
    # workers: debug check X00 against the serial sum and quadrature, 2026-11-19)
    from sage.all import RealField, matrix
    R = RealField(int(DPS * 3.33) + 40)
    KAm = matrix(R, J, NSER, [R(mp.nstr(KA[i][n], DPS + 10)) for i in range(J) for n in range(NSER)])
    Hm = matrix(R, NSER, NSER, [R(mp.nstr(mom[n + m], DPS + 10)) for n in range(NSER) for m in range(NSER)])
    Xm = KAm * Hm * KAm.transpose()
    X = [[mp.mpf(str(Xm[i, k])) for k in range(J)] for i in range(J)]
    if os.environ.get('E4_DEBUG'):
        q00 = mp.quad(lambda t: (2 * mp.sin(a * t) / t) ** 2 * ell(t), [mpq(x) for x in ts]) / a ** 2
        Yser = mp.fsum(KA[0][n] * KA[0][m] * mom[n + m] for n in range(NSER) for m in range(NSER))
        print(f"debug X00 parallel {mp.nstr(X[0][0], 15)}  serial {mp.nstr(Yser, 15)}  quad {mp.nstr(q00, 15)}", flush=True)
        print("debug dps in parent", mp.mp.dps, " KA[0][:3]", [mp.nstr(v, 8) for v in KA[0][:3]], flush=True)
        sys.exit(0)
    rep["elapsed_X_s"] = time.time() - t_start
    print("X done", flush=True)

    # ---- B and its normalised form
    mp.mp.dps = DPS
    k70 = mp.digamma(mp.mpf(1) / 4 + 1j * mp.mpf(T) / 2).real
    mu_true0 = k70 - mp.log(PI) - 2 * (w2 + w3 + w4)
    MU_LO = Fraction(int(mp.floor(mu_true0 * 10 ** 14)), 10 ** 14)
    rep['MU_LO'] = str(MU_LO)
    mu_lam = mpq(MU_LO - LAM)
    B = [[2 * a * mvec[i] * mvec[k] + (mu_lam * mpq(Gp[i][k]) if i == k else 0) + a / PI * X[i][k] for k in range(J)]
         for i in range(J)]
    dg = [mp.sqrt(mpq(Gp[i][i])) for i in range(J)]
    Bh = [[B[i][k] / (dg[i] * dg[k]) for k in range(J)] for i in range(J)]
    sym = max(abs(Bh[i][k] - Bh[k][i]) for i in range(J) for k in range(J))
    rep["Bhat_asym"] = float(sym)
    mp.mp.dps = 60
    E, _ = mp.eigsy(mp.matrix([[Bh[i][k] for k in range(J)] for i in range(J)]))
    ev = sorted(E[i] for i in range(J))
    mp.mp.dps = DPS
    lam_min = ev[0]
    rep["lambda_min_Bhat"] = float(lam_min)
    rep["lambda_first4"] = [float(e) for e in ev[:4]]
    rep["lambda_max"] = float(ev[-1])
    mu_true = k70 - mp.log(PI) - 2 * (w2 + w3 + w4)   # k(T) = Re psi - log pi
    rep["mu_true"] = mp.nstr(mu_true, 25)
    recon = lam_min + mpq(LAM) + (mu_true - mpq(MU_LO))
    rep["lambda_min_plus_lam_plus_mu_gap"] = float(recon)
    rep["receipt_lambda_float"] = float(REC_LAMBDA)
    rep["recon_minus_receipt"] = float(recon - REC_LAMBDA)
    print("lambda_min", float(lam_min), "recon - receipt", float(recon - REC_LAMBDA), flush=True)

    # ---- rounded L D L^T + Gershgorin certificate
    shift = lam_min / 2
    Ash = [[Bh[i][k] - (shift if i == k else 0) for k in range(J)] for i in range(J)]
    Lf = [[mp.mpf(0)] * J for _ in range(J)]
    Df = [mp.mpf(0)] * J
    for j in range(J):
        Df[j] = Ash[j][j] - mp.fsum(Lf[j][k] ** 2 * Df[k] for k in range(j))
        Lf[j][j] = mp.mpf(1)
        for i in range(j + 1, J):
            Lf[i][j] = (Ash[i][j] - mp.fsum(Lf[i][k] * Lf[j][k] * Df[k] for k in range(j))) / Df[j]
    scale = 2 ** PBITS
    def rnd(x):
        return Fraction(int(mp.nint(x * scale)), scale)
    At = [[rnd(Bh[i][k]) for k in range(J)] for i in range(J)]
    for i in range(J):
        for k in range(i):
            At[i][k] = At[k][i]   # symmetric by construction
    Lt = [[rnd(Lf[i][k]) if k < i else (Fraction(1) if k == i else Fraction(0)) for k in range(J)] for i in range(J)]
    Dt = [Fraction(int(mp.floor(Df[k] * scale)), scale) for k in range(J)]
    rep["D_min"] = float(min(Dt))
    rep["L_max_abs"] = float(max(abs(Lf[i][k]) for i in range(J) for k in range(i)))
    rho = RADIUS * J
    slack_min = None
    for i in range(J):
        row = []
        for k in range(J):
            ldl = sum(Lt[i][t] * Dt[t] * Lt[k][t] for t in range(min(i, k) + 1))
            row.append(At[i][k] - ldl - (rho if i == k else 0))
        sl = row[i] - sum(abs(row[k]) for k in range(J) if k != i)
        slack_min = sl if slack_min is None else min(slack_min, sl)
    rep["gershgorin_slack_min"] = float(slack_min)
    rep["certificate_closes"] = bool(min(Dt) >= 0 and slack_min >= 0)
    rep["elapsed_s"] = time.time() - t_start
    print("certificate", rep["certificate_closes"], "slack", float(slack_min), "elapsed", rep["elapsed_s"], flush=True)
    with open(os.path.join(out_dir, "entries.json"), "w") as f:
        json.dump(rep, f, indent=1)


if __name__ == "__main__":
    main(sys.argv[1])
