"""Phase B of the Block4 port (feasibility, not a receipt): the level-4 block in Sage, from the minorant's exact data.

The block of RH.LevelFour.Band.Block4 (x = 4, T = 130, J = 150, half-width a = log 2), computed the way the kernel certificate
will compute it (compute/sage/kernel_block/entries.py's construction, with the minorant of gen_minorant4.py):
  B = 2a m m^T + (mu - lam) G' + (a/pi) X,   X = (K A) H (K A)^T,   A = diag(a^(2n)),   H_nm = mu_(n+m) = int_0^T t^(2(n+m)) l,
  K_in = sum_j Lam_ij 2(-1)^n/((2n)!(2j+2n+1)),  m_i = sum_j Lam_ij int_{-1}^{1} u^(2j) cosh(a u/2) du,  G' = diag(2/(4i+1)),
  mu = k(T) - 2S (arb: Re psi(1/4 + i T/2) - log pi - 2 sum_{n<=4} Lambda(n)/sqrt n), lam = 10^-40.
The moments are exact rationals (Sage QQ) from minorant4.json: l = G(t/T) - P_q((t - c)/w) on piece q. The products are arb
balls (ComplexBallField matrices, FLINT's acb_mat). The Taylor tail of K beyond NSER is added as a radius. Positivity: an LDL^T of
Bhat = D^(-1/2) B D^(-1/2) (D = diag G') in balls, all pivots positive; lambda_min located by inertia (LDL of Bhat - sigma I).
Usage (repository root): sage -python intake/raw/plans_2026-11-19/block4_kernel/block4_arb.py
"""
import json, os, time
from sage.all import QQ, ZZ, RealBallField, ComplexBallField, RealField, matrix, binomial, factorial, PolynomialRing

HERE = os.path.dirname(os.path.abspath(__file__))
PREC = int(os.environ.get('B4_PREC', 1400))
J = int(os.environ.get('B4_J', 150))
NSER = int(os.environ.get('B4_NSER', 320))
T = 130
LAM = QQ(1) / 10 ** 40
RB, CB = RealBallField(PREC), ComplexBallField(PREC)
t_start = time.time()


def log(*a):
    print(f"[{time.time() - t_start:7.1f} s]", *a, flush=True)


d = json.load(open(os.path.join(HERE, 'minorant4.json')))
P, DEN = d['P'], d['DEN']
assert d['T'] == T
ev = [QQ(int(e)) / 2 ** P for e in d['evens']]
R = PolynomialRing(QQ, 'tau'); tau = R.gen()
pieces = []
for pc in d['pieces']:
    c, w = QQ(pc['C']) / DEN, QQ(pc['W']) / DEN
    t0, t1 = QQ(pc['T0']) / DEN, QQ(pc['T1']) / DEN
    poly = sum(QQ(int(x)) / 2 ** P * ((tau - c) / w) ** m for m, x in enumerate(d['pieces'][len(pieces)]['Pi']))
    pieces.append((t0, t1, poly))
log(f"minorant: {len(ev)} global coefficients, {len(pieces)} pieces; PREC {PREC}, J {J}, NSER {NSER}")

# ---- exact moments mu_s = int_0^T t^(2s) l
S = 2 * NSER - 1
mom = []
TT = QQ(T)
for s in range(S):
    g = TT ** (2 * s + 1) * sum(ev[k] / (2 * s + 2 * k + 1) for k in range(len(ev)))
    for (t0, t1, poly) in pieces:
        for j, cj in enumerate(poly.list()):
            if cj:
                e = 2 * s + j + 1
                g -= cj * (t1 ** e - t0 ** e) / e
    mom.append(g)
log("moments (exact):", S, " mu_0 =", RealField(60)(mom[0]), " mu_1 =", RealField(60)(mom[1]))

# ---- Legendre, K, A, m
Lam = [[QQ(0)] * J for _ in range(J)]
for i in range(J):
    for j in range(i + 1):
        Lam[i][j] = QQ((-1) ** (i - j) * binomial(2 * i, i - j) * binomial(2 * i + 2 * j, 2 * i)) / 2 ** (2 * i)
a = RB(2).log()
fact2 = [factorial(2 * n) for n in range(NSER + 1)]
K = [[sum(Lam[i][j] * 2 * (-1) ** n / (fact2[n] * (2 * j + 2 * n + 1)) for j in range(i + 1)) for n in range(NSER)] for i in range(J)]
log("K (exact)")
# Taylor tail of c_i(tau) beyond NSER on tau <= T, as a radius: sum_{n>=N} |K_in| (aT)^(2n) <= tail_i
aT = a * T
lam_abs = [sum(abs(Lam[i][j]) for j in range(i + 1)) for i in range(J)]
N2 = 2 * NSER
geo = 1 / (1 - aT ** 2 / ((N2 + 1) * (N2 + 2)))
tail = [RB(2 * lam_abs[i]) * aT ** N2 / (fact2[NSER] * (N2 + 1)) * geo for i in range(J)]
log("K tail bound, max over i:", max(t.upper() for t in tail))
apow = [a ** (2 * n) for n in range(NSER)]
KA = matrix(CB, J, NSER, [CB(RB(K[i][n]) * apow[n]) for i in range(J) for n in range(NSER)])
H = matrix(CB, NSER, NSER, [CB(RB(mom[n + m])) for n in range(NSER) for m in range(NSER)])
log("KA, H as balls")
X = KA * H * KA.transpose()
log("X = KA H KA^T (acb_mat)")
# tail contribution: |X_ik - X~_ik| <= (1/a^2) int_0^T (|c~_i| t_k + t_i |c~_k| + t_i t_k) |l|, with |c~_i| <= 2 (|c_i| <= 2a)
absl = sum(abs(ev[k]) for k in range(len(ev))) + max(sum(abs(cj) * QQ(T) ** j for j, cj in enumerate(poly.list())) for (_, _, poly) in pieces)
lbound = RB(absl) * T
Mj = []
for j in range(J):
    sm = sum((a / 2) ** (2 * n) * 2 / (fact2[n] * (2 * j + 2 * n + 1)) for n in range(70))
    Mj.append(sm.add_error((a / 2) ** 140 * 2 / factorial(140)))
mvec = [sum(RB(Lam[i][j]) * Mj[j] for j in range(i + 1)) for i in range(J)]
k_T = CB(QQ(1) / 4, QQ(T) / 2).psi().real() - RB.pi().log()
Ssum = RB(2).log() / RB(2).sqrt() + RB(3).log() / RB(3).sqrt() + RB(2).log() / 2
mu = k_T - 2 * Ssum
log("mu = k(T) - 2S =", mu)
pi = RB.pi()
Gd = [QQ(2) / (4 * i + 1) for i in range(J)]
Bh = matrix(CB, J, J)
for i in range(J):
    for k in range(J):
        x = 2 * a * mvec[i] * mvec[k] + a / pi * X[i, k].real()
        err = a / pi * (2 * tail[i] + 2 * tail[k] + tail[i] * tail[k]) * lbound / a ** 2
        x = x.add_error(err.upper())
        if i == k:
            x += (mu - RB(LAM)) * RB(Gd[i])
        Bh[i, k] = CB(x / (RB(Gd[i]).sqrt() * RB(Gd[k]).sqrt()))
log("Bhat as balls; max radius", max(Bh[i, k].real().rad() for i in range(J) for k in range(J)))


def ldl_pivots(M, sigma):
    n = M.nrows()
    A = [[M[i, k].real() - (sigma if i == k else 0) for k in range(n)] for i in range(n)]
    L = [[RB(0)] * n for _ in range(n)]
    Dv = []
    for j in range(n):
        dj = A[j][j] - sum(L[j][k] ** 2 * Dv[k] for k in range(j))
        Dv.append(dj)
        for i in range(j + 1, n):
            L[i][j] = (A[i][j] - sum(L[i][k] * L[j][k] * Dv[k] for k in range(j))) / dj
    return Dv


piv = ldl_pivots(Bh, RB(0))
pos = all(p > 0 for p in piv)
log(f"LDL of Bhat in balls: all {J} pivots positive: {pos}; min pivot {min(p.lower() for p in piv)}")
# lambda_min by inertia on the midpoint matrix
RF = RealField(PREC)
Mid = matrix(RF, J, J, [Bh[i, k].real().mid() for i in range(J) for k in range(J)])


def neg_count(sig):
    n = J
    A = [[Mid[i, k] - (sig if i == k else 0) for k in range(n)] for i in range(n)]
    L = [[RF(0)] * n for _ in range(n)]
    Dv = []
    for j in range(n):
        dj = A[j][j] - sum(L[j][k] ** 2 * Dv[k] for k in range(j))
        Dv.append(dj)
        for i in range(j + 1, n):
            L[i][j] = (A[i][j] - sum(L[i][k] * L[j][k] * Dv[k] for k in range(j))) / dj
    return sum(1 for v in Dv if v < 0)


lo, hi = RF(0), RF(1)
if neg_count(lo) == 0:
    for _ in range(45):
        midv = (lo + hi) / 2
        if neg_count(midv) == 0:
            lo = midv
        else:
            hi = midv
    log(f"lambda_min(Bhat) in [{lo.n(20)}, {hi.n(20)}] (midpoint matrix, inertia bisection); receipt arb lambda_cert 3.2938e-13")
json.dump(dict(J=J, NSER=NSER, PREC=PREC, mu=str(mu), all_pivots_positive=bool(pos),
               min_pivot_lower=str(min(p.lower() for p in piv)), lam_min_lo=str(lo), lam_min_hi=str(hi),
               seconds=time.time() - t_start), open(os.path.join(HERE, f'block4_arb_J{J}.json'), 'w'), indent=1)
log("done")
