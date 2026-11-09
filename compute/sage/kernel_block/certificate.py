"""kernel_block certificate generator (exact integers and Fractions; mpmath only for the LDL^T factors).

Input: a minorant l as JSON {"glob": [q...], "pieces": [{"t0","t1","c","w","coeffs":[q...]}...]} (rationals as "p/q"; the
representation of KernelBlock/Poly.lean: on (t0, t1], l(t) = G(t/70) - P((t - c)/w)). Output: the Lean data module the kernel
checks (KernelBlock/CertData.lean) and a JSON report. Every check the kernel will run is mirrored here first, exactly.

Pipeline (scale 2^-PW for the fixed-point tables):
  mu_s = int_0^70 t^(2s) l (exact),  Hm_s = floor(mu_s / 70^(2s) 2^PW),
  Khat_in = (-1)^n kc_in (70 aLo)^(2n),  Km_in = floor(Khat_in 2^PW),  kc_in = sum_j legC_ij 2/((2n)!(2j+2n+1)),
  Y_im = sum_n Km_in Hm_(n+m),  Xc_ik = sum_m Y_im Km_km  (scale 2^-3PW),
  entry balls for m_i (cosh), X_ik, a, 1/pi; B_ik = 2a m_i m_k + (mu_lo - lam) g_i delta_ik + (a/pi) X_ik;
  Bhat = s_i s_k B; Atil (2^-QA grid), radii R; L, D (2^-QL each) with E = Atil - diag(rho) - L D L^T diagonally dominant.
Usage: sage -python compute/sage/kernel_block/certificate.py <minorant.json> <out_dir>
"""
import sys, os, json, time
from fractions import Fraction as F
from math import factorial, gcd
import mpmath as mp

J, N, S, NC = 70, 160, 319, 60
PR = 640   # grid of the rounded-up radius inputs
PW = 256
QA = 600
QL = 200
LAM = F(1, 10 ** 12)
MU_LO = F(161783327270, 10 ** 12)
ALO_N = 1055450713038013698644718764357784781624682440042196856169480503707
AHI_N = ALO_N + 1
AD = 2 ** 220
ALO, AHI = F(ALO_N, AD), F(AHI_N, AD)
PI_LO = F(314159265358979323846, 10 ** 20)
PI_HI = F(314159265358979323847, 10 ** 20)


def choose(n, k):
    return factorial(n) // (factorial(k) * factorial(n - k))


def legN(i, j):
    return (-1) ** (i - j) * choose(2 * i, i - j) * choose(2 * i + 2 * j, 2 * i) if j <= i else 0


def lcm_odd(n):
    L = 1
    for j in range(J):
        d = 2 * j + 2 * n + 1
        L = L * d // gcd(L, d)
    return L


def up(q):
    """the least multiple of 2^-PR that is >= q"""
    return F(-((-q.numerator * 2 ** PR) // q.denominator), 2 ** PR)


def floor_div(a, b):   # b > 0
    return a // b


def ceil_div(a, b):
    return -((-a) // b)


def load_minorant(path):
    d = json.load(open(path))
    glob = [F(x) for x in d["glob"]]
    pieces = [dict(t0=F(p["t0"]), t1=F(p["t1"]), c=F(p["c"]), w=F(p["w"]), coeffs=[F(x) for x in p["coeffs"]]) for p in d["pieces"]]
    return glob, pieces


def moments(glob, pieces, S):
    """mu_s = int_0^70 t^(2s) l, s < S (exact): global part 70^(2s+1) sum_r g_r/(2s+r+1), pieces by the J recursion."""
    mu = []
    for s in range(S):
        mu.append(F(70) ** (2 * s + 1) * sum(g / (2 * s + r + 1) for r, g in enumerate(glob)))
    for p in pieces:
        t0, t1, c, w, cs = p["t0"], p["t1"], p["c"], p["w"], p["coeffs"]
        M = len(cs)
        nmax = 2 * (S - 1) + M + 1
        row = []
        p0, p1 = F(1) * t0, F(1) * t1   # t0^(n+1), t1^(n+1) built incrementally
        for n in range(nmax + 1):
            row.append((p1 - p0) / (n + 1))
            p0 *= t0
            p1 *= t1
        rows = [row]
        for m in range(1, M):
            prev = rows[-1]
            rows.append([(prev[n + 1] - c * prev[n]) / w for n in range(len(prev) - 1)])
        for s in range(S):
            mu[s] -= sum(cs[m] * rows[m][2 * s] for m in range(M))
    return mu


def main(minorant_json, out_dir):
    t_start = time.time()
    os.makedirs(out_dir, exist_ok=True)
    rep = {}
    glob, pieces = load_minorant(minorant_json)
    sup = up(sum(abs(g) for g in glob) + max(sum(abs(x) for x in p["coeffs"]) for p in pieces))
    rep["supQ"] = float(sup)
    mu = moments(glob, pieces, S)
    rep["elapsed_moments_s"] = time.time() - t_start
    print("moments", rep["elapsed_moments_s"], flush=True)
    # H: Hm_s = floor(mu_s/70^(2s) 2^PW); Rint_s = ceil((aHi/aLo)^(2s) 2^PW)
    mut = [mu[s] / F(70) ** (2 * s) for s in range(S)]
    Hm = [floor_div(mut[s].numerator * 2 ** PW, mut[s].denominator) for s in range(S)]
    Rint = [ceil_div(AHI_N ** (2 * s) * 2 ** PW, ALO_N ** (2 * s)) for s in range(S)]
    Hr = [up(abs(mut[s]) * (F(Rint[s], 2 ** PW) - 1) + F(1, 2 ** PW)) for s in range(S)]
    # K: kcN_in = sum_j legN_ij 2 (L_n/(2j+2n+1)); kc_in = kcN/(4^i (2n)! L_n)
    Ls = [lcm_odd(n) for n in range(N)]
    LN = [[legN(i, j) for j in range(J)] for i in range(J)]
    kcN = [[sum(LN[i][j] * 2 * (Ls[n] // (2 * j + 2 * n + 1)) for j in range(J)) for n in range(N)] for i in range(J)]
    orth = all(kcN[i][n] == 0 for i in range(J) for n in range(N) if n < i)
    rep["orthogonality"] = orth
    num70 = [(70 * ALO_N) ** (2 * n) for n in range(N)]
    den70 = [AD ** (2 * n) for n in range(N)]
    Km = [[floor_div((-1) ** n * kcN[i][n] * num70[n] * 2 ** PW, 4 ** i * factorial(2 * n) * Ls[n] * den70[n])
           for n in range(N)] for i in range(J)]
    rep["elapsed_K_s"] = time.time() - t_start
    print("K", rep["elapsed_K_s"], flush=True)
    Y = [[sum(Km[i][n] * Hm[n + m] for n in range(N)) for m in range(N)] for i in range(J)]
    Xc = [[sum(Y[i][m] * Km[k][m] for m in range(N)) for k in range(J)] for i in range(J)]
    rep["elapsed_X_s"] = time.time() - t_start
    print("X", rep["elapsed_X_s"], flush=True)
    E = F(1, 2 ** PW)
    KA = [sum(F(abs(Km[i][n]), 2 ** PW) for n in range(N)) for i in range(J)]
    Hmax = up(max(F(abs(Hm[s]), 2 ** PW) + Hr[s] for s in range(S)))
    rhmax = max(Hr)
    # Taylor remainder: eps_i = epsC_i (70 aHi)^(2N), Pi_i = sum_n (|Km|+1)/2^PW R_n
    epsC = [sum(F(abs(LN[i][j]), 4 ** i) * F(2, factorial(2 * N) * (2 * j + 2 * N + 1)) for j in range(J)) for i in range(J)]
    eps = [up(epsC[i] * (70 * AHI) ** (2 * N)) for i in range(J)]
    PiQ = [up(sum(F(abs(Km[i][n]) + 1, 2 ** PW) * F(Rint[n], 2 ** PW) for n in range(N))) for i in range(J)]
    # cosh: Mm_in = floor(kc_in (aLo/2)^(2n) 2^PW), n < NC
    Mm = [[floor_div(kcN[i][n] * ALO_N ** (2 * n) * 2 ** PW, 4 ** i * factorial(2 * n) * Ls[n] * (2 * AD) ** (2 * n))
           for n in range(NC)] for i in range(J)]
    epsCc = [sum(F(abs(LN[i][j]), 4 ** i) * F(2, factorial(2 * NC) * (2 * j + 2 * NC + 1)) for j in range(J)) for i in range(J)]
    mm = [sum(F(Mm[i][n], 2 ** PW) for n in range(NC)) for i in range(J)]
    mr = [up(sum((F(abs(Mm[i][n]), 2 ** PW) + E) * (F(Rint[n], 2 ** PW) - 1) + E * F(Rint[n], 2 ** PW) for n in range(NC))
          + epsCc[i] * 2 * (AHI / 2) ** (2 * NC)) for i in range(J)]
    am, ar = (ALO + AHI) / 2, (AHI - ALO) / 2
    ipm = F(int((1 / PI_LO + 1 / PI_HI) / 2 * 2 ** PW), 2 ** PW)
    ipr = up(max(1 / PI_LO - ipm, ipm - 1 / PI_HI))
    g = [F(2, 4 * i + 1) for i in range(J)]   # gramQ i i (orthogonality); the kernel checks it
    cmu = MU_LO - LAM
    # normalisers s_i ~ sqrt((4i+1)/2)
    sI = [F(int(mp.floor(mp.sqrt(mp.mpf(4 * i + 1) / 2) * 2 ** 64)), 2 ** 64) for i in range(J)]

    def ball_mul(mx, rx, my, ry):
        return mx * my, abs(mx) * ry + abs(my) * rx + rx * ry

    Bm, Br = [[None] * J for _ in range(J)], [[None] * J for _ in range(J)]
    for i in range(J):
        for k in range(J):
            xm = F(Xc[i][k], 2 ** (3 * PW))
            xr = up(((KA[i] + N * E) * (KA[k] + N * E) - KA[i] * KA[k]) * Hmax + KA[i] * KA[k] * rhmax
                + 70 * sup * (eps[i] * PiQ[k] + PiQ[i] * eps[k] + eps[i] * eps[k]))
            t1m, t1r = ball_mul(2 * am, 2 * ar, mm[i], mr[i])
            t1m, t1r = ball_mul(t1m, t1r, mm[k], mr[k])
            t3m, t3r = ball_mul(am, ar, ipm, ipr)
            t3m, t3r = ball_mul(t3m, t3r, xm, xr)
            Bm[i][k] = t1m + (cmu * g[i] if i == k else 0) + t3m
            Br[i][k] = t1r + t3r
    rep["elapsed_B_s"] = time.time() - t_start
    print("B", rep["elapsed_B_s"], flush=True)
    At = [[None] * J for _ in range(J)]
    Rr = [[None] * J for _ in range(J)]
    for i in range(J):
        for k in range(J):
            bh = sI[i] * sI[k] * Bm[i][k]
            At[i][k] = int(mp.nint(mp.mpf(bh.numerator) * 2 ** QA / bh.denominator)) if False else \
                (bh.numerator * 2 ** QA * 2 + bh.denominator) // (2 * bh.denominator)
            rad = sI[i] * sI[k] * Br[i][k] + abs(bh - F(At[i][k], 2 ** QA))
            Rr[i][k] = ceil_div(rad.numerator * 2 ** QA, rad.denominator)   # radius on the 2^-QA grid
    rep["radius_max"] = float(max(max(F(r, 2 ** QA) for r in row) for row in Rr))
    rho = [ceil_div(sum(Rr[i][k] for k in range(J)) + sum(Rr[k][i] for k in range(J)), 2) for i in range(J)]
    rep["rho_max"] = float(max(F(r, 2 ** QA) for r in rho))
    # LDL^T of Atil - diag(rho) - sigma I in mpmath
    mp.mp.dps = 220
    Ah = [[mp.mpf(At[i][k]) / mp.mpf(2) ** QA for k in range(J)] for i in range(J)]
    Ev, _ = mp.eigsy(mp.matrix([[Ah[i][k] - (mp.mpf(rho[i]) / mp.mpf(2) ** QA if i == k else 0) for k in range(J)] for i in range(J)]))
    lam_min = min(Ev[i] for i in range(J))
    rep["lambda_min_Atil_minus_rho"] = float(lam_min)
    sigma = lam_min / 2
    Ash = [[Ah[i][k] - ((mp.mpf(rho[i]) / mp.mpf(2) ** QA + sigma) if i == k else 0) for k in range(J)] for i in range(J)]
    Lf = [[mp.mpf(0)] * J for _ in range(J)]
    Df = [mp.mpf(0)] * J
    for j in range(J):
        Df[j] = Ash[j][j] - mp.fsum(Lf[j][t] ** 2 * Df[t] for t in range(j))
        Lf[j][j] = mp.mpf(1)
        for i in range(j + 1, J):
            Lf[i][j] = (Ash[i][j] - mp.fsum(Lf[i][t] * Lf[j][t] * Df[t] for t in range(j))) / Df[j]
    Lint = [[int(mp.nint(Lf[i][k] * 2 ** QL)) if k < i else (2 ** QL if k == i else 0) for k in range(J)] for i in range(J)]
    Dint = [int(mp.floor(Df[k] * 2 ** QL)) for k in range(J)]
    # E = Atil - diag(rho) - L D L^T on the 2^-QA grid (QA = 3 QL)
    assert QA == 3 * QL
    Emat = [[At[i][k] - (rho[i] if i == k else 0) - sum(Lint[i][t] * Dint[t] * Lint[k][t] for t in range(min(i, k) + 1))
             for k in range(J)] for i in range(J)]
    dd = min(2 * Emat[i][i] - sum(abs(Emat[i][k]) + abs(Emat[k][i]) for k in range(J) if k != i) for i in range(J))
    rep["D_min"] = float(F(min(Dint), 2 ** QL))
    rep["diag_dominance_slack_min"] = float(F(dd, 2 ** QA))
    rep["certificate_closes"] = bool(min(Dint) >= 0 and dd >= 0 and orth)
    rep["elapsed_s"] = time.time() - t_start
    print(json.dumps(rep, indent=1), flush=True)
    json.dump(rep, open(os.path.join(out_dir, "certificate.json"), "w"), indent=1)
    # the data the Lean side reads
    data = dict(mu=[str(x) for x in mu], Hm=Hm, Km=Km, Y=Y, Mm=Mm, sI=[str(x) for x in sI], At=At, Rr=Rr, Lint=Lint, Dint=Dint)
    json.dump(data, open(os.path.join(out_dir, "certdata.json"), "w"))


if __name__ == "__main__":
    main(sys.argv[1], sys.argv[2])
