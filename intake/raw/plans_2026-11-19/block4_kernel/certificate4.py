"""Phase C of the Block4 port: the level-4 kernel certificate's tables, in Sage.

The level-3 generator compute/sage/kernel_block/certificate.py (read end to end) at J = 150, T = 130, a = log 2 (aLo, aHi on the
2^-420 grid of KernelBlock4/HalfWidth.lean), mu_lo = 0.08768139331384 (KernelBlock4/FarFloor.lean), lam = 10^-40 (Block4), with
the exact arithmetic in Sage (ZZ, QQ, FLINT integer matrices for the Hankel products) and MPFR for the LDL^T factors.
Every Bool check of KernelBlock4/Cert.lean is mirrored here first, in the same exact arithmetic (the ck_* functions).

Pipeline (P = 2^PW):
  mu_s = int_0^130 t^(2s) l (exact),  Hm_s = floor(mu_s / 130^(2s) P),
  legN_ij = 4^i legC_ij,  kcN_in = 2 sum_j legN_ij (L_n/(2j+2n+1)),  kc_in = kcN_in / (4^i (2n)! L_n),
  Khat_in = (-1)^n kc_in (130 aLo)^(2n),  Km_in = floor(Khat_in P),  Mm_in = floor(kc_in (aLo/2)^(2n) P),
  Y_im = sum_n Km_in Hm_(n+m),  Xc_ik = sum_m Y_im Km_km  (scale P^-3),
  uniform radii: (a/aLo)^(2s) <= Rint/P for 2s <= EXPR; |Htilde_s - Hm_s/P| <= rh; |m_i - MmS_i/P| <= mR; |X_ik - Xc_ik/P^3| <= xR;
  |B_ik - Bm_ik| <= BrU;  Bm_ik = (aLo+aHi) mm_i mm_k + (mu_lo - lam) 2/(4i+1) delta_ik + (aLo+aHi)/2 ipm Xc_ik/P^3;
  Atil_ik = round(s_i s_k Bm_ik 2^QA) (upper triangle), |s_i s_k B_ik - Atil_ik/2^QA| <= R;  rho = J R;
  L, D (2^-QL each) with E = Atil - rho I - L D L^T diagonally dominant.
Usage (repository root): sage -python intake/raw/plans_2026-11-19/block4_kernel/certificate4.py [--lean]
  reads KernelBlock4/MinorantData.lean; writes certificate4.json (the report) here, and with --lean the Lean data modules
  KernelBlock4/CertRows<c>.lean (rows 10c .. 10c + 9) and KernelBlock4/CertData.lean.
"""
import sys, os, json, time, re, subprocess
from math import gcd, comb
from sage.all import ZZ, QQ, Integer, RealField, matrix, factorial, floor
import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
J = int(os.environ.get('C4_J', 150))
N = int(os.environ.get('C4_N', 320))
NC = int(os.environ.get('C4_NC', 60))
S = 2 * N - 1
T = 130
PR = 640            # grid of the rounded-up scalar inputs
PW = int(os.environ.get('C4_PW', 384))
QA, QL = 600, 200
QS = 64
LAM = QQ(1) / 10 ** 40
MU_LO = QQ(8768139331384) / 10 ** 14
CMU = MU_LO - LAM
ALO_N = Integer(1876824395609227333012827928779323266191743313097702438946411434594075065122341625559620327432671006135712522364620446458635100)
AHI_N = ALO_N + 1
AG = 420
AD = Integer(2) ** AG
ALO, AHI = QQ(ALO_N) / AD, QQ(AHI_N) / AD
PI_LO = QQ(314159265358979323846) / 10 ** 20
PI_HI = QQ(314159265358979323847) / 10 ** 20
P = Integer(2) ** PW
E = QQ(1) / P
EXPR = 2 * (S - 1)  # (a/aLo)^(2s) <= (aHi/aLo)^EXPR for s < S
CHUNK = 10
MP, MDEN = 384, 128  # the minorant's grids (MinorantData: coefficients k/2^384, piece ends k/128)
t_start = time.time()


def log(*a):
    print(f"[{time.time() - t_start:8.1f} s]", *a, flush=True)


def descf(n, k):
    r = Integer(1)
    for t in range(k):
        r *= n - t
    return r


def legNF(i, j):
    """the kernel's formula: (-1)^(i-j) C(2i, i-j) C(2i+2j, 2j), binomials as descFactorial / factorial"""
    if j > i:
        return Integer(0)
    v = (descf(2 * i, i - j) // factorial(i - j)) * (descf(2 * i + 2 * j, 2 * j) // factorial(2 * j))
    return v if (i - j) % 2 == 0 else -v


def lcm_odd(n):
    L = Integer(1)
    for j in range(J):
        L = L.lcm(2 * j + 2 * n + 1)
    return L


def up(q, pr=PR):
    """the least multiple of 2^-pr that is >= q"""
    q = QQ(q)
    return QQ(-((-q.numerator() * 2 ** pr) // q.denominator())) / 2 ** pr


def ceil_div(a, b):
    return -((-a) // b)


def sgn(n, x):
    return x if n % 2 == 0 else -x


def load_minorant_lean(path):
    """the minorant of KernelBlock4/MinorantData.lean (minorantGlob = interleave (globNum.map dy), minorantPieces = mkPiece
    T0 W (pieceNums q)), read from the generated source: t0 = T0/128, t1 = (T0 + 2W)/128, c = (T0 + W)/128, w = W/128,
    coefficients k/2^384"""
    src = open(path).read()

    def ints(name):
        m = re.search(r"def " + name + r" : List [ℤℕ] :=\s*\[([^\]]*)\]", src)
        return [Integer(int(x)) for x in m.group(1).replace("\n", " ").split(",")]

    def chunked(name):
        out, i = [], 0
        while re.search(r"def " + name + f"_{i} :", src):
            out += ints(f"{name}_{i}")
            i += 1
        return out

    glob = []
    for k in chunked("globNum"):
        glob += [QQ(k) / 2 ** MP, QQ(0)]
    pieces = []
    for q, (T0, W) in enumerate(zip(ints("pieceT0"), ints("pieceW"))):
        pieces.append(dict(t0=QQ(T0) / MDEN, t1=QQ(T0 + 2 * W) / MDEN, c=QQ(T0 + W) / MDEN, w=QQ(W) / MDEN,
                           coeffs=[QQ(k) / 2 ** MP for k in chunked(f"piece{q}Num")]))
    return glob, pieces


def moments(glob, pieces, S):
    """mu_s = int_0^130 t^(2s) l, s < S (exact): global part 130^(2s+1) sum_r g_r/(2s+r+1); piece part
    int_{t0}^{t1} t^(2s) P((t - c)/w) dt from P expanded in t."""
    from sage.all import PolynomialRing
    R = PolynomialRing(QQ, 'tau')
    tau = R.gen()
    mu = []
    TT = QQ(T)
    for s in range(S):
        mu.append(TT ** (2 * s + 1) * sum(g / (2 * s + r + 1) for r, g in enumerate(glob) if g))
    for p in pieces:
        poly = sum(cm * ((tau - p["c"]) / p["w"]) ** m for m, cm in enumerate(p["coeffs"]))
        cl = poly.list()
        emax = 2 * (S - 1) + len(cl) + 1
        p0, p1 = [QQ(1)], [QQ(1)]
        for e in range(emax):
            p0.append(p0[-1] * p["t0"])
            p1.append(p1[-1] * p["t1"])
        for s in range(S):
            mu[s] -= sum(cj * (p1[2 * s + j + 1] - p0[2 * s + j + 1]) / (2 * s + j + 1) for j, cj in enumerate(cl) if cj)
    return mu


def supQ(glob, pieces):
    """Moments.supQ: absSum glob + maxAbs pieces"""
    return sum(abs(g) for g in glob) + max(sum(abs(x) for x in p["coeffs"]) for p in pieces)


# ---------------------------------------------------------------------------------------------------------------------
# The Bool checks of KernelBlock4/Cert.lean, in the same exact arithmetic.

def ck_cols(f2, Ls):
    if len(f2) != N or len(Ls) != N:
        return False
    for n in range(N):
        if f2[n] != factorial(2 * n) or Ls[n] <= 0:
            return False
        if any(Ls[n] % (2 * j + 2 * n + 1) != 0 for j in range(J)):
            return False
    return True


def ck_rowA(i, r, f2, Ls, Tb, powK, powM):
    leg, km, mm = r["leg"], r["km"], r["mm"]
    if not (len(leg) == i + 1 and len(km) == N and len(mm) == NC and len(r["y"]) == N and len(r["ats"]) == J - i
            and len(r["lrow"]) == i + 1):
        return False
    if any(leg[j] != legNF(i, j) for j in range(i + 1)):
        return False
    if sum(abs(x) for x in leg) > Tb["LA"] * 4 ** i:
        return False
    for n in range(N):
        kcN = 2 * sum(leg[j] * (Ls[n] // (2 * j + 2 * n + 1)) for j in range(i + 1))
        if n < i and kcN != 0:
            return False
        if n == i and leg[i] * kcN * (4 * i + 1) != 2 * Integer(16) ** i * Ls[n]:
            return False
        num = sgn(n, kcN) * powK[n] * P
        den = Integer(4) ** i * f2[n] * Ls[n] * Integer(2) ** (2 * AG * n)
        if not (km[n] * den <= num < (km[n] + 1) * den):
            return False
        if n < NC:
            num2 = kcN * powM[n] * P
            den2 = Integer(4) ** i * f2[n] * Ls[n] * Integer(2) ** ((2 * AG + 2) * n)
            if not (mm[n] * den2 <= num2 < (mm[n] + 1) * den2):
                return False
    if sum(abs(x) for x in km) > Tb["KAN"] or sum(abs(x) for x in mm) > Tb["MAN"]:
        return False
    if sum(mm) != r["mmS"] or abs(r["mmS"]) > Tb["mMaxN"]:
        return False
    if not (0 < r["s"] <= Tb["sMaxN"]):
        return False
    return True


def ck_H(Tb, Hm, mu):
    if len(Hm) != S:
        return False
    Rr = QQ(Tb["RintU"]) / P
    for s in range(S):
        q = mu[s] if s < len(mu) else QQ(0)
        w = Integer(T) ** (2 * s)
        x = q * P / w
        if not (Hm[s] <= x < Hm[s] + 1):
            return False
        if abs(q) / w * (Rr - 1) + QQ(1) / P > Tb["rh"]:
            return False
        if QQ(abs(Hm[s])) / P + Tb["rh"] > Tb["Hmax"]:
            return False
    return True


def bmq(Tb, i, k, mi, mk, xc):
    return ((ALO + AHI) * (QQ(mi) / P) * (QQ(mk) / P) + (CMU * QQ(2) / (4 * i + 1) if i == k else 0)
            + (ALO + AHI) / 2 * Tb["ipm"] * (QQ(xc) / P ** 3))


def brU(Tb):
    c2a, r2a = ALO + AHI, AHI - ALO
    mR, xR = Tb["mR"], Tb["xR"]
    mMax = QQ(Tb["mMaxN"]) / P
    r1 = c2a * mR + mMax * r2a + r2a * mR
    t1R = c2a * mMax * mR + mMax * r1 + r1 * mR
    am, ar = c2a / 2, r2a / 2
    r3 = am * Tb["ipr"] + abs(Tb["ipm"]) * ar + ar * Tb["ipr"]
    xMax = QQ(Tb["xMaxN"]) / P ** 3
    t3R = abs(am * Tb["ipm"]) * xR + xMax * r3 + r3 * xR
    return t1R + t3R


def mR_bound(Tb):
    Rr = QQ(Tb["RintU"]) / P
    return (NC * Rr / P + (Rr - 1) * (QQ(Tb["MAN"]) / P)
            + Tb["LA"] * (QQ(2) / (factorial(2 * NC) * (2 * NC + 1))) * 2 * (AHI / 2) ** (2 * NC))


def epsU(Tb):
    return Tb["LA"] * (QQ(2) / (factorial(2 * N) * (2 * N + 1))) * (T * AHI) ** (2 * N)


def xR_parts(Tb, sup):
    Rr = QQ(Tb["RintU"]) / P
    KA, KA2 = QQ(Tb["KAN"]) / P, QQ(Tb["KAN"] + N) / P
    eps = epsU(Tb)
    PiU = KA2 * Rr
    return dict(round_K=(KA2 ** 2 - KA ** 2) * Tb["Hmax"], round_H=KA ** 2 * Tb["rh"],
                taylor=T * sup * (2 * eps * PiU + eps ** 2))


def xR_bound(Tb, sup):
    p = xR_parts(Tb, sup)
    return p["round_K"] + p["round_H"] + p["taylor"]


def ck_global(Tb, sup, D):
    ok = AHI_N ** EXPR * P <= Tb["RintU"] * ALO_N ** EXPR
    ok = ok and (1 / PI_LO <= Tb["ipm"] + Tb["ipr"]) and (Tb["ipm"] - Tb["ipr"] <= 1 / PI_HI)
    ok = ok and mR_bound(Tb) <= Tb["mR"]
    ok = ok and sup >= 0 and xR_bound(Tb, sup) <= Tb["xR"]
    ok = ok and (QQ(Tb["sMaxN"]) / 2 ** QS) ** 2 * brU(Tb) + Tb["cent"] <= QQ(Tb["RN"]) / 2 ** QA
    ok = ok and J * Tb["RN"] <= Tb["rhoN"]
    ok = ok and all(x >= 0 for x in D)
    return bool(ok)


# ---------------------------------------------------------------------------------------------------------------------
# Lean emission

def zl(xs):
    return "[" + ", ".join(str(x) for x in xs) + "]"


def ql(q):
    q = QQ(q)
    return f"({q.numerator()} / {q.denominator()} : ℚ)"


def write_lean(rows, f2, Ls, Hm, D, Tb, mu, sup, src):
    nch = (J + CHUNK - 1) // CHUNK
    head = f"-- GENERATED by intake/raw/plans_2026-11-19/block4_kernel/certificate4.py from {src} (deterministic; do not edit).\n"
    for c in range(nch):
        o = [head + f"""import KernelBlock4.Cert

/-!
# CertRows{c} — rows {c * CHUNK} to {min(J, (c + 1) * CHUNK) - 1} of the level-4 block certificate's tables

Per row `i`: the Legendre numerators, the rounded Taylor tables `Km` (`n < {N}`), `Mm` (`n < {NC}`), the Hankel products `Y`, the
upper triangle of the rounded normalised block `Ã` and the row of the rounded factor `L`, as `Cert.CkRow`. The rows are split
over modules so that they compile in parallel; `CertData` joins them.
-/

set_option maxHeartbeats 0

namespace RH.LevelFour.KernelBlock.CertData

open RH.LevelFour.KernelBlock
"""]
        for i in range(c * CHUNK, min(J, (c + 1) * CHUNK)):
            r = rows[i]
            o.append(f"def leg{i} : List ℤ := {zl(r['leg'])}")
            o.append(f"def km{i} : List ℤ := {zl(r['km'])}")
            o.append(f"def mm{i} : List ℤ := {zl(r['mm'])}")
            o.append(f"def y{i} : List ℤ := {zl(r['y'])}")
            o.append(f"def at{i} : List ℤ := {zl(r['ats'])}")
            o.append(f"def lr{i} : List ℤ := {zl(r['lrow'])}")
            o.append(f"def row{i} : CkRow := ⟨leg{i}, km{i}, mm{i}, y{i}, at{i}, lr{i}, {r['mmS']}, {r['s']}⟩")
        o.append(f"def rowsC{c} : List CkRow := [" + ", ".join(f"row{i}" for i in range(c * CHUNK, min(J, (c + 1) * CHUNK))) + "]")
        o.append("end RH.LevelFour.KernelBlock.CertData")
        with open(os.path.join(HERE, "KernelBlock4", f"CertRows{c}.lean"), "w") as f:
            f.write("\n\n".join(o) + "\n")
    o = [head + "\n".join(f"import KernelBlock4.CertRows{c}" for c in range(nch)) + f"""

/-!
# CertData — the tables of the level-4 block's kernel certificate

The data `Cert.lean`'s Bool checks read (`CertTables`): the rows (`CertRows0` … `CertRows{nch - 1}`); per `n < {N}` the column
constants `(2n)!` and a common multiple of the `2j + 2n + 1`, `j < {J}`; the rounded moments `Hm`, the rounded `D`, and the scalar
bounds. Also the exact moments `mu` and the bound `sup` the tables were computed from, which the moment check and the global
check read. Every check it feeds is mirrored in the generator and passes there.
-/

set_option maxHeartbeats 0

namespace RH.LevelFour.KernelBlock.CertData

open RH.LevelFour.KernelBlock
"""]
    o.append("def rows : List CkRow := " + " ++ ".join(f"rowsC{c}" for c in range(nch)))
    for c in range(0, N, 20):
        o.append(f"def cols{c // 20} : List (ℕ × ℕ) := [" + ", ".join(f"({f2[n]}, {Ls[n]})" for n in range(c, min(N, c + 20))) + "]")
    o.append("def cols : List (ℕ × ℕ) := " + " ++ ".join(f"cols{c // 20}" for c in range(0, N, 20)))
    o.append(f"def Hm : List ℤ := {zl(Hm)}")
    o.append(f"def D : List ℤ := {zl(D)}")
    o.append("def tables : CertTables where\n  rows := rows\n  cols := cols\n  Hm := Hm\n  D := D")
    for k in ("LA", "RintU", "KAN", "MAN", "mMaxN", "sMaxN", "xMaxN", "RN", "rhoN"):
        o[-1] += f"\n  {k} := {Tb[k]}"
    for k in ("rh", "Hmax", "mR", "xR", "ipm", "ipr", "cent"):
        o[-1] += f"\n  {k} := {ql(Tb[k])}"
    for c in range(0, S, 40):
        o.append(f"def mu{c // 40} : List ℚ := [" + ", ".join(ql(q) for q in mu[c:c + 40]) + "]")
    o.append("def mu : List ℚ := " + " ++ ".join(f"mu{c // 40}" for c in range(0, S, 40)))
    o.append(f"def sup : ℚ := {ql(sup)}")
    o.append("end RH.LevelFour.KernelBlock.CertData")
    with open(os.path.join(HERE, "KernelBlock4", "CertData.lean"), "w") as f:
        f.write("\n\n".join(o) + "\n")


def main():
    lean = "--lean" in sys.argv
    rep = dict(J=J, N=N, NC=NC, S=S, PW=PW, QA=QA, QL=QL)
    src_path = os.path.join(HERE, "KernelBlock4", "MinorantData.lean")
    glob, pieces = load_minorant_lean(src_path)
    sup = supQ(glob, pieces)
    rep["supQ"] = float(sup)
    mu = moments(glob, pieces, S)
    log("moments", S, " mu_0 =", float(mu[0]))
    mut = [mu[s] / QQ(T) ** (2 * s) for s in range(S)]
    Hm = [(mut[s].numerator() * P) // mut[s].denominator() for s in range(S)]
    f2 = [factorial(2 * n) for n in range(N)]
    Ls = [lcm_odd(n) for n in range(N)]
    LN = [[legNF(i, j) for j in range(i + 1)] for i in range(J)]
    assert all(LN[i][j] == (-1) ** (i - j) * comb(2 * i, i - j) * comb(2 * i + 2 * j, 2 * i) for i in range(J) for j in range(i + 1))
    kcN = [[2 * sum(LN[i][j] * (Ls[n] // (2 * j + 2 * n + 1)) for j in range(i + 1)) for n in range(N)] for i in range(J)]
    rep["orthogonality"] = all(kcN[i][n] == 0 for i in range(J) for n in range(N) if n < i)
    powK = [(T * ALO_N) ** (2 * n) for n in range(N)]
    powM = [ALO_N ** (2 * n) for n in range(NC)]
    Km = [[(sgn(n, kcN[i][n]) * powK[n] * P) // (Integer(4) ** i * f2[n] * Ls[n] * Integer(2) ** (2 * AG * n)) for n in range(N)]
          for i in range(J)]
    Mm = [[(kcN[i][n] * powM[n] * P) // (Integer(4) ** i * f2[n] * Ls[n] * Integer(2) ** ((2 * AG + 2) * n)) for n in range(NC)]
          for i in range(J)]
    log("K, M tables")
    KmM = matrix(ZZ, J, N, [x for row in Km for x in row])
    Hk = matrix(ZZ, N, N, [Hm[n + m] for n in range(N) for m in range(N)])
    YM = KmM * Hk
    XM = YM * KmM.transpose()
    Y = [[YM[i, m] for m in range(N)] for i in range(J)]
    assert XM == XM.transpose()
    log("Y = Km Hk, Xc = Y Km^T (FLINT)")
    Tb = {}
    Tb["LA"] = max(ceil_div(sum(abs(x) for x in LN[i]), Integer(4) ** i) for i in range(J))
    Tb["RintU"] = ceil_div(AHI_N ** EXPR * P, ALO_N ** EXPR)
    Rr = QQ(Tb["RintU"]) / P
    Tb["rh"] = up(max(abs(mut[s]) * (Rr - 1) + E for s in range(S)))
    Tb["Hmax"] = up(max(QQ(abs(Hm[s])) / P + Tb["rh"] for s in range(S)))
    Tb["KAN"] = max(sum(abs(x) for x in Km[i]) for i in range(J))
    Tb["MAN"] = max(sum(abs(x) for x in Mm[i]) for i in range(J))
    MmS = [sum(Mm[i]) for i in range(J)]
    Tb["mMaxN"] = max(abs(x) for x in MmS)
    Tb["mR"] = up(mR_bound(Tb))
    Tb["xR"] = up(xR_bound(Tb, sup))
    ipm = QQ(floor((1 / PI_LO + 1 / PI_HI) / 2 * P)) / P
    Tb["ipm"], Tb["ipr"] = ipm, up(max(1 / PI_LO - ipm, ipm - 1 / PI_HI))
    RF = RealField(400)
    sN = [Integer(((RF(4 * i + 1) / 2).sqrt() * 2 ** QS).floor()) for i in range(J)]
    Tb["sMaxN"] = max(sN)
    Tb["xMaxN"] = max(abs(XM[i, k]) for i in range(J) for k in range(i, J))
    Tb["cent"] = QQ(1) / 2 ** (QA + 1)
    rep["KA"] = float(QQ(Tb["KAN"]) / P)
    rep["LA"] = float(Tb["LA"])
    rep["xR_parts"] = {k: float(v) for k, v in xR_parts(Tb, sup).items()}
    rep["epsU"] = float(epsU(Tb))
    rep["Hmax"], rep["rh"] = float(Tb["Hmax"]), float(Tb["rh"])
    At = [[None] * J for _ in range(J)]
    for i in range(J):
        for k in range(i, J):
            bh = QQ(sN[i]) / 2 ** QS * QQ(sN[k]) / 2 ** QS * bmq(Tb, i, k, MmS[i], MmS[k], XM[i, k])
            At[i][k] = (bh.numerator() * 2 ** QA * 2 + bh.denominator()) // (2 * bh.denominator())   # nearest
            At[k][i] = At[i][k]
    bru = brU(Tb)
    rq = (QQ(Tb["sMaxN"]) / 2 ** QS) ** 2 * bru + Tb["cent"]
    Tb["RN"] = ceil_div((rq * 2 ** QA).numerator(), (rq * 2 ** QA).denominator())
    Tb["rhoN"] = J * Tb["RN"]
    rep["mR"], rep["xR"], rep["BrU"] = float(Tb["mR"]), float(Tb["xR"]), float(bru)
    rep["radius_R"] = float(QQ(Tb["RN"]) / 2 ** QA)
    rep["rho"] = float(QQ(Tb["rhoN"]) / 2 ** QA)
    log("Atil; R =", rep["radius_R"], " rho =", rep["rho"], " xR =", rep["xR"], " mR =", rep["mR"])
    # lambda_min of Atil - rho I: float64 estimate (entries O(1)), then LDL^T of Atil - rho I - sigma I in MPFR
    Af = np.array([[float(QQ(At[i][k]) / 2 ** QA) for k in range(J)] for i in range(J)])
    rho_f = float(QQ(Tb["rhoN"]) / 2 ** QA)
    lam_est = float(np.linalg.eigvalsh(Af - rho_f * np.eye(J))[0])
    rep["lambda_min_Atil_minus_rho_float64"] = lam_est
    log("lambda_min(Atil - rho) ~", lam_est)
    RL = RealField(1000)
    sigma = RL(lam_est) / 2
    rho = RL(Tb["rhoN"]) / RL(2) ** QA
    Ash = [[RL(At[i][k]) / RL(2) ** QA - ((rho + sigma) if i == k else 0) for k in range(J)] for i in range(J)]
    Lf = [[RL(0)] * J for _ in range(J)]
    Df = [RL(0)] * J
    for j in range(J):
        Df[j] = Ash[j][j] - sum((Lf[j][t] ** 2 * Df[t] for t in range(j)), RL(0))
        Lf[j][j] = RL(1)
        for i in range(j + 1, J):
            Lf[i][j] = (Ash[i][j] - sum((Lf[i][t] * Lf[j][t] * Df[t] for t in range(j)), RL(0))) / Df[j]
    assert QA == 3 * QL
    Lint = [[Integer((Lf[i][k] * 2 ** QL).round()) if k < i else Integer(2) ** QL for k in range(i + 1)] for i in range(J)]
    Dint = [Integer((Df[k] * 2 ** QL).floor()) for k in range(J)]
    log("LDL^T; min D =", float(min(Df)))
    rows = [dict(leg=LN[i], km=Km[i], mm=Mm[i], y=Y[i], ats=[At[i][k] for k in range(i, J)], lrow=Lint[i], mmS=MmS[i], s=sN[i])
            for i in range(J)]
    # the kernel checks, mirrored
    chk = {}
    chk["cols"] = ck_cols(f2, Ls)
    chk["rowsA"] = all(ck_rowA(i, rows[i], f2, Ls, Tb, powK, powM) for i in range(J))
    log("rowsA", chk["rowsA"])
    # rowsY: y = Km Hk exactly (the FLINT product); re-summed in Python on four rows as a check of the indexing
    chk["rowsY_sample"] = all(all(rows[i]["y"][m] == sum(rows[i]["km"][n] * Hm[n + m] for n in range(N)) for m in range(N))
                       for i in (0, 1, J // 2, J - 1))
    chk["H"] = ck_H(Tb, Hm, mu)
    ent_ok = True
    for i in range(J):
        for k in range(i, J):
            xc = sum(rows[i]["y"][m] * rows[k]["km"][m] for m in range(N))
            if abs(xc) > Tb["xMaxN"]:
                ent_ok = False
            bh = QQ(rows[i]["s"]) / 2 ** QS * (QQ(rows[k]["s"]) / 2 ** QS) * bmq(Tb, i, k, rows[i]["mmS"], rows[k]["mmS"], xc)
            if abs(bh - QQ(rows[i]["ats"][k - i]) / 2 ** QA) > Tb["cent"]:
                ent_ok = False
    chk["entries"] = ent_ok
    log("entries", ent_ok)
    LZ = matrix(ZZ, J, J, lambda i, t: Lint[i][t] if t <= i else 0)
    DZ = matrix.diagonal(ZZ, Dint)
    LDL = LZ * DZ * LZ.transpose()
    Em = [[At[i][k] - (Tb["rhoN"] if i == k else 0) - LDL[i, k] for k in range(J)] for i in range(J)]
    slack = [Em[i][i] - sum(abs(Em[i][k]) for k in range(J) if k != i) for i in range(J)]
    chk["dom"] = all(s_ >= 0 for s_ in slack)
    chk["global"] = ck_global(Tb, sup, Dint)
    chk["lengths"] = len(rows) == J
    rep["checks"] = chk
    rep["D_min"] = float(QQ(min(Dint)) / 2 ** QL)
    rep["diag_dominance_slack_min"] = float(QQ(min(slack)) / 2 ** QA)
    rep["R_slack"] = float(QQ(Tb["RN"]) / 2 ** QA - rq)
    rep["certificate_closes"] = bool(all(chk.values()) and rep["orthogonality"])
    rep["elapsed_s"] = time.time() - t_start
    print(json.dumps(rep, indent=1), flush=True)
    json.dump(rep, open(os.path.join(HERE, f"certificate4_N{N}_PW{PW}.json"), "w"), indent=1)
    if lean:
        commit = subprocess.run(["git", "log", "-1", "--format=%h", "--", src_path], capture_output=True, text=True).stdout.strip() \
            or "uncommitted"
        write_lean(rows, f2, Ls, Hm, Dint, Tb, mu, sup, f"intake/raw/plans_2026-11-19/block4_kernel/KernelBlock4/MinorantData.lean@{commit}")
        log("wrote the Lean data modules")


if __name__ == "__main__":
    main()
