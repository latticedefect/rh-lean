"""kernel_block certificate generator (exact integers and Fractions; mpmath only for the LDL^T factors).

Input: a minorant l as JSON {"glob": [q...], "pieces": [{"t0","t1","c","w","coeffs":[q...]}...]} (rationals as "p/q"; the
representation of KernelBlock/Poly.lean: on (t0, t1], l(t) = G(t/70) - P((t - c)/w)), or the generated
KernelBlock/MinorantData.lean itself (minorantGlob, minorantPieces). The bound sup is Moments.supQ: sum |glob| + max over pieces
of sum |coeffs|. Output: the Lean data module the kernel checks (KernelBlock/CertData.lean, read by KernelBlock/Cert.lean) and a
JSON report. Every check the kernel runs is mirrored
here first, exactly (the functions ck_* below are the Bool checks of Cert.lean, in the same arithmetic).

Pipeline (P = 2^PW):
  mu_s = int_0^70 t^(2s) l (exact),  Hm_s = floor(mu_s / 70^(2s) P),
  legN_ij = 4^i legC_ij,  kcN_in = 2 sum_j legN_ij (L_n/(2j+2n+1)),  kc_in = kcN_in / (4^i (2n)! L_n),
  Khat_in = (-1)^n kc_in (70 aLo)^(2n),  Km_in = floor(Khat_in P),  Mm_in = floor(kc_in (aLo/2)^(2n) P),
  Y_im = sum_n Km_in Hm_(n+m),  Xc_ik = sum_m Y_im Km_km  (scale P^-3),
  uniform radii (they come out ~1e-18 against lambda_min ~1e-10): (a/aLo)^(2s) <= Rint/P for s <= 318; |Htilde_s - Hm_s/P| <= rh; |m_i - MmS_i/P| <= mR;
  |X_ik - Xc_ik/P^3| <= xR; |B_ik - Bm_ik| <= BrU;  Bm_ik = (aLo+aHi) mm_i mm_k + (mu_lo - lam) 2/(4i+1) delta_ik
  + (aLo+aHi)/2 ipm Xc_ik/P^3;  Atil_ik = round(s_i s_k Bm_ik 2^QA) (upper triangle), |s_i s_k B_ik - Atil_ik/2^QA| <= R;
  rho = 70 R;  L, D (2^-QL each) with E = Atil - rho I - L D L^T diagonally dominant.
Usage: sage -python compute/sage/kernel_block/certificate.py <minorant.json | MinorantData.lean> <out_dir> [<CertData.lean>]
"""
import sys, os, json, time
from fractions import Fraction as F
from math import factorial, gcd, comb
import mpmath as mp

J, N, S, NC = 70, 160, 319, 60
PR = 640   # grid of the rounded-up scalar inputs
PW = 256
QA = 600
QL = 200
LAM = F(1, 10 ** 12)
MU_LO = F(161783327270, 10 ** 12)
CMU = MU_LO - LAM
ALO_N = 1055450713038013698644718764357784781624682440042196856169480503707
AHI_N = ALO_N + 1
AD = 2 ** 220
ALO, AHI = F(ALO_N, AD), F(AHI_N, AD)
PI_LO = F(314159265358979323846, 10 ** 20)
PI_HI = F(314159265358979323847, 10 ** 20)
P = 2 ** PW
E = F(1, P)
EXPR = 636          # (a/aLo)^(2s) <= (aHi/aLo)^EXPR for 2s <= 636
CHUNK = 10          # rows per chunk of the generated row list (one kernel check per chunk)


def descf(n, k):
    r = 1
    for t in range(k):
        r *= n - t
    return r


def legNF(i, j):
    """the kernel's formula: (-1)^(i-j) C(2i, i-j) C(2i+2j, 2j), binomials as descFactorial / factorial"""
    if j > i:
        return 0
    v = (descf(2 * i, i - j) // factorial(i - j)) * (descf(2 * i + 2 * j, 2 * j) // factorial(2 * j))
    return v if (i - j) % 2 == 0 else -v


def lcm_odd(n):
    L = 1
    for j in range(J):
        d = 2 * j + 2 * n + 1
        L = L * d // gcd(L, d)
    return L


def up(q, pr=PR):
    """the least multiple of 2^-pr that is >= q"""
    return F(-((-q.numerator * 2 ** pr) // q.denominator), 2 ** pr)


def ceil_div(a, b):
    return -((-a) // b)


def sgn(n, x):
    return x if n % 2 == 0 else -x


def load_minorant_lean(path):
    """the minorant of KernelBlock/MinorantData.lean (minorantGlob = interleave (globNum.map dy), minorantPieces = mkPiece
    T0 W (pieceNums q)), read from the generated source: t0 = T0/128, t1 = (T0 + 2W)/128, c = (T0 + W)/128, w = W/128,
    coefficients k/2^256"""
    import re
    src = open(path).read()

    def ints(name):
        m = re.search(r"def " + name + r" : List [ℤℕ] :=\s*\[([^\]]*)\]", src)
        return [int(x) for x in m.group(1).replace("\n", " ").split(",")]

    def chunked(name):
        out, i = [], 0
        while re.search(r"def " + name + f"_{i} :", src):
            out += ints(f"{name}_{i}")
            i += 1
        return out

    glob = []
    for k in chunked("globNum"):
        glob += [F(k, 2 ** 256), F(0)]
    pieces = []
    for q, (T0, W) in enumerate(zip(ints("pieceT0"), ints("pieceW"))):
        pieces.append(dict(t0=F(T0, 128), t1=F(T0 + 2 * W, 128), c=F(T0 + W, 128), w=F(W, 128),
                           coeffs=[F(k, 2 ** 256) for k in chunked(f"piece{q}Num")]))
    return glob, pieces


def load_minorant(path):
    if path.endswith(".lean"):
        return load_minorant_lean(path)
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


# ---------------------------------------------------------------------------------------------------------------------
# The Bool checks of Cert.lean, in the same exact arithmetic. Each returns True/False; main() asserts all of them.

def ck_cols(f2, Ls):
    if len(f2) != N or len(Ls) != N:
        return False
    for n in range(N):
        if f2[n] != factorial(2 * n) or Ls[n] <= 0:
            return False
        if any(Ls[n] % (2 * j + 2 * n + 1) != 0 for j in range(J)):
            return False
    return True


def ck_rowA(i, r, f2, Ls, T):
    leg, km, mm = r["leg"], r["km"], r["mm"]
    if not (len(leg) == i + 1 and len(km) == N and len(mm) == NC and len(r["y"]) == N and len(r["ats"]) == J - i
            and len(r["lrow"]) == i + 1):
        return False
    if any(leg[j] != legNF(i, j) for j in range(i + 1)):
        return False
    if sum(abs(x) for x in leg) > T["LA"] * 4 ** i:
        return False
    for n in range(N):
        kcN = 2 * sum(leg[j] * (Ls[n] // (2 * j + 2 * n + 1)) for j in range(i + 1))
        if n < i and kcN != 0:
            return False
        if n == i and leg[i] * kcN * (4 * i + 1) != 2 * 16 ** i * Ls[n]:
            return False
        num = sgn(n, kcN) * (70 * ALO_N) ** (2 * n) * 2 ** PW
        den = 4 ** i * f2[n] * Ls[n] * 2 ** (440 * n)
        if not (km[n] * den <= num < (km[n] + 1) * den):
            return False
        if n < NC:
            num2 = kcN * ALO_N ** (2 * n) * 2 ** PW
            den2 = 4 ** i * f2[n] * Ls[n] * 2 ** (442 * n)
            if not (mm[n] * den2 <= num2 < (mm[n] + 1) * den2):
                return False
    if sum(abs(x) for x in km) > T["KAN"] or sum(abs(x) for x in mm) > T["MAN"]:
        return False
    if sum(mm) != r["mmS"] or abs(r["mmS"]) > T["mMaxN"]:
        return False
    if not (0 < r["s"] <= T["sMaxN"]):
        return False
    return True


def ck_rowY(r, Hm):
    return len(r["y"]) == N and all(r["y"][m] == sum(r["km"][n] * Hm[n + m] for n in range(N)) for m in range(N))


def ck_H(T, Hm, mu):
    if len(Hm) != S:
        return False
    Rr = F(T["RintU"], P)
    for s in range(S):
        q = mu[s] if s < len(mu) else F(0)
        w = 70 ** (2 * s)
        x = q * P / w
        if not (Hm[s] <= x < Hm[s] + 1):
            return False
        if abs(q) / w * (Rr - 1) + F(1, P) > T["rh"]:
            return False
        if F(abs(Hm[s]), P) + T["rh"] > T["Hmax"]:
            return False
    return True


def bmq(T, i, k, mi, mk, xc):
    return (ALO + AHI) * F(mi, P) * F(mk, P) + (CMU * F(2, 4 * i + 1) if i == k else 0) + (ALO + AHI) / 2 * T["ipm"] * F(xc, P ** 3)


def ck_entry(T, i, k, ri, rk, at):
    xc = sum(ri["y"][m] * rk["km"][m] for m in range(N))
    if abs(xc) > T["xMaxN"]:
        return False
    return abs(F(ri["s"], 2 ** 64) * F(rk["s"], 2 ** 64) * bmq(T, i, k, ri["mmS"], rk["mmS"], xc) - F(at, 2 ** QA)) <= T["cent"]


def sym_at(rows, i, k):
    return rows[i]["ats"][k - i] if i <= k else rows[k]["ats"][i - k]


def ck_E(T, rows, D, i, k):
    li, lk = rows[i]["lrow"], rows[k]["lrow"]
    return sym_at(rows, i, k) - (T["rhoN"] if i == k else 0) - sum(li[t] * D[t] * lk[t] for t in range(min(len(li), len(lk))))


def ck_dom(T, rows, D, i):
    Es = [ck_E(T, rows, D, i, k) for k in range(J)]
    return sum(abs(Es[k]) for k in range(J) if k != i) <= Es[i], Es[i] - sum(abs(Es[k]) for k in range(J) if k != i)


def brU(T):
    c2a, r2a = ALO + AHI, AHI - ALO
    mR, xR = T["mR"], T["xR"]
    mMax = F(T["mMaxN"], P)
    r1 = c2a * mR + mMax * r2a + r2a * mR
    t1R = c2a * mMax * mR + mMax * r1 + r1 * mR
    am, ar = c2a / 2, r2a / 2
    r3 = am * T["ipr"] + abs(T["ipm"]) * ar + ar * T["ipr"]
    xMax = F(T["xMaxN"], P ** 3)
    t3R = abs(am * T["ipm"]) * xR + xMax * r3 + r3 * xR
    return t1R + t3R


def mR_bound(T):
    Rr = F(T["RintU"], P)
    return 60 * Rr / P + (Rr - 1) * F(T["MAN"], P) + T["LA"] * F(2, factorial(120) * 121) * 2 * (AHI / 2) ** 120


def xR_bound(T, sup):
    Rr = F(T["RintU"], P)
    KA, KA2 = F(T["KAN"], P), F(T["KAN"] + N, P)
    epsU = T["LA"] * F(2, factorial(320) * 321) * (70 * AHI) ** 320
    PiU = KA2 * Rr
    return (KA2 ** 2 - KA ** 2) * T["Hmax"] + KA ** 2 * T["rh"] + 70 * sup * (2 * epsU * PiU + epsU ** 2)


def ck_global(T, sup, D):
    ok = AHI_N ** EXPR * P <= T["RintU"] * ALO_N ** EXPR
    ok &= (1 / PI_LO <= T["ipm"] + T["ipr"]) and (T["ipm"] - T["ipr"] <= 1 / PI_HI)
    ok &= mR_bound(T) <= T["mR"]
    ok &= sup >= 0 and xR_bound(T, sup) <= T["xR"]
    ok &= F(T["sMaxN"], 2 ** 64) ** 2 * brU(T) + T["cent"] <= F(T["RN"], 2 ** QA)
    ok &= 70 * T["RN"] <= T["rhoN"]
    ok &= all(x >= 0 for x in D)
    return bool(ok)


# ---------------------------------------------------------------------------------------------------------------------
# Lean emission

def zl(xs):
    return "[" + ", ".join(str(x) for x in xs) + "]"


def ql(q):
    q = F(q)
    return f"({q.numerator} / {q.denominator} : ℚ)"


def write_lean(path, rows, f2, Ls, Hm, D, T, mu, sup, src):
    o = []
    o.append(f"""-- GENERATED by compute/sage/kernel_block/certificate.py from {src} (deterministic; do not edit).
import KernelBlock.Cert

/-!
# CertData — the tables of the level-3 block's kernel certificate

The data `Cert.lean`'s Bool checks read (`CertTables`): per row `i < 70` the Legendre numerators, the rounded Taylor tables
`Km`, `Mm`, the Hankel products `Y`, the upper triangle of the rounded normalised block `Ã` and the row of the rounded factor
`L`; per `n < 160` the column constants `(2n)!` and a common multiple of the `2j + 2n + 1`; the rounded moments `Hm`, the
rounded `D`, and the scalar bounds. Also the exact moments `mu` and the bound `sup` the tables were computed from, which the
moment check and the global check read. Generated by `compute/sage/kernel_block/certificate.py`; every check it feeds is
mirrored there and passes.
-/

namespace RH.LevelThree.KernelBlock.CertData

open RH.LevelThree.KernelBlock
""")
    for i, r in enumerate(rows):
        o.append(f"def leg{i} : List ℤ := {zl(r['leg'])}")
        o.append(f"def km{i} : List ℤ := {zl(r['km'])}")
        o.append(f"def mm{i} : List ℤ := {zl(r['mm'])}")
        o.append(f"def y{i} : List ℤ := {zl(r['y'])}")
        o.append(f"def at{i} : List ℤ := {zl(r['ats'])}")
        o.append(f"def lr{i} : List ℤ := {zl(r['lrow'])}")
        o.append(f"def row{i} : CkRow := ⟨leg{i}, km{i}, mm{i}, y{i}, at{i}, lr{i}, {r['mmS']}, {r['s']}⟩")
    nch = (J + CHUNK - 1) // CHUNK
    for c in range(nch):
        o.append(f"def rowsC{c} : List CkRow := [" + ", ".join(f"row{i}" for i in range(c * CHUNK, min(J, (c + 1) * CHUNK))) + "]")
    o.append("def rows : List CkRow := " + " ++ ".join(f"rowsC{c}" for c in range(nch)))
    for c in range(0, N, 20):
        o.append(f"def cols{c // 20} : List (ℕ × ℕ) := [" + ", ".join(f"({f2[n]}, {Ls[n]})" for n in range(c, min(N, c + 20))) + "]")
    o.append("def cols : List (ℕ × ℕ) := " + " ++ ".join(f"cols{c // 20}" for c in range(0, N, 20)))
    o.append(f"def Hm : List ℤ := {zl(Hm)}")
    o.append(f"def D : List ℤ := {zl(D)}")
    o.append("def tables : CertTables where\n  rows := rows\n  cols := cols\n  Hm := Hm\n  D := D")
    for k in ("LA", "RintU", "KAN", "MAN", "mMaxN", "sMaxN", "xMaxN", "RN", "rhoN"):
        o[-1] += f"\n  {k} := {T[k]}"
    for k in ("rh", "Hmax", "mR", "xR", "ipm", "ipr", "cent"):
        o[-1] += f"\n  {k} := {ql(T[k])}"
    for c in range(0, S, 40):
        o.append(f"def mu{c // 40} : List ℚ := [" + ", ".join(ql(q) for q in mu[c:c + 40]) + "]")
    o.append("def mu : List ℚ := " + " ++ ".join(f"mu{c // 40}" for c in range(0, S, 40)))
    o.append(f"def sup : ℚ := {ql(sup)}")
    o.append("end RH.LevelThree.KernelBlock.CertData")
    with open(path, "w") as f:
        f.write("\n\n".join(o) + "\n")


def main(minorant_json, out_dir, lean_out=None):
    t_start = time.time()
    os.makedirs(out_dir, exist_ok=True)
    rep = {}
    glob, pieces = load_minorant(minorant_json)
    sup = sum(abs(g) for g in glob) + max(sum(abs(x) for x in p["coeffs"]) for p in pieces)   # Moments.supQ, exactly
    rep["supQ"] = float(sup)
    mu = moments(glob, pieces, S)
    rep["elapsed_moments_s"] = time.time() - t_start
    print("moments", rep["elapsed_moments_s"], flush=True)
    mut = [mu[s] / F(70) ** (2 * s) for s in range(S)]
    Hm = [(mut[s].numerator * P) // mut[s].denominator for s in range(S)]
    # columns and Legendre numerators
    f2 = [factorial(2 * n) for n in range(N)]
    Ls = [lcm_odd(n) for n in range(N)]
    LN = [[legNF(i, j) for j in range(i + 1)] for i in range(J)]
    assert all(LN[i][j] == (-1) ** (i - j) * comb(2 * i, i - j) * comb(2 * i + 2 * j, 2 * i) for i in range(J) for j in range(i + 1))
    kcN = [[2 * sum(LN[i][j] * (Ls[n] // (2 * j + 2 * n + 1)) for j in range(i + 1)) for n in range(N)] for i in range(J)]
    rep["orthogonality"] = all(kcN[i][n] == 0 for i in range(J) for n in range(N) if n < i)
    Km = [[(sgn(n, kcN[i][n]) * (70 * ALO_N) ** (2 * n) * P) // (4 ** i * f2[n] * Ls[n] * 2 ** (440 * n)) for n in range(N)]
          for i in range(J)]
    Mm = [[(kcN[i][n] * ALO_N ** (2 * n) * P) // (4 ** i * f2[n] * Ls[n] * 2 ** (442 * n)) for n in range(NC)] for i in range(J)]
    rep["elapsed_K_s"] = time.time() - t_start
    print("K", rep["elapsed_K_s"], flush=True)
    Y = [[sum(Km[i][n] * Hm[n + m] for n in range(N)) for m in range(N)] for i in range(J)]
    Xc = [[sum(Y[i][m] * Km[k][m] for m in range(N)) for k in range(J)] for i in range(J)]
    assert all(Xc[i][k] == Xc[k][i] for i in range(J) for k in range(J))
    rep["elapsed_X_s"] = time.time() - t_start
    print("X", rep["elapsed_X_s"], flush=True)
    # scalar bounds (uniform)
    T = {}
    T["LA"] = max(ceil_div(sum(abs(x) for x in LN[i]), 4 ** i) for i in range(J))
    T["RintU"] = ceil_div(AHI_N ** EXPR * P, ALO_N ** EXPR)
    Rr = F(T["RintU"], P)
    T["rh"] = up(max(abs(mut[s]) * (Rr - 1) + E for s in range(S)))
    T["Hmax"] = up(max(F(abs(Hm[s]), P) + T["rh"] for s in range(S)))
    T["KAN"] = max(sum(abs(x) for x in Km[i]) for i in range(J))
    T["MAN"] = max(sum(abs(x) for x in Mm[i]) for i in range(J))
    MmS = [sum(Mm[i]) for i in range(J)]
    T["mMaxN"] = max(abs(x) for x in MmS)
    T["mR"] = up(mR_bound(T))
    T["xR"] = up(xR_bound(T, sup))
    ipm = F(int((1 / PI_LO + 1 / PI_HI) / 2 * P), P)
    T["ipm"], T["ipr"] = ipm, up(max(1 / PI_LO - ipm, ipm - 1 / PI_HI))
    sN = [int(mp.floor(mp.sqrt(mp.mpf(4 * i + 1) / 2) * 2 ** 64)) for i in range(J)]
    T["sMaxN"] = max(sN)
    T["xMaxN"] = max(abs(Xc[i][k]) for i in range(J) for k in range(i, J))
    T["cent"] = F(1, 2 ** (QA + 1))
    At = [[None] * J for _ in range(J)]
    for i in range(J):
        for k in range(i, J):
            bh = F(sN[i], 2 ** 64) * F(sN[k], 2 ** 64) * bmq(T, i, k, MmS[i], MmS[k], Xc[i][k])
            At[i][k] = (bh.numerator * 2 ** QA * 2 + bh.denominator) // (2 * bh.denominator)   # nearest
            At[k][i] = At[i][k]
    bru = brU(T)
    T["RN"] = ceil_div(((F(T["sMaxN"], 2 ** 64) ** 2 * bru + T["cent"]) * 2 ** QA).numerator,
                       ((F(T["sMaxN"], 2 ** 64) ** 2 * bru + T["cent"]) * 2 ** QA).denominator)
    T["rhoN"] = 70 * T["RN"]
    rep["mR"], rep["xR"], rep["BrU"] = float(T["mR"]), float(T["xR"]), float(bru)
    rep["radius_R"] = float(F(T["RN"], 2 ** QA))
    rep["rho"] = float(F(T["rhoN"], 2 ** QA))
    rep["elapsed_B_s"] = time.time() - t_start
    print("B", rep["elapsed_B_s"], flush=True)
    # LDL^T of Atil - rho I - sigma I in mpmath
    mp.mp.dps = 220
    rho = mp.mpf(T["rhoN"]) / mp.mpf(2) ** QA
    Ah = [[mp.mpf(At[i][k]) / mp.mpf(2) ** QA for k in range(J)] for i in range(J)]
    Ev, _ = mp.eigsy(mp.matrix([[Ah[i][k] - (rho if i == k else 0) for k in range(J)] for i in range(J)]))
    lam_min = min(Ev[i] for i in range(J))
    rep["lambda_min_Atil_minus_rho"] = float(lam_min)
    sigma = lam_min / 2
    Ash = [[Ah[i][k] - ((rho + sigma) if i == k else 0) for k in range(J)] for i in range(J)]
    Lf = [[mp.mpf(0)] * J for _ in range(J)]
    Df = [mp.mpf(0)] * J
    for j in range(J):
        Df[j] = Ash[j][j] - mp.fsum(Lf[j][t] ** 2 * Df[t] for t in range(j))
        Lf[j][j] = mp.mpf(1)
        for i in range(j + 1, J):
            Lf[i][j] = (Ash[i][j] - mp.fsum(Lf[i][t] * Lf[j][t] * Df[t] for t in range(j))) / Df[j]
    assert QA == 3 * QL
    Lint = [[int(mp.nint(Lf[i][k] * 2 ** QL)) if k < i else 2 ** QL for k in range(i + 1)] for i in range(J)]
    Dint = [int(mp.floor(Df[k] * 2 ** QL)) for k in range(J)]
    rows = [dict(leg=LN[i], km=Km[i], mm=Mm[i], y=Y[i], ats=[At[i][k] for k in range(i, J)], lrow=Lint[i], mmS=MmS[i], s=sN[i])
            for i in range(J)]
    # the kernel checks, mirrored
    chk = {}
    chk["cols"] = ck_cols(f2, Ls)
    chk["rowsA"] = all(ck_rowA(i, rows[i], f2, Ls, T) for i in range(J))
    chk["rowsY"] = all(ck_rowY(rows[i], Hm) for i in range(J))
    chk["H"] = ck_H(T, Hm, mu)
    chk["entries"] = all(ck_entry(T, i, k, rows[i], rows[k], rows[i]["ats"][k - i]) for i in range(J) for k in range(i, J))
    doms = [ck_dom(T, rows, Dint, i) for i in range(J)]
    chk["dom"] = all(d[0] for d in doms)
    chk["global"] = ck_global(T, sup, Dint)
    chk["lengths"] = len(rows) == J
    rep["checks"] = chk
    rep["D_min"] = float(F(min(Dint), 2 ** QL))
    rep["diag_dominance_slack_min"] = float(F(min(d[1] for d in doms), 2 ** QA))
    rep["R_slack"] = float(F(T["RN"], 2 ** QA) - F(T["sMaxN"], 2 ** 64) ** 2 * bru - T["cent"])
    rep["certificate_closes"] = bool(all(chk.values()) and rep["orthogonality"])
    rep["elapsed_s"] = time.time() - t_start
    print(json.dumps(rep, indent=1), flush=True)
    json.dump(rep, open(os.path.join(out_dir, "certificate.json"), "w"), indent=1)
    data = dict(mu=[str(x) for x in mu], Hm=Hm, Km=Km, Y=Y, Mm=Mm, sN=sN, At=At, Lint=Lint, Dint=Dint,
                T={k: (str(v) if isinstance(v, F) else v) for k, v in T.items()}, sup=str(sup))
    json.dump(data, open(os.path.join(out_dir, "certdata.json"), "w"))
    if lean_out:
        import subprocess
        try:
            commit = subprocess.run(["git", "log", "-1", "--format=%h", "--", minorant_json], capture_output=True,
                                    text=True).stdout.strip() or "uncommitted"
        except OSError:
            commit = "unknown"
        write_lean(lean_out, rows, f2, Ls, Hm, Dint, T, mu, sup, f"{minorant_json}@{commit}")
        print("wrote", lean_out, os.path.getsize(lean_out), "bytes", flush=True)


if __name__ == "__main__":
    main(sys.argv[1], sys.argv[2], sys.argv[3] if len(sys.argv) > 3 else None)
