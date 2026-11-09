"""Generator for KernelBlock/MinorantData.lean: the level-3 block's minorant l <= m - mu on (0, 70] (x = 7/2, T = 70).

Deterministic; exact integer / Fraction arithmetic for everything the Lean file states, mpmath only for choosing the
log / sqrt approximations (each is then checked here exactly, as the Lean proof checks it) and for the sampled defect.

The construction (the same as compute/sage/kernel_block/entries.py, with the head split once more):
  m - mu = -E(t) + 2 sum_{p=2,3} w_p (1 - cos(t log p)),  w_p = log p / sqrt p,
  E(t) = k(70) - k(t) = sum_n eTerm(1225, t^2/4, n)                                        (hasSum_termK)
       <= sum_{n<N} f_n(t) - C_U + tailHi(N - 19/4, 1225, t^2/4)                           (tail_enclosure),
  f_n(t) = 4b/(4b^2 + t^2), b = n + 1/4,  C_U = sum_{n<N} b/(b^2 + 1225).
  n < N1:      per piece [t0, t1] (centre c, half-width w, eta = (t - c)/w), the exact recurrence
               (4b^2 + t^2) sum_{m<M} g_m eta^m = 4b + eta^M X + eta^(M+1) Y, so f_n <= sum_m g_m eta^m + R_n;
  N1 <= n < N: 1/(1+x) <= sum_{k<=K} (-x)^k (K even), x = t^2/(4b^2), a polynomial in s = (t/70)^2;
  primes:      1 - cos(t log p) >= 1 - cos(t L) - 70 delta >= -sum_{1<=j<=D} (-1)^j (tL)^(2j)/(2j)! - (tL)^(2D+2)/(2D+2)! - 70 delta,
               L <= log p <= L + delta, and w_p >= wlo = L r, r <= 1/sqrt p.
Every per-term quantity is rounded outward to the 2^-P grid by integer floor / ceiling, exactly as the Lean check does.
The global part is G(t) = sum_k e_k t^(2k); each piece is G(t/70) - P_q((t - c)/w).

Usage (repository root): sage -python intake/raw/plans_2026-11-08/level_three/kernel_block/gen_minorant.py
Writes intake/raw/plans_2026-11-08/level_three/kernel_block/KernelBlock/MinorantData.lean and prints the report.
"""
import os, sys, time
from fractions import Fraction as F
from math import factorial

HERE = os.path.dirname(os.path.abspath(__file__))
OUT = os.path.join(HERE, "KernelBlock", "MinorantData.lean")

# These parameters are also fixed in KernelBlock/Minorant.lean (its checks and lemmas are stated for exactly these values).
P = 256            # coefficient grid 2^-P
SC = 1 << P
N = 2000           # tail_enclosure cut
N1 = 100           # head terms expanded per piece
K = 18             # geometric order for N1 <= n < N (even)
MC = 30            # coefficients per piece (degree MC - 1 in eta)
D = 130            # cos Taylor: sum_{j <= D}, remainder (tL)^(2D+2)/(2D+2)!
DEN = 128          # common denominator of t0, t1, c, w
LBITS = 68         # log / sqrt approximations on the 2^-LBITS grid
NEXP = 30          # exponential-series length in the log bounds
T = 70
KAPPA = F(3, 10)   # piece ratio w / |z0| for n = 0
RG = D + 2         # number of even global coefficients (s^0 .. s^(D+1))


def fl(x, y):      # floor(x / y), y > 0 (Lean: Nat division, or flQ / -ceilN for a negative numerator)
    return x // y


def cl(x, y):      # ceil(x / y), y > 0 (Lean: ceilN a d = (a + d - 1)/d, or clQ / -(a/d) for a negative numerator)
    return -((-x) // y)


def exp_sum(x, n):
    return sum(x ** i / factorial(i) for i in range(n))


def exp_rem(x, n):  # Real.exp_bound' remainder, 0 <= x <= 1
    return x ** n * (n + 1) / (factorial(n) * n)


# ---------------------------------------------------------------- log / sqrt constants (checked exactly)
def log_consts(mp):
    out = {}
    for p in (2, 3):
        lp = mp.log(p)
        Llo = F(int(mp.floor(lp * 2 ** LBITS)), 2 ** LBITS)
        Lhi = Llo + F(2, 2 ** LBITS)
        r = F(int(mp.floor(2 ** LBITS / mp.sqrt(p))), 2 ** LBITS)
        # upper: p <= sum_{i<NEXP} Lhi^i/i!  (Real.sum_le_exp_of_nonneg)
        assert p <= exp_sum(Lhi, NEXP)
        # lower: exp(Llo) <= p via exp_bound' (p = 2: x = Llo; p = 3: x = Llo/2, squared)
        if p == 2:
            assert Llo <= 1 and exp_sum(Llo, NEXP) + exp_rem(Llo, NEXP) <= 2
        else:
            x = Llo / 2
            U = exp_sum(x, NEXP) + exp_rem(x, NEXP)
            assert x <= 1 and U * U <= 3
        assert r >= 0 and r * r * p <= 1
        out[p] = dict(Llo=Llo, Lhi=Lhi, r=r, wlo=Llo * r, delta=Lhi - Llo,
                      Lnum=int(Llo * 2 ** LBITS), rnum=int(r * 2 ** LBITS), dnum=int((Lhi - Llo) * 2 ** LBITS))
        assert all(F(out[p][k], 2 ** LBITS) == v for k, v in (("Lnum", Llo), ("rnum", r), ("dnum", Lhi - Llo)))
    return out


# ---------------------------------------------------------------- pieces (entries.py make_pieces)
def make_pieces(mp):
    ts = [F(0)]
    while ts[-1] < T:
        t0 = mp.mpf(ts[-1].numerator) / ts[-1].denominator
        k = mp.mpf(KAPPA.numerator) / KAPPA.denominator
        A_ = 1 - k * k
        B_ = -2 * k * k * t0
        C_ = -k * k * (t0 * t0 + mp.mpf(1) / 4)
        w = (-B_ + mp.sqrt(B_ * B_ - 4 * A_ * C_)) / (2 * A_)
        t1 = F(int(mp.floor((t0 + 2 * w) * 64)), 64)
        if t1 >= T:
            t1 = F(T)
        ts.append(t1)
    return ts


# ---------------------------------------------------------------- the head on one piece (mirrors headCheck in Minorant.lean)
def head_piece(T0, W):
    """T0, W in units of 1/DEN; c = (T0 + W)/DEN. G_m = p_m - q_m from the Nat recurrence of gNat."""
    C = T0 + W
    lo = [0] * MC
    hi = [0] * MC
    R = 0
    for n in range(N1):
        B = 4 * n + 1
        Dl = B * B * DEN * DEN + 4 * C * C
        A, Bc = 2 * C * W, W * W * Dl
        st = [(4 * B * DEN * DEN, 0, 0, 0)]              # (p_m, q_m, p_{m-1}, q_{m-1})
        for m in range(MC):
            p_, q_, pp, qq = st[-1]
            st.append((4 * (A * q_ + Bc * qq), 4 * (A * p_ + Bc * pp), p_, q_))
        g = [a - b for (a, b, _, _) in st]
        gi = [4 * B * DEN * DEN]                           # the Int recurrence, as a check
        for m in range(MC):
            gi.append(-4 * (A * gi[m] + Bc * (gi[m - 1] if m >= 1 else 0)))
        assert g == gi
        for m in range(MC):
            lo[m] += fl(g[m] * SC, Dl ** (m + 1))
            hi[m] += cl(g[m] * SC, Dl ** (m + 1))
        R += cl((abs(g[MC]) + 4 * W * W * abs(g[MC - 1])) * SC, Dl ** MC * (B * B * DEN * DEN + 4 * T0 * T0))
    Pi = [0] * MC
    for m in range(1, MC):
        Pi[m] = (lo[m] + hi[m]) // 2
    slack = sum(max(hi[m] - Pi[m], Pi[m] - lo[m]) for m in range(1, MC))
    Pi[0] = hi[0] + R + slack
    return dict(T0=T0, T1=T0 + 2 * W, C=C, W=W, lo=lo, hi=hi, R=R, Pi=Pi)


# ---------------------------------------------------------------- the global part (mirrors globFl in Minorant.lean)
def Qs(s0):
    Q1 = 1 / ((4 + s0) * (5 + s0))
    Q2 = 1 / ((3 + s0) * (4 + s0) * (5 + s0) * (6 + s0))
    Q3 = 1 / ((2 + s0) * (3 + s0) * (4 + s0) * (5 + s0) * (6 + s0) * (7 + s0))
    Q4 = 1 / ((1 + s0) * (2 + s0) * (3 + s0) * (4 + s0) * (5 + s0) * (6 + s0) * (7 + s0) * (8 + s0))
    return Q1, Q2, Q3, Q4


def tail_coef(k):
    """coefficient of s^k in -tailHi(N - 19/4, 1225, 1225 s)."""
    Q1, Q2, Q3, Q4 = Qs(F(N) - F(19, 4))
    A1 = Q1 / 2 - Q2 / 4 + 5 * (Q3 / 6)
    A2 = Q2 / 4 - 5 * (Q3 / 6)
    A3 = Q3 / 6
    A4 = Q4 / 8
    u = F(1225)
    return [-(u * A1 - u ** 2 * A2 + u ** 3 * A3), u * A1, -u ** 2 * A2, u ** 3 * A3, -u ** 4 * A4][k] if k < 5 else F(0)


def prime_fl(c, k):
    """primeFl in Minorant.lean: the 2^-P floor of the coefficient of s^k in
    2 wlo (1 - 70 delta - sum_{j<=D} (-1)^j (70L)^(2j) s^j/(2j)! - (70L)^(2D+2) s^(D+1)/(2D+2)!), L = Lnum/2^68, wlo = L r."""
    Ln, rn, dn = c["Lnum"], c["rnum"], c["dnum"]
    X = 2 * Ln * rn * (70 * Ln) ** (2 * k) * SC
    Dn = 2 ** (2 * LBITS * (k + 1)) * factorial(2 * k)
    if k == 0:
        return -cl(140 * Ln * rn * dn * SC, 2 ** (3 * LBITS))
    if k <= D:
        return fl(X, Dn) if k % 2 == 1 else -cl(X, Dn)
    if k == D + 1:
        return -cl(X, Dn)
    return 0


def prime_coef(c, k):
    """the exact coefficient (for the report)."""
    L, wlo, dl = c["Llo"], c["wlo"], c["delta"]
    v = F(0)
    if k == 0:
        v += 1 - 70 * dl
    if k < D + 1:
        v -= (-1) ** k * (70 * L) ** (2 * k) / factorial(2 * k)
    if k == D + 1:
        v -= (70 * L) ** (2 * D + 2) / factorial(2 * D + 2)
    return 2 * wlo * v


def cu_lo():
    return sum(4 * (4 * n + 1) * SC // ((4 * n + 1) ** 2 + 19600) for n in range(N))


def geo_hi(k):
    if k > K:
        return 0
    if k % 2 == 0:
        return sum(cl(4 * 19600 ** k * SC, (4 * n + 1) ** (2 * k + 1)) for n in range(N1, N))
    return -sum(4 * 19600 ** k * SC // (4 * n + 1) ** (2 * k + 1) for n in range(N1, N))


def glob_fl(cs):
    """globFl in Minorant.lean, k < RG."""
    cu = cu_lo()
    out = []
    for k in range(RG):
        v = (cu if k == 0 else 0) + (tail_coef(k) * SC).__floor__() + prime_fl(cs[2], k) + prime_fl(cs[3], k) - geo_hi(k)
        exact = (F(cu, SC) if k == 0 else F(0)) + tail_coef(k) + prime_coef(cs[2], k) + prime_coef(cs[3], k) - F(geo_hi(k), SC)
        assert F(v, SC) <= exact
        out.append(v)
    return out


# ---------------------------------------------------------------- Lean output
def chunks(xs, n=100):
    return [xs[i:i + n] for i in range(0, len(xs), n)]


def lean_list_defs(name, xs, ty="ℤ"):
    lines = []
    parts = chunks(xs)
    for i, part in enumerate(parts):
        lines.append(f"/-- Chunk {i} of `{name}`. -/")
        lines.append(f"def {name}_{i} : List {ty} :=\n  [" + ",\n   ".join(str(v) for v in part) + "]")
        lines.append("")
    lines.append(f"/-- `{name}`, assembled from its chunks. -/")
    lines.append(f"def {name} : List {ty} := " + " ++ ".join(f"{name}_{i}" for i in range(len(parts))))
    lines.append("")
    return "\n".join(lines)


def qlit(q):
    return f"({q.numerator} / {q.denominator} : ℚ)" if q.denominator != 1 else f"({q.numerator} : ℚ)"


def write_lean(cs, pieces, evens):
    assert len(pieces) == 10 and all(len(p["Pi"]) == MC for p in pieces) and len(evens) == RG
    hdr = f'''-- GENERATED by gen_minorant.py in this folder (deterministic; do not edit).
import KernelBlock.Poly

/-!
# MinorantData — the polynomial data of the level-3 block's minorant

The block's form keeps the multiplier `m − μ` on `(0, 70]` only through a pointwise minorant `ℓ ≤ m − μ`, and the block's entries
are computed from the moments `∫ τ^{{2s}} ℓ`; for those moments to be exact finite rational sums, `ℓ` is a polynomial with dyadic
coefficients on each piece. This file is that data:
* `minorantGlob`: the coefficients, in `t = τ/70`, of the global part `G(t) = Σₖ eₖ t^{{2k}}` (`k < {RG}`), each `eₖ = globNum[k]/2^{P}`;
* `minorantPieces`: {len(pieces)} pieces `(t₀, t₁]` with centre `c = (t₀ + t₁)/2`, half-width `w = (t₁ − t₀)/2` (all with denominator
  `{DEN}`) and the coefficients of `P_q` in `η = (τ − c)/w` (`{MC}` of them, numerators over `2^{P}`); on piece `q`, `ℓ = G(τ/70) − P_q(η)`;
* the dyadic constants `L₂, δ₂, r₂, L₃, δ₃, r₃` (numerators over `2^{LBITS}`) with `L ≤ log p ≤ L + δ` and `r ≤ 1/√p`, which the proof
  of `ℓ ≤ m − μ` uses for the primes `2` and `3`.
-/

namespace RH.LevelThree.KernelBlock

/-- `k / 2^{P}`: the dyadic grid of every coefficient of the minorant. -/
def dy (k : ℤ) : ℚ := (k : ℚ) / 2 ^ {P}

/-- `[a₀, 0, a₁, 0, …]`: the coefficients in `t` of `Σₖ aₖ t^{{2k}}`, the form of the minorant's global part. -/
def interleave : List ℚ → List ℚ
  | [] => []
  | a :: l => a :: 0 :: interleave l

/-- The piece `(T₀/{DEN}, (T₀ + 2W)/{DEN}]` with centre `(T₀ + W)/{DEN}`, half-width `W/{DEN}` and coefficient numerators `cs`
(over `2^{P}`): one polynomial piece of the minorant. -/
def mkPiece (T0 W : ℕ) (cs : List ℤ) : Piece :=
  ⟨(T0 : ℚ) / {DEN}, ((T0 + 2 * W : ℕ) : ℚ) / {DEN}, ((T0 + W : ℕ) : ℚ) / {DEN}, (W : ℚ) / {DEN}, cs.map dy⟩

namespace MinorantData

/-- `t₀` of each piece, in units of `1/{DEN}`. -/
def pieceT0 : List ℕ := [{", ".join(str(p["T0"]) for p in pieces)}]

/-- The half-width `w` of each piece, in units of `1/{DEN}`. -/
def pieceW : List ℕ := [{", ".join(str(p["W"]) for p in pieces)}]

/-- `L₂ = L2num/2^{LBITS} ≤ log 2`. -/
def L2num : ℕ := {cs[2]["Lnum"]}
/-- `r₂ = r2num/2^{LBITS} ≤ 1/√2`. -/
def r2num : ℕ := {cs[2]["rnum"]}
/-- `δ₂ = d2num/2^{LBITS}`, with `log 2 ≤ L₂ + δ₂`. -/
def d2num : ℕ := {cs[2]["dnum"]}
/-- `L₃ = L3num/2^{LBITS} ≤ log 3`. -/
def L3num : ℕ := {cs[3]["Lnum"]}
/-- `r₃ = r3num/2^{LBITS} ≤ 1/√3`. -/
def r3num : ℕ := {cs[3]["rnum"]}
/-- `δ₃ = d3num/2^{LBITS}`, with `log 3 ≤ L₃ + δ₃`. -/
def d3num : ℕ := {cs[3]["dnum"]}

'''
    body = [lean_list_defs("globNum", evens)]
    for q, p in enumerate(pieces):
        body.append(lean_list_defs(f"piece{q}Num", p["Pi"]))
    body.append("/-- The coefficient numerators of the pieces, in order. -/")
    body.append("def pieceNums : List (List ℤ) := [" + ", ".join(f"piece{q}Num" for q in range(len(pieces))) + "]")
    body.append("")
    body.append("end MinorantData")
    body.append("")
    body.append("open MinorantData in")
    body.append("/-- The minorant's global part `G(t) = Σₖ eₖ t^{2k}`, as coefficients in `t = τ/70`. -/")
    body.append("def minorantGlob : List ℚ := interleave (globNum.map dy)")
    body.append("")
    body.append("open MinorantData in")
    body.append("/-- The minorant's pieces: on `(t₀, t₁]`, `ℓ(τ) = G(τ/70) − P((τ − c)/w)`. -/")
    body.append("def minorantPieces : List Piece :=")
    body.append(f"  (List.range {len(pieces)}).map fun q => mkPiece (pieceT0.getD q 0) (pieceW.getD q 0) (pieceNums.getD q [])")
    body.append("")
    body.append("end RH.LevelThree.KernelBlock\n")
    with open(OUT, "w") as f:
        f.write(hdr + "\n".join(body))


# ---------------------------------------------------------------- main
def main():
    import mpmath as mp
    t_start = time.time()
    mp.mp.dps = 80
    cs = log_consts(mp)
    ts = make_pieces(mp)
    pieces = []
    for q in range(len(ts) - 1):
        T0, T1 = ts[q] * DEN, ts[q + 1] * DEN
        assert T0.denominator == 1 and T1.denominator == 1 and (T1 - T0) % 2 == 0
        pieces.append(head_piece(int(T0), int(T1 - T0) // 2))
    assert pieces[0]["T0"] == 0 and pieces[-1]["T1"] == T * DEN
    assert all(pieces[i]["T1"] == pieces[i + 1]["T0"] for i in range(len(pieces) - 1))
    evens = glob_fl(cs)
    write_lean(cs, pieces, evens)
    print(f"wrote {OUT}  ({time.time() - t_start:.1f} s)")
    print("pieces:", [str(t) for t in ts])
    print("max |Pi_m| bits:", max(abs(x).bit_length() for p in pieces for x in p["Pi"]),
          " max |e_k| bits:", max(abs(x).bit_length() for x in evens))
    print("piece remainders R/2^P:", [f"{p['R'] / SC:.3e}" for p in pieces])

    # ---- sampled defect against mpmath's digamma
    mp.mp.dps = 60
    w2, w3 = mp.log(2) / mp.sqrt(2), mp.log(3) / mp.sqrt(3)
    k70 = mp.digamma(mp.mpf(1) / 4 + 35j).real

    def true_f(t):
        kt = mp.digamma(mp.mpf(1) / 4 + 1j * t / 2).real
        return -(k70 - kt) + 2 * (w2 * (1 - mp.cos(t * mp.log(2))) + w3 * (1 - mp.cos(t * mp.log(3))))

    ev = [mp.mpf(e) / SC for e in evens]

    def ell(t):
        s = (t / 70) ** 2
        g = mp.polyval(ev[::-1], s)
        for p in pieces:
            t0, t1 = mp.mpf(p["T0"]) / DEN, mp.mpf(p["T1"]) / DEN
            if t <= t1:
                c, w = mp.mpf(p["C"]) / DEN, mp.mpf(p["W"]) / DEN
                eta = (t - c) / w
                return g - mp.polyval([mp.mpf(x) / SC for x in p["Pi"]][::-1], eta)
        raise ValueError(t)

    GRID = int(sys.argv[1]) if len(sys.argv) > 1 else 4000
    grid = [mp.mpf(T) * (i + 1) / GRID for i in range(GRID)] + [mp.mpf(p["T0"]) / DEN for p in pieces[1:]] + \
           [mp.mpf(p["T0"]) / DEN + mp.mpf(10) ** -9 for p in pieces] + [mp.mpf(10) ** -6]
    dmin = dmax = None
    for t in grid:
        dv = true_f(t) - ell(t)
        if dmin is None or dv < dmin[0]:
            dmin = (dv, t)
        if dmax is None or dv > dmax[0]:
            dmax = (dv, t)
    print(f"defect (m - mu) - ell on {len(grid)} points: min {mp.nstr(dmin[0], 4)} at {mp.nstr(dmin[1], 6)}, "
          f"max {mp.nstr(dmax[0], 4)} at {mp.nstr(dmax[1], 6)}")
    print(f"elapsed {time.time() - t_start:.1f} s")


if __name__ == "__main__":
    main()
