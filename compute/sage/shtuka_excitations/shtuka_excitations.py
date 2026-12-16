#!/usr/bin/env python3
"""shtuka_excitations: do the lepton mass ratios or alpha appear in the shtuka's excitation spectrum?

Pre-registered test. The grammar, thresholds, success criterion and null models are fixed in
compute/receipts/2026-12-16_shtuka_excitations/PREREG.md (written before any comparison was computed); this script
implements exactly that file. Anything printed under "POST HOC" is not counted.

Data: only what the rh-lean tree has exactly, parsed from the Lean sources (file:line printed in the log):
  rank 16 at p = 2, 3 (RH.ExchangeCoupling, RH.Rank24Ladder); rank 24 at p = 2, the 24 Nebe-Venkov eigenvalues
  (RH.ShtukaMassLaw.nebeVenkovT2), the spectrum of the 2-neighbour table RH.ShtukaThree.nbr24TwoL; rank 24 at p = 3, the
  two modes whose trace the tree has as a formula in tau(3); the cusp forms Delta, E4 Delta, E6 Delta, E4^2 Delta,
  E4 E6 Delta with the a_w(p) the tree has (Delta at 2 and 3, the others at 2).

Run:  sage -python compute/sage/shtuka_excitations/shtuka_excitations.py > compute/receipts/2026-12-16_shtuka_excitations/log.txt
Exact arithmetic (Python ints, Fractions, sympy) for the data and cross-checks; mpmath at 40 digits for the observed
values; numpy float64 for the null draws (seed 20261216, 20000 draws per null).
"""

import ast
import itertools
import math
import platform
import re
import sys
import time
from fractions import Fraction as Fr
from pathlib import Path

import mpmath as mp
import numpy as np
import sympy

T0 = time.time()
mp.mp.dps = 40
REPO = Path(__file__).resolve().parents[3]
SEED = 20261216
NDRAW = 20000
CHUNK = 2000

F_MASS = REPO / "Vendor/Whole/Dec14/ShtukaMassLaw/ShtukaMassLaw.lean"
F_THREE = REPO / "Vendor/Whole/Dec14/ShtukaThree/ShtukaThree.lean"
F_LADDER = REPO / "Vendor/Whole/Dec14/Rank24Ladder/Rank24Ladder.lean"
F_EXCH = REPO / "Vendor/Whole/Dec13/ExchangeCoupling/ExchangeCoupling.lean"
F_FAMILY = REPO / "Vendor/Whole/Dec13/ShtukaRungs/ShtukaFamily.lean"
F_LEECH = REPO / "Vendor/Whole/Nov17/LeechLock.lean"

TARGETS = [  # (key, label, value) -- the brief's values, CODATA 2022 / PDG 2024
    ("mu_e", "mmu/me", mp.mpf("206.7682830")),
    ("tau_e", "mtau/me", mp.mpf("3477.23")),
    ("tau_mu", "mtau/mmu", mp.mpf("16.8170")),
    ("alpha", "alpha^-1", mp.mpf("137.035999177")),
]
TV = np.array([float(t[2]) for t in TARGETS])
LOOSE, TIGHT, ALPHA_TIGHT = 1e-2, 1e-3, 1e-4


def out(*a):
    print(*a)
    sys.stdout.flush()


def rel(path):
    return str(path.relative_to(REPO))


def line_of(path, needle):
    for i, ln in enumerate(path.read_text().splitlines(), 1):
        if needle in ln:
            return i
    raise SystemExit(f"STOP: '{needle}' not found in {rel(path)}")


def src(path, needle):
    return f"{rel(path)}:{line_of(path, needle)}"


def lean_list(path, header):
    """The bracketed list literal that follows `header ... :=` in a Lean file, as a Python object."""
    text = path.read_text()
    i = text.index(header)
    k = text.index("[", text.index(":=", i))
    depth = 0
    for m in range(k, len(text)):
        if text[m] == "[":
            depth += 1
        elif text[m] == "]":
            depth -= 1
            if depth == 0:
                return ast.literal_eval(text[k:m + 1])
    raise SystemExit(f"STOP: unterminated list after {header}")


FAILS = []


def check(name, ok, detail=""):
    out(f"  [{'PASS' if ok else 'FAIL'}] {name}" + (f"  ({detail})" if detail else ""))
    if not ok:
        FAILS.append(name)


# ----------------------------------------------------------------------------------------------------------------------
# The tree's formulas (RH.ShtukaFamily, RH.Rank24Ladder), over the integers
# ----------------------------------------------------------------------------------------------------------------------
def photon(n, x):  # photonPoly n x = sum_{j < n-1} x^j + x^(n/2 - 1)
    return sum(x ** j for j in range(n - 1)) + x ** (n // 2 - 1)


def bracket(k, x):  # [k]_x
    return sum(x ** i for i in range(k))


def rank16_matter(t, x):  # matterBlock t x 0 + sum_{j<7} x^(j+4) + x^7
    return t * bracket(4, x) + sum(x ** (j + 4) for j in range(7)) + x ** 7


def sym2_mode(t, x):  # t^2 - x^11 + sum_{i<21} x^(i+1)
    return t * t - x ** 11 + sum(x ** (i + 1) for i in range(21))


def delta_mode(t, x):  # t [12]_x
    return t * bracket(12, x)


def ikeda_mode(k, a, x):  # a [k]_x + x^11 + sum_{i < 23-2k} x^(k+i)
    return a * bracket(k, x) + x ** 11 + sum(x ** (k + i) for i in range(23 - 2 * k))


# q-expansions, to recompute tau and a_w(2) independently of the tree
def qmul(a, b, n):
    c = [0] * n
    for i, x in enumerate(a):
        if x:
            for j in range(n - i):
                c[i + j] += x * b[j]
    return c


def sigma(k, n):
    return sum(d ** k for d in range(1, n + 1) if n % d == 0)


QN = 13
DELTA = [0] * QN
DELTA[1] = 1
for nn in range(1, QN):
    f = [0] * QN
    f[0], f[nn] = 1, -1
    for _ in range(24):
        DELTA = qmul(DELTA, f, QN)
E4 = [1] + [240 * sigma(3, n) for n in range(1, QN)]
E6 = [1] + [-504 * sigma(5, n) for n in range(1, QN)]
QF = {12: DELTA, 16: qmul(E4, DELTA, QN), 18: qmul(E6, DELTA, QN), 20: qmul(qmul(E4, E4, QN), DELTA, QN),
      22: qmul(qmul(E4, E6, QN), DELTA, QN)}


def bareiss_det(M):
    M = [row[:] for row in M]
    n = len(M)
    sign, prev = 1, 1
    for k in range(n - 1):
        if M[k][k] == 0:
            for r in range(k + 1, n):
                if M[r][k] != 0:
                    M[k], M[r] = M[r], M[k]
                    sign = -sign
                    break
            else:
                return 0
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                M[i][j] = (M[i][j] * M[k][k] - M[i][k] * M[k][j]) // prev
        prev = M[k][k]
    return sign * M[n - 1][n - 1]


def main():
    out("shtuka_excitations -- pre-registered test (PREREG.md, 2026-12-16)")
    out(f"python {platform.python_version()}, numpy {np.__version__}, mpmath {mp.__version__}, sympy {sympy.__version__}; "
        f"{platform.system()} {platform.machine()}")
    out(f"seed {SEED}, {NDRAW} draws per null, mpmath dps {mp.mp.dps}")
    out("")

    # ------------------------------------------------------------------------------------------------------------------
    out("=" * 118)
    out("1. DATA FROM THE TREE (exact), with sources")
    out("=" * 118)
    nv = lean_list(F_MASS, "def nebeVenkovT2")
    B = lean_list(F_THREE, "def nbr24TwoL")
    V = lean_list(F_THREE, "def nvVecL")
    tauvals = lean_list(F_THREE, "def tauVals")
    out(f"  nebeVenkovT2 (24 eigenvalues of T_2 at rank 24): {src(F_MASS, 'def nebeVenkovT2')}")
    out(f"  nbr24TwoL (2-neighbour table, 24 x 24):         {src(F_THREE, 'def nbr24TwoL')}")
    out(f"  nvVecL (24 integer eigenvectors):               {src(F_THREE, 'def nvVecL')}")
    out(f"  tauVals (tau(0..11)):                           {src(F_THREE, 'def tauVals')}")
    out(f"  niemeier (24 classes, glue orders):             {src(F_LADDER, 'def niemeier : List NiemeierClass')}")
    out(f"  photonCount / photonPoly:                       {src(F_FAMILY, 'def photonCount')}, "
        f"{src(F_FAMILY, 'def photonPoly')}")
    out(f"  bracket, deltaMode, rank16Matter, sym2Mode, ikedaMode: {src(F_LADDER, 'def bracket')}, "
        f"{src(F_LADDER, 'def deltaMode')}, {src(F_LADDER, 'def rank16Matter')}, {src(F_LADDER, 'def sym2Mode')}, "
        f"{src(F_LADDER, 'def ikedaMode')}")
    out(f"  tau(2) = -24, tau(3) = 252:                     {src(F_LEECH, 'theorem tau_two')}, {src(F_LEECH, 'theorem tau_three')}")
    out(f"  a_16(2) = 216, a_18(2) = -528, a_20(2) = 456, a_22(2) = -288: {src(F_LADDER, 'theorem f16_coeff_two')}, "
        f"{src(F_LADDER, 'theorem f18_coeff_two')}, {src(F_LADDER, 'theorem f20_coeff_two')}, "
        f"{src(F_LADDER, 'theorem f22_coeff_two')}")
    out(f"  rank 16 at 2 (b = 18225, c = 12870, N = 32895, lambda = 1800): {src(F_EXCH, 'theorem rank16_reciprocity')}, "
        f"{src(F_EXCH, 'theorem rank16_matter_two')}, {src(F_EXCH, 'theorem lam16_two')}")
    out(f"  rank 16 at 3 (N = 7176640, lambda = 100800):    {src(F_EXCH, 'theorem N16_three')}, {src(F_EXCH, 'theorem lam16_three')}")
    out(f"  gaps at 2 and 3 (31095, 4197825; 7075840, 31381350400): {src(F_LADDER, 'theorem gaps_two')}, "
        f"{src(F_LADDER, 'theorem gaps_three')}")
    out(f"  seven NV entries = tree modes:                  {src(F_MASS, 'theorem nebeVenkov_tree_modes')}, "
        f"{src(F_THREE, 'theorem modes_eigen')}")
    out("")

    # Niemeier |Aut|
    text = F_LADDER.read_text()
    blk = text[text.index("def niemeier : List NiemeierClass"):text.index("theorem niemeier_length")]
    coZero = int(re.search(r"def coZero : ℕ := (\d+)", text).group(1))
    a1 = re.search(r"def a1Class : NiemeierClass := ⟨List\.replicate (\d+) \(\.A 1\), (\d+)⟩", text)

    def weyl(c):
        c = c.strip()
        if c == "E6":
            return 51840
        if c == "E7":
            return 2903040
        if c == "E8":
            return 696729600
        kind, n = c.split()
        n = int(n)
        return math.factorial(n + 1) if kind == "A" else 2 ** (n - 1) * math.factorial(n)

    auts = []
    for m in re.finditer(r"⟨(\[[^\]]*\]|List\.replicate (\d+) \(([^)]*)\)), (\d+)⟩|a1Class|leechClass", blk):
        if m.group(0) == "a1Class":
            auts.append(weyl("A 1") ** int(a1.group(1)) * int(a1.group(2)))
        elif m.group(0) == "leechClass":
            auts.append(coZero)
        elif m.group(2):
            auts.append(weyl(m.group(3)) ** int(m.group(2)) * int(m.group(4)))
        else:
            comps = [c for c in m.group(1).strip("[]").split(",") if c.strip()]
            w = 1
            for c in comps:
                w *= weyl(c)
            auts.append(w * int(m.group(4)))

    # ------------------------------------------------------------------------------------------------------------------
    out("=" * 118)
    out("2. CROSS-CHECKS AGAINST THE TREE'S THEOREMS (the run stops if any fails)")
    out("=" * 118)
    N2 = photon(24, 2)
    n = 24
    check("photonCount 24 2 = 8390655 = nebeVenkovT2[0]", N2 == 8390655 == nv[0])
    check("24 classes parsed from RH.Rank24Ladder.niemeier", len(auts) == 24, f"{len(auts)}")
    massnum, massden = 1027637932586061520960267, 129477933340026851560636148613120000000
    mass = sum(Fr(1, a) for a in auts)
    check("sum 1/|Aut| = Siegel mass 24 (siegelMass_24)", mass == Fr(massnum, massden), f"{mass}")
    bern = Fr(abs(sympy.bernoulli(12)).p, abs(sympy.bernoulli(12)).q) / 24
    for j in range(1, 12):
        bj = sympy.bernoulli(2 * j)
        bern *= Fr(abs(bj.p), bj.q) / (4 * j)
    check("Siegel's formula |B_12|/24 prod |B_2j|/(4j) (sympy Bernoulli) = the same mass", bern == mass)
    check("row sums of nbr24TwoL = 8390655 (rowSum_two)", all(sum(r) == N2 for r in B))
    check("reciprocity B_ij |Aut_j| = B_ji |Aut_i| for all 576 pairs (balanced_two)",
          all(B[i][j] * auts[j] == B[j][i] * auts[i] for i in range(n) for j in range(n)))
    check("B v_k = lambda_k v_k for the 24 eigenvectors nvVecL (nv_eigen)",
          all(all(sum(B[i][j] * V[k][j] for j in range(n)) == nv[k] * V[k][i] for i in range(n)) for k in range(n)))
    check("the 24 eigenvalues are distinct (nvVal_injective)", len(set(nv)) == 24)
    X = sympy.symbols("X")
    cp = sympy.Matrix(B).charpoly(X).as_expr()
    check("charpoly(B) = prod (X - lambda_k) (charpoly_two; sympy)",
          sympy.expand(cp - sympy.prod([X - lam for lam in nv])) == 0)
    check("trace B = sum lambda = 17924625 (trace_two)", sum(B[i][i] for i in range(n)) == sum(nv) == 17924625)
    detB = bareiss_det(B)
    check("det B = prod lambda (det_two; Bareiss)", detB == math.prod(nv), f"{detB}")
    L = [[(N2 if i == j else 0) - B[i][j] for j in range(n)] for i in range(n)]
    cusp = sum(bareiss_det([[L[r][c] for c in range(n) if c != i] for r in range(n) if r != i]) for i in range(n))
    gaps2 = [N2 - lam for lam in nv[1:]]
    check("cusp determinant Tr adj(N - B) = prod of the 23 gaps (cuspDet_two)", cusp == math.prod(gaps2), f"{cusp}")
    check("mass numerator 131*283*593*617*691^2*3617*43867 divides it (cuspGaps2_prod_dvd)", cusp % massnum == 0,
          f"quotient {cusp // massnum}")
    check("massNum = 131*283*593*617*691^2*3617*43867 (massNum_eq)", massnum == 131 * 283 * 593 * 617 * 691 ** 2 * 3617 * 43867)
    # q-expansions
    check("tau(n), n < 12, from q prod (1-q^n)^24 = tauVals", DELTA[:12] == tauvals, f"{DELTA[:12]}")
    a2 = {w: QF[w][2] for w in QF}
    check("a_w(2) from E4, E6, Delta: tau 2 = -24, a16 216, a18 -528, a20 456, a22 -288",
          a2 == {12: -24, 16: 216, 18: -528, 20: 456, 22: -288}, f"{a2}")
    check("tau(3) = 252", DELTA[3] == 252)
    # modes = NV entries (nebeVenkov_tree_modes)
    tau2, tau3 = -24, 252
    check("photon, Sym2 Delta+[21], Delta21[2], Delta19[4], Delta17[6], Delta15[8], Delta11[12] = NV entries 0,1,2,4,10,12,23",
          [photon(24, 2), sym2_mode(tau2, 2), ikeda_mode(2, -288, 2), ikeda_mode(4, 456, 2), ikeda_mode(6, -528, 2),
           ikeda_mode(8, 216, 2), delta_mode(tau2, 2)] == [nv[0], nv[1], nv[2], nv[4], nv[10], nv[12], nv[23]])
    # rank 16
    b, c, N16_2 = 18225, 12870, 32895
    autE, autD = 2 * 696729600 ** 2, 2 ** 15 * math.factorial(16)
    check("rank 16: photon N16(2) = 32895, matter = 32895 - b - c = 1800 = rank16Matter(-24, 2)",
          photon(16, 2) == N16_2 and N16_2 - b - c == 1800 == rank16_matter(tau2, 2))
    M16 = sympy.Matrix([[N16_2 - b, b], [c, N16_2 - c]])
    check("rank 16: eigenvalues of [[N-b, b], [c, N-c]] are {32895, 1800}", set(M16.eigenvals()) == {32895, 1800})
    check("rank 16: reciprocity b/|Aut E| = c/|Aut D| (rank16_reciprocity)", Fr(b, autE) == Fr(c, autD))
    check("rank 16: 1/|Aut E| + 1/|Aut D| = 691/277667181515243520000 (mass_rank16)",
          Fr(1, autE) + Fr(1, autD) == Fr(691, 277667181515243520000))
    check("rank 16: 691 | b + c = 31095 (exchange_two_691, rank16_mass_law)", (b + c) % 691 == 0)
    check("rank 16 at 3: N16(3) = 7176640, rank16Matter(252, 3) = 100800 (N16_three, lam16_three)",
          photon(16, 3) == 7176640 and rank16_matter(tau3, 3) == 100800)
    check("gaps_three: 7075840 = 2^11*5*691, 31381350400 = 2^11*5^2*691*887",
          photon(16, 3) - rank16_matter(tau3, 3) == 7075840 == 2 ** 11 * 5 * 691
          and photon(24, 3) - sym2_mode(tau3, 3) == 31381350400 == 2 ** 11 * 5 ** 2 * 691 * 887)
    check("gaps_two: 31095 and 4197825 = 3^5*5^2*691", 31095 == 3 ** 2 * 5 * 691 and gaps2[0] == 4197825 == 3 ** 5 * 5 ** 2 * 691)
    if FAILS:
        raise SystemExit(f"STOP: cross-checks failed: {FAILS}")
    out("  all cross-checks pass")
    out("")

    # ------------------------------------------------------------------------------------------------------------------
    out("=" * 118)
    out("3. THE SPECTRA USED")
    out("=" * 118)
    ident = {1: "Sym2 Delta11 + [21]", 2: "Delta21[2] + [1] + [19]", 4: "Delta19[4] + [1] + [15]",
             10: "Delta17[6] + [1] + [11]", 12: "Delta15[8] + [1] + [7]", 23: "Delta11[12]"}
    EXC = []  # (id, p, rank, label, lam, N, gap)
    EXC.append((0, 2, 16, "rank16 Delta[4]+[7]+[1]", 1800, N16_2, N16_2 - 1800))
    for k in range(1, 24):
        EXC.append((k, 2, 24, f"rank24 NV#{k}" + (f" {ident[k]}" if k in ident else ""), nv[k], N2, N2 - nv[k]))
    N16_3, N24_3 = photon(16, 3), photon(24, 3)
    EXC.append((24, 3, 16, "rank16 Delta[4]+[7]+[1]", rank16_matter(tau3, 3), N16_3, N16_3 - rank16_matter(tau3, 3)))
    EXC.append((25, 3, 24, "rank24 Sym2 Delta11 + [21]", sym2_mode(tau3, 3), N24_3, N24_3 - sym2_mode(tau3, 3)))
    EXC.append((26, 3, 24, "rank24 Delta11[12]", delta_mode(tau3, 3), N24_3, N24_3 - delta_mode(tau3, 3)))
    assert [e[0] for e in EXC] == list(range(27))
    out(f"  photons: N16(2) = {N16_2}, N24(2) = {N2}, N16(3) = {N16_3}, N24(3) = {N24_3}")
    out(f"  {'id':>3} {'p':>2} {'rank':>4}  {'excitation':<38} {'lambda':>16} {'gap = N - lambda':>18}  factorisation of the gap")
    for e in EXC:
        fac = " * ".join(f"{q}^{m}" if m > 1 else f"{q}" for q, m in sorted(sympy.factorint(e[6]).items()))
        out(f"  {e[0]:>3} {e[1]:>2} {e[2]:>4}  {e[3]:<38} {e[4]:>16} {e[6]:>18}  {fac}")

    FORMS = [(12, 2, tau2, "Delta"), (12, 3, tau3, "Delta"), (16, 2, 216, "E4 Delta"), (18, 2, -528, "E6 Delta"),
             (20, 2, 456, "E4^2 Delta"), (22, 2, -288, "E4 E6 Delta")]
    out("")
    out("  Frobenius data: a = 2 p^((w-1)/2) cos(theta); D- = det(1 - Frob) = 1 + p^(w-1) - a; D+ = 1 + p^(w-1) + a")
    out(f"  {'form':<12} {'w':>3} {'p':>2} {'a_w(p)':>8} {'D-':>10} {'D+':>10} {'theta':>14} {'theta/pi':>14}  factorisations D-, D+")
    DETS = []  # exact Fractions
    THETA = []
    for (w, p, a, nm) in FORMS:
        dm, dp = 1 + p ** (w - 1) - a, 1 + p ** (w - 1) + a
        th = mp.acos(mp.mpf(a) / (2 * mp.power(p, mp.mpf(w - 1) / 2)))
        DETS += [dm, dp]
        THETA.append(th)
        fm = "*".join(f"{q}^{m}" if m > 1 else f"{q}" for q, m in sorted(sympy.factorint(dm).items()))
        fp = "*".join(f"{q}^{m}" if m > 1 else f"{q}" for q, m in sorted(sympy.factorint(dp).items()))
        out(f"  {nm:<12} {w:>3} {p:>2} {a:>8} {dm:>10} {dp:>10} {mp.nstr(th, 12):>14} {mp.nstr(th / mp.pi, 12):>14}  {fm}; {fp}")
    F1MODES = [(0, 4, "rank16 Delta[4] @2"), (0, 12, "rank24 Delta11[12] @2"), (2, 8, "Delta15[8] @2"),
               (3, 6, "Delta17[6] @2"), (4, 4, "Delta19[4] @2"), (5, 2, "Delta21[2] @2"), (1, 4, "rank16 Delta[4] @3"),
               (1, 12, "rank24 Delta11[12] @3")]
    F1EXC = [0, 23, 12, 10, 4, 2, 24, 26]  # the excitation of each identified mode
    out("")
    out("  identified modes: gap = [k]_p * D-  (photonPoly_16_sub_rank16Matter, photonPoly_24_sub_deltaMode, _ikedaMode)")
    for (f, k, nm), x in zip(F1MODES, F1EXC):
        p = FORMS[f][1]
        okm = bracket(k, p) * DETS[2 * f] == EXC[x][6]
        out(f"    {nm:<24} [{k}]_{p} = {bracket(k, p):>7}  D- = {DETS[2 * f]:>8}  product = {bracket(k, p) * DETS[2 * f]:>12}  "
            f"gap = {EXC[x][6]:>12}  {'ok' if okm else 'MISMATCH'}")
        if not okm:
            raise SystemExit("STOP: identified-mode gap factorisation fails")
    okS = DETS[0] * DETS[1] == EXC[1][6] and DETS[2] * DETS[3] == EXC[25][6]
    out(f"    Sym2 mode: gap = D- * D+ at 2 ({DETS[0]}*{DETS[1]}) and at 3 ({DETS[2]}*{DETS[3]}): {'ok' if okS else 'MISMATCH'}")
    if not okS:
        raise SystemExit("STOP: Sym2 gap factorisation fails")
    out("")

    # ------------------------------------------------------------------------------------------------------------------
    # The grammar as index structure (PREREG.md)
    # ------------------------------------------------------------------------------------------------------------------
    X2, X3 = list(range(24)), [24, 25, 26]
    R1P = list(itertools.combinations(X2, 2)) + list(itertools.combinations(X3, 2))
    R2P = [(x, y) for x in X3 for y in X2]
    DET2 = [0, 1, 4, 5, 6, 7, 8, 9, 10, 11]
    DET3 = [2, 3]
    F2P = list(itertools.combinations(DET2, 2)) + list(itertools.combinations(DET3, 2))
    F3P = list(itertools.combinations(range(6), 2))
    RULES = [("R1", "id"), ("R1", "sqrt"), ("R1", "ln"), ("R2", "id"), ("R2", "sqrt"), ("R2", "ln"), ("R3", "id"),
             ("F1", "id"), ("F2", "id"), ("F2", "sqrt"), ("F3", "id")]
    BINARY = {"R1", "R2", "F2"}
    sizes = {"R1": len(R1P), "R2": len(R2P), "R3": 27, "F1": 16, "F2": len(F2P), "F3": len(F3P) + 6}
    nvals = sum(sizes[f] for f, _ in RULES)
    out("=" * 118)
    out("4. THE GRAMMAR (PREREG.md)")
    out("=" * 118)
    for f, t in RULES:
        out(f"  {f} {t:<5} {sizes[f]:>4} values")
    out(f"  total {nvals} values x {len(TARGETS)} targets = {nvals * len(TARGETS)} comparisons")
    assert (len(R1P), len(R2P), len(F2P), nvals) == (279, 72, 46, 1209), "grammar size differs from PREREG"
    out("")

    def tr(t, v, lib):
        if t == "id":
            return v
        return lib.sqrt(v) if t == "sqrt" else lib.log(v)

    # descriptors and exact base values for the observed data
    G = [Fr(e[6]) for e in EXC]
    DESC, OBS = [], []  # per rule: list of (desc, num_obj, den_obj, mp value)

    def base_lists():
        lst = {}
        r = []
        for (i, j) in R1P:
            num, den = (i, j) if G[i] >= G[j] else (j, i)
            r.append((f"gap[{num}]/gap[{den}] @p={EXC[i][1]}", num, den, G[num] / G[den]))
        lst["R1"] = r
        r = []
        for (i, j) in R2P:
            num, den = (i, j) if G[i] >= G[j] else (j, i)
            r.append((f"gap[{num}]@p={EXC[num][1]} / gap[{den}]@p={EXC[den][1]}", num, den, G[num] / G[den]))
        lst["R2"] = r
        lst["R3"] = [(f"N{EXC[x][2]}({EXC[x][1]})/gap[{x}]", x, x, Fr(EXC[x][5]) / G[x]) for x in range(27)]
        r = []
        for (f, k, nm) in F1MODES:
            p = FORMS[f][1]
            for s, sn in ((0, "D-"), (1, "D+")):
                r.append((f"{sn}({FORMS[f][3]},w={FORMS[f][0]},p={p})/[{k}]_{p}  [{nm}]", f, f,
                          Fr(DETS[2 * f + s], bracket(k, p))))
        lst["F1"] = r
        r = []
        for (i, j) in F2P:
            num, den = (i, j) if DETS[i] >= DETS[j] else (j, i)
            nmn = f"{'D-' if num % 2 == 0 else 'D+'}({FORMS[num // 2][3]},p={FORMS[num // 2][1]})"
            nmd = f"{'D-' if den % 2 == 0 else 'D+'}({FORMS[den // 2][3]},p={FORMS[den // 2][1]})"
            r.append((f"{nmn}/{nmd}", num, den, Fr(DETS[num], DETS[den])))
        lst["F2"] = r
        r = []
        for (i, j) in F3P:
            num, den = (i, j) if THETA[i] >= THETA[j] else (j, i)
            r.append((f"theta({FORMS[num][3]},w={FORMS[num][0]},p={FORMS[num][1]})/theta({FORMS[den][3]},"
                      f"w={FORMS[den][0]},p={FORMS[den][1]})", num, den, THETA[num] / THETA[den]))
        for i in range(6):
            r.append((f"pi/theta({FORMS[i][3]},w={FORMS[i][0]},p={FORMS[i][1]})", i, i, mp.pi / THETA[i]))
        lst["F3"] = r
        return lst

    BL = base_lists()

    def mpv(x):
        return mp.mpf(x.numerator) / x.denominator if isinstance(x, Fr) else mp.mpf(x)

    observed = []  # (rule, transform, desc, num, den, value, exact)
    for f, t in RULES:
        for (d, num, den, x) in BL[f]:
            observed.append((f, t, d, num, den, tr(t, mpv(x), mp), x))
    assert len(observed) == nvals

    # ------------------------------------------------------------------------------------------------------------------
    out("=" * 118)
    out("5. OBSERVED: hits and closest values")
    out("=" * 118)

    def relerr(v, T):
        return abs(v / T - 1)

    nhit = {LOOSE: 0, TIGHT: 0}
    nhit_alpha_tight = 0
    hits_list = []
    per_t = {(k, th): 0 for k, _, _ in TARGETS for th in (LOOSE, TIGHT)}
    per_f = {(f, th): 0 for f in sizes for th in (LOOSE, TIGHT)}
    for o in observed:
        for (k, lab, T) in TARGETS:
            e = relerr(o[5], T)
            for th in (LOOSE, TIGHT):
                if e < th:
                    nhit[th] += 1
                    per_t[(k, th)] += 1
                    per_f[(o[0], th)] += 1
            if e < LOOSE:
                hits_list.append((float(e), o, lab, T))
            if k == "alpha" and e < ALPHA_TIGHT:
                nhit_alpha_tight += 1
    out(f"  hits at 1%: {nhit[LOOSE]}   at 0.1%: {nhit[TIGHT]}   alpha^-1 at 0.01%: {nhit_alpha_tight}")
    out("  per target (1% / 0.1%): " + ", ".join(f"{lab} {per_t[(k, LOOSE)]}/{per_t[(k, TIGHT)]}" for k, lab, _ in TARGETS))
    out("  per family (1% / 0.1%): " + ", ".join(f"{f} {per_f[(f, LOOSE)]}/{per_f[(f, TIGHT)]}" for f in sizes))
    out("")
    out("  every hit at 1% (sorted by error):")
    for (e, o, lab, T) in sorted(hits_list, key=lambda h: h[0]):
        ex = f"  exact {o[6]}" if isinstance(o[6], Fr) and o[1] == "id" else ""
        out(f"    {lab:<9} {o[0]} {o[1]:<4} {mp.nstr(o[5], 12):>16}  err {100 * (o[5] / T - 1):+.4f}%   {o[2]}{ex}")
    out("")
    out("  closest value per target, overall and per family (signed % error):")
    for (k, lab, T) in TARGETS:
        best = min(observed, key=lambda o: relerr(o[5], T))
        out(f"  {lab} = {mp.nstr(T, 12)}")
        out(f"    overall  {best[0]} {best[1]:<4} {mp.nstr(best[5], 12):>16}  {100 * float(best[5] / T - 1):+.4f}%   {best[2]}")
        for f in sizes:
            cand = [o for o in observed if o[0] == f]
            bo = min(cand, key=lambda o: relerr(o[5], T))
            out(f"    {f:<8} {bo[1]:<4} {mp.nstr(bo[5], 12):>16}  {100 * float(bo[5] / T - 1):+.4f}%   {bo[2]}")
    out("")

    def s1_check(obs, th):
        found = []
        for f, t in RULES:
            rows = [o for o in obs if o[0] == f and o[1] == t]
            mu = [o for o in rows if relerr(o[5], TARGETS[0][2]) < th]
            ta = [o for o in rows if relerr(o[5], TARGETS[1][2]) < th]
            if f in BINARY:
                for a in mu:
                    for bb in ta:
                        if a[4] == bb[4]:
                            found.append((f, t, a[2], bb[2]))
            elif mu and ta:
                found.append((f, t, mu[0][2], ta[0][2]))
        return found

    s1 = s1_check(observed, TIGHT)
    s1_loose = s1_check(observed, LOOSE)
    s2 = [o for o in observed if relerr(o[5], TARGETS[3][2]) < ALPHA_TIGHT]
    out(f"  (S1) joint mmu/me and mtau/me within 0.1% in one rule: {'MET ' + str(s1) if s1 else 'not met'}")
    out(f"       descriptive, the same at 1%: {'met ' + str(s1_loose) if s1_loose else 'not met'}")
    out(f"  (S2) alpha^-1 within 0.01%: {'MET ' + str([(o[0], o[1], o[2]) for o in s2]) if s2 else 'not met'}")
    out("")

    # ------------------------------------------------------------------------------------------------------------------
    # Nulls, vectorised
    # ------------------------------------------------------------------------------------------------------------------
    LAM = np.array([float(e[4]) for e in EXC])
    NPH = np.array([float(e[5]) for e in EXC])
    GOBS = np.array([float(e[6]) for e in EXC])
    FW = np.array([float(fm[0]) for fm in FORMS])
    FP = np.array([float(fm[1]) for fm in FORMS])
    FA = np.array([float(fm[2]) for fm in FORMS])
    BRK = np.array([float(bracket(k, FORMS[f][1])) for (f, k, _) in F1MODES])
    F1F = np.array([f for (f, _, _) in F1MODES])
    r1a, r1b = np.array([i for i, _ in R1P]), np.array([j for _, j in R1P])
    r2a, r2b = np.array([i for i, _ in R2P]), np.array([j for _, j in R2P])
    f2a, f2b = np.array([i for i, _ in F2P]), np.array([j for _, j in F2P])
    f3a, f3b = np.array([i for i, _ in F3P]), np.array([j for _, j in F3P])

    def evaluate(Gm, Dm, THm, BRm):
        """Gm (nd,27) gaps, Dm (nd,12) determinants, THm (nd,6) angles, BRm (nd,8) brackets -> per rule (vals, dens)."""
        res = {}
        lo, hi = np.minimum(Gm[:, r1a], Gm[:, r1b]), np.maximum(Gm[:, r1a], Gm[:, r1b])
        den1 = np.where(Gm[:, r1a] <= Gm[:, r1b], r1a, r1b)
        rr1 = hi / lo
        lo, hi = np.minimum(Gm[:, r2a], Gm[:, r2b]), np.maximum(Gm[:, r2a], Gm[:, r2b])
        den2 = np.where(Gm[:, r2a] <= Gm[:, r2b], r2a, r2b)
        rr2 = hi / lo
        for t in ("id", "sqrt", "ln"):
            res[("R1", t)] = (tr(t, rr1, np), den1)
            res[("R2", t)] = (tr(t, rr2, np), den2)
        res[("R3", "id")] = (NPH[None, :] / Gm, None)
        f1 = np.empty((Gm.shape[0], 16))
        for m in range(8):
            f1[:, 2 * m] = Dm[:, 2 * F1F[m]] / BRm[:, m]
            f1[:, 2 * m + 1] = Dm[:, 2 * F1F[m] + 1] / BRm[:, m]
        res[("F1", "id")] = (f1, None)
        lo, hi = np.minimum(Dm[:, f2a], Dm[:, f2b]), np.maximum(Dm[:, f2a], Dm[:, f2b])
        den = np.where(Dm[:, f2a] <= Dm[:, f2b], f2a, f2b)
        res[("F2", "id")] = (hi / lo, den)
        res[("F2", "sqrt")] = (np.sqrt(hi / lo), den)
        lo, hi = np.minimum(THm[:, f3a], THm[:, f3b]), np.maximum(THm[:, f3a], THm[:, f3b])
        res[("F3", "id")] = (np.concatenate([hi / lo, np.pi / THm], axis=1), None)
        return res

    def dets_from(Am):
        P = FP[None, :] ** (FW[None, :] - 1)
        D = np.empty((Am.shape[0], 12))
        D[:, 0::2] = 1 + P - Am
        D[:, 1::2] = 1 + P + Am
        th = np.arccos(np.clip(Am / (2 * FP[None, :] ** ((FW[None, :] - 1) / 2)), -1, 1))
        return D, th

    # float check: observed through the vectorised path agrees with the exact path
    D0, TH0 = dets_from(FA[None, :])
    res0 = evaluate(GOBS[None, :], D0, TH0, BRK[None, :])
    flat0 = np.concatenate([res0[r][0][0] for r in RULES])
    flatx = np.array([float(o[5]) for o in observed])
    agree = np.max(np.abs(flat0 / flatx - 1))
    out(f"  vectorised path reproduces the exact observed values to {agree:.2e} relative")
    if agree > 1e-12:
        raise SystemExit("STOP: vectorised evaluation disagrees with the exact one")

    def stats(res):
        """per draw: hits at 1%, 0.1% (total, per family, per target), alpha at 0.01%, S1, S2."""
        nd = next(iter(res.values()))[0].shape[0]
        tot = {LOOSE: np.zeros(nd, int), TIGHT: np.zeros(nd, int)}
        fam = {(f, th): np.zeros(nd, int) for f in sizes for th in (LOOSE, TIGHT)}
        tgt = {(k, th): np.zeros(nd, int) for k, _, _ in TARGETS for th in (LOOSE, TIGHT)}
        a_t = np.zeros(nd, int)
        s1v = np.zeros(nd, bool)
        for (f, t) in RULES:
            vals, den = res[(f, t)]
            for ti, (k, _, _) in enumerate(TARGETS):
                e = np.abs(vals / TV[ti] - 1)
                for th in (LOOSE, TIGHT):
                    h = (e < th).sum(axis=1)
                    tot[th] += h
                    fam[(f, th)] += h
                    tgt[(k, th)] += h
                if k == "alpha":
                    a_t += (e < ALPHA_TIGHT).sum(axis=1)
            mu = np.abs(vals / TV[0] - 1) < TIGHT
            ta = np.abs(vals / TV[1] - 1) < TIGHT
            cand = np.where(mu.any(axis=1) & ta.any(axis=1))[0]
            for d in cand:
                if den is None:
                    s1v[d] = True
                elif set(den[d][mu[d]]) & set(den[d][ta[d]]):
                    s1v[d] = True
        return tot, fam, tgt, a_t, s1v, a_t > 0

    rng = np.random.default_rng(SEED)
    grid = np.linspace(0, np.pi, 200001)
    cdf = (grid - np.sin(grid) * np.cos(grid)) / np.pi

    blocks = {"(24,2)": list(range(1, 24)), "(24,3)": [25, 26], "(16,2)": [0], "(16,3)": [24]}

    def draw_A(nd):
        Gm = np.empty((nd, 27))
        for nm, ids in blocks.items():
            g = GOBS[ids]
            lo, hi = (g.min(), g.max()) if len(ids) > 1 else (g[0] / 2, g[0] * 2)
            Gm[:, ids] = np.exp(rng.uniform(np.log(lo), np.log(hi), size=(nd, len(ids))))
        th = np.interp(rng.uniform(0, 1, size=(nd, 6)), cdf, grid)
        Am = 2 * FP[None, :] ** ((FW[None, :] - 1) / 2) * np.cos(th)
        Dm, THm = dets_from(Am)
        return Gm, Dm, THm, np.repeat(BRK[None, :], nd, axis=0)

    def draw_B(nd):
        s = rng.choice([-1.0, 1.0], size=(nd, 27))
        Gm = NPH[None, :] - s * LAM[None, :]
        sa = rng.choice([-1.0, 1.0], size=(nd, 6))
        Dm, THm = dets_from(sa * FA[None, :])
        BRm = np.empty((nd, 8))
        for d in range(nd):
            BRm[d, :6] = BRK[:6][rng.permutation(6)]
            BRm[d, 6:] = BRK[6:][rng.permutation(2)]
        return Gm, Dm, THm, BRm

    obs_tot = {LOOSE: nhit[LOOSE], TIGHT: nhit[TIGHT]}
    null_summary = {}
    for nname, drawer in (("A (log-uniform spectra, Sato-Tate Frobenius)", draw_A),
                          ("B (random signs of the true spectrum, permuted brackets in F1)", draw_B)):
        T1 = time.time()
        acc_tot = {LOOSE: [], TIGHT: []}
        acc_fam = {(f, th): [] for f in sizes for th in (LOOSE, TIGHT)}
        acc_tgt = {(k, th): [] for k, _, _ in TARGETS for th in (LOOSE, TIGHT)}
        acc_a, acc_s1, acc_s2 = [], [], []
        for _ in range(NDRAW // CHUNK):
            res = evaluate(*drawer(CHUNK))
            tot, fam, tgt, a_t, s1v, s2v = stats(res)
            for th in (LOOSE, TIGHT):
                acc_tot[th].append(tot[th])
            for key in acc_fam:
                acc_fam[key].append(fam[key])
            for key in acc_tgt:
                acc_tgt[key].append(tgt[key])
            acc_a.append(a_t)
            acc_s1.append(s1v)
            acc_s2.append(s2v)
        cat = lambda L: np.concatenate(L)
        out("=" * 118)
        out(f"6. NULL {nname}: {NDRAW} draws, {time.time() - T1:.1f} s")
        out("=" * 118)
        summ = {}
        for th, nmth in ((LOOSE, "1%"), (TIGHT, "0.1%")):
            v = cat(acc_tot[th])
            p_ge = (v >= obs_tot[th]).mean()
            out(f"  hits at {nmth:<4}: expected {v.mean():.3f}  (sd {v.std():.3f}; 95th pct {np.percentile(v, 95):.0f}, "
                f"99th pct {np.percentile(v, 99):.0f}); observed {obs_tot[th]}; P(null >= observed) = {p_ge:.4f}")
            summ[th] = (v.mean(), np.percentile(v, 99), p_ge)
            out("     per family: " + ", ".join(f"{f} {cat(acc_fam[(f, th)]).mean():.3f}" for f in sizes))
            out("     per target: " + ", ".join(f"{lab} {cat(acc_tgt[(k, th)]).mean():.3f}" for k, lab, _ in TARGETS))
        a = cat(acc_a)
        s1r, s2r = cat(acc_s1).mean(), cat(acc_s2).mean()
        out(f"  alpha^-1 at 0.01%: expected {a.mean():.4f}; observed {nhit_alpha_tight}")
        out(f"  P(S1: joint mmu/me & mtau/me within 0.1% in one rule) = {s1r:.4f}")
        out(f"  P(S2: alpha^-1 within 0.01%) = {s2r:.4f}")
        out(f"  P(criterion S1 or S2) = {(cat(acc_s1) | cat(acc_s2)).mean():.4f}")
        summ["crit"] = (cat(acc_s1) | cat(acc_s2)).mean()
        null_summary[nname[0]] = summ
        out("")

    # ------------------------------------------------------------------------------------------------------------------
    out("=" * 118)
    out("7. VERDICT (rule of PREREG.md)")
    out("=" * 118)
    met = bool(s1) or bool(s2)
    if met:
        verdict = "positive" if all(null_summary[k]["crit"] < 0.01 for k in "AB") else "inconclusive"
    else:
        excess = all(nhit[TIGHT] > null_summary[k][TIGHT][1] for k in "AB")
        verdict = "inconclusive" if excess else "negative"
    out(f"  criterion met: {met}; 0.1% hits {nhit[TIGHT]} vs null 99th pct A {null_summary['A'][TIGHT][1]:.0f}, "
        f"B {null_summary['B'][TIGHT][1]:.0f}")
    out(f"  VERDICT: {verdict}")
    out("")

    # ------------------------------------------------------------------------------------------------------------------
    out("=" * 118)
    out("POST HOC, not counted: where the values near 137 and 206.8 come from")
    out("=" * 118)
    out(f"  cross-rank gap ratios at p = 2 lie in [D+(Delta,2)/[4]_2, [12]_2/[4]_2] = [{Fr(DETS[1], 15)}, "
        f"{Fr(bracket(12, 2), bracket(4, 2))}]: every rank-24 gap at 2 is in [4197825, 8488935] and the rank-16 gap is "
        f"[4]_2 D-(Delta,2) = 15*2073")
    for p in (2, 3):
        out(f"  p = {p}: p^11/[4]_p = {mp.nstr(mp.mpf(p) ** 11 / bracket(4, p), 10)},  "
            f"Sym2 gap/rank16 gap = D+/[4]_p = {mp.nstr(mp.mpf(1 + p ** 11 + (tau2 if p == 2 else tau3)) / bracket(4, p), 10)}, "
            f"D-/[4]_p = {mp.nstr(mp.mpf(1 + p ** 11 - (tau2 if p == 2 else tau3)) / bracket(4, p), 10)}")
    out("")
    out(f"wall time {time.time() - T0:.1f} s")


if __name__ == "__main__":
    main()
