# gap_survival (2026-12-14). Tom: "put it all in the tree".
# Proposal (written before the run; the same text is in compute/receipts/2026-12-14_gap_survival/RUN.md):
#   QUESTION: Do the statements of RH.GapSurvival (Vendor/Whole/Dec14/GapSurvival/GapSurvival.lean) hold on the real
#   spectra of B2(167) and B3(167), read from the tree's Lean sources? (1) normalised cusp gaps against 1 - sech eta_q,
#   Ramanujan at q = 3, the q = 3 LDL certificate L3, D3 checked exactly; (2) at alpha^-1, the muon and the tau, each
#   cusp factor 1 - lam/x against 1 - cos(theta)/cosh(eta_x) and the floor 1 - sech(eta_x), the Ward factor against
#   1 - cosh(eta_q)/cosh(eta_x), and the spectral parameter s of each point; (3) the Gibbs state of L = 3I - B2(167):
#   1 - rho_t(vacuum) against 14 e^{-dt}, the doubling defect against [0, 28 e^{-dt}] and against -log Tr rho_t^2, with
#   d = (sqrt2 - 1)^2; (4) Tr p6(B2) = 144 split as p6(3) + sum over the cusp of p6(lam), and the share of the golden
#   pair; Tr p4 and the Ihara-Bass non-backtracking trace Tr(p6 - p4). Cross-check of section 5 (not a proposal item):
#   the fixed point of f(b) = 137 + sum lam/(b - lam) against the Lean window [137.0315, 137.0322].
#   HYPOTHESIS: every check holds; the cusp part of Tr p6 is 17, the golden pair gives 4, Tr(p6 - p4) = 106.
#   REFUTES: any normalised gap below its floor; max |lam| over the B3 cusp above 2 sqrt3; L3 D3 L3^T != N3 or a negative
#   pivot; a cusp factor below 1 - sech(eta_x) or differing from 1 - cos/cosh beyond 1e-25; a concentration or doubling
#   defect outside its bound; the cusp share of Tr p6 not 17. Stop (a Lean statement contradicted): any of these.
#   NODES: (none)
# Run: sage -python compute/sage/gap_survival/gap_survival.py > compute/receipts/2026-12-14_gap_survival/log.txt
import re
import time
from fractions import Fraction
from pathlib import Path

import mpmath as mp

mp.mp.dps = 40
T0 = time.time()
ROOT = Path(__file__).resolve().parents[3]
FAIL = []


def check(name, ok):
    print(f"  [{'ok' if ok else 'FAIL'}] {name}")
    if not ok:
        FAIL.append(name)


def lean_block(path, head, opener, closer="]"):
    text = (ROOT / path).read_text()
    i = text.index(head)
    j = text.index(opener, i) + len(opener)
    k = text.index(closer, j)
    return text[j:k]


def parse_matrix(body):
    rows = [r for r in body.split(";")]
    return [[Fraction(x.strip().strip("()")) for x in r.split(",")] for r in rows]


def parse_vec(body):
    return [Fraction(x.strip().strip("()")) for x in body.split(",")]


B2 = parse_matrix(lean_block("Definitions/Def_RH_Thesis_Framework_Brandt.lean", "def B167 ", "!!["))
B3 = parse_matrix(lean_block("Vendor/Nov01/RicciBrandt/BrandtMatrix167.lean", "def B3_167 ", "!!["))
M = parse_vec(lean_block("Definitions/Def_RH_Thesis_Ramanujan167.lean", "def mass167 ", "!["))
L3 = parse_matrix(lean_block("Vendor/Whole/Dec14/GapSurvival/GapSurvival.lean", "def L3 ", "!!["))
D3 = parse_vec(lean_block("Vendor/Whole/Dec14/GapSurvival/GapSurvival.lean", "def D3 ", "!["))
n = 15
assert all(len(r) == n for r in B2 + B3 + L3) and len(B2) == len(B3) == len(L3) == n == len(M) == len(D3)
print("== data read from the tree: B167, B3_167, mass167, and this module's L3, D3 ==")
print("  row sums B2:", sorted(set(sum(r) for r in B2)), " B3:", sorted(set(sum(r) for r in B3)), " sum mass167:", sum(M))


def eig_sym(B):
    """Eigenvalues of B through the mass symmetrisation S = M^{1/2} B M^{-1/2} (real symmetric)."""
    S = mp.matrix(n, n)
    for i in range(n):
        for j in range(n):
            S[i, j] = mp.sqrt(M[i]) * B[i][j] / mp.sqrt(M[j])
    E, Q = mp.eigsy(S)
    return sorted([E[i] for i in range(n)])


def eta(q):
    return mp.log(q) / 2


sp2, sp3 = eig_sym(B2), eig_sym(B3)
cusp2 = [x for x in sp2 if abs(x - 3) > mp.mpf("1e-20")]
cusp3 = [x for x in sp3 if abs(x - 4) > mp.mpf("1e-20")]
print("== 1. gap survival ==")
print("  spectrum B2(167):", [mp.nstr(x, 8) for x in sp2])
print("  spectrum B3(167):", [mp.nstr(x, 8) for x in sp3])
check("B2 has the vacuum 3 once and 14 cusp values", len(cusp2) == 14)
check("B3 has the vacuum 4 once and 14 cusp values", len(cusp3) == 14)
for q, cusp in ((2, cusp2), (3, cusp3)):
    floor = 1 - 1 / mp.cosh(eta(q))
    floor2 = (mp.sqrt(q) - 1) ** 2 / (q + 1)
    gaps = [(q + 1 - x) / (q + 1) for x in cusp]
    print(f"  q = {q}: floor 1 - sech eta_q = {mp.nstr(floor, 12)}  (sqrt q - 1)^2/(q + 1) = {mp.nstr(floor2, 12)}"
          f"  min normalised cusp gap = {mp.nstr(min(gaps), 12)}  top cusp = {mp.nstr(max(cusp), 10)}"
          f"  max |cusp| = {mp.nstr(max(abs(x) for x in cusp), 10)}  2 sqrt q = {mp.nstr(2 * mp.sqrt(q), 10)}")
    check(f"q = {q}: floor identity (gap_floor_eq)", abs(floor - floor2) < mp.mpf("1e-35"))
    check(f"q = {q}: every normalised gap >= floor (gap_survival)", min(gaps) >= floor)
    check(f"q = {q}: Ramanujan |lam| <= 2 sqrt q on the cusp", max(abs(x) for x in cusp) <= 2 * mp.sqrt(q))
    check(f"q = {q}: every cusp value below T_min = 2 sqrt q (matter_colder)", max(cusp) <= 2 * mp.sqrt(q))
print("  thesis Ch15 minima over its prime sets: 0.060 (q = 2), 0.147 (q = 3); floors above:",
      mp.nstr(1 - 1 / mp.cosh(eta(2)), 6), mp.nstr(1 - 1 / mp.cosh(eta(3)), 6))
BB = [[sum(B3[i][k] * B3[k][j] for k in range(n)) for j in range(n)] for i in range(n)]
N3 = [[83 * M[i] * ((12 if i == j else 0) - BB[i][j]) + 4 * M[i] * M[j] for j in range(n)] for i in range(n)]
LDL = [[sum(L3[i][k] * D3[k] * L3[j][k] for k in range(n)) for j in range(n)] for i in range(n)]
check("N3 = L3 diag(D3) L3^T exactly over Q (N3_ldl)", LDL == N3)
check("D3 >= 0, one zero pivot (the last)", all(d >= 0 for d in D3) and [i for i in range(n) if D3[i] == 0] == [14])
check("L3 unit lower triangular", all(L3[i][i] == 1 and all(L3[i][j] == 0 for j in range(i + 1, n)) for i in range(n)))

print("== 2. the alpha domain at 167 (q = 2) ==")
pts = (("photon x = 3", mp.mpf(3)), ("alpha^-1", mp.mpf("137.035999177")), ("muon", mp.mpf("206.7682827")),
       ("tau", mp.mpf("3477.23")))
for nm, x in pts:
    ex = mp.acosh(x / (2 * mp.sqrt(2)))
    s = mp.log(x / 2 + mp.sqrt(x * x / 4 - 2)) / mp.log(2)  # root of 2^s + 2^{1-s} = x with s >= 1/2
    ward = 1 - 3 / x
    ward_b = 1 - mp.cosh(eta(2)) / mp.cosh(ex)
    floor = 1 - 1 / mp.cosh(ex)
    fac = [1 - lam / x for lam in cusp2]
    fac_b = [1 - mp.cos(mp.acos(lam / (2 * mp.sqrt(2)))) / mp.cosh(ex) for lam in cusp2]
    print(f"  {nm:<13} x = {mp.nstr(x, 12)}  eta_x = {mp.nstr(ex, 10)} (eta_2 = {mp.nstr(eta(2), 10)})"
          f"  s = {mp.nstr(s, 10)}  2^s + 2^(1-s) - x = {mp.nstr(2 ** s + 2 ** (1 - s) - x, 3)}")
    print(f"     Ward 1 - 3/x = {mp.nstr(ward, 12)}  min cusp factor = {mp.nstr(min(fac), 12)}"
          f"  floor 1 - sech eta_x = {mp.nstr(floor, 12)}")
    check(f"{nm}: Ward factor = 1 - cosh eta_2/cosh eta_x (ward_factor)", abs(ward - ward_b) < mp.mpf("1e-30"))
    check(f"{nm}: cusp factors = 1 - cos theta/cosh eta_x (mode_factor)",
          max(abs(a - b) for a, b in zip(fac, fac_b)) < mp.mpf("1e-30"))
    check(f"{nm}: eta_x = (2s - 1) eta_2 (spectral_rapidity)", abs(ex - (2 * s - 1) * eta(2)) < mp.mpf("1e-30"))
    if x > 3:
        check(f"{nm}: u < kappa_c, eta_x > eta_2, s > 1 (below_critical_iff, alpha_domain_spectral)",
              1 / x < mp.mpf(1) / 3 and ex > eta(2) and s > 1)
        check(f"{nm}: every cusp factor >= 1 - sech eta_x > 0 (alpha_domain_two)", min(fac) >= floor > 0)
    else:
        check(f"{nm}: at the photon the Ward factor vanishes and eta_x = eta_2", abs(ward) < 1e-30 and abs(ex - eta(2)) < 1e-30)

print("== 3. concentration and the doubling defect, L = 3I - B2(167) ==")
E = [3 - x for x in sp2]
E0 = min(E, key=abs)
d = (mp.sqrt(2) - 1) ** 2
gap = sorted(E)[1]
print(f"  energies: vacuum {mp.nstr(E0, 3)}, gap {mp.nstr(gap, 12)} >= d = (sqrt2 - 1)^2 = {mp.nstr(d, 12)}")
check("one zero energy, the rest >= (sqrt2 - 1)^2 (energies_167)", abs(E0) < 1e-30 and gap >= d)
for t in (mp.mpf(0), mp.mpf("0.5"), mp.mpf(1), mp.mpf(5), mp.mpf(10), mp.mpf(20), mp.mpf(50)):
    Z = mp.fsum(mp.exp(-t * e) for e in E)
    Z2 = mp.fsum(mp.exp(-2 * t * e) for e in E)
    rho0 = 1 / Z
    pur = mp.fsum((mp.exp(-t * e) / Z) ** 2 for e in E)
    p = 2 * mp.log(Z) - mp.log(Z2)
    bd = 14 * mp.exp(-d * t)
    bd_true = 14 * mp.exp(-gap * t)
    print(f"  t = {mp.nstr(t, 4):>4}: 1 - rho0 = {mp.nstr(1 - rho0, 10):<18} 14e^(-dt) = {mp.nstr(bd, 10):<18}"
          f" 14e^(-gap t) = {mp.nstr(bd_true, 10):<18} p(t) = {mp.nstr(p, 10):<18} 28e^(-dt) = {mp.nstr(2 * bd, 10)}")
    check(f"t = {mp.nstr(t, 4)}: 1 - rho0 <= 14 e^(-dt) (concentration)", 1 - rho0 <= bd)
    check(f"t = {mp.nstr(t, 4)}: 1 - rho0 <= e^(-(dt - log 15)) (concentration_exp)",
          1 - rho0 <= mp.exp(-(d * t - mp.log(15))))
    check(f"t = {mp.nstr(t, 4)}: 0 <= p(t) <= 28 e^(-dt) (doublingDefect_nonneg, _le)", 0 <= p + mp.mpf("1e-35") and p <= 2 * bd)
    check(f"t = {mp.nstr(t, 4)}: p(t) = -log Tr rho^2 (doublingDefect_eq)", abs(p + mp.log(pur)) < mp.mpf("1e-30"))

print("== 4. the alpha backbone: Tr p6(B2(167)) ==")


def p_k(q, lam, k):
    a, b = mp.mpf(1), lam
    if k == 0:
        return a
    for _ in range(k - 1):
        a, b = b, lam * b - q * a
    return b


def matmul(A, B):
    return [[sum(A[i][l] * B[l][j] for l in range(n)) for j in range(n)] for i in range(n)]


def trace(A):
    return sum(A[i][i] for i in range(n))


I = [[Fraction(int(i == j)) for j in range(n)] for i in range(n)]
P = [I, B2]
for k in range(2, 7):
    nxt = matmul(B2, P[-1])
    P.append([[nxt[i][j] - 2 * P[-2][i][j] for j in range(n)] for i in range(n)])
tr = [trace(X) for X in P]
print("  Tr p_k(B2), k = 0..6 (exact):", [str(x) for x in tr])
check("Tr p6(B2) = 144 (trace_p6_two)", tr[6] == 144)
check("Tr p4(B2) = 38 (trace_p4_two)", tr[4] == 38)
vac = p_k(2, mp.mpf(3), 6)
cusp_sum = mp.fsum(p_k(2, x, 6) for x in cusp2)
phi = (1 + mp.sqrt(5)) / 2
golden = [x for x in cusp2 if min(abs(x - 1 / phi), abs(x + phi)) < mp.mpf("1e-25")]
gold_sum = mp.fsum(p_k(2, x, 6) for x in golden)
print(f"  vacuum p6(3) = {mp.nstr(vac, 20)}; cusp sum of p6 = {mp.nstr(cusp_sum, 25)};"
      f" golden pair {[mp.nstr(x, 12) for x in golden]} gives {mp.nstr(gold_sum, 20)}; orbit b gives {mp.nstr(cusp_sum - gold_sum, 20)}")
check("vacuum share p6(3) = 127", abs(vac - 127) < mp.mpf("1e-30"))
check("cusp share = 17 (alpha_backbone_split)", abs(cusp_sum - 17) < mp.mpf("1e-25"))
check("golden pair present and gives 4", len(golden) == 2 and abs(gold_sum - 4) < mp.mpf("1e-25"))
# Ihara-Bass non-backtracking polynomials: A1 = B, A2 = B^2 - 3, A_{k+1} = B A_k - 2 A_{k-1} (k >= 2)
A = [I, B2, [[matmul(B2, B2)[i][j] - 3 * I[i][j] for j in range(n)] for i in range(n)]]
for k in range(3, 7):
    nxt = matmul(B2, A[-1])
    A.append([[nxt[i][j] - 2 * A[-2][i][j] for j in range(n)] for i in range(n)])
print("  Ihara-Bass Tr A_k(B2), k = 0..6:", [str(trace(X)) for X in A])
check("Tr A6 = Tr p6 - Tr p4 = 106", trace(A[6]) == 106 == tr[6] - tr[4])

print("== cross-check of section 5 (not in the proposal): the alpha fixed point, delta = 0 ==")
f = lambda b: 137 + mp.fsum(x / (b - x) for x in sp2)
b = mp.mpf(137)
for _ in range(60):
    b = f(b)
fp = mp.diff(f, b)
K = mp.fsum(abs(x) / (135 - x) ** 2 for x in sp2)
eb = mp.acosh(b / (2 * mp.sqrt(2)))
print(f"  fixed point {mp.nstr(b, 25)}; f'(b*) = {mp.nstr(fp, 12)}; K on [135, oo) = {mp.nstr(K, 12)}"
      f" (Lean bound 5/1936 = {mp.nstr(mp.mpf(5) / 1936, 12)}); eta_b* = {mp.nstr(eb, 10)}")
check("fixed point in the Lean window [137.0315, 137.0322]", mp.mpf("137.0315") <= b <= mp.mpf("137.0322"))
check("K <= 5/1936", K <= mp.mpf(5) / 1936)
print(f"VERDICT: {'positive' if not FAIL else 'negative'}  ({len(FAIL)} failures)")
print(f"wall time {time.time() - T0:.1f} s")
