from sage.all import *
import math

# glueball phi-depths (file 41/42)
phi = (1 + 5**0.5) / 2
me = 0.51099895
for name, m in [("0++ 1704", 1704), ("2++ 2343", 2343), ("0-+ 2556", 2556), ("tau 1776.86", 1776.86), ("mu 105.658", 105.6583755)]:
    print(name, "n =", round(math.log(m / me) / math.log(phi), 4))
print("ratios 11/8, 12/8:", 11/8, 12/8)

# A2g/A2u multiplicities in Y_l under O_h, l=0..15 (file 46)
# rotation subgroup O classes: E, 8C3, 3C2(=C4^2), 6C4, 6C2'
def chi_l(l, theta):
    if abs(theta) < 1e-12: return 2*l + 1
    return math.sin((l + 0.5) * theta) / math.sin(theta / 2)
classes = [(1, 0.0, 1), (8, 2*math.pi/3, 1), (3, math.pi, 1), (6, math.pi/2, -1), (6, math.pi, -1)]  # (size, angle, chi_A2)
tot = 0
row = []
for l in range(0, 16):
    m = sum(s * chi_l(l, th) * a for s, th, a in classes) / 24
    m = round(m)
    if l <= 11: tot += m
    row.append((l, m, "A2g" if l % 2 == 0 else "A2u"))
print("A2 multiplicity in Y_l (O, then parity):", row)
print("total A2 for l<=11:", tot)

# 196560 vs Leech form at p=2 (file 47)
tau2 = -24
print("(65520/691)*(1+2^11-tau(2)) =", Integer(65520) * (1 + 2**11 - tau2) / 691, " 1+2^11-tau(2)=", 1 + 2**11 - tau2, "=", factor(1 + 2**11 - tau2))
print("196560 =", factor(196560), " 65520 =", factor(65520), " 2730 =", factor(2730))
print("gap16(2) = 15*2073 =", 15 * 2073)

# zeta(-n)^-1 and Eisenstein normalisers (file 48)
for k in [2, 4, 6, 8, 10, 12, 14, 16, 18]:
    z = -bernoulli(k) / k   # zeta(1-k)
    print("k", k, "zeta(1-k) =", z, " 1/zeta =", 1 / z, " E_k coeff 2/zeta =", 2 / z, " dim S_k(SL2Z) =", CuspForms(1, k).dimension())

# defect trapping threshold on (q+1)-regular tree: V_c = 1/G(2 sqrt q) = (q-1)/sqrt q = 2 sinh(eta)
for q in [2, 3, 5, 7]:
    Vc = (q - 1) / math.sqrt(q)
    print("q", q, "V_c =", round(Vc, 6), " 2 sinh eta =", round(2 * math.sinh(0.5 * math.log(q)), 6), " 1/sqrt q =", round(1 / math.sqrt(q), 6))

# numeric check of V_c on a large finite (q+1)-regular tree-like graph: truncated tree, q=2,3
import numpy as np
def tree_top_eig(q, depth, V):
    # radial reduction of the (q+1)-regular tree with potential V at root: symmetric tridiagonal
    # shells: root, then (q+1) q^{r-1} vertices; radial hopping root-shell1: sqrt(q+1), then sqrt(q)
    n = depth + 1
    M = np.zeros((n, n))
    M[0, 0] = V
    M[0, 1] = M[1, 0] = math.sqrt(q + 1)
    for r in range(1, depth):
        M[r, r + 1] = M[r + 1, r] = math.sqrt(q)
    return max(np.linalg.eigvalsh(M))
for q in [2, 3, 5]:
    edge = 2 * math.sqrt(q)
    Vc = (q - 1) / math.sqrt(q)
    for V in [0.9 * Vc, 1.1 * Vc, 1.5 * Vc]:
        e = tree_top_eig(q, 4000, V)
        print("q", q, "V/Vc", round(V / Vc, 2), "top eig - 2sqrt(q) =", round(e - edge, 6))
