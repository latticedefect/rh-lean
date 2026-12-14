# vertex_walks (2026-12-14). Tom: "put it all in the tree"; for this module, "Yes, build them".
# Proposal (written before the run; the same text is in compute/receipts/2026-12-14_vertex_walks/RUN.md):
#   QUESTION: (1) Is heckeMat 2 B j (T T_{2^j} = T_{2^{j+1}} + 2 T_{2^{j-1}} from B = B(2)) Sage's
#   BrandtModule(p).hecke_matrix(2^j) for j <= 9 at p = 83, 167, 197, 263, 349, as whole matrices? Are the tree's B167
#   and Cert83.brandt Sage's hecke_matrix(2)? (2) Does B^k = sum_j m(k, j) 2^((k-j)/2) T_{2^j} hold as whole matrices
#   for k <= 12 at all five levels? (3) At vertex 0: (T_{2^j})_00 for j <= 9, (B^k)_00 for k <= 9, the first k where
#   (B^k)_00 leaves the universal 1, 1, 3, 5, 15, 29, 87, 181, 543, and the class number. (4) At 167, in the
#   mass-symmetrised basis: the photon's vertex-0 weight, the matter weight, the largest matter |lambda|, and
#   |(B^k)_00 - 3^k 3/83| against (80/83)(2 sqrt 2)^k for k <= 60; (B^k)_00/3^k at large k against 3/83 and 1/15.
#   (5) checks2.py section 4: Tr T_{2^k} on M_2(Gamma_0(167)), k <= 6, against Tr heckeMat 2 B167 k.
#   HYPOTHESIS: (1) yes, and the tree's matrices are Sage's. (2) yes. (3) class numbers 8, 15, 17, 23, 29; universal
#   through k = 4 everywhere; departures at k = 5 (83), 6 (167), 5 (197), 8 (263), 6 (349). (4) photon weight 3/83 (to
#   1e-12), matter weight 80/83, matter |lambda| <= 2 sqrt 2, the bound at every k <= 60, (B^k)_00/3^k -> 3/83.
#   (5) 15, 4, 20, 18, 38, 60, 144 both ways.
#   REFUTES: any of (1)-(5) failing. Stop (a Lean statement contradicted): (2) fails; at 167 (T_{2^j})_00, j <= 9, is
#   not 1,1,1,1,1,1,5,9,13,33, or (B^k)_00, k <= 9, not 1,1,3,5,15,29,91,189,611,1341; at 83 (T_{2^j})_00, j <= 5, not
#   1,1,1,1,1,5; the photon weight differs from 3/83 beyond 1e-12; the bound fails at some k.
# Run: sage -python compute/sage/vertex_walks/vertex_walks.py > compute/receipts/2026-12-14_vertex_walks/log.txt
import os
import re
import sys
import time
from math import comb

import numpy as np
from sage.all import QQ, RealField, BrandtModule, Gamma0, ModularForms, identity_matrix, matrix, ZZ

T0 = time.time()
ROOT = os.path.abspath(os.path.join(os.path.dirname(__file__), "..", "..", ".."))
LEVELS = [83, 167, 197, 263, 349]
STOP = []


def lean_matrix(path, name):
    """Read a `def name : Matrix ... := !![...]` from a tree file."""
    text = open(os.path.join(ROOT, path), encoding="utf-8").read()
    m = re.search(r"def " + re.escape(name) + r" : Matrix[^\n]*:=\s*!!\[(.*?)\]", text, re.S)
    rows = [r.strip() for r in m.group(1).split(";")]
    return matrix(ZZ, [[int(x) for x in r.replace("\n", " ").split(",")] for r in rows])


def ballot(k, i):
    """m(k, j) with i = (k - j)/2: C(k, i) - C(k, i - 1)."""
    return comb(k, i) - (comb(k, i - 1) if i >= 1 else 0)


def hecke_mats(B, q, J):
    n = B.nrows()
    H = [identity_matrix(ZZ, n), B]
    for _ in range(2, J + 1):
        H.append(B * H[-1] - q * H[-2])
    return H


def expansion(H, q, k):
    return sum(ballot(k, (k - j) // 2) * q ** ((k - j) // 2) * H[j] for j in range(k + 1) if (k - j) % 2 == 0)


def class_number(p):
    return p // 12 + {1: 0, 5: 1, 7: 1, 11: 2}[p % 12]


UNIVERSAL = [sum(ballot(k, (k - j) // 2) * 2 ** ((k - j) // 2) for j in range(k + 1) if (k - j) % 2 == 0)
             for k in range(13)]
print("== vertex_walks: closed walks at a vertex of a Brandt graph (RH.VertexWalks) ==")
print("m(k, j), k <= 8:", [[ballot(k, (k - j) // 2) if (k - j) % 2 == 0 else 0 for j in range(k + 1)] for k in range(9)])
print("universal sum_j m(k, j) 2^((k-j)/2), k <= 12:", UNIVERSAL)
if UNIVERSAL[:9] != [1, 1, 3, 5, 15, 29, 87, 181, 543]:
    STOP.append("universalWalk_two")

# the tree's matrices
tree = {167: lean_matrix("Definitions/Def_RH_Thesis_Framework_Brandt.lean", "B167"),
        83: lean_matrix("Definitions/Def_RH_Thesis_Cert83.lean", "brandt")}

# the reader's tables (fresh_start 68 lines 64-74 and 69 lines 31-42, (B^k)_00 for k = 0..9)
notes = {167: [1, 1, 3, 5, 15, 29, 91, 189, 611, 1341], 197: [1, 1, 3, 5, 15, 31, 91, 215, 625, 1617],
         263: [1, 1, 3, 5, 15, 29, 87, 181, 547, 1197], 349: [1, 1, 3, 5, 15, 29, 89, 189, 585, 1337]}
notes_H = {167: 15, 197: 17, 263: 13, 349: 29}

print("\n-- (1)-(3) by level --")
summary = []
for p in LEVELS:
    M = BrandtModule(p)
    B = M.hecke_matrix(2).change_ring(ZZ)
    h = B.nrows()
    H = hecke_mats(B, 2, 12)
    same_hecke = all(H[j] == M.hecke_matrix(2 ** j).change_ring(ZZ) for j in range(1, 10))
    tree_same = (tree[p] == B) if p in tree else None
    P = [identity_matrix(ZZ, h)]
    for _ in range(12):
        P.append(P[-1] * B)
    ballot_ok = all(P[k] == expansion(H, 2, k) for k in range(13))
    d = [H[j][0, 0] for j in range(10)]
    w = [P[k][0, 0] for k in range(10)]
    dep = next(k for k in range(13) if P[k][0, 0] != UNIVERSAL[k])
    first_j = next(j for j in range(1, 13) if H[j][0, 0] != 1)
    print("p = %d: h = %d (formula %d)  heckeMat = Sage's T_{2^j}, j <= 9: %s  tree matrix = Sage's: %s  ballot "
          "identity as matrices, k <= 12: %s" % (p, h, class_number(p), same_hecke, tree_same, ballot_ok))
    print("   (T_{2^j})_00, j <= 9: %s   (B^k)_00, k <= 9: %s" % (d, w))
    print("   first j with (T_{2^j})_00 != 1: %d   first k with (B^k)_00 != universal: %d   (B^4)_00 = %d"
          % (first_j, dep, P[4][0, 0]))
    if p in notes:
        print("   reader's table (B^k)_00: %s  matches: %s   reader's H(p) = %d, true h = %d"
              % (notes[p], notes[p] == w, notes_H[p], h))
    summary.append((p, h, dep, P[4][0, 0]))
    if not ballot_ok:
        STOP.append("ballot identity at %d" % p)
    if p == 167 and (d != [1, 1, 1, 1, 1, 1, 5, 9, 13, 33] or w != [1, 1, 3, 5, 15, 29, 91, 189, 611, 1341]):
        STOP.append("hecke_diag_167 / walks_167")
    if p == 83 and d[:6] != [1, 1, 1, 1, 1, 5]:
        STOP.append("hecke_diag_83")

print("\n-- (4) photon and matter at 167, mass-symmetrised --")
B = tree[167]
mass = [3, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 2, 6, 6, 6]  # RH.Thesis.Ramanujan167.mass167 = 6/w
sq = np.sqrt(np.array(mass, dtype=float))
Bf = np.array([[float(B[i, j]) for j in range(15)] for i in range(15)])
S = np.diag(sq) @ Bf @ np.diag(1 / sq)
print("S symmetric: max |S - S^T| = %.2e" % np.max(np.abs(S - S.T)))
lam, U = np.linalg.eigh((S + S.T) / 2)
wts = U[0, :] ** 2
ph = [i for i in range(15) if abs(lam[i] - 3) < 1e-9]
photon_w = float(sum(wts[i] for i in ph))
matter_w = float(sum(wts[i] for i in range(15) if i not in ph))
max_matter = max(abs(lam[i]) for i in range(15) if i not in ph)
print("eigenvalues:", [round(float(x), 6) for x in lam])
print("photon columns: %d  photon weight U_00^2 = %.15f  3/83 = %.15f  diff = %.1e" %
      (len(ph), photon_w, 3 / 83, photon_w - 3 / 83))
print("matter weight = %.15f  80/83 = %.15f   largest matter |lambda| = %.6f <= 2 sqrt 2 = %.6f: %s" %
      (matter_w, 80 / 83, max_matter, 2 * np.sqrt(2), max_matter <= 2 * np.sqrt(2) + 1e-12))
pi0_exact = QQ(mass[0]) / sum(mass)
print("pi_0 exact = m_0 / sum m = %s; (1/w_0)/sum(1/w) with w = 6/m: %s" %
      (pi0_exact, (QQ(1) / 2) / sum(QQ(m) / 6 for m in mass)))
if abs(photon_w - 3 / 83) > 1e-12:
    STOP.append("photon_weight")
R = RealField(300)
s8 = R(8).sqrt()
worst = None
Pk = identity_matrix(ZZ, 15)
ok_all = True
rows = []
for k in range(61):
    v = Pk[0, 0]
    rem = QQ(v) - QQ(3) ** k * QQ(3) / 83
    bound = R(80) / 83 * s8 ** k
    ratio = R(abs(rem)) / bound
    ok_all = ok_all and R(abs(rem)) <= bound
    worst = ratio if worst is None or ratio > worst else worst
    mop = R(abs(rem)) / (R(3) ** k * 3 / 83)
    if k <= 12 or k % 12 == 0:
        rows.append((k, v, float(R(rem)), float(bound), float(mop), float(R(80) / 3 * (s8 / 3) ** k),
                     float(R(v) / R(3) ** k)))
    Pk = Pk * B
print(" k  (B^k)_00   matter = (B^k)_00 - 3^k 3/83   bound (80/83)(2sqrt2)^k   matter/photon   (80/3)sech^k   "
      "(B^k)_00/3^k")
for r in rows:
    print("%2d %10d %24.6f %24.6f %14.6f %14.6f %14.6f" % r)
print("bound holds for every k <= 60: %s   worst |matter|/bound = %.6f" % (ok_all, float(worst)))
print("(B^60)_00/3^60 = %.12f   3/83 = %.12f   1/15 = %.12f" % (rows[-1][6], 3 / 83, 1 / 15))
if not ok_all:
    STOP.append("matter_bound")

print("\n-- (5) checks2.py section 4: Tr T_{2^k} on M_2(Gamma_0(167)) against Tr heckeMat 2 B167 k --")
MF = ModularForms(Gamma0(167), 2)
H = hecke_mats(B, 2, 6)
tr_mf = [MF.hecke_matrix(2 ** k).trace() if k > 0 else MF.dimension() for k in range(7)]
tr_b = [H[k].trace() for k in range(7)]
print("Tr on M_2(Gamma_0(167)):", tr_mf, "  Tr heckeMat 2 B167 k:", tr_b, "  equal:", tr_mf == tr_b)

print("\n-- summary --")
for p, h, dep, b4 in summary:
    print("p = %d  h = %d  (B^4)_00 = %d  departs at k = %d" % (p, h, b4, dep))
print("STOP conditions hit:", STOP if STOP else "none")
print("wall time %.1f s" % (time.time() - T0))
sys.exit(1 if STOP else 0)
