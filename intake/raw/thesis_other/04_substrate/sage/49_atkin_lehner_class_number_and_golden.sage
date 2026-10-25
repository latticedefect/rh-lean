"""
46_atkin_lehner_class_number_and_golden.sage
Chase for the Hecke-profile GR reading (scripts 44/45). For each framework prime:
 (1) W_p = hecke_matrix(p) on BrandtModule(p): verify W^2 = I; fixed (=trace), 2-cycles.
 (2) Deuring/Eichler class-number formula for the fixed-point count = # of F_p-rational
     supersingular j-invariants:  p=1 mod 4 -> h(-4p)/2 ;  p=3 mod 4 -> (h(-p)+h(-4p))/2.
     Direct cross-check by counting supersingular j in GF(p).
 (3) The W=-1 eigenspace (arrow sector) restricted to T_2: characteristic polynomial,
     and golden divisibility (T^2+T-1 <=> orbit-a golden pair).
Date: 2026-06-29
"""

import sys, os

FRAMEWORK = [(23, 'seed'), (67, 'spacetime'), (107, 'n_e'), (167, 'vacuum'),
             (197, 'electron'), (263, 'muon'), (349, 'tau')]
FC = {2: 'q', 3: 'n_c', 4: 'sig1', 5: 'S', 6: 'Z_B', 7: 'b', 8: 'rkE8',
      9: 'n_c^2', 11: 'b0', 12: 'Z_A', 13: 'N+', 14: 'dimG2', 15: 'H167'}


def fc(v):
    return FC.get(int(v), '')


x = polygen(ZZ)
golden = x ** 2 + x - 1


def hclass(D):
    return len(BinaryQF_reduced_representatives(D, primitive_only=True))


def ss_j_in_Fp(p):
    Fp = GF(p)
    return sum(1 for j in Fp if EllipticCurve_from_j(j).is_supersingular())


OUT = []
def w(s=""):
    OUT.append(s)


w("=" * 92)
w("(1)+(2) Atkin-Lehner W_p fixed points = Deuring count of F_p-rational supersingular j")
w("=" * 92)
w("  %4s %-10s %4s | %5s %5s | %7s %7s | %-18s %5s | %6s | %s" % (
    "p", "role", "dim", "fixed", "swaps", "h(-p)", "h(-4p)", "Deuring formula", "val", "ss/Fp", "fixed = fc"))
w("  " + "-" * 100)

for p, role in FRAMEWORK:
    M = BrandtModule(p); dim = M.dimension()
    W = M.hecke_matrix(p)
    is_inv = (W * W == identity_matrix(dim))
    fixed = int(W.trace())
    nm = (dim - fixed) // 2                      # number of (-1) eigenvalues = 2-cycles
    h4p = hclass(-4 * p)
    if p % 4 == 3:
        hp = hclass(-p)
        deuring = (hp + h4p) // 2
        formula = "(h(-p)+h(-4p))/2"
        hp_s = str(hp)
    else:
        hp = None
        deuring = h4p // 2
        formula = "h(-4p)/2"
        hp_s = "-"
    ssfp = ss_j_in_Fp(p)
    match = "OK" if (deuring == fixed == ssfp) else "** MISMATCH **"
    w("  %4d %-10s %4d | %5d %5d | %7s %7d | %-18s %5d | %6d | %2d %-5s  [W^2=I:%s %s]" % (
        p, role, dim, fixed, nm, hp_s, h4p, formula, deuring, ssfp, fixed, fc(fixed),
        "yes" if is_inv else "NO", match))

w("")
w("  fixed = trace(W_p) = # supersingular j-invariants defined over F_p (Frobenius-stable).")
w("  swaps = (dim-fixed)/2 = # of 2-cycles = the W=-1 eigenvalues (the CPT-antisymmetric sector).")
w("")

w("=" * 92)
w("(3) The W=-1 arrow sector restricted to T_2  (golden <=> charpoly divisible by T^2+T-1)")
w("=" * 92)
w("  %4s %-10s | %6s | %-46s | %s" % ("p", "role", "dim(-)", "charpoly( T_2 | ker(W+I) )", "golden?"))
w("  " + "-" * 92)

for p, role in FRAMEWORK:
    M = BrandtModule(p); dim = M.dimension()
    W = M.hecke_matrix(p); T2 = M.hecke_matrix(2)
    S = (W + identity_matrix(dim)).right_kernel()
    dminus = S.dimension()
    if dminus == 0:
        w("  %4d %-10s | %6d | (trivial -- W=+I, no arrow sector)            | -" % (p, role, dminus))
        continue
    P = S.basis_matrix().transpose()             # columns span ker(W+I)
    C = P.solve_right(T2 * P)                     # T2|_S in this basis
    cp = C.charpoly()
    _, r = cp.quo_rem(golden)
    gdiv = (r == 0)
    fac = str(cp.factor())
    if len(fac) > 46:
        fac = fac[:43] + "..."
    w("  %4d %-10s | %6d | %-46s | %s" % (p, role, dminus, fac, "YES (orbit-a)" if gdiv else "no"))

w("")
w("  167 (vacuum): the entire W=-1 sector IS the golden pair {1/phi,-phi} (charpoly = T^2+T-1).")
w("  Non-golden levels: T^2+T-1 does NOT divide their W=-1 charpoly.")
w("")

text = "\n".join(OUT)
outdir = os.path.join(os.path.dirname(os.path.abspath(__file__)), "_out")
os.makedirs(outdir, exist_ok=True)
outpath = os.path.join(outdir, "46_atkin_lehner_class_number_and_golden.txt")
with open(outpath, 'w') as f:
    f.write(text + "\n")
print(text)
print("Saved to %s" % outpath)
