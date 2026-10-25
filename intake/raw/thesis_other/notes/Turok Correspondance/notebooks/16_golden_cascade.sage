# 16_golden_cascade.sage  (2026-09-03)
# Re-runs the golden-phi cascade census of the receipt
# thesis_final/experiments/sage/ch14_number_theory/160_cascade_census.sage
# (and its saved output _out/160_cascade_census.json), restricted to p < 600
# for runtime, using the exact polynomial test T^2+T-1 | charpoly(B_2(p))
# (rather than the receipt's floating-point eigenvalue-proximity test) per
# spec (chapter text 05_brandt_hamiltonian/chapter.md lines 2078-2111).
# For all primes p < 600: does T^2+T-1 divide charpoly(B_2(p))? List those p
# with their dim B_2(p), mark triangular numbers T_k = k(k+1)/2 and
# generalized pentagonal numbers GP(k) = k(3k-1)/2 among the dims. Then for
# p in {23, 67, 107}: count eigenvalues of B_2(p) coinciding with eigenvalues
# of B_2(167) to a stated tolerance (exact < 1e-9, close in [1e-9, 0.3)).
# Numbers only.
from sage.all import *

T = polygen(ZZ, 'T')
orbit_a = T**2 + T - 1


def triangular_index(d):
    tk = (-1 + Integer(1 + 8 * d).isqrt()) if (1 + 8 * d) >= 0 else None
    for k in range(0, d + 2):
        if k * (k + 1) // 2 == d:
            return k
    return None


def gp_index(d):
    for k in range(-40, 41):
        if k * (3 * k - 1) // 2 == d:
            return k
    return None


print("=" * 70)
print("A. GOLDEN-PHI CENSUS, primes p < 600: T^2+T-1 | charpoly(B_2(p))")
print("=" * 70)

golden = []
for p in prime_range(11, 600):
    Bp = BrandtModule(p)
    d = Bp.dimension()
    if d < 2:
        continue
    T2 = Bp.hecke_matrix(2)
    cp = T2.charpoly(T)
    if cp % orbit_a == 0:
        tk = triangular_index(d)
        gp = gp_index(d)
        golden.append((p, d, tk, gp))
        print("  p=%5d  dim=%3d  triangular=%s  GP=%s" %
              (p, d, ("T_%d" % tk) if tk is not None else "-",
               ("GP(%d)" % gp) if gp is not None else "-"))

print("\nTotal golden-phi primes p < 600:", len(golden))

print("\n" + "=" * 70)
print("EXPECTED (chapter, receipt 160): 23,67,107,167 dims 3,6,10,15 (triangular);")
print("above 167: dims 15,22,57 named as GP numbers.")
tri_apex = [(p, d, tk, gp) for (p, d, tk, gp) in golden if p in (23, 67, 107, 167)]
print("apex set found:", tri_apex)
gp_above = [(p, d, tk, gp) for (p, d, tk, gp) in golden if p > 167 and gp is not None]
print("GP-marked primes above 167 (p<600):", gp_above)

# ─── B. Cascade embedding: 23, 67, 107 -> 167 ──────────────────────────
print("\n" + "=" * 70)
print("B. CASCADE EMBEDDING: eigenvalues of B_2(p) vs B_2(167)")
print("=" * 70)
tol_exact = 1e-9
tol_close = 0.3
print("tolerance: exact < %.1e ; close in [%.1e, %.1f)" % (tol_exact, tol_exact, tol_close))

ev167 = sorted([float(e) for e in BrandtModule(167).hecke_matrix(2).eigenvalues()], reverse=True)
print("eigenvalues B_2(167):", [round(e, 6) for e in ev167])

for p in [23, 67, 107]:
    evp = sorted([float(e) for e in BrandtModule(p).hecke_matrix(2).eigenvalues()], reverse=True)
    exact = 0
    close = 0
    miss = 0
    for e in evp:
        dmin = min(abs(e - e2) for e2 in ev167)
        if dmin < tol_exact:
            exact += 1
        elif dmin < tol_close:
            close += 1
        else:
            miss += 1
    print("  p=%3d (dim=%2d): eigenvalues=%s" % (p, len(evp), [round(e, 6) for e in evp]))
    print("    -> %d exact, %d close, %d miss  (into B_2(167)'s %d eigenvalues)" %
          (exact, close, miss, len(ev167)))

print("\nEXPECTED (chapter/receipt 160): 23->167 3/3 exact; 107->167 3 exact + 5 close + 2 miss.")
