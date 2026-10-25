# 15_six_conditions_theorem_16L.sage  (2026-09-03)
# Re-runs the six-conditions test of Theorem 1.6.L on p in {163, 167, 173, 181}.
# Receipt: thesis_final/05_brandt_hamiltonian/sage/04a_six_conditions_theorem_16L.sage
# (chapter text 05_brandt_hamiltonian/chapter.md lines 1858-1996). For each p:
# p mod 12; whether j=0 and j=1728 are supersingular over GF(p^2)
# (EllipticCurve_from_j, .is_supersingular()); h(Q(sqrt(-p))); whether T^2+T-1
# divides charpoly(B_2(p)); degrees of the irreducible factors of charpoly(B_2(p))
# over Z and the order of the Galois group of the largest-degree factor;
# genus(X_0(p)) via Gamma0(p).genus(); N_B6 = tr p_6(B) with p_0=I, p_1=B,
# p_k = B p_{k-1} - 2 p_{k-2}; the Atkin-Lehner split of the cuspidal newspace
# into U_p=-1 and U_p=+1 dimensions (ModularSymbols(p,2,sign=1) new cuspidal
# subspace, atkin_lehner_operator()). Numbers only.
from sage.all import *

T = polygen(ZZ, 'T')
orbit_a = T**2 + T - 1
levels = [163, 167, 173, 181]

rows = []
for p in levels:
    print("=" * 70)
    print("p =", p)

    modp12 = p % 12
    Fp2 = GF(p**2)
    E0 = EllipticCurve_from_j(Fp2(0))
    E1728 = EllipticCurve_from_j(Fp2(1728))
    ss0 = E0.is_supersingular()
    ss1728 = E1728.is_supersingular()
    print("  p mod 12 =", modp12, " j=0 ss:", ss0, " j=1728 ss:", ss1728)

    h = QuadraticField(-p).class_number()
    print("  h(Q(sqrt(-%d))) =" % p, h)

    B2 = BrandtModule(p).hecke_matrix(2)
    n = B2.nrows()
    cp = B2.charpoly(T)
    golden = (cp % orbit_a == 0)
    print("  dim B_2(%d) =" % p, n, " T^2+T-1 | charpoly:", golden)

    fac = cp.factor()
    degs = sorted([f.degree() for f, e in fac for _ in range(e)])
    largest = max(fac, key=lambda fe: fe[0].degree())[0]
    G = largest.galois_group(algorithm='pari') if largest.degree() <= 12 else None
    Gorder = G.order() if G is not None else None
    print("  charpoly factor degrees over Z:", degs)
    print("  largest factor degree =", largest.degree(), " Galois group order =", Gorder,
          " = %d! :" % largest.degree(), Gorder == factorial(largest.degree()) if Gorder is not None else None)

    genus = Gamma0(p).genus()
    print("  genus(X_0(%d)) =" % p, genus)

    I_mat = identity_matrix(ZZ, n)
    pk = [I_mat, B2]
    for k in range(2, 7):
        pk.append(B2 * pk[k - 1] - 2 * pk[k - 2])
    nb6 = pk[6].trace()
    print("  N_B6 =", nb6)

    M = ModularSymbols(p, 2, sign=1).cuspidal_subspace().new_subspace()
    decomp = M.decomposition()
    dim_plus = sum(c.dimension() for c in decomp if c.atkin_lehner_operator().matrix()[0, 0] == 1)
    dim_minus = sum(c.dimension() for c in decomp if c.atkin_lehner_operator().matrix()[0, 0] == -1)
    print("  Atkin-Lehner split (U_p=+1, U_p=-1) = (%d, %d)" % (dim_plus, dim_minus))

    rows.append((p, modp12, ss0, ss1728, h, golden, degs, largest.degree(), Gorder,
                 genus, nb6, dim_plus, dim_minus))

print("=" * 70)
print("SUMMARY TABLE")
print("%6s %5s %6s %8s %4s %7s %14s %10s %6s %6s %10s" %
      ("p", "mod12", "ss(j0)", "ss(j1728)", "h", "golden", "factor_degs", "gal_ord",
       "genus", "N_B6", "AL(+,-)"))
for (p, modp12, ss0, ss1728, h, golden, degs, ldeg, Gorder, genus, nb6, dp, dm) in rows:
    print("%6d %5d %6s %8s %4d %7s %14s %10s %6d %6d %10s" %
          (p, modp12, ss0, ss1728, h, golden, degs, Gorder, genus, nb6, (dp, dm)))

print()
print("EXPECTED (from chapter text, thesis_final/05_brandt_hamiltonian/chapter.md):")
print("  p=167: mod12=11, both ss, h=11, golden present, factor degs [1,2,12] Gal(S_12)=479001600,")
print("         genus=14, N_B6=144, AL split (2,12)")
print("  p=163: mod12=7, h=1, no golden, wild split 5+7 (degs [1,5,7]), genus=13, N_B6=117")
print("  p=173: genus=14, N_B6=159, AL split (4,10)")
print("  p=181: genus=14, N_B6=141, AL split (5,9)")
print()
print("VERDICTS:")
checks = {
    167: {"modp12": 11, "ss0": True, "ss1728": True, "h": 11, "golden": True,
          "degs": [1, 2, 12], "genus": 14, "nb6": 144, "AL": (2, 12)},
    163: {"modp12": 7, "h": 1, "golden": False, "degs": [1, 5, 7], "genus": 13, "nb6": 117},
    173: {"genus": 14, "nb6": 159, "AL": (4, 10)},
    181: {"genus": 14, "nb6": 141, "AL": (5, 9)},
}
for (p, modp12, ss0, ss1728, h, golden, degs, ldeg, Gorder, genus, nb6, dp, dm) in rows:
    exp = checks[p]
    got = {"modp12": modp12, "ss0": ss0, "ss1728": ss1728, "h": h, "golden": golden,
           "degs": degs, "genus": genus, "nb6": nb6, "AL": (dp, dm)}
    for key, val in exp.items():
        status = "matches the chapter" if got[key] == val else "differs: got %s expected %s" % (got[key], val)
        print("  p=%d %s: %s" % (p, key, status))
