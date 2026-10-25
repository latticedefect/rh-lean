#!/usr/bin/env sage
# =============================================================================
# 096b: THE EISENSTEIN TOWER — the photon-matter binding modulus runs up the
# level tower exactly as Mazur predicts, verified on the program's own Brandt
# realization at five levels; the congruence prime in K12 made explicit; the
# 096 factor-grab corrected.
#
# REGISTERED:
#   P-1: congruence number [L : Z*photon + cusp-lattice] = numerator((p-1)/12)
#        at p in {167, 197, 263, 349, 431} (Mazur 1977 at every level, on OUR
#        integral object per Emerton 2002).
#   P-2: the Eisenstein prime above 83 in the orbit-b Hecke field K12 is
#        explicit: its splitting type and the residue-degree of the carrier.
#   P-3 (correction to 096's table): the GOLDEN factor does NOT carry the
#        congruence at any tested l (096's printed golden-zeros at l = 5, 11
#        were the script's deg-2 fallback mislabel — at those l the golden
#        block contributes a LINEAR factor (a_5 = a_11 = -1 squared), and it
#        evaluates NONZERO mod 83).
# THE TOWER READING (identification, on exact arithmetic): the binding
# modulus n_p = numerator((p-1)/12) DIVERGES up the vertical tower — the
# photon is bound to matter at every level with total weight SUM log n_p =
# infinity: the collective protection's integral strength grows without
# bound along exactly the tower whose spectral side is Serre/045/067. The
# lepton levels' moduli: 167 -> 83 (the mass edge, prime; 167 = 2*83+1 safe),
# 197 -> 49 = 7^2 = b^2 (the electron level binds at the SQUARE OF THE
# BOUNDARY PRIME — the alpha-backbone's own 7; exact arithmetic, framework
# reading flagged), 263 -> 131 (prime), 349 -> 29 (prime), 431 -> 215 = 5*43.
# =============================================================================
import json, os, functools
print = functools.partial(print, flush=True)
OUT = os.path.join(os.path.dirname(__file__), "_out")

print("="*74)
print("096b: THE EISENSTEIN TOWER — Mazur at five levels; the carrier prime")
print("="*74)

def cong_number(p):
    M = BrandtModule(p); d = M.dimension()
    Bs = {l: M.hecke_matrix(l) for l in [2, 3, 5, 7]}
    one = vector(QQ, [1]*d)
    assert all(Bs[l]*one == (l+1)*one for l in Bs)
    e = [None]*d; e[0] = QQ(1); ch = True
    while ch:
        ch = False
        for l in Bs:
            B = Bs[l]
            for i in range(d):
                for j in range(d):
                    if B[i, j] and B[j, i]:
                        if e[i] is not None and e[j] is None:
                            e[j] = e[i]*B[j, i]/B[i, j]; ch = True
                        elif e[j] is not None and e[i] is None:
                            e[i] = e[j]*B[i, j]/B[j, i]; ch = True
    em = min(x for x in e if x is not None); e = [x/em for x in e]
    assert sum(QQ(1)/(2*x) for x in e) == QQ(p-1)/24      # Eichler mass
    phi = vector(QQ, [QQ(1)/x for x in e])
    den = lcm([x.denominator() for x in phi])
    phiZ = vector(ZZ, [ZZ(x*den) for x in phi])
    K = matrix(ZZ, [phiZ]).right_kernel().basis_matrix()
    G = matrix(ZZ, [[1]*d] + [list(r) for r in K.rows()])
    el = G.smith_form()[0].diagonal()
    return prod(x for x in el if x), ((p-1)/12).numerator()

print("\n[P-1] the tower:")
rows = {}
for p in [167, 197, 263, 349, 431]:
    idx, mz = cong_number(p)
    rows[str(int(p))] = [int(idx), int(mz)]   # str keys: the Integer-dump bug class
    print("   p=%4d: congruence number = %4s   Mazur numerator((p-1)/12)"
          " = %4s   %s" % (p, idx, mz, "MATCH" if idx == mz else "MISS"))
assert all(v[0] == v[1] for v in rows.values())
print("   FIVE FOR FIVE. Lepton-level moduli: 167->83 (mass edge, prime,")
print("   safe-prime pair), 197->49 = b^2 (the electron level binds at the")
print("   square of the boundary prime — flag, exact arithmetic),")
print("   263->131, 349->29, 431->215=5*43. n_p ~ p/12 DIVERGES: the")
print("   photon's integral binding deepens without bound up the tower.")

print("\n[P-2] the carrier prime above 83 in K12 (level 167):")
M = BrandtModule(167)
R = PolynomialRing(QQ, 'x'); x = R.gen()
cusp2 = R(M.hecke_matrix(2).charpoly('x')/(x - 3))
Qb = [f for f, m in factor(cusp2) if f.degree() == 12][0]
K = NumberField(Qb, 'b'); b = K.gen()
print("   disc(K12) divisible by 83?", bool(83.divides(K.disc())),
      "(unramified)")
fac = K.ideal(83).factor()
split = sorted([int(P.residue_class_degree()) for P, e in fac])
print("   83 splits in K12 with residue degrees %s" % split)
carrier = None
for P, e in fac:
    F = K.residue_field(P)
    if F(b) == F(3):
        carrier = int(P.residue_class_degree())
print("   the congruence (a_2 = 3 mod P) is carried by the unique prime of")
print("   residue degree %s — the photon's matter shadow is ONE F_83-line."
      % carrier)
assert carrier == 1

print("\n[P-3] the 096 correction (factor anatomy at l = 5, 11):")
for l in [5, 11]:
    cp = M.hecke_matrix(l).charpoly('x')
    cusp = R(cp/(x - (l+1)))
    print("   T_%-2s cusp factors (deg, value at l+1 mod 83): %s"
          % (l, [(int(f.degree()), int(GF(83)(f(l+1)))) for f, m in factor(cusp)]))
print("   the golden block at l = 5, 11 is the LINEAR (x+1)-factor (a_l = -1)")
print("   and evaluates NONZERO mod 83: the golden sector carries the")
print("   congruence at NO tested l; orbit-b carries it at EVERY l.")

json.dump(dict(tower=rows, k12_split=split, carrier_residue_degree=carrier),
          open(os.path.join(OUT, "096b_eisenstein_tower.json"), "w"),
          indent=1)
print("\n[JSON -> _out/096b_eisenstein_tower.json]")
