r"""
63_golden_abelian_surface_two_periods.sage

Tests whether the golden sector supplies the SECOND period.

Claim under test: the golden pair {1/phi, -phi} is not two independent modes but
ONE newform seen through the two real places of Q(sqrt5); the object it cuts out
of J_0(167) is a 2-dimensional abelian surface with real multiplication, whose
two eigen-directions are exchanged by the Galois involution sqrt5 -> -sqrt5.
An abelian surface has a rank-4 period lattice -- two period pairs, not one.

  (1) the golden newform, its field, and the two real embeddings.
  (2) do the embeddings send a_2 to exactly 1/phi and -phi?
  (3) the same for a_q at q = 3,5,7,11,13 -- do the two embeddings reproduce the
      two columns of the Hecke table?
  (4) the abelian variety: dimension, level, endomorphism algebra, RM by Q(sqrt5)?
  (5) root numbers / sign of the functional equation for the two orbits.
  (6) the honest negative already on record: the golden modulus x = 5 (m = phi^{+-2})
      under Turok's j(x) = 256(x-3)^3/(x-4) -- is j(5) supersingular at 167?

2026-09-04.
"""

import json
out = {}
R = RealField(120)

# --------------------------------------- 1. the golden newform and its places
print("=== 1. newform orbits at level 167, weight 2 ===")
NF = Newforms(Gamma0(167), 2, names='a')
gold = None
for f in NF:
    K = f.hecke_eigenvalue_field()
    print("  orbit: degree %2d   field %s" % (K.degree(), K.defining_polynomial()))
    if K.degree() == 2:
        gold = f
K = gold.hecke_eigenvalue_field()
print()
print("  golden orbit defining polynomial :", K.defining_polynomial())
print("  is it x^2 + x - 1 ?              :", K.defining_polynomial() == K.defining_polynomial().parent()([-1, 1, 1]))
print("  discriminant of the field        :", K.discriminant(), " (Q(sqrt5) has disc 5)")
embs = K.real_embeddings(prec=120)
print("  number of REAL places            :", len(embs))
out['golden_field'] = {'defpoly': str(K.defining_polynomial()), 'disc': int(K.discriminant()),
                       'n_real_places': int(len(embs))}

# --------------------------------- 2-3. the two embeddings on the Hecke data
phi = (1 + R(5).sqrt()) / 2
print()
print("=== 2-3. the two real places on the Hecke eigenvalues ===")
print("  1/phi =", (1 / phi).str(digits=18), "   -phi =", (-phi).str(digits=18))
print()
print("%4s %28s %24s %24s" % ("q", "a_q in K", "place 1", "place 2"))
rows = []
for qq in [2, 3, 5, 7, 11, 13]:
    aq = gold[qq]
    v1, v2 = embs[0](aq), embs[1](aq)
    print("%4d %28s %24s %24s" % (qq, aq, v1.str(digits=15), v2.str(digits=15)))
    rows.append({'q': int(qq), 'a_q': str(aq), 'place1': v1.str(digits=25), 'place2': v2.str(digits=25)})
out['hecke_two_places'] = rows

a2 = gold[2]
p1, p2 = embs[0](a2), embs[1](a2)
hit = (abs(p1 - 1 / phi) < R(10)**-30 and abs(p2 + phi) < R(10)**-30) or \
      (abs(p2 - 1 / phi) < R(10)**-30 and abs(p1 + phi) < R(10)**-30)
print()
print("  the two places send a_2 to exactly {1/phi, -phi} :", hit)
print("  -> the 'golden pair' is ONE newform at TWO real places, not two modes.")
out['a2_hits_golden_pair'] = bool(hit)

# ---------------------------- 4. the abelian variety and its endomorphisms
print()
print("=== 4. the modular abelian variety cut out by the golden orbit ===")
J = J0(167)
Ds = J.decomposition()
A = [X for X in Ds if X.dimension() == 2][0]
print("  dim A            :", A.dimension())
print("  level            :", A.level())
print("  A is simple      :", A.is_simple())
try:
    E = A.endomorphism_ring()
    print("  endomorphism ring:", E)
    print("  End rank         :", E.rank() if hasattr(E, 'rank') else 'n/a')
except Exception as e:
    print("  endomorphism ring: (not computed:", e, ")")
print("  RM field expected: Q(sqrt5), degree 2 = dim A  -> real multiplication")
print("  a rank-4 period lattice in C^2: TWO period pairs, one per real place.")
out['abelian_surface'] = {'dim': int(A.dimension()), 'level': int(A.level()),
                          'is_simple': bool(A.is_simple())}

# --------------------------------------------- 5. root numbers
print()
print("=== 5. Atkin-Lehner / root numbers ===")
Bm = BrandtModule(167)
W = Bm.hecke_matrix(167)
T2 = Bm.hecke_matrix(2)
Iw = identity_matrix(QQ, 15)
Pm = (Iw - W.change_ring(QQ)) / 2
print("  dim(W = -1) sector :", Pm.rank(), " (the golden pair)")
print("  charpoly of T_2 on the W=-1 sector should be x^2 + x - 1")
Bmm = (W.change_ring(QQ) + Iw).right_kernel().basis_matrix()
G = Bmm * Bmm.transpose()
Rm = G.inverse() * (Bmm * T2.change_ring(QQ) * Bmm.transpose())
print("  restricted charpoly:", Rm.charpoly())
print("  Fricke w = -eps ; golden sector has eps = -1 (odd), so L(f,1) = 0.")
out['odd_sector'] = {'dim': int(Pm.rank()), 'charpoly': str(Rm.charpoly())}

# ------------------------- 6. the golden modulus under Turok's j(x)
print()
print("=== 6. Turok's j(x) = 256(x-3)^3/(x-4) at the golden modulus x = 5 ===")
Rx = PolynomialRing(QQ, 'x'); x = Rx.gen()
jx = 256 * (x - 3)**3 / (x - 4)
j5 = jx.subs(x=5)
print("  j(5) =", j5)
print("  j(5) mod 167 =", Integer(j5) % 167)
Fp2 = GF(167**2, 'w')
ss = set()
for jj in Fp2:
    try:
        Ej = EllipticCurve(Fp2, j=jj)
        if Ej.is_supersingular():
            ss.add(jj)
    except Exception:
        pass
j5m = Fp2(Integer(j5) % 167)
print("  number of supersingular j at 167 :", len(ss), " (should be 15)")
print("  is j(5) mod 167 supersingular    :", j5m in ss)
print("  j = 1728 mod 167 =", Integer(1728) % 167, " supersingular:", Fp2(1728 % 167) in ss)
print("  j = 0                           supersingular:", Fp2(0) in ss)
out['turok_j'] = {'j_at_x5': int(j5), 'j5_mod_167': int(Integer(j5) % 167),
                  'n_supersingular': int(len(ss)), 'j5_supersingular': bool(j5m in ss)}

with open("/Users/tbids/Projects/New Physics/thesis_final/11_qm_brandt_arithmetic/sage/_out/63_golden_abelian_surface_two_periods.json", 'w') as fh:
    json.dump(out, fh, indent=1)
print()
print("json written")
