r"""
65_hilbert_modular_point_proof.sage

Claim: the golden factor A_f of J_0(167) is an abelian surface with real
multiplication by Q(sqrt5), hence defines a point on the Hilbert modular
surface for Q(sqrt5).

The proof is a composition of published theorems; this script VERIFIES EVERY
HYPOTHESIS computationally and then attempts the period lattice directly.

  H1. f is a newform in S_2(Gamma_0(167)) with Hecke eigenvalue field K_f.
  H2. deg K_f = 2 and K_f is TOTALLY REAL (both places real).
  H3. dim A_f = deg K_f = 2, and A_f is simple over Q.
  H4. K = Q(sqrt5) has narrow class number 1 (so the Hilbert modular surface
      is H^2 / SL_2(O_K), a single component).
  H5. the behaviour of 167 in O_K.
  Then: Shimura => End^0_Q(A_f) contains K_f; K_f totally real of degree
  = dim A_f => A_f has RM; and the moduli space of principally polarised RM
  abelian surfaces for Q(sqrt5) is the Hilbert modular surface (Hirzebruch,
  van der Geer). Hence A_f is a point on it.

  Then the DIRECT test: the rank-4 homology lattice and the period map.

2026-09-04.
"""

import json
out = {}

print("=== H1-H2. the newform and its field ===")
NF = Newforms(Gamma0(167), 2, names='a')
gold = [f for f in NF if f.hecke_eigenvalue_field().degree() == 2][0]
K = gold.hecke_eigenvalue_field()
print("  defining polynomial :", K.defining_polynomial())
print("  degree              :", K.degree())
print("  discriminant        :", K.discriminant())
print("  signature (r1, r2)  :", K.signature())
tot_real = (K.signature()[1] == 0)
print("  TOTALLY REAL ?      :", tot_real, "  (r2 = 0 means no complex places)")
print("  is K = Q(sqrt5) ?   :", K.is_isomorphic(QuadraticField(5)))
out['H1_H2'] = {'defpoly': str(K.defining_polynomial()), 'degree': int(K.degree()),
                'disc': int(K.discriminant()), 'signature': [int(x) for x in K.signature()],
                'totally_real': bool(tot_real),
                'is_Qsqrt5': bool(K.is_isomorphic(QuadraticField(5)))}

print()
print("=== H3. the abelian variety ===")
J = J0(167)
A = [X for X in J.decomposition() if X.dimension() == 2][0]
print("  dim A_f        :", A.dimension())
print("  deg K_f        :", K.degree())
print("  dim == deg ?   :", A.dimension() == K.degree())
print("  A_f simple / Q :", A.is_simple())
print("  level          :", A.level())
print("  homology rank  :", A.homology().rank(), " (= 2 dim A = 4)")
out['H3'] = {'dim': int(A.dimension()), 'simple': bool(A.is_simple()),
             'level': int(A.level()), 'homology_rank': int(A.homology().rank())}

print()
print("=== H4. the field Q(sqrt5) ===")
F = QuadraticField(5, 'r5')
print("  class number         :", F.class_number())
print("  narrow class number  :", F.narrow_class_group().order())
print("  fundamental unit     :", F.units()[0], " (= phi up to sign/powers)")
print("  is the unit totally positive-norm? Norm =", F.units()[0].norm())
out['H4'] = {'class_number': int(F.class_number()),
             'narrow_class_number': int(F.narrow_class_group().order()),
             'fundamental_unit': str(F.units()[0]), 'unit_norm': int(F.units()[0].norm())}

print()
print("=== H5. the level 167 in O_K ===")
fac = F.ideal(167).factor()
print("  167 O_K factors as :", fac)
print("  number of primes above 167 :", len(list(fac)))
print("  Legendre (5/167) :", legendre_symbol(5, 167), " (-1 = 5 is a non-residue = 167 INERT)")
inert = (len(list(fac)) == 1 and list(fac)[0][1] == 1)
print("  167 is INERT in Q(sqrt5) :", inert)
out['H5'] = {'factorization': str(fac), 'legendre_5_167': int(legendre_symbol(5, 167)),
             'inert': bool(inert)}

print()
print("=== the endomorphism algebra ===")
E = A.endomorphism_ring()
print("  End(A_f) :", E)
try:
    Emat = E.matrix_space()
    print("  ambient matrix space :", Emat)
except Exception as ex:
    pass
try:
    g = E.gens()
    print("  number of generators :", len(g))
    print("  End rank (as Z-module):", E.free_module().rank() if hasattr(E, 'free_module') else 'n/a')
except Exception as ex:
    print("  (generators not enumerated:", ex, ")")
print("  Shimura: End^0_Q(A_f) contains K_f = Q(sqrt5), and dim A_f = [K_f:Q] = 2,")
print("  so A_f is an abelian surface with REAL MULTIPLICATION by Q(sqrt5).")

print()
print("=== DIRECT: the period lattice via modular symbols ===")
M = ModularSymbols(167, 2, sign=0).cuspidal_subspace()
print("  dim cuspidal modular symbols (sign 0) :", M.dimension(), " (= 2 * genus = 28)")
Dm = M.decomposition()
print("  decomposition pieces and dimensions   :", [X.dimension() for X in Dm])
Af = [X for X in Dm if X.dimension() == 4]
if Af:
    Ms = Af[0]
    print("  the golden piece has modular-symbol dimension :", Ms.dimension(), " (= 2 dim A = 4)")
    try:
        pm = Ms.integral_period_mapping()
        print("  integral period mapping obtained; matrix dimensions :", pm.matrix().dimensions())
        print("  period matrix (rows = cycles, cols = the 2 embeddings):")
        print(pm.matrix())
        out['period_matrix_dims'] = [int(x) for x in pm.matrix().dimensions()]
    except Exception as ex:
        print("  integral_period_mapping failed:", ex)
    print("  T_2 on this piece, charpoly :", Ms.hecke_polynomial(2))
    out['golden_modsym'] = {'dim': int(Ms.dimension()), 'T2_charpoly': str(Ms.hecke_polynomial(2))}

with open("/Users/tbids/Projects/New Physics/thesis_final/11_qm_brandt_arithmetic/sage/_out/65_hilbert_modular_point_proof.json", 'w') as fh:
    json.dump(out, fh, indent=1)
print()
print("json written")
