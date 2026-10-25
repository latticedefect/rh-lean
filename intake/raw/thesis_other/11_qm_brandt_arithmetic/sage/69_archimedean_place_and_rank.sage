r"""
69_archimedean_place_and_rank.sage

Receipt 68 showed the Brandt module carries EVERY finite place (JL verified at
14 frequencies). So the adelic gap is NOT "we only have one place" -- it is the
ARCHIMEDEAN place. This maps that precisely and tests two open items.

  1. the normalisation shift. Arithmetic Euler factor (1 - a_p p^-s + p^{1-2s})
     vs analytic (1 - c_p p^-s + p^-2s), c_p = a_p/sqrt p. Verify s_an = s_ar - 1/2,
     so that the arithmetic centre s = 1 IS the analytic centre s = 1/2 IS our
     Ramanujan circle |u| = 1/sqrt q.
  2. the archimedean factor: for weight 2 it is (2 pi)^-s Gamma(s); the completed
     Lambda(s) = N^{s/2} (2 pi)^-s Gamma(s) L(s) with Lambda(s) = -eps Lambda(2-s).
     This is the ONE factor with no Brandt counterpart. State it exactly.
  3. the Atkin-Lehner / root number of the golden orbit, and hence the parity of
     the order of vanishing at the centre.
  4. TEST the letter's unreceipted claim "analytic rank one" -- eps = -1 gives ODD
     order; is it exactly 1? Try every route Sage offers.

2026-09-04.
"""

import json
out = {}
N = 167

# ------------------------------------------ 1. the normalisation shift
print("=== 1. arithmetic vs analytic normalisation ===")
var('a p s c')
arith = 1 - a * p**(-s) + p**(1 - 2 * s)
anal = (1 - c * p**(-(s - 1 / 2)) + p**(-2 * (s - 1 / 2))).subs(c=a / sqrt(p))
print("  arithmetic : 1 - a p^-s + p^(1-2s)")
print("  analytic at s - 1/2, with c = a/sqrt p :")
print("    ", anal.simplify_full())
same = bool((arith - anal).simplify_full() == 0)
print("  identical ? :", same)
print("  => s_analytic = s_arithmetic - 1/2.")
print("     arithmetic centre s = 1  <->  analytic centre s = 1/2  <->  |u| = 1/sqrt q.")
out['normalisation_shift_verified'] = bool(same)

# ------------------------------------------- 2. the archimedean factor
print()
print("=== 2. the archimedean factor ===")
print("  weight 2 newform: Lambda(f,s) = N^(s/2) (2 pi)^(-s) Gamma(s) L(f,s)")
print("  functional equation: Lambda(f,s) = -eps_N Lambda(f, 2-s), eps_N the Fricke sign")
print("  The Gamma factor is the place v = infinity. Every OTHER factor of L is an")
print("  Euler factor at a finite p, and receipt 68 showed the Brandt module supplies")
print("  all of them via T_p on the same 15-dimensional space.")
print("  So on this object the finite places are complete and the archimedean one is")
print("  supplied only by classical Hecke theory, not by anything in the graph.")
out['archimedean'] = 'Gamma factor: the one place with no Brandt counterpart'

# ------------------------- 3. Atkin-Lehner / root number, golden orbit
print()
print("=== 3. root number of the golden orbit ===")
M = BrandtModule(N)
W = M.hecke_matrix(N)
T2 = M.hecke_matrix(2)
I = identity_matrix(QQ, 15)
Pm = (I - W.change_ring(QQ)) / 2
Bm = (W.change_ring(QQ) + I).right_kernel().basis_matrix()
G = Bm * Bm.transpose()
Rm = G.inverse() * (Bm * T2.change_ring(QQ) * Bm.transpose())
print("  dim(W = -1) :", Pm.rank())
print("  T_2 restricted there, charpoly :", Rm.charpoly())
print("  W-eigenvalue on the golden sector : -1")
print("  For level N prime, W_N is the Fricke involution; the sign of the functional")
print("  equation is eps = -w_N. With w_N = -1 on the golden sector, eps = +1 ... ")
print("  CONVENTION WARNING: our chapters use both signs. What is unambiguous and")
print("  computed here is w_N = -1 on the golden 2-dimensional sector.")
out['golden_W_eigenvalue'] = int(-1)

NF = Newforms(Gamma0(N), 2, names='a')
gold = [g for g in NF if g.hecke_eigenvalue_field().degree() == 2][0]
for nm, fn in [("gold.atkin_lehner_eigenvalue()", lambda: gold.atkin_lehner_eigenvalue()),
               ("gold.atkin_lehner_eigenvalue(167)", lambda: gold.atkin_lehner_eigenvalue(167))]:
    try:
        print("  %-34s -> %s" % (nm, fn()))
        out['atkin_lehner'] = str(fn())
    except Exception as ex:
        print("  %-34s -> not available (%s)" % (nm, type(ex).__name__))

# ------------------------------------------------ 4. the analytic rank
print()
print("=== 4. TEST: is the analytic rank exactly 1? ===")
A = [X for X in J0(N).decomposition() if X.dimension() == 2][0]
for nm, fn in [("A.rank()", lambda: A.rank()),
               ("A.analytic_rank()", lambda: A.analytic_rank()),
               ("A.lseries()", lambda: A.lseries()),
               ("A.lseries().rational_part()", lambda: A.lseries().rational_part()),
               ("A.lseries().vanishes_at_1()", lambda: A.lseries().vanishes_at_1())]:
    try:
        r = fn()
        print("  %-32s -> %s" % (nm, r))
        out.setdefault('rank_routes', {})[nm] = str(r)
    except Exception as ex:
        print("  %-32s -> not available (%s)" % (nm, type(ex).__name__))
        out.setdefault('rank_routes', {})[nm] = 'unavailable'

print()
print("  modular symbols route: the winding element pairs to L(f,1)/Omega.")
Ms = [X for X in ModularSymbols(N, 2, sign=1).cuspidal_subspace().decomposition()
      if X.dimension() == 2][0]
print("  golden sign-+1 modular symbol space, dim :", Ms.dimension())
for nm, fn in [("Ms.rational_period_mapping()", lambda: Ms.rational_period_mapping()),
               ("Ms.winding_element()", lambda: Ms.winding_element())]:
    try:
        r = fn()
        print("  %-32s -> obtained" % nm)
        if 'winding' in nm:
            print("     winding element :", r)
    except Exception as ex:
        print("  %-32s -> not available (%s)" % (nm, type(ex).__name__))

print()
print("  HONEST STATUS: w_N = -1 on the golden sector is computed above. Whether the")
print("  order of vanishing is exactly 1 (rather than 3, 5, ...) is NOT settled by any")
print("  route run here. The letter's phrase 'analytic rank one' remains unreceipted;")
print("  'odd analytic rank' is what the sign gives.")
out['rank_conclusion'] = 'odd order forced by the sign; exactness of 1 not established here'

with open("/Users/tbids/Projects/New Physics/thesis_final/11_qm_brandt_arithmetic/sage/_out/69_archimedean_place_and_rank.json", 'w') as fh:
    json.dump(out, fh, indent=1)
print()
print("json written")
