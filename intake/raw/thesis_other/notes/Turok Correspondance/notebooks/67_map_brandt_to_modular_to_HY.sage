r"""
67_map_brandt_to_modular_to_HY.sage

A careful, exact map from our operator to the modular side and on to the
Hartnoll-Yang local L-factor. Everything over Q or QQbar; no numerics where
an exact statement is available.

  1. Jacquet-Langlands, checked: charpoly of B_2(167) on the cuspidal part
     against the Hecke polynomial of T_2 on S_2(Gamma_0(167)).
  2. The Ihara determinant factored exactly in Q[u]: Eisenstein x cuspidal.
  3. The Hartnoll-Yang normalisation. Their local factor is
     (1 - c_p p^-s + p^-2s); ours is (1 - a u + q u^2). Test v = sqrt(q) u.
  4. The two real places on the Hecke eigenvalues, extended, with the exact
     algebraic integers and their norms/traces.
  5. The period matrix of A_f: what Sage can and cannot give (stated, not guessed).

2026-09-04.
"""

import json
out = {}
q = 2
N = 167

Ru = PolynomialRing(QQ, 'u'); u = Ru.gen()
Rx = PolynomialRing(QQ, 'x'); x = Rx.gen()

# ------------------------------------------------ 1. Jacquet-Langlands
print("=== 1. Jacquet-Langlands: Brandt vs modular symbols ===")
B = BrandtModule(N).hecke_matrix(2)
cpB = B.charpoly('x')
print("  charpoly B_2(167)        :", cpB.factor())
S = ModularSymbols(N, 2, sign=1).cuspidal_subspace()
hp = S.hecke_polynomial(2)
print("  dim S_2(Gamma0(167))^+   :", S.dimension())
print("  hecke_polynomial(T_2)    :", hp.factor())
quot = cpB // (x - 3)
print("  charpoly(B)/(x-3)        :", quot.factor())
match = (quot == hp)
print("  EXACT MATCH (cuspidal Brandt == modular T_2) :", match)
print("  -> the Eisenstein factor (x-3) is the only difference: q+1 = 3.")
out['JL'] = {'charpoly_B': str(cpB.factor()), 'hecke_poly': str(hp.factor()),
             'cuspidal_match': bool(match)}

# --------------------------------------- 2. the Ihara determinant, exactly
print()
print("=== 2. the Ihara determinant in Q[u] ===")
n = B.nrows()
zinv = (identity_matrix(Ru, n) - B.change_ring(Ru) * u + q * u**2 * identity_matrix(Ru, n)).det()
print("  degree :", zinv.degree(), " (= 2 * dim = 30)")
fz = zinv.factor()
print("  factorisation over Q :")
for g, e in fz:
    print("     deg %2d  mult %d   %s" % (g.degree(), e, g))
eis = 1 - 3 * u + q * u**2
print("  Eisenstein factor 1 - 3u + 2u^2 =", eis.factor(), " (poles u = 1, 1/2)")
print("  does it divide zeta^-1 ? :", zinv % eis == 0)
cusp = zinv // eis
print("  cuspidal part degree     :", cusp.degree(), " (= 28 = 2 * 14)")
out['ihara'] = {'degree': int(zinv.degree()),
                'factors': [[str(g), int(e), int(g.degree())] for g, e in fz],
                'eisenstein_divides': bool(zinv % eis == 0)}

# ---------------------- 3. the Hartnoll-Yang normalisation v = sqrt(q) u
print()
print("=== 3. Hartnoll-Yang local factor vs ours ===")
print("  HY (their eq 15):  1 - c_p p^{-s} + p^{-2s},  |c_p| <= 2   (Ramanujan)")
print("  ours:              1 - a  u      + q u^2,     |a| <= 2 sqrt q  (Deligne)")
print("  substitution v = sqrt(q) u, a = sqrt(q) c :")
Rv = PolynomialRing(QQbar, 'v'); v = Rv.gen()
sq = QQbar(q).sqrt()
c_sym = var('c')
# symbolic check
uu, cc, qq = var('uu cc qq')
lhs = 1 - (sqrt(qq) * cc) * uu + qq * uu**2
rhs = (1 - cc * (sqrt(qq) * uu) + (sqrt(qq) * uu)**2)
print("  1 - (sqrt q c) u + q u^2  ==  1 - c v + v^2  with v = sqrt(q) u ? :",
      bool((lhs - rhs).simplify_full() == 0))
print("  so |u| = 1/sqrt q  <=>  |v| = 1  <=>  Re(s) = 1/2.  The Ramanujan circle IS")
print("  their critical line, in their normalisation.")
out['HY_normalisation'] = bool((lhs - rhs).simplify_full() == 0)

# the golden factor in both normalisations
K.<a0> = NumberField(x**2 + x - 1)
print()
print("  golden local factor, ours   : 1 - a u + 2u^2 with a^2 + a - 1 = 0")
print("  golden local factor, HY     : 1 - c v +  v^2 with c = a/sqrt2, so c^2 = a^2/2")
for emb, nm in zip(K.real_embeddings(prec=100), ['place 1', 'place 2']):
    av = emb(a0)
    print("     %-8s a = %-22s c = a/sqrt2 = %-22s |c| <= 2 ? %s" %
          (nm, av.str(digits=15), (av / sqrt(RealField(100)(2))).str(digits=15),
           abs(av / sqrt(RealField(100)(2))) <= 2))

# ------------------------------- 4. the two places, extended and exact
print()
print("=== 4. the two real places on a_q, exact algebraic integers ===")
NF = Newforms(Gamma0(N), 2, names='a')
gold = [g for g in NF if g.hecke_eigenvalue_field().degree() == 2][0]
Kf = gold.hecke_eigenvalue_field()
embs = Kf.real_embeddings(prec=120)
print("%5s %14s %12s %10s %14s %14s" % ("q", "a_q in K", "Norm", "Trace", "place 1", "place 2"))
rows = []
for qq2 in [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31]:
    aq = gold[qq2]
    nm = aq.norm(); tr = aq.trace()
    v1, v2 = embs[0](aq), embs[1](aq)
    print("%5d %14s %12s %10s %14s %14s" % (qq2, aq, nm, tr, v1.str(digits=10), v2.str(digits=10)))
    rows.append({'q': int(qq2), 'a_q': str(aq), 'norm': str(nm), 'trace': str(tr),
                 'place1': v1.str(digits=20), 'place2': v2.str(digits=20),
                 'ramanujan_ok': bool(abs(v1) <= 2 * sqrt(RealField(120)(qq2)) and
                                      abs(v2) <= 2 * sqrt(RealField(120)(qq2)))})
print("  Deligne |a_q| <= 2 sqrt q at both places, every q listed :",
      all(r['ramanujan_ok'] for r in rows))
out['two_places'] = rows

# ------------------------------------------- 5. the period matrix, honestly
print()
print("=== 5. the period matrix of A_f -- what is and is not available ===")
Ms = [X for X in ModularSymbols(N, 2, sign=0).cuspidal_subspace().decomposition()
      if X.dimension() == 4][0]
print("  golden modular-symbol space, dim :", Ms.dimension())
ipm = Ms.integral_period_mapping()
print("  integral_period_mapping matrix   :", ipm.matrix().dimensions(),
      "over", ipm.matrix().base_ring())
print("  -> this is the map to the INTEGRAL homology lattice (Z-structure),")
print("     NOT the complex period matrix. Sage does not expose the latter for")
print("     a dimension-2 modular abelian variety without further work.")
for nm, fn in [("Ms.period_mapping()", lambda: Ms.period_mapping()),
               ("A.period_lattice()", lambda: J0(N).decomposition()[0].period_lattice())]:
    try:
        r = fn()
        print("  %-24s -> %s" % (nm, r))
    except Exception as ex:
        print("  %-24s -> not available (%s)" % (nm, type(ex).__name__))
out['period_matrix'] = {'integral_dims': [int(t) for t in ipm.matrix().dimensions()],
                        'complex_periods_available': False}

with open("/Users/tbids/Projects/New Physics/thesis_final/11_qm_brandt_arithmetic/sage/_out/67_map_brandt_to_modular_to_HY.json", 'w') as fh:
    json.dump(out, fh, indent=1)
print()
print("json written")
