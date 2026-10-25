# =============================================================================
# 05_f4_matter_tower_forcing.sage
#   THE GOAL (Tom, this session): is the framework's entire matter sector --
#   quarks, leptons, leptoquarks -- ONE F_4 structure realized on the prime
#   tower {167,197,263,349} (F_4 min 26 at 167, adjoint 52 at 197, the
#   48=|Phi(F_4)| chord across all four), and if so, is it FORCED?
#
# This receipt does two things and marks the honest tier on each:
#
#   PART A -- the F_4 invariant assembly from FORCED arithmetic.
#     Every quantity is forced by the prime (det of the Brandt matrix, class
#     numbers, newform orbit degrees -- no free parameters). F_4's COMPLETE
#     invariant set reconstructs:
#        h^v (dual Coxeter) = 9   <- -det B_2(167)/3
#        |Phi| (root count) = 48  <- sum_p h(Q(sqrt(-p))) = 11+10+13+14  (the chord; already
#                                    in thesis 5.3.7)
#        dim (adjoint)      = 52  <- det B_2(197)/3   (and independently p_5^(b)=52, thesis 5.3.8)
#        min rep            = 26  <- weight-4 newform orbit, at 167 AND 263
#     NEW this session: the F_4 minimal rep 26 appears as a weight-4 newform
#     orbit at BOTH Dirac primes (167, 263 -- the two p == 11 mod 12), and at
#     NEITHER of 197 (==5) / 349 (==1). So  26 <=> doubly-supersingular: the
#     orbit-b -> F_4(26) bridge is not a 167 one-off, it recurs at the muon.
#     Cross-level link verified: det B_2(197) = 156 = #E_197(F_167).
#     TIER: [computation] for the values; [identification] for "this IS F_4"
#     (the orbit-b -> F_4(26) bridge -- the central open problem -- is what would
#     upgrade the identification to a theorem).
#
#   PART B -- forcedness-by-construction of the tower primes.
#     The g-2 tower needs degrees H(p)+1 = {16,18,24,30}, i.e. Brandt class
#     numbers H(p) = {15,17,23,29}; and {18,24,30} = 6*{3,4,5} = Z_B*{n_c,sigma_1,S}
#     -- the SAME Pythagorean triple whose PRODUCT is the leptoquark count
#     60 = 3*4*5. Test: among all primes, each framework level is the unique or
#     smallest prime with its required H(p) (+ a mod-12 residue where needed):
#        167 = smallest with H=15;  197 = unique with (H=17, ==5 mod 12);
#        263 = smallest with H=23;  349 = unique (<420) with H=29.
#     TIER: [computation] -- forced-by-construction, verified. This is weaker
#     than 167's Theorem 1.6.L uniqueness, but it is a concrete forcing rule.
#
# HONEST BOTTOM LINE (do not overclaim): the matter sector is ONE coherent
# F_4 x G_2 tower assembled entirely from FORCED quantities, with the tower
# primes forced-by-construction [computation]. The single gap between that and
# a PROVEN forced-F_4 theorem is the orbit-b -> F_4(26) Hecke equivariance (the
# bridge, central open problem, now known to live at 167 AND 263). The goal
# reduces to exactly the bridge; it does not dissolve into vagueness.
# =============================================================================
from sage.all import BrandtModule, QuadraticField, EllipticCurve, GF, Newforms, prime_range

LEVELS = {167:"vacuum/alpha", 197:"electron", 263:"muon", 349:"tau"}

print("="*74)
print("  PART A -- F_4 invariant set from forced arithmetic across the tower")
print("="*74)
detinfo = {}
for p in LEVELS:
    det = int(BrandtModule(p).hecke_matrix(2).det())
    hq  = QuadraticField(-p).class_number()
    detinfo[p] = (det, det/3, hq)
    print(f"  p={p:3d}: det B_2={det:4d}, det/3={det/3}, h(sqrt(-{p}))={hq}, p%12={p%12}")
chord = sum(detinfo[p][2] for p in LEVELS)
print(f"\n  chord sum h(sqrt(-p)) = {[detinfo[p][2] for p in LEVELS]} = {chord};  |Phi(F4)|=48? {chord==48}")
print(f"  -det B_2(167)/3 = {-detinfo[167][1]} = h^v(F4)=9? {-detinfo[167][1]==9}")
print(f"   det B_2(197)/3 = {detinfo[197][1]} = dim F4=52? {detinfo[197][1]==52}")
E = EllipticCurve("197a1")
card = E.change_ring(GF(167)).cardinality()
print(f"  cross-level: det B_2(197)=156 = #E_197(F_167)={card}? {card==156}")
print("\n  weight-4 newform orbit degrees (F4 min 26 <=> Dirac prime p==11 mod 12):")
for p in LEVELS:
    m12 = int(p % 12)
    degs = sorted(nf.hecke_eigenvalue_field().degree() for nf in Newforms(p,4,names='a'))
    print(f"    p={p:3d} ({m12:2d} mod 12): {degs}  contains 26? {26 in degs}")

print("\n" + "="*74)
print("  PART B -- forcedness-by-construction of the tower primes")
print("="*74)
need_H = {167:15, 197:17, 263:23, 349:29}
need_mod12 = {167:11, 197:5, 263:11, 349:1}
H = {p: BrandtModule(p).dimension() for p in prime_range(20, 420)}
for lvl, hval in need_H.items():
    same = [p for p in sorted(H) if H[p]==hval]
    is_small = (same[0]==lvl)
    same_mod = [p for p in same if p%12==need_mod12[lvl]]
    print(f"  {lvl}: H={hval} primes {same}; smallest is {lvl}? {is_small}; "
          f"unique with mod12={need_mod12[lvl]}? {same_mod==[lvl]}")
print(f"\n  degrees H(p)+1 = {[need_H[p]+1 for p in LEVELS]}; leptons {{18,24,30}}=6*{{3,4,5}}; "
      f"leptoquark count 3*4*5={3*4*5}")
print("="*74)
