# =============================================================================
# 59_tree_trapping_threshold_is_critical_line_at_q2.sage
#   RESULT (from receipt 58's "wrong but interesting" finite test): the photon->matter trapping
#   threshold is an INFINITE-TREE (Bruhat-Tits / adelic) property, not a finite-graph one.
#   On the infinite (q+1)-regular tree (= the p-adic universal cover of the supersingular q-isogeny
#   graph), a single-site attractive defect binds a state below the band E_edge = -2 sqrt(q) iff
#       V > V_c = (q-1)/sqrt(q).
#   This EQUALS the critical-line / Ramanujan radius 1/sqrt(q) EXACTLY and ONLY at q=2.
#   So: the photon->matter fold sits on the critical line precisely at q=2 (the 2-isogeny spine),
#   on the adelic/tree object -- a NEW reason q=2 is the framework's through-line.
#   Exact (symbolic) derivation below; finite B2(167) datum (V*~2.515, no clean band) is in receipt 58.
# =============================================================================
from sage.all import sqrt, SR, simplify

print("="*84)
print(" 59  infinite-tree trapping threshold V_c = (q-1)/sqrt(q); = 1/sqrt(q) (critical line) iff q=2")
print("="*84)
print("\n tree self-energy t solves (q) t^2 - E t + 1 = 0  (branch eqn, d-1=q);")
print(" at band edge E=-2sqrt(q) the discriminant vanishes => t = E/(2q) = -1/sqrt(q) (exact double root).")
print(" diagonal Green's fn G = 1/(E - (q+1) t);  single-site binding threshold V_c = 1/|G|.\n")
print("   q    t=-1/sqrt(q)   G(band edge)        V_c=1/|G|       1/sqrt(q) (crit line)    EQUAL?")
print("   " + "-"*82)
for q in [2,3,5,7,11]:
    d = q+1
    E = -2*sqrt(q)
    t = E/(2*q)                       # = -1/sqrt(q)
    G = 1/(E - d*t)
    G = G.simplify_full()
    Vc = (1/abs(G)).simplify_full()
    cl = 1/sqrt(q)
    eq = bool((Vc - cl).simplify_full() == 0)
    print(f"   {q:>2}   {t.simplify_full()!s:>12}   {G!s:>14}   {Vc!s:>12}   {cl!s:>14}     {eq}")

print("\n closed form: V_c = (q-1)/sqrt(q).  V_c = 1/sqrt(q)  <=>  q-1 = 1  <=>  q = 2.")
q = SR.var('q')
Vc_general = (q-1)/sqrt(q)
print(f"   V_c(q) = {Vc_general};   V_c(2) = {Vc_general.subs(q==2).simplify_full()} = 1/sqrt(2) (the critical-line radius).")
print("\n INTERPRETATION (honest): the photon->matter trapping fold coincides with the critical-line/Ramanujan")
print(" radius 1/sqrt(q) UNIQUELY at q=2 -- on the infinite (Bruhat-Tits/adelic) tree, not the finite graph")
print(" (receipt 58: finite B2(167) has no clean band, threshold ~2.515). This ties Tom's photon->matter fold")
print(" to the critical line AND to the q=2 spine AND to the adelic/tree object -- localizes, does NOT prove RH.")
print("="*84)
