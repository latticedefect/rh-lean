# =============================================================================
# 08_bdl_oxidation_orbit_b_test.sage
# THE TEST: is the orbit-b → F₄(26) Hecke lift the BDL D=5→D=4 oxidation?
#
# BDL framework:
#   D=5: E₆ symmetry, cubic invariant I₃, 27 charges (Albert algebra J₃(O))
#   D=4: E₇ symmetry, quartic invariant I₄, 56 charges (Freudenthal triple)
#   The D=5→D=4 reduction embeds E₆ ↪ E₇ via 56 → (2,6) ⊕ (1,15) → 27+27+1+1
#
# Framework:
#   Weight 2: B₂(167) has 15-dim Brandt module, charpoly = (T-3)(T²+T-1)Q_b(T)
#   Weight 4: S₄(Γ₀(167)) has dim 41 = 15 + 26, with a 26-dim orbit (the F₄(26) target)
#   The Hecke lift maps orbit-b (dim 12, weight 2) → F₄(26) (dim 26, weight 4)
#
# TEST: compute the weight-4 Hecke eigenvalues at level 167 and check:
#   (a) Does the 26-dim orbit exist? (Already known: yes, from ch13 scripts)
#   (b) Do its Hecke eigenvalues match the weight-2 orbit-b via the BDL
#       D=5→D=4 oxidation formula?
#
# The BDL oxidation connects the E₆ cubic and E₇ quartic invariants:
#   I₄ = -2[αβ - Tr(A,B)]² - 8[αN(A) + βN(B) - Tr(A♯, B♯)]
# where (α, A, B, β) is the Freudenthal triple system element.
# The cubic invariant I₃ = N(A) = det J₃(Q) = a³ + b³ + c³ + 6abc
# sits inside I₄ when the reduction is done.
#
# The Hecke eigenvalue relation between weight k and weight k' for the
# same automorphic representation under "base change" / dimensional lift is:
#   a_ℓ(f, weight 4) = a_ℓ(f, weight 2) · ℓ   (for ℓ ∤ N)
# because the weight-4 eigenvalue at prime ℓ is ℓ times the weight-2 one
# (the Hecke normalization shift by ℓ^{(k-2)/2}).
#
# So the TEST is: if f_b is the orbit-b newform at weight 2 with a_ℓ(f_b),
# and g is the F₄(26) newform at weight 4 with a_ℓ(g), does
#   a_ℓ(g) = ℓ · a_ℓ(f_b)?
# No — that would require SAME automorphic representation. The lift here
# is a DIFFERENT construction (harmonic theta lift, Howe correspondence).
# Let me just compute both and compare.
# =============================================================================

from sage.all import *

N = Integer(167)
print("=" * 80)
print(f" ORBIT-B → F₄(26) TEST: weight-2 vs weight-4 Hecke eigenvalues at level {N}")
print("=" * 80)

# §1 — Weight 2: the orbit-b eigenvalues
print(f"\n§1 WEIGHT 2: orbit-b Hecke eigenvalues")
S2 = CuspForms(N, Integer(2))
print(f"  dim S₂(Γ₀(167)) = {S2.dimension()}")

# Get newforms at weight 2
nf2 = S2.newforms('a')
print(f"  {len(nf2)} newform orbits at weight 2")
for i, f in enumerate(nf2):
    K = f.base_ring()
    deg = 1 if K == QQ else K.degree()
    print(f"    orbit {i}: degree {deg}, a₂ = {f[Integer(2)]}")

# The orbit-b is the degree-12 one
orbit_b = None
for f in nf2:
    K = f.base_ring()
    deg = 1 if K == QQ else K.degree()
    if deg == 12:
        orbit_b = f
        break

if orbit_b is None:
    print("  ERROR: orbit-b not found!")
else:
    print(f"\n  Orbit-b (degree 12) Hecke traces Tr(T_ℓ|orbit-b):")
    for ell in [Integer(2), Integer(3), Integer(5), Integer(7), Integer(11), Integer(13)]:
        if ell == N:
            continue
        a = orbit_b[ell]
        # The trace over the orbit is the sum of Galois conjugates
        # For a newform f with coefficient field K of degree d,
        # the trace of T_ℓ on the orbit = Tr_{K/Q}(a_ℓ(f))
        try:
            tr = a.trace()
        except:
            tr = a
        print(f"    Tr(T_{int(ell)}|orbit-b) = {tr}")

# §2 — Weight 4: the F₄(26) target
print(f"\n§2 WEIGHT 4: cuspidal newforms at level {N}")
S4 = CuspForms(N, Integer(4))
print(f"  dim S₄(Γ₀(167)) = {S4.dimension()}")

# Get newforms at weight 4
nf4 = S4.newforms('b')
print(f"  {len(nf4)} newform orbits at weight 4")
for i, f in enumerate(nf4):
    K = f.base_ring()
    deg = 1 if K == QQ else K.degree()
    print(f"    orbit {i}: degree {deg}, a₂ = {f[Integer(2)]}")

# Find the degree-26 orbit (the F₄(26) target)
f4_orbit = None
for f in nf4:
    K = f.base_ring()
    deg = 1 if K == QQ else K.degree()
    if deg == 26:
        f4_orbit = f
        break

if f4_orbit is not None:
    print(f"\n  F₄(26) orbit (degree 26) Hecke traces:")
    for ell in [Integer(2), Integer(3), Integer(5), Integer(7), Integer(11), Integer(13)]:
        if ell == N:
            continue
        a = f4_orbit[ell]
        try:
            tr = a.trace()
        except:
            tr = a
        print(f"    Tr(T_{int(ell)}|F₄(26)) = {tr}")
else:
    # Maybe the dimensions are different
    print("  No degree-26 orbit found. Listing all orbit degrees:")
    for i, f in enumerate(nf4):
        K = f.base_ring()
        deg = 1 if K == QQ else K.degree()
        print(f"    orbit {i}: degree {deg}")

# §3 — Compare
print(f"\n§3 COMPARISON: weight-2 orbit-b vs weight-4 F₄(26)")
if orbit_b is not None and f4_orbit is not None:
    print(f"  {'ℓ':>3} {'Tr(T_ℓ|orb-b,wt2)':>20} {'Tr(T_ℓ|F₄,wt4)':>20} {'ratio':>10}")
    for ell in [Integer(3), Integer(5), Integer(7), Integer(11), Integer(13)]:
        if ell == N:
            continue
        a2 = orbit_b[ell]
        a4 = f4_orbit[ell]
        try:
            tr2 = a2.trace()
        except:
            tr2 = a2
        try:
            tr4 = a4.trace()
        except:
            tr4 = a4
        ratio = "?" 
        if tr2 != 0:
            try:
                ratio = f"{float(tr4)/float(tr2):.4f}"
            except:
                ratio = "?"
        print(f"  {int(ell):>3} {str(tr2):>20} {str(tr4):>20} {ratio:>10}")
    
    print(f"\n  If the lift were naive (a_ℓ(wt4) = ℓ · a_ℓ(wt2)):")
    for ell in [Integer(3), Integer(5), Integer(7), Integer(11), Integer(13)]:
        if ell == N:
            continue
        a2 = orbit_b[ell]
        try:
            tr2 = a2.trace()
        except:
            tr2 = a2
        predicted = int(ell) * int(tr2)
        print(f"    ℓ={int(ell)}: predicted = {int(ell)}·{int(tr2)} = {predicted}")

print(f"\n{'='*80}")
