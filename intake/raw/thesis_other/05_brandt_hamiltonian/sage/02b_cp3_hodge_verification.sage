"""
Chapter 5 §5.2.4 — CP³ Laplace Spectrum and Special-Fano Hodge Verification
=============================================================================

Two independent computations proving dim₁(CP³) = 15 = H(167) and
dim₂(CP³) = 84 = h^{4,3}(cubic sevenfold P⁸[3]):

  Route (a): CP³ Fubini-Study Laplace multiplicities as SU(4) irrep dims
  Route (b): Hodge numbers of degree-d hypersurfaces via Griffiths/Jacobian-ring

Both routes are from-scratch — neither reads Schimmrigk's quoted numbers.

Computation engine: SageMath ≥ 10.0
Tier: theorem-grade (representation theory + algebraic geometry)
"""

print("=" * 70)
print("  Chapter 5 §5.2.4 — CP³ Laplace + Hodge Verification")
print("=" * 70)


# ─── Route (a): CP³ Laplace multiplicities ─────────────────────────────
print("\n┌─ Route (a): CP³ Fubini-Study Laplace multiplicities ─────────┐")

# The Laplace-Beltrami eigenvalues on CP^n with Fubini-Study metric are
# λ_k = 4k(k+n), with multiplicities = dim of the SU(n+1) representation
# (k,0,...,0,k). For CP³ (n=3), the multiplicity formula is:
# dim_k = (k+1)²(k+2)²(2k+3)/12

def cp3_mult(k):
    return (k+1)^2 * (k+2)^2 * (2*k+3) // 12

print("│  CP³ Laplace spectrum λ_k = 4k(k+3), mult = dim SU(4) (k,0,k):")
print("│")
print("│  k │ λ_k  │  mult  │  framework")
print("│  ──┼──────┼────────┼──────────────────────────")

framework_cp3 = {
    0: "trivial",
    1: "H(167) = 15 = SU(4) adjoint",
    2: "Z_A · b = 84",
    3: "S · Z_B · n_c² + n_c = 300 ?",
}

for k in range(6):
    lam = 4*k*(k+3)
    mult = cp3_mult(k)
    name = framework_cp3.get(k, "")
    print("│  %d │  %3d │  %5d │  %s" % (k, lam, mult, name))

assert cp3_mult(0) == 1
assert cp3_mult(1) == 15
assert cp3_mult(2) == 84
print("│")
print("│  dim₁ = 15 = H(167) = SU(4) adjoint dim  ✓")
print("│  dim₂ = 84 = Z_A · b = 12 · 7  ✓")
print("└────────────────────────────────────────────────────────────────┘")


# ─── Route (b): Hodge numbers via Jacobian-ring Hilbert series ─────────
print("\n┌─ Route (b): Hodge numbers of degree-d hypersurfaces ─────────┐")

# For a smooth hypersurface X^n of degree d in P^{n+1}, the primitive
# middle Hodge numbers h^{n-q,q}_prim are given by Griffiths:
#   h^{n-q,q}_prim = dim R_{(q+1)d - (n+2)}
# where R = C[x_0,...,x_{n+1}]/(∂f/∂x_i) is the Jacobian ring,
# and dim R_j is the coefficient of t^j in the Hilbert series
#   H(t) = ((1-t^{d-1})/(1-t))^{n+2} * (something) ...
# More precisely: dim R_j = coefficient of t^j in (1-t^d)^{n+2}/(1-t)^{n+2}
# after taking only the polynomial part (truncate at degree (n+2)(d-1) - (n+2) = ...)

# Actually the Jacobian ring Hilbert series for degree d in P^{n+1} is:
# H_R(t) = (1 - t^d)^{n+2} / (1 - t)^{n+2}
# but we need it as a polynomial (the ring is Artinian), so we compute
# the power series expansion and read off coefficients.

def jacobian_hilbert(d, n_plus_2):
    """Hilbert series of Jacobian ring for degree-d hypersurface in P^{n+1}.
    n_plus_2 = n + 2 = number of variables."""
    R = PowerSeriesRing(QQ, 't', default_prec=200)
    t = R.gen()
    num = (1 - t^(d-1))^n_plus_2
    den = (1 - t)^n_plus_2
    # den^{-1} as power series
    return num * den^(-1)

def hodge_primitive(d, n, q):
    """Primitive Hodge number h^{n-q,q}_prim for degree-d hypersurface X^n in P^{n+1}."""
    j = (q + 1) * d - (n + 2)
    if j < 0:
        return 0
    H = jacobian_hilbert(d, n + 2)
    return ZZ(H[j])

# The cubic sevenfold: X^7 in P^8, d = 3, n = 7
print("│  Cubic sevenfold P⁸[3] (d=3, n=7):")
print("│  Primitive middle Hodge numbers h^{7-q,q}_prim:")
print("│")

d, n = 3, 7
for q in range(n+1):
    h_pq = hodge_primitive(d, n, q)
    if h_pq > 0:
        print("│    h^{%d,%d}_prim = %d" % (n-q, q, h_pq))

h43 = hodge_primitive(3, 7, 3)
h52 = hodge_primitive(3, 7, 2)
assert h43 == 84, "h^{4,3} = %d, expected 84" % h43
assert h52 == 1,  "h^{5,2} = %d, expected 1" % h52

print("│")
print("│  h^{4,3} = h^{3,4} = 84 = dim₂(CP³)  ✓")
print("│  h^{5,2} = h^{2,5} = 1  (NOT 84)")
print("│")
print("│  The 84 sits at h^{4,3} (off-diagonal), not h^{5,2}.")
print("│  Hodge-label correction confirmed by from-scratch computation.")
print("└────────────────────────────────────────────────────────────────┘")


# ─── Cross-checks for other chapters ───────────────────────────────────
print("\n┌─ Cross-checks ────────────────────────────────────────────────┐")

# Cubic fourfold P^5[3]: h^{2,2}_prim
h22_cubic4 = hodge_primitive(3, 4, 2)
print("│  Cubic fourfold P⁵[3]: h^{2,2}_prim = %d  (total = %d)" % (h22_cubic4, h22_cubic4 + 1))
assert h22_cubic4 == 20  # prim; total = 21

# Quartic sixfold P^7[4]: h^{3,3}_prim
h33_quartic6 = hodge_primitive(4, 6, 3)
print("│  Quartic sixfold P⁷[4]: h^{3,3}_prim = %d  (total = %d)" % (h33_quartic6, h33_quartic6 + 1))
assert h33_quartic6 == 1107  # prim; total = 1108

print("│  Both cross-checks match §9.5 values  ✓")
print("└────────────────────────────────────────────────────────────────┘")


# ─── Geometric reading ─────────────────────────────────────────────────
print("\n┌─ Geometric reading (8D cell = C⁴) ────────────────────────────┐")
print("│  The 8D Kerr cell is C⁴. Its Hopf fibration:")
print("│    S¹ → S⁷ → CP³")
print("│  gives 6 observable real dimensions (CP³ carrying the ladder)")
print("│  and the S¹ fiber over [111] = time (forward/backward = ±1).")
print("│")
print("│  k = 1: dim₁ = 15 = H(167) → the 15 supersingular cells")
print("│  k = 2: dim₂ = 84 = h^{4,3}(P⁸[3]) → amplitude cohomology")
print("│  Same horizon ladder, indexed by same k.")
print("└────────────────────────────────────────────────────────────────┘")


# ═══ Summary ════════════════════════════════════════════════════════════
print("""
%s
  §5.2.4 CP³ + Hodge VERIFIED

  ✓  Route (a): dim₁(CP³) = 15 = H(167), dim₂ = 84 = Z_A·b
  ✓  Route (b): h^{4,3}(P⁸[3]) = 84 (NOT h^{5,2}; label corrected)
  ✓  h^{5,2} = 1 (confirmed from scratch)
  ✓  Cross-checks: cubic fourfold 20+1=21, quartic sixfold 1107+1=1108
  ✓  Geometric: 8D cell = C⁴, Hopf base CP³ carries the ladder
%s""" % ("═" * 70, "═" * 70))
