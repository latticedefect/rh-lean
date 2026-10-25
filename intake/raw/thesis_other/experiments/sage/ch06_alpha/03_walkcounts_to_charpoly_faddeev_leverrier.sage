#!/usr/bin/env sage
# =============================================================================
# 03 -- Walk counts -> charpoly -> determinant, the Faddeev-LeVerrier / Newton way
# =============================================================================
#
# WHY THIS SCRIPT EXISTS (framework + Lean context, non-compressed)
# -----------------------------------------------------------------
# The framework's alpha^-1 is NOT computed from a determinant. It is the fixed
# point of a Banach contraction (see fresh_derivation/30/68_alpha_full_precision.sage
# and 44_..._T1_T5_selection.sage Part C):
#
#       beta  <-  137  +  Tr[ B (beta I - B)^-1 ]  +  delta
#
# The only linear-algebra primitive there is the RESOLVENT  (beta I - B)^-1,
# iterated to a fixed point. And the resolvent TRACE is the walk-count generating
# function -- for beta above the spectral radius (here beta ~ 137 >> rho(B) <= 3):
#
#       Tr[ B (beta I - B)^-1 ]  =  sum_{k>=1}  Tr(B^k) / beta^k
#                               =  sum_{k>=1}  p_k / beta^k        (p_k = walk counts)
#
# So the framework's actual primitive is the sequence of CLOSED-WALK COUNTS
# p_k = Tr(B^k). Those are matrix products + a trace -- which Lean's `native_decide`
# evaluates happily on the real 15x15 integer matrix (BrandtMatrix167.lean already
# proves p_1..p_6). The PERMUTATION-SUM determinant Matrix.det (Fin 15) is what
# overflows native_decide's interpreter (15! ~ 1.3e12 terms).
#
# This script verifies the bridge that lets Lean reach the determinant + the full
# characteristic polynomial WITHOUT the permutation sum, using only the walk counts:
#
#   Newton's identities (a.k.a. the Faddeev-LeVerrier recursion):
#       e_0 = 1
#       e_k = (1/k) * sum_{i=1..k} (-1)^(i-1) e_{k-i} p_i        (k = 1..n)
#   give the elementary symmetric polynomials e_k of the eigenvalues from the
#   power sums p_k = Tr(B^k). Then:
#       charpoly(B)(T) = sum_{k=0..n} (-1)^k e_k T^(n-k)
#       det(B)         = e_n          (= product of eigenvalues)
#       Tr(B)          = e_1
#   Every step is +,-,*, and division-by-k that is guaranteed exact (e_k are
#   integers for an integer matrix). So the Lean port is: native_decide the p_k
#   (matrix products, fine), then run the Newton recursion in Lean (integer/rational
#   arithmetic, also native_decide-friendly) -- never the permutation sum.
#
# WHAT WE PIN HERE (targets for the Lean native_decide goals)
#   (A) B_2(167): dimension, p_k = Tr(B^k) for k = 1..15, the Newton-derived e_k,
#       the charpoly coefficients, det, and a cross-check that Newton-from-walk-counts
#       reproduces Sage's own .charpoly()/.det() EXACTLY. Also the (T-3)(T^2+T-1)Q_b
#       factorization (Eisenstein photon x golden orbit-a x deg-12 orbit-b matter).
#   (B) B_2(197) and B_2(349): dimensions + dets (the PMNS ratio det B(349)/det B(197),
#       Chapter 7/8), to know whether those dets are reachable by the same route and at
#       what matrix size native_decide would have to multiply.
#
# Tier: this is COMPUTATION-grade (it tells Lean the right target integers and proves
# the Newton bridge holds for these matrices). The THEOREM-grade upgrade -- proving the
# Lean function `detFL = Matrix.det` for all matrices -- is a separate Newton-identities
# formalization, noted in the Lean docstring as the open bridge.
# =============================================================================
from sage.all import *

def newton_to_elem(p, n):
    """Elementary symmetric e_1..e_n from power sums p_1..p_n via Newton's identities.
       p is 1-indexed: p[k] = Tr(B^k). Returns e 0-indexed list e[0..n], e[0]=1.
       Uses exact rational arithmetic; asserts each e_k is an integer (it is, for an
       integer matrix's charpoly)."""
    e = [QQ(0)] * (n + 1)
    e[0] = QQ(1)
    for k in range(1, n + 1):
        s = QQ(0)
        for i in range(1, k + 1):
            s += (-1) ** (i - 1) * e[k - i] * p[i]
        e[k] = s / k
        assert e[k].is_integer(), "e_%d not integer: %s" % (k, e[k])
    return [ZZ(x) for x in e]

def charpoly_from_elem(e, n):
    """charpoly(T) = sum_{k=0..n} (-1)^k e_k T^(n-k), as a coefficient list low..high."""
    R = PolynomialRing(ZZ, 'T'); T = R.gen()
    poly = sum((-1) ** k * e[k] * T ** (n - k) for k in range(n + 1))
    return poly

print("=" * 74)
print(" PART A -- B_2(167): walk counts -> charpoly/det via Newton (Faddeev-LeVerrier)")
print("=" * 74)
B = BrandtModule(167).hecke_matrix(2)
n = B.nrows()
print("  dimension n =", n, " (Fin %d in Lean)" % n)

# (A1) the walk counts p_k = Tr(B^k), k = 1..n -- the framework's resolvent primitive
p = [None] + [ZZ((B ** k).trace()) for k in range(1, n + 1)]
print("\n  walk counts p_k = Tr(B^k), k=1..%d  (the Banach/resolvent series coefficients):" % n)
for k in range(1, n + 1):
    print("    p_%2d = %s" % (k, p[k]))

# (A2) Newton's identities: power sums -> elementary symmetric e_k
e = newton_to_elem(p, n)
print("\n  Newton-derived elementary symmetric e_k (e_0..e_%d):" % n)
print("    ", e)

# (A3) charpoly from e_k, and det = e_n; cross-check against Sage's own routines
cp_newton = charpoly_from_elem(e, n)
cp_sage = B.charpoly()                         # Sage's built-in (NOT a permutation sum; LinBox)
det_newton = e[n]
det_sage = ZZ(B.det())
print("\n  det B_2(167):")
print("    e_n (Newton from walk counts) =", det_newton)
print("    Sage B.det()                  =", det_sage)
print("    MATCH:", det_newton == det_sage)
print("  Tr B_2(167):")
print("    e_1 (Newton)                  =", e[1], "   Sage trace =", ZZ(B.trace()),
      "  MATCH:", e[1] == ZZ(B.trace()))
print("  charpoly:")
print("    Newton charpoly == Sage charpoly:", cp_newton == cp_sage.change_ring(ZZ))
print("    coeffs (low..high)            =", cp_newton.list())

# (A4) the (T-3)(T^2+T-1)Q_b factorization -- Eisenstein photon x golden orbit-a x orbit-b
print("\n  charpoly factorization (framework's three sectors):")
for f, m in cp_sage.factor():
    print("    factor deg %2d (mult %d): %s" % (f.degree(), m, f))

# (A5) full Lean target block: the p_k to native_decide, and the e_k/det/coeffs to check
print("\n  --- LEAN TARGETS (Part A) ---")
print("  p (1..15):", [int(p[k]) for k in range(1, n + 1)])
print("  e (0..15):", [int(x) for x in e])
print("  charpoly coeffs low..high:", [int(c) for c in cp_newton.list()])
print("  det = e_15 =", int(det_newton))

print("\n" + "=" * 74)
print(" PART B -- B_2(197) and B_2(349): dimensions + dets (PMNS ratio)")
print("=" * 74)
for pp in (197, 349):
    Bp = BrandtModule(pp).hecke_matrix(2)
    np_ = Bp.nrows()
    pk = [None] + [ZZ((Bp ** k).trace()) for k in range(1, np_ + 1)]
    ek = newton_to_elem(pk, np_)
    det_n = ek[np_]; det_s = ZZ(Bp.det())
    print("  B_2(%d): dim n = %d (Fin %d), det (Newton) = %s, det (Sage) = %s, MATCH = %s"
          % (pp, np_, np_, det_n, det_s, det_n == det_s))

# the PMNS ratio the framework cites (Chapter 7/8): see which dets feed it
B197 = BrandtModule(197).hecke_matrix(2); B349 = BrandtModule(349).hecke_matrix(2)
d197 = ZZ(B197.det()); d349 = ZZ(B349.det())
print("\n  det B_2(197) =", d197, "  det B_2(349) =", d349)
if d197 != 0:
    print("  ratio det B_2(349)/det B_2(197) =", QQ(d349) / QQ(d197),
          "  (=", (QQ(d349) / QQ(d197)).n(digits=10), ")")
print("\n  NOTE: dims are %d and %d -- native_decide multiplies %dx%d / %dx%d integer"
      % (B197.nrows(), B349.nrows(), B197.nrows(), B197.nrows(), B349.nrows(), B349.nrows()))
print("  matrices that many times; the Newton recursion then runs in pure integer arith.")
print("\n03 done.")
