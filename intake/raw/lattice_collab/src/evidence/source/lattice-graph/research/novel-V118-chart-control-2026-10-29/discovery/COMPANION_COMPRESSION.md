# A fixed positive compression in the degree32 companion

29 October 2026. This is a bounded discovery from the project's recorded
subdimension operators. The finite algebra has Lean proofs; the identification
with actual complete-shell operators still has the V113 paper/external provenance.
It is not a signed-gate estimate or an RH proof.

## The tested mechanism and its failure

A candidate for coupling prime powers is to generate the p^k shell operators
from repeated p transport. That would let the original prime-power weights
be organized through a single local operator, rather than estimate unrelated
shells. The exact identity tested was

    T_p^2 - T_(p^2) = p^3 I,
    T_n = A_n/(240 n^16)

on the recorded invariant harmonic degree32 carrier. Here A_n is the original
homogeneous complete-shell sum; the factor n^16 converts degree32 to the sphere,
and 240 makes T_1=I on this invariant carrier. This T_n is NOT the
collision-normalized return D_n=B_n^2/L_n used in the actual gate.

The V113 five-dimensional block splits into cubic and quadratic parts. Let
A=A_2. On the two-dimensional companion the exact p=2 defect is

    T_2^2 - T_4 - 8I
      = (-9710208 A - 2046038969548800 I)/(240^2 2^32).

It is strictly negative on both companion eigenlines. On the cubic block it
vanishes. The complete recorded 5x5 matrix defect therefore has rank2. Exact
p=3,5,7 tests also give negative companion defects. No floating eigensolver
is needed for these statements: trace and determinant have the indicated
strict signs, and rational root intervals fix the real spectra.

The uncorrected recurrence fails in this recorded block. No full-shell theorem
is declared from the matrix calculation alone.

## The fixed positive mixture explaining the defect

Write alpha for either root of

    5 alpha^2 - 252384 alpha - 3246704640 = 0,

and beta_1,beta_2,beta_3 for the three roots of

    P(z)=z^3-139656 z^2-59208339456 z-1467625047588864.

The roots have the disjoint rational enclosures

    alpha_- in (-10627,-10626), alpha_+ in (61103,61104),
    beta_1 in (-165110,-165109),
    beta_2 in (-26809,-26808),
    beta_3 in (331573,331574).

Exact sign changes in these intervals exhaust the roots by the degrees. Define

    w_j(alpha) = [beta_j^2+(alpha-139656)beta_j
                  -48720 alpha-23037488640]/P'(beta_j).

All six weights are strictly positive. They obey the exact identities

    sum_j w_j = 1,
    sum_j w_j beta_j = alpha,
    sum_j w_j beta_j^2 = 90936 alpha+36170850816.

The exact rational interval enclosures are saved in companion_mixture.json.
For orientation only, their approximate values are

    alpha_-: (0.43025, 0.35857, 0.21118),
    alpha_+: (0.20696, 0.46787, 0.32517).

These are NOT empirically fitted coefficients. Rational quotient-ring trace
arithmetic verifies the three moments identically in alpha. Lagrange
interpolation supplies an independent universal Lean derivation conditional
on the explicitly stated Vieta data and distinct nodes.

V113 writes every recorded shell matrix using the same coefficient triple

    a_n=[q^n]Delta E4^6,
    b_n=[q^n]Delta^2 E4^3,
    c_n=[q^n]Delta^3.

For arbitrary real a,b,c set

    C_beta(a,b,c)=a+(beta-1416)b
                      +(-beta^2/72+2025 beta+478120448)c,
    F_alpha(a,b,c)=a+(alpha-1416)b+(762 alpha-24252480)c.

Then the new finite identity is

    F_alpha(a,b,c)=sum_j w_j(alpha) C_beta_j(a,b,c).       (1)

The same weights work for EVERY coefficient triple, hence every n if the
recorded all-shell identification is supplied. There is no p-dependent fit.
The source formulas and their all-n interpretation are inherited from V113;
the positive mixture and prime-power defect are the new bounded investigation.
No claim of literature-wide novelty is made.

Equation (1) exhibits the companion as a compression: V maps a scalar v to
(sqrt(w_1)v,sqrt(w_2)v,sqrt(w_3)v), so V*V=1 and
F_alpha=V*diag(C_beta_j)V. The isometric-compression interpretation is a paper
consequence of the proved finite weighted identities, not a new Lean operator
construction in this checkpoint.

If the three channels satisfy x_j^2-y_j=q, their mixture satisfies

    (sum_j w_j x_j)^2 - sum_j w_j y_j - q
      = -sum_(i<j) w_i w_j (x_i-x_j)^2.                (2)

Thus the failure of the recurrence measures the variance between three
retained channels. It is not an unexplained numerical residual. Identity (2)
is proved in Lean for arbitrary real channels and nonnegative weights.
The all-prime recurrence for the cubic channels remains the older modular
input; no such theorem is newly formalized here.

## What this changes, and what it does not

The two companion channels are not independent unknown scalar sequences in
this recorded block: they are fixed positive compressions of the three cubic
channels. Any valid bound for the cubic channels transfers to the companion
with no amplification. This is a concrete structural reduction and explains
why an exact multiplicative recurrence is too strong.

The finite weighted identity continues to hold with any signed arithmetic
coefficients, including the original Mangoldt/taper/cosine coefficients,
without changing their height or deleting prime powers. Lean proves this
commutation with finite sums. But the resulting channels contain extra
harmonic coefficients C_beta_j(a_n,b_n,c_n)/n^16. They are NOT the original
scalar gate G, and no upper bound on those signed channel sums is proved.
Bounding a mixture by equally unestimated channel sums does not close the
signed obligation.

This fixed degree32 carrier also cannot stand for the height-dependent
clock's growing angular degrees. The existing V111 ANGULAR_FRONT.md already
shows why a fixed angular truncation loses mass as height grows. A useful
continuation would need a geometrically identified positive compression over
the increasing angular range, together with an independent estimate of the
actual signed channel readout. Neither is inferred from this finite block.

## Proof and provenance ledger

- **Lean finite real-algebra results:** CompanionMixture.lean proves the
  Lagrange moments, equality (1) from Vieta/distinct-node data, strict positivity
  of the displayed weights on the stated intervals, variance identity (2),
  the exact negative p=2 scalar defect from the displayed quadratic equation,
  and finite signed-sum linearity/conditional convex upper bound. These are
  the exact claims of the source. No actual octavian shell is defined there.
- **Exact external checks:** companion_mixture.py uses only Python integers
  and fractions, independently expands the coefficient products through49,
  checks the saved 5x5 matrices, computes the rank2 defect, verifies exact
  quotient-ring interpolation, isolates roots by sign changes, certifies
  rational weight intervals, and records p=2,3,5,7 defects. Its source hashes
  bind the V113 matrices/note. It does not re-enumerate complete shells.
- **Paper/external inherited link:** V113 invariant/INVARIANT_BLOCK.md and
  invariant_exact.json identify the basis, complete shells, block split and
  all-shell coefficient formula. That bridge is NOT turned into Lean by
  checking the rational formulas here. The invariant-ring and harmonic-theta
  inputs remain where V113 explicitly places them.
- **Still open:** intended-object Lean bridge for the shell block, growing
  angular-degree compression, independent signed same-height upper estimate,
  and the exact implication from the stated growing-height gate to actual RH.

## Duplicate checks and failed candidates

Before computing, the search read V114 returns/WORD_STATE.md; V116
SIGNED_MECHANISM.md; V113 invariant/INVARIANT_BLOCK.md, SOURCE_KERNEL.md and
readout/NATURAL_READOUT.md; V110 SHELL_MOMENTS.md and clock-transport/TRANSPORT.md;
and searched local reports for prime-power, recurrence, companion, and Hecke.
The old 3+2 split and all-shell formulas were reused, not called new discoveries.
The old scalar prime-power/Adams-tower and recurrence screens were also found;
this test concerns the actual recorded angular operator block, not a revival
of those scalar methods. No web survey was used.

Rejected: exact second-order p^k transport recurrence on the full recorded
invariant block. Rejected as a conclusion: positive compression alone proves
cancellation. Retained: explicit fixed positive weights and the negative
variance correction as a bounded structural object with stated open links.

## Reproduction

From this directory:

    python3 companion_mixture.py
    sh check.sh

The second command uses the established Lean4.28 audit container and Mathlib,
with default limits and no proof admissions/custom axioms/native shortcuts.
The final lean-check.log lists the standard transitive axioms. Root supplies
independent review and fresh integrated validation before release.
