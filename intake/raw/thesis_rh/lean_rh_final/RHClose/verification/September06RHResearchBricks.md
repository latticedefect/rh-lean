# RH research bricks outside the current Pólya line — source audit, 2026-09-06

## Scope and status convention

This is a bounded, read-only inventory of eight complementary RH construction chains in
`thesis_final/16_riemann_hypothesis`, `thesis_final/14_number_theory`, and
`thesis_final/experiments/sage/ch14_number_theory`.  No Lean, Sage, build, or numerical job was
run for this audit.  “Proved” below means that the theorem statement and proof body were inspected
in the cited source; it was freshly checked only where an existing verification receipt is cited.
This pass did not newly certify any declaration.  “Receipt” means a saved external computation or
verification record.  None of the chains below proves RH.  Current source is primary; the old
`proof.md` records the journey and is used only to identify the historical status of old modules.
Later correction ledgers are used in preference to optimistic prose in older scripts.

Path convention: `RHROOT` means `thesis_final/16_riemann_hypothesis`, `LEAN` means
`RHROOT/lean_rh_final`, `OLD` means `thesis_final/14_number_theory`, and `EXP` means
`thesis_final/experiments/sage/ch14_number_theory`.  Every source below is relative to one of
these declared roots.

## 1. Finite stability bands and width induction

**Reusable exact brick.**  `RiemannHypothesis/WidthInduction.lean:60-72` defines
`WidthInduction.StabilityAt` and the exact `WidthInduction.StepCondition`: flank nonnegativity
plus a Cauchy–Schwarz inequality for the Weil bilinear cross term.  The ladder engine is already
proved: `stabilityAt_rung` at `:110-121`, `stabilityHypothesis_of_base_and_step` at `:133-142`,
`rh_of_base_and_step` at `:144-149`, and `rh_of_certificate_and_step` at `:151-156`.
`RiemannHypothesis/TheClose.lean:103-108` supplies a genuinely unconditional small stability
band, while `:117-133` packages the sole infinite residual as `TheClose.StepClosure` and proves
`stability_of_step_closure`.

**Finite certificate layer.**  `RiemannHypothesis/BandKernel.lean:224-253` gives
`stability_band_299` and `rh_of_band_299_and_step`, but the displayed theorem still assumes the
45-by-45 block inequality `hM` and two numerical bounds `hδ`, `hS`.  The external band ledger
`RHROOT/stability_band_1_to_299.md:18-28,161-167,190-225` records certified finite computations and
their non-kernel status.  The newer correction in `RHClose/PROOF-PATH.md:256-272` matters:
the saved `(299,45,45)` receipt has an `N=64` run with `all_hypotheses = False`; only `N=160`
certifies.  The active Lean theorem is therefore conditional on `hM,hδ,hS`; it is not a
kernel-checked `(1,2.99]` band merely because a receipt exists.

**Exact unresolved joint.**  Supply `StepCondition (rung x0 c n) (rung x0 c (n+1))` for every
rung.  The cross term is between two pieces at the same larger width, and invoking Weil
positivity/Cauchy–Schwarz to prove it would be circular.  This is the most direct existing
finite-to-all-window skeleton, but the all-rung supplier is the theorem, not an implementation
detail.

## 2. Signed Born–Krein and resolvent tower

**Reusable arithmetic brick.**  `notes/W3_per_level_fluctuation_2026-09-02.md:21-43` fixes the
windowed Hecke operator `Z`, signed involution `J = sgn(S2)`, and the unsigned/signed quadratic
forms.  The exact Hecke product rule is recorded at `:33-43`.  The Gross/Eichler trace split at
`:45-70` yields

`Tr(Z^2)(p) = (p-1) S_sq/24 + S_B - C(p)`

and hence the corrected `Q_E` formula.  Lines `:65-70` explicitly record and repair an earlier
factor-of-two error.  The saved run `sage/_out/279.stdout.txt` reports the exact Hecke gate,
direct trace reconstruction to roughly `4.5e-13`, and the first-moment check; the note indexes
these receipts at `:175-208`.

**Current exact resolvent suppliers and correction.**
`RiemannHypothesis/SignResolvent.lean:127-155` proves
`SignResolvent.trace_signOp_comp_eq_resolvent_integral` for any real finite-dimensional linear
operator `T` with `T.IsSymmetric`, an explicit `Module.finrank = n` identification, every
eigenvalue nonzero, and any linear map `A`.  It identifies the signed trace with the
`(2/pi)` resolvent integral.  `SignResolvent.Q5_trace_eq_resolvent` at `:158-166` specializes it
to a `BrandtLevel`, `T_2`, and `A = Zmat^2`; its only extra mathematical hypothesis is that all
eigenvalues of the symmetric `T_2` are nonzero.  Separately,
`RHClose/SquareWaveConvergence.lean:406-430` proves
`SquareWaveConvergence.signSeriesOp_tendsto_specOp_sgnR`: for symmetric finite-dimensional `T`,
positive spectral radius `r`, nonzero eigenvalues, and the bound `|eigenvalue_i| <= r`, the
truncated Chebyshev sign operators converge strongly to `specOp ... sgnR`.  Its proof uses the
proved square-wave convergence and does not depend on the old scaffold axiom.

The research note `W3_per_level_fluctuation_2026-09-02.md:108-120` explains how each fixed
resolvent moment can be reduced through the finite Hecke/class-number dictionary.  This useful
algebra does not make the saved `240` experiment an all-pass certificate:
`sage/_out/240_crux_resolvent_bridge.json` records a large tail-truncation error for H240a and a
near-zero-eigenvalue failure for H240c.  The W3 verdict at `:238-278` likewise says the signed
values are nonmonotone and raw quadrature is delicate.  The current Lean theorems establish the
finite spectral/resolvent identities; the experiment does not establish the tower limit.

**Exact unresolved joint.**  A fixed finite moment truncation has only a constant plus `O(1/p)`
level asymptotic and cannot generate the missing pole/digamma terms (`W3...md:90-127`).  A full,
uniformly controlled infinite resolvent expansion together with a separate archimedean/weight
carrier would be new mathematics.  The finite level-aspect tower by itself is not a supplier of
the Weil form.

## 3. Pair correlation, Bessel positivity, and the entropy collision target

**Reusable exact brick.**  `RiemannHypothesis/PairCorrelationFinite.lean:117-174` defines the
finite conjugation-invariant zero-cloud sums and proves the finite Montgomery-style inequality.
`RiemannHypothesis/PairCorrelationBessel.lean:93-156` provides the general Gram/Bessel inequality;
the specialized finite theorem `PairCorrelationKey.tensor_bessel`, the unconditional
`PairCorrelationKey.keyProposition_holds`, and `simpleReal_ge` occur at `:1044-1067`.  The header
of `PairCorrelationFinite.lean:72-93` correctly limits the result to an arbitrary finite
conjugation-invariant multiset; it does not manufacture the zeta-zero truncation.

**Current target.**  `RHClose/ENTROPY-COLLISION-TARGET-2026-09-06.md:175-214` turns the desired
positive-time no-collision statement into a precise zero-spacing condition.  Lines `:216-243`
give the proposed transfer shape
`B_N,J(t) <= A_J R_G(T-t) + b_J`; `:245-291` list the mirror, tail, and boundary terms and warn
that the known Rodgers–Tao implication points in the wrong direction for an RH proof.

**Exact unresolved joint.**  Construct the actual finite multiset from all zeros up to height
`T`, prove the required pair-sum asymptotic/local lower weights, and control the boundary and
mirror errors uniformly.  Bessel positivity is a real reusable theorem, but substituting an
abstract finite cloud for the zeta zeros is the missing analytic transfer.

## 4. de Bruijn–Newman flow and the finite-product budget

**Reusable exact brick.**  `RHClose/DeBruijnStrip.lean:842-855` proves `deBruijn_strip` on the
project's approximation class.  For the project normalization it proves
`realRootedApprox_H_eighth`, `lambda_le_eighth`, and `deBruijnLargeTime_sharp` at `:902-925`, and
packages the remaining door as `rh_of_lambda_nonpos''` at `:932-934`.  The normalization
correction is essential: `RHClose/PROOF-PATH.md:289-294` explains that the kernel uses the KKL
`e^(2u)` convention, so the sharp threshold is `1/8` and Rodgers–Tao time is four times this
time variable.

**Newest finite-product component.**  `RHClose/PROOF-PATH.md:625-647` records the 2026-09-06
reduction: `BudgetRootReality`, `BudgetPositiveRoot`, and `BudgetReduction` construct the
sign-adjusted polynomial `g`, locate its roots, and preserve the logarithmic-derivative budget.
`RHClose/BudgetProductLimit.lean:31-114` contains the product convergence layer, and
`RHClose/BudgetTransformLimit.lean:139,209,278` contains transform-limit interfaces.  This is a
substantial proof of the finite algebraic step.  It does not discharge the original theorem:
`RHClose/DeBruijnBudget.lean:485-520` still has `sorry` in `deBruijn_budget_poly` and
`deBruijn_budget_prod`.

**Receipt and exact unresolved joint.**  The older experiment
`experiments/sage/ch14_number_theory/095_criticality_debruijn_frame.sage:81-128,252-293` checks a
finite zero-flow velocity rail and records its convention repair; `_out/095_criticality_frame.json`
reports relative errors around `7e-6` to `2e-5` for the first tested velocities.  The remaining
joint is the degree-uniform initial strip plus factorization/normalization and locally uniform
transform assembly (`PROOF-PATH.md:636-640`).  Reality back to `t=0`, or equivalently the needed
nonpositive threshold, remains RH-strength; the proved forward flow must not be presented as
that backward conclusion.

## 5. Lee–Yang finite systems and corrected Xi doors

**Reusable exact brick.**  The older project proves the two-spin case in
`14_number_theory/rh_proof/lean/RHProof/LeeYangProof.lean:214-253` (`lee_yang_two_spins`,
`lee_yang_circle_two_spins`).  Its generic theorem is an axiom in
`RHProof/LeeYang.lean:97`, and the old bridge is axiomatized in `RHProof/SchurClosure.lean:207-215`;
the contemporaneous ledger `14_number_theory/rh_proof/proof.md:135-161,1808-1828` admits this.
Finite Brandt experiments in `14_number_theory/README.md:12240-12263,12328-12350` report all
tested roots on the circle (30/30 in one run, 746/746 across the larger sweep), but these are
measurements.

**Corrected current door.**  `RHClose/LeeYangDoor.lean:135-185` proves real zero parameter for
the weighted centered fugacity approximants under positive temperature, positive weights, and
ferromagnetic symmetric couplings.  `LeeYangRepresentationWeighted` and
`rh_of_leeYangRepresentationWeighted` are at `:224-258`; the centered diagonal version is at
`:301-320`.  `RHClose/TypedDoorUnsatisfiable.lean:535-663` proves the old typed, uncentered door
cannot be satisfied, so it is not a viable target.

**Exact unresolved joint.**  Construct a sequence of weighted or centered ferromagnetic systems
whose entire functions converge locally uniformly to `Xi_line`.  The zero-location theorem is
proved once such a representation exists; neither finite circle data nor the old uncentered
encoding supplies that representation.

## 6. Hankel moment tower and its exact obstruction

**Reusable exact brick.**  `RHClose/HankelTower.lean:86-89,234-305` defines the Pólya moments and
Hankel matrices and develops the PSD/real-root machinery, including the conditional
`rh_of_hankel_converges`.  `RHClose/HankelGrowth.lean:29-107` proves an exponential moment lower
bound and unbounded eigenvalues, correcting the early bounded-spectrum intuition.

**Definitive correction.**  `RHClose/HankelConvergenceObstruction.lean:24-53` proves every root
of the raw Hankel characteristic polynomial is real and nonnegative, then proves
`no_hankel_convergence` for every complex scalar normalization.  The accepted audit
`RHClose/HANKEL-CONVERGENCE-AUDIT-2026-09-06.md:1-17,19-48,61-63` states the scope precisely:
the raw characteristic-polynomial candidate is dead, while shifted, symmetrized, or orthogonal
polynomial constructions are not ruled out.

**Exact unresolved joint.**  Reuse PSD/nesting only after defining a different spectral
polynomial with two-sided zero geometry and proving its local-uniform limit.  More scalar
renormalization of the raw Hankel characteristic polynomial cannot work.

## 7. Connes minimizer and Hurwitz zeros-of-limits

**Reusable exact brick.**  `RiemannHypothesis/HurwitzZeros.lean:7-26` records the corpus search
and proves the missing zeros-of-limits theorem internally; `hurwitzOnLine_holds` is the named
`ConnesChainA.HurwitzOnLine` theorem at `:206-211`.  Thus the last analytic passage from locally
uniform approximants with real zeros to a real-zero limit is already available.

**Object dictionary and measurement.**  `notes/W4_minimizer_xi_rate_2026-09-02.md:14-49`
identifies the precise hypothesis: locally uniform convergence of transforms of the *actual*
minimizers `theta_lambda`, not merely the prolate comparison objects `k_lambda`.  Lines `:52-69`
give the proposed object dictionary without using RH, while `:96-111` derives the norm/Cauchy–
Schwarz transfer requirement.  The bounded run at `:125-188` timed out after `x=3`; it found no
nonreal zero there but did not test the intended sequence.  The status table at `:235-252`
correctly calls Hurwitz theorem-grade and the object correspondence/convergence conjectural.

**Exact unresolved joint.**  Prove Connes' missing `theta_lambda ~ k_lambda` estimate strongly
enough on complex rectangles to imply the locally uniform transform convergence required by
`HurwitzOnLine`.  An `L2` overlap or a single-level zero plot is not that estimate.  This route
has a finished final analytic bridge, but the minimizer-to-prolate transfer is load-bearing.

## 8. Arithmetic per-term dictionaries, and the failed form dictionary

**Reusable exact low-order brick.**  `sage/203_comb_from_class_numbers.sage:1-13,45-79`
reconstructs `sigma_1(n)` and then `Lambda(n)` from a finite Hurwitz class-number table for
`n <= 5`; `_out/203_comb_from_class_numbers.json` records the exact gates.  The formal counterpart
`lean_rh_final/ClassicalRH/Confluence/ClassNumberComb.lean:31-107` contains the finite Hurwitz
table, five Kronecker–Hurwitz instances, and `H_zero_eq_zeta_neg_one`.  These are exact finite
identities, not an all-discriminant theory.

**Correction from the direct form experiments.**  `14_number_theory/README.md:6689-6757`
preserves the useful finite square/product-moment observations from experiment 093b.  Its later
094 correction at `:6759-6795` supersedes the optimistic prose in the script: the soft/generic
ratio is nonmonotone, correlation is only `0.7168`, relative Frobenius residual is `0.6973`, and
the bottom spectra differ by orders of magnitude.  The raw receipt
`experiments/sage/ch14_number_theory/_out/094_form_dictionary.txt:5-25` shows those numbers.
Lines `:27-31` of that old receipt still print “corr -> 1”; that interpretation is contradicted
by its own data and the later README correction.

**Exact point-sampling obstruction.**  The current Brandt coefficient map samples `g(log m)`.
`RHClose/PointSampleTransferObstruction.lean:81-115` constructs a genuine window on which every
such coefficient and every `Q5` vanish, while `:125-193` proves the autocorrelation at `log 2`
and `primeComb 4` are positive and proves `primeComb_four_not_factor_through_cCoef`.
`not_tendsto_Q5_add_archPoleSide` at `:209-229` rules out repairing the displayed arch/pole side
with the current raw point-sampled `Q5` along any level sequence.

**Exact unresolved joint.**  Replace the coefficient map with an autocorrelation- or genuinely
Fourier-sampled arithmetic object and prove the archimedean part and limiting identity.  The
class-number identities are reusable teeth, and the Hecke form squares are reusable finite
objects; the 094 experiment and the formal bump theorem rule out identifying their current
point-sampled assembly with the Weil form.

## Ranked reuse conclusions (research judgment)

The ordering below is an assessment of which existing components appear most reusable.  It is
not a demonstrated ordering of proof paths or evidence that the first route is closest to RH.

1. **Width induction is the cleanest global chassis.**  Its next theorem is exactly an
   unconditional supplier for `WidthInduction.StepCondition`, especially its cross term.  A
   finite head certificate alone does not address this.
2. **The de Bruijn budget has the deepest completed alternate algebra.**  Reuse the finite
   reduction and transform infrastructure; the next honest joint is the uniform
   factorization/initial-strip/limit theorem, not another forward-flow calculation.
3. **Pair-correlation Bessel positivity is ready for arithmetic input.**  The next useful result
   is a proved finite-height zeta-zero truncation estimate with mirror and boundary errors.
4. **The Connes route already has its Hurwitz endpoint.**  The minimizer-to-prolate locally
   uniform transform estimate is the singular missing supplier.
5. **The class-number/Hecke dictionaries should be reused only after changing the sampling
   interface.**  The current point-sample `Q5` and the naive 094 form compression have explicit
   counterevidence; a new autocorrelation/Fourier coefficient construction is falsifiable and
   genuinely different.
6. **Lee–Yang remains a representation problem.**  Weighted and centered zero-location lemmas
   are available, but a convergent Xi approximant family has not been built.
7. **Raw Hankel convergence should be retired.**  Preserve the PSD/moment estimates for a
   transformed construction; `no_hankel_convergence` settles the raw scalar-normalized proposal.

The exact common bottleneck across these chains is not a lack of finite positivity.  It is a
uniform transfer from the arithmetic/finite object to the analytic object whose positivity or
zero geometry is equivalent to RH.  The corpus contains several strong endpoints and finite
certificates, but no existing source supplies that transfer without an explicit hypothesis.
