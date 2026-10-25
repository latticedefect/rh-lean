# Moving-prime reuse audit — 2026-09-06

## Finding

The source searches in this audit did not locate an older exact equivalent of
`movingPrimeSum_tendsto`, with the same `exp (w-R)`/`exp (w+R)` finite block,
the weight `exp (-log x/2) * F (w-log x)`, or its logarithmic substitution.
The moving modules supply the specialization needed by the current interface;
this audit does not claim an exhaustive search of every historical document.
They do, however, sit on several pre-existing general results.  The clean reuse
boundary is: retain the current PNT wrapper and Mathlib Abel/change-of-variable
applications; do not import or copy the older stand-alone StrongPNT Abel proof.

## Exact reused results

* `RiemannHypothesis/PNTCite.lean:46-51` proves
  `psi_div_self_tendsto_one` directly from the vendored
  `PrimeNumberTheoremAnd.Consequences.WeakPNT''`.
  `RHClose/PolyaPrimeNumberTheorem.lean:22-24` is an exact re-export with a
  local audited name.  This is deliberate duplication of interface, not proof.
* `RiemannHypothesis/PNTCite.lean:77-105` (continuing below line 105) derives
  `psi_sub_id_isBigO : (psi-id)=O(x/log(x)^2)` from
  `PrimeNumberTheoremAnd/MediumPNT.lean:3795-3797`, whose stronger bound is
  `O(x*exp(-c*(log x)^(1/10)))`.  The RHClose theorem at
  `PolyaPrimeNumberTheorem.lean:28-30` is again an exact re-export.
* `PrimeNumberTheoremAnd/Consequences.lean:85-112` contains the underlying
  weak PNT forms (`WeakPNT'`, `WeakPNT''`).  It has no moving weighted finite
  interval corollary.
* `Mathlib.NumberTheory.AbelSummation.sum_mul_eq_sub_sub_integral_mul` is the
  exact general real interval supplier used at `RHClose/PolyaPrimeAbel.lean:50-58`.
  The code at `PolyaPrimeAbel.lean:69-101` adds the specialized integration
  by parts which changes the main density from `psi` to `t` and yields the
  `(psi(t)-t)` discrepancy.
* `PrimeNumberTheoremAnd/MellinCalculus.lean:215-226` and `:229-250` contain
  complex-valued integration-by-parts helpers on `Ioi 0`, including a compact
  support variant.  They are adjacent infrastructure, but not replacements:
  their domains, codomain, boundary formulation, and conclusion differ from
  the finite real `Ioc a b` discrepancy needed here.
* The logarithmic substitution in `RHClose/PolyaMovingIntegral.lean:20-96`
  correctly reuses Mathlib's
  `intervalIntegral.integral_comp_mul_deriv'`; searches found no project theorem
  with `w-log x` and endpoints `exp(w±R)`.  Its two corollaries at `:98-117`
  are thin specializations and should remain so.
* The support, endpoint, derivative, and global `ContDiff` package in
  `RHClose/PolyaMovingWeight.lean:28-186` has no exact older equivalent.  It
  uses standard support and calculus APIs and is the adapter needed to feed the
  generic Abel theorem.

## Similar older material that should not replace the current bridge

* `refs/strongpnt/StrongPNT/PNT3_RiemannZeta.lean:919-1016` proves a custom
  complex Abel formula for a shifted `Finset.range N`, over `[1,N]`.  It is
  substantially longer and less general than the Mathlib Abel theorem already
  used by `PolyaPrimeAbel`; adapting it would reintroduce indexing, coercion,
  and endpoint work without producing the two-endpoint `Ioc floor a floor b`
  statement.
* `PrimeNumberTheoremAnd/Wiener.lean:591-610` provides purely discrete
  `summation_by_parts` identities.  These are useful ancestors, but lack the
  continuous derivative integral and the Chebyshev `psi` bridge.
* `RiemannHypothesis/CombFloor.lean:23-145` and
  `RiemannHypothesis/CombBound.lean:317-369` use Abel summation plus a coarse
  Chebyshev upper bound for fixed initial segments.  They prove ceilings, not a
  moving compact-profile asymptotic, and cannot supply the required limit.
* `RiemannHypothesis/RouteBridges.lean:209-331` and
  `PoleCombDominance.lean:24-66` use the already-proved limits for
  `sum Lambda(n)/n` and `psi(x)/x`.  Their weights and initial segments are
  different, so neither implies the new moving-window result.
* `RHProof/ZeroFreeRegion.lean:54-64`, `RHProof/OS3.lean:48-97`, and related
  older RHProof files expose von Mangoldt positivity, L-series summability, and
  monotonicity of psi.  They contain no quantitative moving Abel estimate.

## Version and import assessment

The archived `refs/strongpnt` checkout declares Lean **4.21.0**, while the
active project declares Lean **4.28.0**.  Both manifests point to Mathlib commit
`8f9d9cff6bd728b17a24e163c9402775d9e6a365` (`v4.28.0`), so the archived
toolchain declaration is internally stale.  Its source should not be imported
as a second package.  The active vendored `PrimeNumberTheoremAnd` sources are
already ported and compiled in the current environment; they are the correct
dependency.

## Recommendation

Keep `PolyaPrimeNumberTheorem` as a small audited re-export, and keep
`PolyaPrimeAbel`, `PolyaMovingWeight`, `PolyaMovingIntegral`, and
`PolyaMovingPrime` as the missing adapters/specialization.  Add comments or
module documentation pointing to the exact suppliers above, but do not replace
the current code with the archived `lem_abelSummation` or Wiener identities.
If API consolidation is desired later, the only worthwhile extraction is a
general two-endpoint theorem combining Mathlib Abel summation with subtraction
of the identity density; `primeAbelDiscrepancy_eq` already effectively is that
theorem.  Re-exporting it from a neutral arithmetic namespace would reduce the
appearance of Pólya-specific reinvention without changing the proof.

