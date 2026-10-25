/-
Copyright (c) 2026 the Brandt-FCC-Kerr framework authors.
Released under Apache 2.0 license.
-/
import RiemannHypothesis.DigammaQuarter
import RHClose.GroundEnergyFloor
import RHClose.CombTelescope
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# `RHClose.ArchKernelZeroBound` — the UPPER bound on `k(0)`, and three floors made unconditional

**REBUILD RULE (verbatim, binds this file).** SEARCH SPHERE PACKING FIRST — the vendored
Sphere-Packing-Lean corpus (and Mathlib under it) almost always already contains or has
REDUCED what you are about to build. Before any build, derivation, or agent dispatch:
(1) search the corpus under MATHEMATICAL names (not our project names — the nomenclature
differs); (2) name the corpus file whose reduction the work stands on; (3) if no file can be
named, the search has not happened — stop and search. Absence claims require an exhaustive
SHOWN search (terms listed). THE THIRD CORPUS: our own sibling namespaces — `ClassicalRH/`
(incl. `Confluence/`), `RiemannHypothesis/`, `PrimeNumberTheoremAnd/` under `lean_rh_final` —
are corpora under the SAME rule. Every search sweeps them; every absence claim covers them.

## The search actually run for this file (terms shown)

`grep -rn "archKernel 0 ≤|archKernel 0 <|archKernel_zero_lt|archKernel_zero_le|archKernel_0_lt|
archKernel_0_le" RHClose/ RiemannHypothesis/ ClassicalRH/ PrimeNumberTheoremAnd/ SpherePacking/`
returns, across all four sibling corpora, exactly: `ArchKernel.lean:1007`
(`archKernel_neg_at_zero : archKernel 0 < 0`, qualitative — no numeral),
`TheSwing.lean:306` / `BandKernel.lean:198` / `FiniteCertificate.lean:273` (all the *monotonicity*
direction `archKernel 0 ≤ archKernel τ`), `LevyFloor.lean:165-171` (`comb_discarding_cap`, which
*consumes* an upper bound on `k(0)`), and the three sites that carry the bound as a NAMED
HYPOTHESIS — `GroundEnergyFloor.lean:412`, `CombTelescope.lean:417,602,675`. So a numeric UPPER
bound on `archKernel 0` is genuinely absent from the tree: what exists is the LOWER side
(`ArchKernel45.archKernel_zero_gt : -5.48 < archKernel 0`, and `BandKernel`'s cruder `-7`).
The two directions are not interchangeable — the floors need the upper one.

Mathlib sweep under mathematical names: `Real.eulerMascheroniConstant` bounds live in
`Mathlib/NumberTheory/Harmonic/EulerMascheroni.lean`, which exports exactly
`one_half_lt_eulerMascheroniConstant` (`γ > 1/2`) and `eulerMascheroniConstant_lt_two_thirds`,
**but also** the sequence bound `eulerMascheroniSeq_lt_eulerMascheroniConstant (n) :
harmonic n - log (n+1) < γ` for EVERY `n` — a certified-remainder lower bound of arbitrary
quality, used below at `n = 63` (where `log 64 = 6 log 2` is Mathlib-numeric) to get
`γ > 0.5693`, far past the exported `1/2`. `log π` from below: no `Real.log_pi_gt_*` exists in
Mathlib (searched `log_three`, `log_pi`, `pi_gt_d*`, `log_two_gt_d9`); it is built here as the
mirror of `ArchKernel45.log_pi_lt` from `Real.one_sub_inv_le_log_of_pos`
(`Mathlib/Analysis/SpecialFunctions/Log/Basic.lean:299`), sharpened by taking two square roots.

Corpus files this file STANDS ON, none reproved:

* `RiemannHypothesis/DigammaQuarter.lean:287` — `archKernel_zero_closed`, the exact closed form
  `k(0) = −γ − π/2 − 3 log 2 − log π` (Gauss's digamma theorem at `¼`, via
  `ArchKernelZetaResidue.archKernel_zero_shares_eulerMascheroni_of_digamma_quarter`). This file
  adds NO new analysis of `archKernel`; it only bounds the four constants of that identity.
* `RHClose/ArchKernel45.lean:112-135` — `log_pi_lt` / `archKernel_zero_gt`, the template. This
  file is its mirror image: same closed form, opposite direction, hence lower bounds on all four
  constants where that file used upper bounds.
* `RHClose/GroundEnergyFloor.lean:412` — `logSquareFloor_neg` (hypothesis `k(0) ≤ −2`).
* `RHClose/CombTelescope.lean:601,674` — `fullRecoveryFloor_neg`, `halfMassFloor_neg`
  (hypothesis `k(0) ≤ −4`).
* Mathlib: `Real.eulerMascheroniSeq_lt_eulerMascheroniConstant`, `Real.log_two_lt_d9`,
  `Real.log_two_gt_d9`, `Real.pi_gt_d20`, `Real.exp_one_lt_d9`, `Real.one_sub_inv_le_log_of_pos`,
  `Real.log_sqrt`, `Real.log_pow`, `harmonic`/`harmonic_succ`.

## What is proved

* `log_pi_gt` — `1.1421 < log π` (true value `1.14472988…`). Mirror of `ArchKernel45.log_pi_lt`:
  from `1 − x⁻¹ ≤ log x` at `x = (π/e)^{1/4}`, i.e. `log π ≥ 1 + 4(1 − (π/e)^{−1/4})`. Two square
  roots are taken because the tangent-line bound is sharp only near `1`; at `x = π/e` directly it
  gives only `1.1347`, at `√(π/e)` `1.1395`, at `(π/e)^{1/4}` `1.1421`.
* `eulerMascheroni_gt` — `0.5693 < γ` (true value `0.5772156649…`), from Mathlib's monotone
  sequence at `n = 63`: `γ > harmonic 63 − log 64 = harmonic 63 − 6 log 2`, with `harmonic 63` an
  exact rational and `log 2` bounded by `Real.log_two_lt_d9`.
* `archKernel_zero_lt` — **the target**: `archKernel 0 < −5.36` (true value `−5.37225…`), the
  UPPER bound, previously absent from the tree in every direction-sensitive sense.
* `archKernel_zero_lt_neg_five`, `archKernel_zero_le_neg_two`, `archKernel_zero_le_neg_four` —
  the weaker forms the floors ask for.
* `logSquareFloor_neg_uncond`, `halfMassFloor_neg_uncond`, `fullRecoveryFloor_neg_uncond` —
  the three floor theorems with their numeric hypothesis DISCHARGED. Nothing else about them
  changes; their own files are untouched.

## What this does NOT mean (honesty clause, carried from the source files)

These three conclusions are **negative results**: each says a candidate floor for the Weil
quadratic form is `< 0`, i.e. that the route as it stands cannot reach `0`. Removing their
hypothesis makes the obstruction unconditional — it is progress in *closing off* a route, and is
in no sense progress toward RH. The direction of the bound is the direction that makes the
conclusions negative (`k(0)` is bounded ABOVE), so no positive statement can be manufactured from
it. RH is assumed nowhere here, and nothing equivalent to it is used.

## Tier

Theorem-grade, kernel-checked, `sorry`-free, no new `axiom`, no `native_decide`. Additive only:
`RHClose/ArchKernelZeroBound.lean` is the sole file created or edited.
-/

set_option maxHeartbeats 4000000

namespace RHClose.ArchKernelZeroBound

/-! ## Part 1 — lower bounds on the four constants of the closed form

`archKernel_zero_closed` reads `k(0) = −γ − π/2 − 3 log 2 − log π`. An UPPER bound on `k(0)`
therefore needs a LOWER bound on each of `γ`, `π`, `log 2`, `log π`. Mathlib supplies `π`
(`pi_gt_d20`) and `log 2` (`log_two_gt_d9`) directly; the other two are built here.
-/

/-- **`log π` from below**, `1.1421 < log π` — the mirror of `ArchKernel45.log_pi_lt`
(`log π < 1.1558`). Mathlib has no `log π` lower bound and no `log 3`, so this is built from
`Real.one_sub_inv_le_log_of_pos : 1 − x⁻¹ ≤ log x`, applied at `x = (π/e)^{1/4}` where that
tangent-line bound is nearly tight: `log π = 1 + 4 log ((π/e)^{1/4}) ≥ 1 + 4(1 − (π/e)^{−1/4})`.
Taking the fourth root rather than using `x = π/e` directly is what buys the last `0.007`
(`1.1347 → 1.1395 → 1.1421`); the true value is `1.14472988…`. -/
theorem log_pi_gt : (1.1421 : ℝ) < Real.log Real.pi := by
  have hpi : (3.14159265358979323846 : ℝ) < Real.pi := Real.pi_gt_d20
  have he : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  have hepos : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
  have hz : (0 : ℝ) < Real.pi / Real.exp 1 := by positivity
  have hzge : (1.1557273 : ℝ) ≤ Real.pi / Real.exp 1 := by
    rw [le_div_iff₀ hepos]; nlinarith
  have hs2 : (1.07504 : ℝ) ≤ Real.sqrt (Real.pi / Real.exp 1) := by
    rw [show (1.07504 : ℝ) = Real.sqrt (1.07504 ^ 2) by rw [Real.sqrt_sq]; norm_num]
    exact Real.sqrt_le_sqrt (by nlinarith)
  have hs4 : (1.03684 : ℝ) ≤ Real.sqrt (Real.sqrt (Real.pi / Real.exp 1)) := by
    rw [show (1.03684 : ℝ) = Real.sqrt (1.03684 ^ 2) by rw [Real.sqrt_sq]; norm_num]
    refine Real.sqrt_le_sqrt ?_
    norm_num
    linarith
  have hspos : (0 : ℝ) < Real.sqrt (Real.sqrt (Real.pi / Real.exp 1)) := by linarith
  have hlow := Real.one_sub_inv_le_log_of_pos hspos
  have hlogs : Real.log (Real.sqrt (Real.sqrt (Real.pi / Real.exp 1)))
      = (Real.log Real.pi - 1) / 4 := by
    rw [Real.log_sqrt (Real.sqrt_nonneg _), Real.log_sqrt hz.le,
      Real.log_div (by positivity) (Real.exp_ne_zero 1), Real.log_exp]
    ring
  rw [hlogs] at hlow
  have hinv : (Real.sqrt (Real.sqrt (Real.pi / Real.exp 1)))⁻¹ ≤ (1.03684 : ℝ)⁻¹ :=
    inv_anti₀ (by norm_num) hs4
  have h2 : ((1.03684 : ℝ))⁻¹ < 0.964474 := by norm_num
  linarith

/-- **`γ` from below**, `0.5693 < γ`, well past Mathlib's exported `1/2`. Mathlib's
`eulerMascheroniSeq_lt_eulerMascheroniConstant n : harmonic n − log (n+1) < γ` holds for every
`n`; at `n = 63` the logarithm is `log 64 = 6 log 2`, which `Real.log_two_lt_d9` bounds, and
`harmonic 63` is an exact rational evaluated by `norm_num`. (`n = 63` rather than Mathlib's `n = 6`
is chosen only because `n + 1 = 2^6`; the error of the sequence is `≈ 1/(2(n+1))`, so this is
`γ − 0.0078 < harmonic 63 − 6 log 2`. True value `γ = 0.5772156649…`.) -/
theorem eulerMascheroni_gt : (0.5693 : ℝ) < Real.eulerMascheroniConstant := by
  have hseq := Real.eulerMascheroniSeq_lt_eulerMascheroniConstant 63
  have hq : (4728265 / 1000000 : ℚ) < harmonic 63 := by
    norm_num [harmonic, Finset.sum_range_succ]
  have hqR : ((4728265 / 1000000 : ℚ) : ℝ) < ((harmonic 63 : ℚ) : ℝ) := by exact_mod_cast hq
  push_cast at hqR
  have hlog64 : Real.log (((63 : ℕ) : ℝ) + 1) = 6 * Real.log 2 := by
    norm_num
    rw [show (64 : ℝ) = 2 ^ (6 : ℕ) by norm_num, Real.log_pow]
    norm_num
  have hlog2 : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  rw [Real.eulerMascheroniSeq, hlog64] at hseq
  linarith

/-! ## Part 2 — the upper bound on `k(0)` -/

/-- **The target: `archKernel 0 < −5.36`.** The direction `ArchKernel45.archKernel_zero_gt`
(`−5.48 < k(0)`) does not give this, and the two together pin `k(0) ∈ (−5.48, −5.36)`; the true
value is `−5.37225…`. Proof: substitute the exact closed form `archKernel_zero_closed` and bound
each of its four constants from below — `γ > 0.5693` (`eulerMascheroni_gt`), `π > 3.14159265…`
(`Real.pi_gt_d20`), `log 2 > 0.6931471803` (`Real.log_two_gt_d9`), `log π > 1.1421`
(`log_pi_gt`). Sum of the lower bounds: `5.36163…`.

Where the remaining `0.0106` of slack sits, honestly: `0.0079` is the truncation error of
Mathlib's Euler–Mascheroni sequence at `n = 63`, and `0.0026` is the fourth-root tangent-line
error on `log π`. Reaching the true `−5.3722` needs a certified `γ` (or a `log π`) that Mathlib
does not export; **this is the one place a sharper numeral was wanted and the library does not
support it**, and the bound is stated at what is actually proved rather than at the true value. -/
theorem archKernel_zero_lt : RiemannHypothesis.archKernel 0 < (-5.36 : ℝ) := by
  rw [RiemannHypothesis.archKernel_zero_closed]
  have hγ : (0.5693 : ℝ) < Real.eulerMascheroniConstant := eulerMascheroni_gt
  have hπ : (3.14159265358979323846 : ℝ) < Real.pi := Real.pi_gt_d20
  have hlog2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hlogπ : (1.1421 : ℝ) < Real.log Real.pi := log_pi_gt
  linarith

/-- `archKernel 0 < −5`, the round form. -/
theorem archKernel_zero_lt_neg_five : RiemannHypothesis.archKernel 0 < (-5 : ℝ) := by
  linarith [archKernel_zero_lt]

/-- `archKernel 0 ≤ −2` — exactly the hypothesis `harch` of
`RHClose.GroundEnergyFloor.logSquareFloor_neg`. -/
theorem archKernel_zero_le_neg_two : RiemannHypothesis.archKernel 0 ≤ (-2 : ℝ) := by
  linarith [archKernel_zero_lt]

/-- `archKernel 0 ≤ −4` — exactly the hypothesis `harch` of
`RHClose.CombTelescope.fullRecoveryFloor_neg` and `RHClose.CombTelescope.halfMassFloor_neg`. -/
theorem archKernel_zero_le_neg_four : RiemannHypothesis.archKernel 0 ≤ (-4 : ℝ) := by
  linarith [archKernel_zero_lt]

/-! ## Part 3 — the three floors, unconditionally negative

Each statement below is the existing theorem with its `harch` slot filled by Part 2. The source
files are untouched; these are instantiations, not restatements — the proofs are literally the
existing proof terms applied to `archKernel_zero_le_neg_two` / `archKernel_zero_le_neg_four`.

Again: each conclusion is `… < 0`, a NEGATIVE result about a floor, and making it unconditional
closes a route rather than advancing one.
-/

/-- **`GroundEnergyFloor.logSquareFloor_neg`, unconditional.** The log-square floor is `< 0` at
every `x ≥ 2`, with no named numeric hypothesis left. -/
theorem logSquareFloor_neg_uncond {x : ℝ} (hx2 : 2 ≤ x) :
    64 * Real.exp (-2) / (Real.log x + 4) ^ 2 - RiemannHypothesis.GroundState.kappa x < 0 :=
  RHClose.GroundEnergyFloor.logSquareFloor_neg hx2 archKernel_zero_le_neg_two

/-- **`CombTelescope.halfMassFloor_neg`, unconditional.** The half-mass floor is `< 0` at every
`x > 1` and every `k ≥ 1`. -/
theorem halfMassFloor_neg_uncond {x : ℝ} (hx : 1 < x) {k : ℕ} (hk : 0 < k) :
    RHClose.CombTelescope.halfMassFloor x k < 0 :=
  RHClose.CombTelescope.halfMassFloor_neg hx hk archKernel_zero_le_neg_four

/-- **`CombTelescope.fullRecoveryFloor_neg`, unconditional.** Even total recovery of the prime
comb (`R = 2S_x`, the ceiling of `pointwise_recovery_le`) leaves the floor strictly negative: the
`2S_x` cancels against `κ(x) = 2S_x − k(0)` and what remains is the constant `A_k + k(0) < 4 −
5.36 < 0`. The archimedean budget `4` against the digamma constant is what keeps the route
negative, now with no hypothesis attached. -/
theorem fullRecoveryFloor_neg_uncond {x : ℝ} (hx : 1 < x) {k : ℕ} (hk : 0 < k) :
    4 * Real.exp (-(Real.log x / (2 * (k : ℝ)))) / (k : ℝ) ^ 2
      + 2 * RiemannHypothesis.LevyEnergy.combMass x - RiemannHypothesis.GroundState.kappa x < 0 :=
  RHClose.CombTelescope.fullRecoveryFloor_neg hx hk archKernel_zero_le_neg_four

#print axioms RHClose.ArchKernelZeroBound.log_pi_gt
#print axioms RHClose.ArchKernelZeroBound.eulerMascheroni_gt
#print axioms RHClose.ArchKernelZeroBound.archKernel_zero_lt
#print axioms RHClose.ArchKernelZeroBound.archKernel_zero_lt_neg_five
#print axioms RHClose.ArchKernelZeroBound.archKernel_zero_le_neg_two
#print axioms RHClose.ArchKernelZeroBound.archKernel_zero_le_neg_four
#print axioms RHClose.ArchKernelZeroBound.logSquareFloor_neg_uncond
#print axioms RHClose.ArchKernelZeroBound.halfMassFloor_neg_uncond
#print axioms RHClose.ArchKernelZeroBound.fullRecoveryFloor_neg_uncond

end RHClose.ArchKernelZeroBound
