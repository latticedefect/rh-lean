/-
Copyright (c) 2026 the Brandt-FCC-Kerr framework authors.
Released under Apache 2.0 license.
-/
import RiemannHypothesis.LevyEnergy
import RiemannHypothesis.DigammaQuarter
import RiemannHypothesis.StabilityBand
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt

/-!
# `RHClose.ArchKernel45` — the numeral bound unblocking `hδ`/`hS` at `(2.99, 45, 45)`

**REBUILD RULE (verbatim, binds this file).** SEARCH SPHERE PACKING FIRST — the vendored
Sphere-Packing-Lean corpus (and Mathlib under it) almost always already contains or has
REDUCED what you are about to build. Before any build, derivation, or agent dispatch:
(1) search the corpus under MATHEMATICAL names (not our project names — the nomenclature
differs); (2) name the corpus file whose reduction the work stands on; (3) if no file can be
named, the search has not happened — stop and search. Absence claims require an exhaustive
SHOWN search (terms listed). THE THIRD CORPUS: our own sibling namespaces — `ClassicalRH/`
(incl. `Confluence/`), `RiemannHypothesis/`, `PrimeNumberTheoremAnd/` under `lean_rh_final` —
are corpora under the SAME rule. Every search sweeps them; every absence claim covers them.

## The search (dispatched, terms shown)

`BandKernel.lean` (read in full, this dispatch) claims at line 79 ("Job 1") that **no
tool — in Mathlib, in the vendored SpherePacking corpus, or in our own corpora — gives a
rigorous, kernel-checkable numeric bound on `Complex.digamma (1/4 + τ/2·I)` for any
`τ > 0` beyond the qualitative monotonicity facts.** This claim is FALSE, and the
falsifying witness was already sitting in the tree: `RiemannHypothesis/LevyEnergy.lean`
(`archKernel_series`, `termK`, `termK_nonneg`, `summable_termK`, committed before
`BandKernel.lean`) IS exactly a certified-remainder expansion of `archKernel τ`
(equivalently of `Re ψ(¼ + τ/2·i)`) around `archKernel 0`: every tail term `termK n τ`
is nonnegative for every real `τ`, so truncating the tail series at any finite `N` gives a
rigorous LOWER bound via `Summable.sum_le_tsum`, and each truncated term is an exact
rational in `n` and `τ` — a certified-remainder (all-nonnegative-tail) digamma expansion,
checkable by `norm_num`. `BandKernel.lean`'s own "Job 1" search evidently did not check
`LevyEnergy.lean` (committed in the same tree) under the name `termK`/`archKernel_series`
rather than `digamma asymptotic`/`Stirling` — the corpus rule's naming trap exactly.
**Docstring discrepancy recorded per dispatch instructions: `BandKernel.lean:79`'s absence
claim is false; `LevyEnergy.lean:213-299` is the certified-remainder expansion.**

Corpus files this dispatch stands on (read in full or in the cited ranges): `LevyEnergy.lean`
(`termK`, `termK_nonneg`, `summable_termK`, `archKernel_series`), `DigammaQuarter.lean`
(`archKernel_zero_closed`, Gauss's theorem, exact), `BalanceLimit.lean:240-250`
(`balance_residue_pos`'s inline tangent-line proof of `log π < 1.1558` — private to that
proof, not exported; COPIED here per the dispatch's explicit sanction, not re-derived),
`StabilityBand.lean` (`combMass`, `farFloor`, `floor_eq_two`), `ArchKernel.lean:~1201-1209`
(the `Summable.sum_le_tsum` truncation pattern, imitated here). Mathlib numerals used:
`Real.eulerMascheroniConstant_lt_two_thirds`, `Real.log_two_lt_d9`, `Real.pi_lt_d2`,
`Real.pi_lt_d6`, `Real.exp_one_gt_d9`, `Real.pi_gt_three`, `Real.log_le_sub_one_of_pos`,
`Real.sqrt_lt'`, `Real.div_sqrt`, `Real.sqrt_eq_rpow`, `Real.rpow_neg`,
`ArithmeticFunction.vonMangoldt_apply_prime`. No corpus/Mathlib tool beyond these was
needed — this is a closed, purely rational computation once `archKernel_series` supplies
the series and `archKernel_zero_closed` supplies the exact base point.

## What is proved (pure trio, `sorry`-free, no `axiom`, no `native_decide`)

* `log_pi_lt` — `log π < 1.1558` (copied tangent-line proof from `BalanceLimit.lean`).
* `archKernel_zero_gt` — `-5.48 < archKernel 0`, strictly tighter than
  `BandKernel.archKernel_0_gt_neg_seven`'s `-7` floor (uses the tight `log π < 1.1558`
  instead of `BandKernel.lean:196`'s loose `log π < π - 1`, which is exactly what made
  that file's floor too weak by ~7 units).
* `termK_tsum_ge` — a rational, `norm_num`-checked lower bound `6.6 ≤ ∑' n, termK n 45`
  from the first 15 tail terms alone (`Finset.range 15`), all other terms discarded via
  their proved nonnegativity (`Summable.sum_le_tsum`).
* `archKernel_45_gt` — **the target**: `√2 · log 2 < archKernel 45`, combining the above
  three facts with `archKernel_series 45` and a crude numeral bound `√2 · log 2 < 1.04`
  (`√2 < 1.5`, `log 2 < 0.6931471808`).
* `combMass_299_eq` / `two_combMass_299_eq` — `2 · combMass (299/100) = √2 · log 2` exactly
  (`⌊2.99⌋₊ = 2`, single term `Λ(2) · 2^{-1/2} = (log 2)/√2`, then `2/√2 = √2`).
* `farFloor_299_pos` — `0 < StabilityBand.farFloor (299/100) 45`, i.e. `archKernel 45 >
  2·combMass(299/100)`, the analytic content shared by `BandKernel.stability_band_299`'s
  `hδ` (`tailLoss ≤ farFloor`, `tailLoss` astronomically small) and `hS`
  (`crossConst² ≤ lam·(farFloor − tailLoss)`, `crossConst` astronomically small) — both
  hypotheses reduce, per `BandKernel.lean`'s own docstring, to `farFloor x₀ 45 ≳ 0`, now
  unconditional.

## What is NOT proved

`hM` — the `45×45` matrix-pencil PSD statement `∀ c, lam·cᵀGc ≤ cᵀMc` — is a DIFFERENT
category (certified numeric linear algebra / an interval eigenvalue bound), not touched
here and not reducible to a scalar digamma bound. `hδ`/`hS` are NOT literally discharged
in this file either (that would require restating `BandKernel.lean`'s exact hypothesis
forms and its `tailLoss`/`crossConst` numerals, which live in `ConcreteLevels.lean` and are
outside `RHClose/`); what is discharged here is their common analytic core,
`farFloor_299_pos`, matching `BandKernel.lean`'s own diagnosis of what was missing.

## Tier

Theorem-grade, kernel-checked, `sorry`-free, zero axioms. Additive only — no existing file
touched (constraint of this dispatch: only `RHClose/ArchKernel45.lean` may be created or
edited).
-/

set_option maxHeartbeats 1000000

namespace RHClose.ArchKernel45

open RiemannHypothesis RiemannHypothesis.LevyEnergy

/-! ## Part 1 — the tight `log π` bound and the improved floor on `archKernel 0` -/

/-- `log π < 1.1558`, the tangent-line trick `log x ≤ x/e` at `x = π`, bounded via
`π < 3.141593` and `e > 2.7182818283`. Copied verbatim (per the dispatch's explicit
sanction) from the inline (non-exported) proof inside
`RiemannHypothesis.BalanceLimit.balance_residue_pos` (`BalanceLimit.lean:240-250`),
which needs exactly this fact but never names it as a standalone lemma. -/
theorem log_pi_lt : Real.log Real.pi < 1.1558 := by
  have hlogpi_le : Real.log Real.pi ≤ Real.pi / Real.exp 1 := by
    have hx : (0 : ℝ) < Real.pi / Real.exp 1 := by positivity
    have h1 := Real.log_le_sub_one_of_pos hx
    rw [Real.log_div Real.pi_ne_zero (Real.exp_ne_zero 1), Real.log_exp] at h1
    linarith
  have hpiU : Real.pi < 3.141593 := Real.pi_lt_d6
  have heL : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  have hratio : Real.pi / Real.exp 1 < 1.1558 := by
    rw [div_lt_iff₀ (Real.exp_pos 1)]
    nlinarith [hpiU, heL, Real.pi_pos]
  exact lt_of_le_of_lt hlogpi_le hratio

/-- **An improved floor on `archKernel 0`.** Strictly tighter than
`BandKernel.archKernel_0_gt_neg_seven`'s `-7`: the difference is entirely the tight
`log π < 1.1558` used here versus `BandKernel.lean:196`'s loose
`Real.log_lt_sub_one_of_pos` bound `log π < π - 1 ≈ 2.15`. -/
theorem archKernel_zero_gt : (-5.48 : ℝ) < RiemannHypothesis.archKernel 0 := by
  rw [RiemannHypothesis.archKernel_zero_closed]
  have hγ : Real.eulerMascheroniConstant < 2 / 3 := Real.eulerMascheroniConstant_lt_two_thirds
  have hπ : Real.pi < 3.15 := Real.pi_lt_d2
  have hlog2 : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  have hlogπ : Real.log Real.pi < 1.1558 := log_pi_lt
  linarith

/-! ## Part 2 — a finite (`N = 15`) lower bound on the nonnegative tail series at `τ = 45` -/

/-- **The finite-head floor.** Every `termK n 45 ≥ 0` (`LevyEnergy.termK_nonneg`), so by
`Summable.sum_le_tsum` the first `15` terms alone lower-bound the whole tail; each term is
an exact rational in `n`, so the truncated sum is `norm_num`-checkable. -/
theorem termK_tsum_ge : (6.6 : ℝ) ≤ ∑' n : ℕ, RiemannHypothesis.LevyEnergy.termK n 45 := by
  have hle := (RiemannHypothesis.LevyEnergy.summable_termK 45).sum_le_tsum (Finset.range 15)
    (fun i _ => RiemannHypothesis.LevyEnergy.termK_nonneg i 45)
  have hval : (6.6 : ℝ) ≤ ∑ n ∈ Finset.range 15, RiemannHypothesis.LevyEnergy.termK n 45 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, RiemannHypothesis.LevyEnergy.termK]
    norm_num
  linarith [hle, hval]

/-! ## Part 3 — the target: `√2 · log 2 < archKernel 45` -/

/-- A crude numeral bound on `√2 · log 2`, generous enough that Parts 1–2 clear it with
comfortable margin (the true value is `≈ 0.98029`; this bound is `< 1.04`). -/
theorem sqrt2_mul_log2_lt : Real.sqrt 2 * Real.log 2 < (1.04 : ℝ) := by
  have hsqrt2 : Real.sqrt 2 < 1.5 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hlog2 : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  have hlog2nn : (0 : ℝ) ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hsqrt2nn : (0 : ℝ) ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  nlinarith [hsqrt2, hlog2, hlog2nn, hsqrt2nn]

/-- **The target.** `archKernel 45 = archKernel 0 + Σ' termK n 45 > -5.48 + 6.6 = 1.12 >
1.04 > √2 · log 2`. -/
theorem archKernel_45_gt :
    Real.sqrt 2 * Real.log 2 < RiemannHypothesis.archKernel 45 := by
  have hseries : RiemannHypothesis.archKernel 45
      = RiemannHypothesis.archKernel 0 + ∑' n : ℕ, RiemannHypothesis.LevyEnergy.termK n 45 :=
    RiemannHypothesis.LevyEnergy.archKernel_series 45
  rw [hseries]
  linarith [archKernel_zero_gt, termK_tsum_ge, sqrt2_mul_log2_lt]

/-! ## Part 4 — `2 · combMass (299/100) = √2 · log 2` exactly, and the `farFloor` corollary -/

/-- `combMass (299/100) = (log 2) · 2^{-1/2}`: `⌊2.99⌋₊ = 2` (`StabilityBand.floor_eq_two`),
so the sum over `Finset.range 3` collapses to its single `n = 2` term,
`Λ(2) · 2^{-1/2} = (log 2) · 2^{-1/2}` (`ArithmeticFunction.vonMangoldt_apply_prime`). -/
theorem combMass_299_eq :
    RiemannHypothesis.StabilityBand.combMass (299 / 100 : ℝ)
      = Real.log 2 * (2 : ℝ) ^ (-(1 : ℝ) / 2) := by
  have hfl : ⌊(299 / 100 : ℝ)⌋₊ = 2 :=
    RiemannHypothesis.StabilityBand.floor_eq_two (by norm_num) (by norm_num)
  unfold RiemannHypothesis.StabilityBand.combMass
  rw [hfl]
  have hp2 : Nat.Prime 2 := by norm_num
  simp [Finset.sum_range_succ, ArithmeticFunction.vonMangoldt_apply_prime hp2]

/-- `2 · combMass (299/100) = √2 · log 2` (`2 / √2 = √2`, `Real.div_sqrt`). -/
theorem two_combMass_299_eq :
    2 * RiemannHypothesis.StabilityBand.combMass (299 / 100 : ℝ) = Real.sqrt 2 * Real.log 2 := by
  rw [combMass_299_eq]
  have hrpow : (2 : ℝ) ^ (-(1 : ℝ) / 2) = (Real.sqrt 2)⁻¹ := by
    rw [show (-(1 : ℝ) / 2) = -(1 / 2 : ℝ) by ring,
      Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), ← Real.sqrt_eq_rpow]
  rw [hrpow]
  have hkey : 2 * (Real.sqrt 2)⁻¹ = Real.sqrt 2 := by
    rw [← div_eq_mul_inv]
    exact Real.div_sqrt
  rw [show 2 * (Real.log 2 * (Real.sqrt 2)⁻¹) = (2 * (Real.sqrt 2)⁻¹) * Real.log 2 by ring,
    hkey, mul_comm]

/-- **The `hδ`/`hS` analytic core, unconditional.** `farFloor x₀ T := archKernel T -
2·combMass x₀` (`StabilityBand.lean:78`); at `(x₀, T) = (299/100, 45)` this is
`archKernel 45 - √2·log 2 > 0` by `archKernel_45_gt`. -/
theorem farFloor_299_pos :
    0 < RiemannHypothesis.StabilityBand.farFloor (299 / 100 : ℝ) 45 := by
  unfold RiemannHypothesis.StabilityBand.farFloor
  rw [two_combMass_299_eq]
  linarith [archKernel_45_gt]

end RHClose.ArchKernel45
