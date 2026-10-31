-- GENERATED from intake/raw/plans_2026-10-31/base/BaseCase.lean@71ec505 (namespace RH.Thesis.Base) :: RH.Thesis.Base.cos_sub_cosh_le
-- (intake copy intake/raw/plans_2026-10-31/base/BaseCase.lean: the plan's code block verbatim; compiled at the pin as module Plans.Oct31.BaseCase = the
-- config preamble + the copy).
-- by skeleton subtraction (Stage 1/2 spans): the node's declaration verbatim with its proof, renamed `_root_.P2MW.S_RH_Thesis_Base_cos_sub_cosh_le.solution`;
-- 0 inline helper(s) kept `private` in their source namespaces: [];
-- node dependencies imported as their Theorems/ stubs: []; bundles: [].
-- Generator: scripts/pipeline/gen.py (source_kind plan); config scripts/pipeline/units/unit14.json (gen.py --units unit14).
-- Renaming: references to node declarations -> their statement names;
-- imports = the rh-lean modules and the Mathlib modules (filtered to 0df444a) of the kept constants + tactic front doors.
-- Each source module in its own section; `#print axioms` lines dropped. Do not edit; regenerate.
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.GroupWithZero.Basic
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Algebra.Order.Group.Defs
import Mathlib.Algebra.Order.Group.Unbundled.Abs
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Algebra.Order.GroupWithZero.Defs
import Mathlib.Algebra.Order.Monoid.Defs
import Mathlib.Algebra.Order.Monoid.Unbundled.Basic
import Mathlib.Algebra.Order.Monoid.Unbundled.Defs
import Mathlib.Algebra.Order.Monoid.Unbundled.ExistsOfLE
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.Order.Ring.Basic
import Mathlib.Algebra.Order.Ring.Defs
import Mathlib.Algebra.Order.Ring.Unbundled.Basic
import Mathlib.Algebra.Order.Star.Basic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Data.Real.Basic
import Mathlib.Data.Real.Star
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.Order.Lattice
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Convert
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Set
import Mathlib.Tactic.SimpRw

section

/-!

Photon-free positivity holds at every level `1 < x ≤ x₀` for some `x₀ > 1` (`photonFree_base`).
Route: Plancherel in the window normalisation `∫₀^∞ ĝ² = π ∫ g²` (`plancherel_window`, from Mathlib's
`HasCompactSupport.toSchwartzMap` + `SchwartzMap.integral_norm_sq_fourier`); the photon-free squeeze
`ĝ(τ) = ∫ g (cos τw − cosh(w/2))` (`cosTransform_photonFree`) with `|cos τw − cosh(w/2)| ≤ (T²/2 + ¼) a²`
(`cos_sub_cosh_le`) and Cauchy–Schwarz `(∫|g|)² ≤ log x ∫ g²` (`sq_integral_abs_le`) make the low band `[0, T]`
carry `O(a⁵)` of the mass; `k` is increasing (`archKernel_mono`, sealed) and `k(T) > 0` for some `T`
(`exists_archKernel_pos`, from the sealed `sharp_digamma_strip`); below `x = 2` the prime comb is empty.
Intake (not built).
-/

open MeasureTheory Real

namespace RH.Thesis.Base

lemma _root_.P2MW.S_RH_Thesis_Base_cos_sub_cosh_le.solution {a T τ w : ℝ} (ha1 : a ≤ 1) (hτ : 0 ≤ τ) (hτT : τ ≤ T) (hw : |w| ≤ a) :
    |Real.cos (τ * w) - Real.cosh (w / 2)| ≤ (T ^ 2 / 2 + 1 / 4) * a ^ 2 := by
  have hw2 : w ^ 2 ≤ a ^ 2 := by
    rw [← sq_abs w]; exact pow_le_pow_left₀ (abs_nonneg w) hw 2
  have hτ2 : τ ^ 2 ≤ T ^ 2 := pow_le_pow_left₀ hτ hτT 2
  have hc1 : 1 - (τ * w) ^ 2 / 2 ≤ Real.cos (τ * w) := Real.one_sub_sq_div_two_le_cos
  have hc2 : Real.cos (τ * w) ≤ 1 := Real.cos_le_one _
  have hh1 : 1 ≤ Real.cosh (w / 2) := Real.one_le_cosh _
  have hh2 : Real.cosh (w / 2) ≤ Real.exp ((w / 2) ^ 2 / 2) := Real.cosh_le_exp_half_sq _
  have hsmall : |(w / 2) ^ 2 / 2| ≤ 1 := by
    rw [abs_of_nonneg (by positivity)]
    have : |w| ≤ 1 := hw.trans ha1
    have : w ^ 2 ≤ 1 := by rw [← sq_abs w]; nlinarith [abs_nonneg w]
    nlinarith
  have he := Real.abs_exp_sub_one_le hsmall
  rw [abs_of_nonneg (by positivity : (0:ℝ) ≤ (w / 2) ^ 2 / 2)] at he
  have hexp : Real.exp ((w / 2) ^ 2 / 2) - 1 ≤ 2 * ((w / 2) ^ 2 / 2) := (le_abs_self _).trans he
  rw [abs_of_nonpos (by linarith)]
  have : (τ * w) ^ 2 ≤ T ^ 2 * a ^ 2 := by
    rw [mul_pow]; exact mul_le_mul hτ2 hw2 (sq_nonneg _) (sq_nonneg _)
  nlinarith

end RH.Thesis.Base

end
