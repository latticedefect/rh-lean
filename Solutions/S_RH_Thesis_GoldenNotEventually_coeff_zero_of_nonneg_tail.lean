-- GENERATED from intake/raw/plans_2026-10-31/golden_kernel/KernelNotEventually.lean@860845a (namespace RH.Thesis.GoldenNotEventually) :: RH.Thesis.GoldenNotEventually.coeff_zero_of_nonneg_tail
-- (intake copy intake/raw/plans_2026-10-31/golden_kernel/KernelNotEventually.lean: the plan's code block verbatim; compiled at the pin as module Plans.Oct31.KernelNotEventually = the
-- config preamble + the copy).
-- by skeleton subtraction (Stage 1/2 spans): the node's declaration verbatim with its proof, renamed `_root_.P2MW.S_RH_Thesis_GoldenNotEventually_coeff_zero_of_nonneg_tail.solution`;
-- 5 inline helper(s) kept `private` in their source namespaces: ['cont_cos', 'ii_term', 'ii_term2', 'cross_le', 'diag_ge'];
-- node dependencies imported as their Theorems/ stubs: ['RH_Thesis_GoldenNotEventually_abs_integral_cos_le_two']; bundles: [].
-- Generator: scripts/pipeline/gen.py (source_kind plan); config scripts/pipeline/units/unit14.json (gen.py --units unit14).
-- Renaming: references to node declarations -> their statement names;
-- imports = the rh-lean modules and the Mathlib modules (filtered to 0df444a) of the kept constants + tactic front doors.
-- Each source module in its own section; `#print axioms` lines dropped. Do not edit; regenerate.
import Theorems.Thm_RH_Thesis_GoldenNotEventually_abs_integral_cos_le_two
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.GroupWithZero.Action.Defs
import Mathlib.Algebra.GroupWithZero.Basic
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.GroupWithZero.NeZero
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.NeZero
import Mathlib.Algebra.Notation.Pi.Defs
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Algebra.Order.Group.Abs
import Mathlib.Algebra.Order.Group.Defs
import Mathlib.Algebra.Order.Group.Unbundled.Abs
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Algebra.Order.GroupWithZero.Defs
import Mathlib.Algebra.Order.Monoid.Defs
import Mathlib.Algebra.Order.Monoid.Unbundled.Basic
import Mathlib.Algebra.Order.Monoid.Unbundled.Defs
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.Order.Ring.Defs
import Mathlib.Algebra.Order.ZeroLEOne
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Group.Continuity
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Finset.Erase
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Defs
import Mathlib.Data.SetLike.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.Order.Interval.Set.Defs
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
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Algebra.Monoid.Defs
import Mathlib.Topology.Algebra.Order.Group
import Mathlib.Topology.Algebra.Ring.Basic
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Continuous
import Mathlib.Topology.Defs.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.UniformSpace.Defs
import Mathlib.Topology.UniformSpace.Real

section

/-!

`kernel_ineq_not_eventually`: for `2 ≤ x^φ` there is no `τ₁` with `(k(τ) − k(τ/φ))/2 ≤ P_{1,x}(τ) − P_{φ,x^φ}(τ)` for
all `τ ≥ τ₁`. (a) `coeff_zero_of_nonneg_tail`: a finite cosine sum `≥ 0` on a half-line has zero coefficient at every
isolated positive frequency. (b) the frequency `log 2 / φ < log 2` occurs only in `P_{φ,x^φ}`, coefficient `−log 2/√2`.
(c) `k(τ/φ) ≤ k(τ)` is the sealed `RH.Thesis.Golden.archKernel_mono`. LSP-checked at the pin, pure trio. Intake.
-/

open MeasureTheory RH.Thesis

namespace RH.Thesis.GoldenNotEventually

private lemma cont_cos (b : ℝ) : Continuous (fun τ : ℝ => Real.cos (τ * b)) :=
  Real.continuous_cos.comp (continuous_id.mul continuous_const)

private lemma ii_term (c b α β : ℝ) : IntervalIntegrable (fun τ : ℝ => c * Real.cos (τ * b)) volume α β :=
  (continuous_const.mul (cont_cos b)).intervalIntegrable α β

private lemma ii_term2 (c b d α β : ℝ) :
    IntervalIntegrable (fun τ : ℝ => c * (Real.cos (τ * b) * Real.cos (τ * d))) volume α β :=
  (continuous_const.mul ((cont_cos b).mul (cont_cos d))).intervalIntegrable α β

private lemma cross_le {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) (α β : ℝ) :
    |∫ τ in α..β, Real.cos (τ * a) * Real.cos (τ * b)| ≤ 1 / |a - b| + 1 / (a + b) := by
  have hsplit : (∫ τ in α..β, Real.cos (τ * a) * Real.cos (τ * b))
      = (∫ τ in α..β, Real.cos (τ * (a - b))) / 2 + (∫ τ in α..β, Real.cos (τ * (a + b))) / 2 := by
    rw [← intervalIntegral.integral_div, ← intervalIntegral.integral_div,
      ← intervalIntegral.integral_add ((cont_cos _).intervalIntegrable _ _ |>.div_const _)
        ((cont_cos _).intervalIntegrable _ _ |>.div_const _)]
    congr 1; funext τ
    rw [show τ * (a - b) = τ * a - τ * b by ring, show τ * (a + b) = τ * a + τ * b by ring,
      Real.cos_sub, Real.cos_add]; ring
  have h1 := RH.Thesis.GoldenNotEventually.abs_integral_cos_le_two (sub_ne_zero.mpr hab) α β
  have h2 := RH.Thesis.GoldenNotEventually.abs_integral_cos_le_two (show a + b ≠ 0 by linarith) α β
  rw [abs_of_pos (by linarith : 0 < a + b)] at h2
  rw [hsplit]
  calc |(∫ τ in α..β, Real.cos (τ * (a - b))) / 2 + (∫ τ in α..β, Real.cos (τ * (a + b))) / 2|
      ≤ |∫ τ in α..β, Real.cos (τ * (a - b))| / 2 + |∫ τ in α..β, Real.cos (τ * (a + b))| / 2 := by
        rw [← abs_two, ← abs_div, ← abs_div, abs_two]; exact abs_add_le _ _
    _ ≤ (2 / |a - b|) / 2 + (2 / (a + b)) / 2 := by linarith
    _ = 1 / |a - b| + 1 / (a + b) := by ring

private lemma diag_ge {a : ℝ} (ha : 0 < a) (α β : ℝ) :
    (β - α) / 2 - 1 / (2 * a) ≤ ∫ τ in α..β, Real.cos (τ * a) * Real.cos (τ * a) := by
  have hsplit : (∫ τ in α..β, Real.cos (τ * a) * Real.cos (τ * a))
      = (β - α) / 2 + (∫ τ in α..β, Real.cos (τ * (2 * a))) / 2 := by
    have : (fun τ => Real.cos (τ * a) * Real.cos (τ * a)) = fun τ => 1 / 2 + Real.cos (τ * (2 * a)) / 2 := by
      funext τ
      rw [show τ * (2 * a) = 2 * (τ * a) by ring, Real.cos_two_mul]; ring
    rw [this, intervalIntegral.integral_add intervalIntegrable_const ((cont_cos _).intervalIntegrable _ _ |>.div_const _),
      intervalIntegral.integral_const, intervalIntegral.integral_div, smul_eq_mul]
    ring
  have h2 := RH.Thesis.GoldenNotEventually.abs_integral_cos_le_two (show 2 * a ≠ 0 by linarith) α β
  rw [abs_of_pos (by linarith : 0 < 2 * a)] at h2
  rw [hsplit]
  have := (abs_le.mp h2).1
  have e : (2 / (2 * a)) / 2 = 1 / (2 * a) := by field_simp
  linarith

/-- **(a)** -/
theorem _root_.P2MW.S_RH_Thesis_GoldenNotEventually_coeff_zero_of_nonneg_tail.solution (s : Finset ℕ) (c a : ℕ → ℝ) (ha : ∀ j ∈ s, 0 < a j) {j0 : ℕ} (hj0 : j0 ∈ s)
    (hd : ∀ j ∈ s, j ≠ j0 → a j ≠ a j0) {τ₁ : ℝ}
    (hf : ∀ τ, τ₁ ≤ τ → 0 ≤ ∑ j ∈ s, c j * Real.cos (τ * a j)) : c j0 = 0 := by
  have ha0 : 0 < a j0 := ha j0 hj0
  have hfc : Continuous (fun τ => ∑ j ∈ s, c j * Real.cos (τ * a j)) :=
    continuous_finsetSum _ fun j _ => continuous_const.mul (cont_cos _)
  set B := ∑ j ∈ s, |c j| * (2 / a j) with hB
  have hBf : ∀ α β, |∫ τ in α..β, ∑ j ∈ s, c j * Real.cos (τ * a j)| ≤ B := by
    intro α β
    rw [intervalIntegral.integral_finsetSum (fun j _ => ii_term (c j) (a j) α β)]
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun j hj => ?_)
    rw [intervalIntegral.integral_const_mul, abs_mul]
    have := RH.Thesis.GoldenNotEventually.abs_integral_cos_le_two (ha j hj).ne' α β
    rw [abs_of_pos (ha j hj)] at this
    exact mul_le_mul_of_nonneg_left this (abs_nonneg _)
  set K := ∑ j ∈ s.erase j0, |c j| * (1 / |a j - a j0| + 1 / (a j + a j0)) with hK
  have hK0 : 0 ≤ K := Finset.sum_nonneg fun j hj =>
    mul_nonneg (abs_nonneg _) (add_nonneg (by positivity)
      (div_nonneg zero_le_one (by linarith [ha j (Finset.mem_of_mem_erase hj)])))
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun j hj => mul_nonneg (abs_nonneg _) (div_nonneg (by norm_num) (ha j hj).le)
  by_contra hc0
  have hcpos : 0 < |c j0| := abs_pos.mpr hc0
  set R := τ₁ + 2 * (B + K + 1) / |c j0| + 1 / a j0 with hR
  have hτR : τ₁ ≤ R := by
    have : 0 ≤ 2 * (B + K + 1) / |c j0| := by positivity
    have : 0 ≤ 1 / a j0 := by positivity
    linarith
  set I := ∫ τ in τ₁..R, (∑ j ∈ s, c j * Real.cos (τ * a j)) * Real.cos (τ * a j0) with hI
  have hIle : |I| ≤ B := by
    have h1 : |I| ≤ ∫ τ in τ₁..R, |(∑ j ∈ s, c j * Real.cos (τ * a j)) * Real.cos (τ * a j0)| :=
      intervalIntegral.abs_integral_le_integral_abs hτR
    have h2 : ∫ τ in τ₁..R, |(∑ j ∈ s, c j * Real.cos (τ * a j)) * Real.cos (τ * a j0)|
        ≤ ∫ τ in τ₁..R, ∑ j ∈ s, c j * Real.cos (τ * a j) := by
      apply intervalIntegral.integral_mono_on hτR
        ((hfc.mul (cont_cos _)).abs.intervalIntegrable _ _) (hfc.intervalIntegrable _ _)
      intro τ hτ
      show |(∑ j ∈ s, c j * Real.cos (τ * a j)) * Real.cos (τ * a j0)| ≤ ∑ j ∈ s, c j * Real.cos (τ * a j)
      rw [abs_mul, abs_of_nonneg (hf τ hτ.1)]
      exact mul_le_of_le_one_right (hf τ hτ.1) (Real.abs_cos_le_one _)
    have h3 := (abs_le.mp (hBf τ₁ R)).2
    linarith
  have hexp : I = c j0 * (∫ τ in τ₁..R, Real.cos (τ * a j0) * Real.cos (τ * a j0))
      + ∑ j ∈ s.erase j0, c j * (∫ τ in τ₁..R, Real.cos (τ * a j) * Real.cos (τ * a j0)) := by
    rw [hI]
    have : (fun τ => (∑ j ∈ s, c j * Real.cos (τ * a j)) * Real.cos (τ * a j0))
        = fun τ => ∑ j ∈ s, c j * (Real.cos (τ * a j) * Real.cos (τ * a j0)) := by
      funext τ; rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro j _; ring
    rw [this, intervalIntegral.integral_finsetSum (fun j _ => ii_term2 (c j) (a j) (a j0) τ₁ R)]
    simp_rw [intervalIntegral.integral_const_mul]
    rw [← Finset.add_sum_erase s _ hj0]
  have hcross : |∑ j ∈ s.erase j0, c j * (∫ τ in τ₁..R, Real.cos (τ * a j) * Real.cos (τ * a j0))| ≤ K := by
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun j hj => ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left
      (cross_le (ha j (Finset.mem_of_mem_erase hj)) ha0
        (hd j (Finset.mem_of_mem_erase hj) (Finset.ne_of_mem_erase hj)) _ _) (abs_nonneg _)
  have hdiag := diag_ge ha0 τ₁ R
  set D := ∫ τ in τ₁..R, Real.cos (τ * a j0) * Real.cos (τ * a j0)
  have e : (R - τ₁) / 2 - 1 / (2 * a j0) = (B + K + 1) / |c j0| := by
    rw [hR]; field_simp; ring
  have hD0 : 0 ≤ D := by
    have : 0 ≤ (B + K + 1) / |c j0| := by positivity
    linarith
  have hcD : |c j0| * D ≤ B + K := by
    have h' : c j0 * D = I - ∑ j ∈ s.erase j0, c j * (∫ τ in τ₁..R, Real.cos (τ * a j) * Real.cos (τ * a j0)) := by
      rw [hexp]; ring
    calc |c j0| * D = |c j0 * D| := by rw [abs_mul, abs_of_nonneg hD0]
      _ = |I - ∑ j ∈ s.erase j0, c j * (∫ τ in τ₁..R, Real.cos (τ * a j) * Real.cos (τ * a j0))| := by rw [h']
      _ ≤ |I| + K := le_trans (abs_sub _ _) (by linarith [hcross])
      _ ≤ B + K := by linarith
  have hlow : B + K + 1 ≤ |c j0| * D := by
    have := mul_le_mul_of_nonneg_left hdiag hcpos.le
    rw [e, mul_div_cancel₀ _ hcpos.ne'] at this
    exact this
  linarith

end RH.Thesis.GoldenNotEventually

end
