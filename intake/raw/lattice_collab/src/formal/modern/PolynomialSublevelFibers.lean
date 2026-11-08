import PolynomialSublevel
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Topology.Algebra.MvPolynomial

open scoped BigOperators ENNReal
open MeasureTheory Set Polynomial

namespace DesertPolynomialSublevel

/-- Fubini split used in the dimension induction: arbitrary small-coefficient fibers
are charged to their base measure; every other fiber uses the proved 1D estimate. -/
theorem polynomial_fiber_sublevel_bound
    {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]
    (P : α → ℝ[X]) (d : ℕ) (hd : 0 < d) (hdeg : ∀ a, (P a).natDegree ≤ d)
    (ε η : ℝ) (hε : 0 ≤ ε) (hη : 0 < η) (k : ℕ)
    (hS : MeasurableSet {z : α × ℝ | z.2 ∈ Icc (-1) 1 ∧ |(P z.1).eval z.2| ≤ ε})
    (hE : MeasurableSet {a | |(P a).coeff k| < η}) :
    (μ.prod volume) {z : α × ℝ | z.2 ∈ Icc (-1) 1 ∧ |(P z.1).eval z.2| ≤ ε} ≤
      2 * μ {a | |(P a).coeff k| < η} +
      ENNReal.ofReal ((sublevelConstant d * ε / η) ^ ((d : ℝ)⁻¹)) * μ univ := by
  let B := (sublevelConstant d * ε / η) ^ ((d : ℝ)⁻¹)
  let E := {a | |(P a).coeff k| < η}
  have hB : 0 ≤ B := Real.rpow_nonneg (by
    exact div_nonneg (mul_nonneg (le_of_lt (sublevelConstant_pos d)) hε) (le_of_lt hη)) _
  rw [Measure.prod_apply hS]
  calc
    (∫⁻ a, volume (Prod.mk a ⁻¹' {z : α × ℝ |
        z.2 ∈ Icc (-1) 1 ∧ |(P z.1).eval z.2| ≤ ε}) ∂μ) ≤
        ∫⁻ a, E.indicator (fun _ => (2 : ℝ≥0∞)) a + ENNReal.ofReal B ∂μ := by
      apply lintegral_mono
      intro a
      change volume (sublevelSet (P a) ε) ≤ E.indicator (fun _ => (2 : ℝ≥0∞)) a + ENNReal.ofReal B
      by_cases ha : a ∈ E
      · rw [Set.indicator_of_mem ha]
        apply le_trans (b := (2 : ℝ≥0∞))
        · calc
            volume (sublevelSet (P a) ε) ≤ volume (Icc (-1 : ℝ) 1) :=
              measure_mono (fun x hx => hx.1)
            _ = 2 := by norm_num [Real.volume_Icc]
        · exact le_add_right le_rfl
      · rw [Set.indicator_of_notMem ha, zero_add]
        have hcoef : η ≤ |(P a).coeff k| := le_of_not_gt ha
        have h1 := sublevel_measure_le d hd (P a) (hdeg a) ε η hε hη ⟨k, hcoef⟩
        have hfin : volume (sublevelSet (P a) ε) ≠ ⊤ :=
          measure_ne_top_of_subset (s := Icc (-1 : ℝ) 1) (fun x hx => hx.1)
            (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
        rw [← ENNReal.ofReal_toReal hfin]
        exact ENNReal.ofReal_le_ofReal h1
    _ = 2 * μ E + ENNReal.ofReal B * μ univ := by
      rw [lintegral_add_left (measurable_const.indicator hE), lintegral_indicator hE]
      simp only [lintegral_const, Measure.restrict_apply_univ]
      rfl
    _ = _ := rfl

#print axioms polynomial_fiber_sublevel_bound

end DesertPolynomialSublevel
