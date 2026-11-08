import MixedShell
import WeightedCorrection

noncomputable section
namespace DesertOctavian.V176
open scoped BigOperators

/-- Totalization at zero only; the original gate support always has n≥2. -/
def mixedValue (n : ℕ) (t : ℝ) : ℂ :=
  if hn : 1 ≤ n then mixedShell n hn t else 0

def offProfileValue (n : ℕ) (t : ℝ) : ℂ :=
  if hn : 1 ≤ n then offProfile n hn t else 0

theorem mixedValue_eq (n : ℕ) (hn : 1 ≤ n) (t : ℝ) :
    mixedValue n t = mixedShell n hn t := by
  simp only [mixedValue, dif_pos hn]

theorem offProfileValue_eq (n : ℕ) (hn : 1 ≤ n) (t : ℝ) :
    offProfileValue n t = offProfile n hn t := by
  simp only [offProfileValue, dif_pos hn]

/-- The full mixed phase reader with the unchanged cutoff, weights and height. -/
def mixedGate (X t : ℝ) : ℝ :=
  (∑ n ∈ Finset.Icc 2 ⌊X⌋₊,
    (DesertTransfer.gateWeight X n : ℂ) * mixedValue n t).re

/-- The original-weight gate of the independently defined complementary source. -/
def offProfileGate (X t : ℝ) : ℝ :=
  (∑ n ∈ Finset.Icc 2 ⌊X⌋₊,
    (DesertTransfer.gateWeight X n : ℂ) * carrier n t * offProfileValue n t).re

theorem carrier_re (n : ℕ) (t : ℝ) :
    (carrier n t).re = Real.cos (t * Real.log n) := by
  have he : (carrier n t).re = Real.cos (-t * Real.log n) := by
    simp only [carrier, Complex.exp_re, Complex.mul_re, Complex.mul_im,
      Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, zero_mul, one_mul, zero_add, sub_zero, Real.exp_zero]
  rw [he, neg_mul, Real.cos_neg]

theorem carrier_real_weight (n : ℕ) (t w a : ℝ) :
    ((w : ℂ) * carrier n t * (a : ℂ)).re =
      w * a * Real.cos (t * Real.log n) := by
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, zero_mul, sub_zero, carrier_re]
  ring

theorem weighted_carrier_split (n : ℕ) (t w a : ℝ) (z : ℂ) :
    ((w : ℂ) * (carrier n t * ((a : ℂ) + z))).re =
      w * a * Real.cos (t * Real.log n) + ((w : ℂ) * carrier n t * z).re := by
  simp only [mul_add, ← mul_assoc, Complex.add_re, carrier_real_weight]

/-- The actual full mixed reader splits into the earlier coefficient gate and
its literal complementary-profile gate, at every cutoff and real height. -/
theorem mixedGate_eq (X t : ℝ) :
    mixedGate X t = V175.coefficientGate X t + offProfileGate X t := by
  unfold mixedGate V175.coefficientGate offProfileGate
  rw [Complex.re_sum, Complex.re_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro n hn
  have hn1 : 1 ≤ n := by have := (Finset.mem_Icc.mp hn).1; omega
  rw [mixedValue_eq n hn1, offProfileValue_eq n hn1, mixedShell_eq,
    V175.coefficient_eq n hn1]
  exact weighted_carrier_split n t _ _ _

/-- Baseline, arithmetic residual and off-profile terms are all retained. -/
theorem mixedGate_eq_baseline (X t : ℝ) :
    mixedGate X t = V159.c_id * originalMangoldtGate X t +
      V175.residualGate X t + offProfileGate X t := by
  rw [mixedGate_eq, V175.coefficientGate_eq]

/-- V175 bounds only the arithmetic part after the explicit off-profile term
is retained. This theorem asserts no independent bound on that term or reader. -/
theorem mixedGate_arithmetic_remainder_bound :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ X : ℝ, 2 ≤ X → ∀ t : ℝ,
      |mixedGate X t - V159.c_id * originalMangoldtGate X t - offProfileGate X t| ≤ M := by
  obtain ⟨M, hM, hb⟩ := V175.residualGate_uniform_bound
  refine ⟨M, hM, ?_⟩
  intro X hX t
  have he : mixedGate X t - V159.c_id * originalMangoldtGate X t -
      offProfileGate X t = V175.residualGate X t := by
    rw [mixedGate_eq_baseline]
    ring
  rw [he]
  exact hb X hX t

end DesertOctavian.V176
