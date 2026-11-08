import NaturalReturn
import CollisionNormalization
import OriginalDeterministicTransfer

/-!
The literal physical norm-ratio return with the original Mangoldt/taper weights.
The amplitude in the completed identity is the actual complete-shell squared
norm. No uniform amplitude estimate or signed cancellation is assumed.
-/
namespace DesertOctavian
open scoped BigOperators

/-- Totalized only at n=0; every gate term has n≥2. -/
noncomputable def actualShellAmplitude (n : ℕ) (t : ℝ) : ℝ :=
  if hn : 1 ≤ n then shellAmplitude n hn t else 0

theorem actualShellAmplitude_eq (n : ℕ) (hn : 1 ≤ n) (t : ℝ) :
    actualShellAmplitude n t = shellAmplitude n hn t := by
  simp only [actualShellAmplitude, dif_pos hn]

/-- The literal full-field-norm return, with fixed arithmetic collision normalization. -/
noncomputable def actualReturnGate (X t : ℝ) : ℝ :=
  (∑ n ∈ Finset.Icc 2 ⌊X⌋₊,
    (DesertTransfer.gateWeight X n : ℂ) * fullNormRatioReturn n t /
      (collisionNormalization n : ℂ)).re

/-- The original cosine gate, retaining all integers and therefore all prime powers. -/
noncomputable def originalMangoldtGate (X t : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 2 ⌊X⌋₊,
    DesertTransfer.gateWeight X n * Real.cos (t*Real.log n)

theorem fullNormRatioReturn_re (n : ℕ) (hn : 1 ≤ n) (t : ℝ) :
    (fullNormRatioReturn n t).re = actualShellAmplitude n t * Real.cos (t*Real.log n) := by
  rw [fullNormRatioReturn_eq n hn t, actualShellAmplitude_eq n hn t]
  simp only [Complex.mul_re, Complex.exp_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, zero_mul, mul_zero,
    one_mul, zero_add, sub_zero, Real.exp_zero]
  rw [neg_mul, Real.cos_neg]
  ring

theorem weighted_fullNormRatioReturn_re (n : ℕ) (hn : 1 ≤ n) (t w L : ℝ) :
    ((w : ℂ)*fullNormRatioReturn n t/(L : ℂ)).re =
      w*(actualShellAmplitude n t/L)*Real.cos (t*Real.log n) := by
  rw [Complex.div_ofReal_re, Complex.mul_re]
  simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  rw [fullNormRatioReturn_re n hn t]
  ring

/-- An unconditional operator-to-original-weight identity, with the actual shell amplitude. -/
theorem actualReturnGate_eq (X t : ℝ) :
    actualReturnGate X t =
      ∑ n ∈ Finset.Icc 2 ⌊X⌋₊,
        DesertTransfer.gateWeight X n * (actualShellAmplitude n t/collisionNormalization n) *
          Real.cos (t*Real.log n) := by
  unfold actualReturnGate
  rw [Complex.re_sum]
  apply Finset.sum_congr rfl
  intro n hn
  have hn1 : 1 ≤ n := by
    have := (Finset.mem_Icc.mp hn).1
    omega
  exact weighted_fullNormRatioReturn_re n hn1 t _ _

/-- Exact finite discrepancy bound. The actual amplitude discrepancy remains explicit. -/
theorem actualReturnGate_discrepancy (X t : ℝ) (hX : 2 ≤ X) :
    |actualReturnGate X t-originalMangoldtGate X t| ≤
      (∑ n ∈ Finset.Icc 2 ⌊X⌋₊,
        DesertTransfer.gateWeight X n * |actualShellAmplitude n t-collisionNormalization n|)/2 := by
  rw [actualReturnGate_eq]
  unfold originalMangoldtGate
  apply DesertTransfer.conditional_gate_transfer X t
    (fun n => actualShellAmplitude n t) collisionNormalization
    (fun n => |actualShellAmplitude n t-collisionNormalization n|) hX
  · intro n hn
    apply collisionNormalization_two_le
    have := (Finset.mem_Icc.mp hn).1
    omega
  · intro n _
    exact le_rfl

#print axioms actualReturnGate_eq
#print axioms actualReturnGate_discrepancy

end DesertOctavian
