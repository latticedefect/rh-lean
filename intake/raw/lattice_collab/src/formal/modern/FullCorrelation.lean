import ShiftedCorrelation
import PairRegrouping

open Finset Complex

namespace DesertRoot

/-- The full shifted family, identified with the existing arithmetic
cutoff coefficients at the restored exponent. -/
theorem full_shifted_root_correlation {D : Finset ℕ} {d : ℕ}
    (hd : 0 < d) (N : ℕ) (s : ℂ) :
    (∑ ε : D → Fin d,
        partialRootMember D d N (s / d) ε *
        partialRootMember D d N (s / d) (shiftColors hd ε)) =
      (d : ℂ) ^ D.card *
        ∑ k ∈ Finset.Icc 1 (N * N), rootCutCoefficient D d N k *
          ((k : ℝ) : ℂ) ^ (-s) := by
  rw [partial_root_shifted_pair_sum hd, admissible_pair_clock_sum hd]

/-- Literal normalized correlation, with the actual modular color shift. -/
noncomputable def shiftedRootCorrelation (D : Finset ℕ) {d : ℕ}
    (hd : 0 < d) (N : ℕ) (s : ℂ) : ℂ :=
  ((d : ℂ) ^ D.card)⁻¹ *
    ∑ ε : D → Fin d,
      partialRootMember D d N (s / d) ε *
      partialRootMember D d N (s / d) (shiftColors hd ε)

theorem shiftedRootCorrelation_eq {D : Finset ℕ} {d : ℕ}
    (hd : 0 < d) (N : ℕ) (s : ℂ) :
    shiftedRootCorrelation D hd N s =
      ∑ k ∈ Finset.Icc 1 (N * N), rootCutCoefficient D d N k *
        ((k : ℝ) : ℂ) ^ (-s) := by
  have hd0 : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  rw [shiftedRootCorrelation, full_shifted_root_correlation hd,
    ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hd0), one_mul]

/-- At N=M^d, the outer cutoff is exactly M^2 for every root degree. -/
theorem shiftedRootCorrelation_pow_cutoff {D : Finset ℕ} {d : ℕ}
    (hd : 0 < d) (M : ℕ) (s : ℂ) :
    shiftedRootCorrelation D hd (M ^ d) s =
      ∑ k ∈ Finset.Icc 1 (M * M), rootCutCoefficient D d (M ^ d) k *
        ((k : ℝ) : ℂ) ^ (-s) := by
  rw [shiftedRootCorrelation_eq hd, root_coefficient_sum_pow_cutoff hd]

theorem critical_cpow_re {k : ℕ} (hk : 1 ≤ k) (t : ℝ) :
    (((k : ℝ) : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * Complex.I))).re =
      (k : ℝ) ^ (-(1 / 2 : ℝ)) * Real.cos (t * Real.log k) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hk0.ne'),
    ← Complex.ofReal_log hk0.le]
  have he : (Real.log k : ℂ) * (-((1 / 2 : ℂ) + (t : ℂ) * Complex.I)) =
      ((Real.log k * (-(1 / 2 : ℝ)) : ℝ) : ℂ) +
        ((-(t * Real.log k) : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [he, Complex.exp_re, Real.rpow_def_of_pos hk0]
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, add_zero, zero_add, sub_zero, Real.cos_neg]

/-- The real readout uses the original height t, with the actual real
cutoff coefficient and no omitted integer frequencies. -/
theorem shiftedRootCorrelation_real_readout {D : Finset ℕ} {d : ℕ}
    (hd : 0 < d) (M : ℕ) (t : ℝ) :
    (shiftedRootCorrelation D hd (M ^ d) ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)).re =
      ∑ k ∈ Finset.Icc 1 (M * M),
        (rootCutCoefficient D d (M ^ d) k).re *
          ((k : ℝ) ^ (-(1 / 2 : ℝ)) * Real.cos (t * Real.log k)) := by
  rw [shiftedRootCorrelation_pow_cutoff hd, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro k hk
  rw [Complex.mul_re, rootCutCoefficient_im D hd, zero_mul, sub_zero,
    critical_cpow_re (Finset.mem_Icc.mp hk).1]

end DesertRoot
