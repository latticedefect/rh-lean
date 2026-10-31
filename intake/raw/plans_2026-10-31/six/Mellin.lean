import Mathlib.Analysis.MellinTransform

/-!
# `RH.Mellin.inv_eq`, `RH.Mellin.im_eq_zero_of_inv_fixed` (2026-10-31)
`ι g = u⁻² g(1/u)` is `s ↦ 2 − s` on the Mellin side (`mellin_cpow_smul`, `mellin_comp_inv`, congruence on `Ioi 0`);
for a real `ι`-fixed `g`, `M(s) = M(2 − s) = M(s̄) = conj M(s)` on `Re s = 1`. LSP-checked at the pin, pure trio.
Intake (not built).
-/

open Complex MeasureTheory Set

namespace RH.Mellin

theorem inv_eq (g : ℝ → ℂ) (s : ℂ) :
    mellin (fun u : ℝ => (u : ℂ)⁻¹ ^ 2 * g u⁻¹) s = mellin g (2 - s) := by
  have h : mellin (fun u : ℝ => (u : ℂ)⁻¹ ^ 2 * g u⁻¹) s
      = mellin (fun u : ℝ => (u : ℂ) ^ (-2 : ℂ) • g u⁻¹) s := by
    unfold mellin
    refine setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
    simp only [smul_eq_mul]
    congr 2
    rw [Complex.cpow_neg, inv_pow]
    norm_cast
  rw [h, mellin_cpow_smul, mellin_comp_inv]
  congr 1; ring

lemma conj_mellin (g : ℝ → ℝ) (s : ℂ) :
    (starRingEnd ℂ) (mellin (fun u : ℝ => (g u : ℂ)) s) = mellin (fun u : ℝ => (g u : ℂ)) ((starRingEnd ℂ) s) := by
  unfold mellin
  rw [← integral_conj]
  refine setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
  simp only [smul_eq_mul, map_mul, Complex.conj_ofReal]
  congr 1
  have hu' : (u : ℂ).arg ≠ Real.pi := by
    rw [Complex.arg_ofReal_of_nonneg (le_of_lt hu)]; exact Real.pi_ne_zero.symm
  rw [show (starRingEnd ℂ) s - 1 = (starRingEnd ℂ) (s - 1) by simp, Complex.cpow_conj _ _ hu',
    Complex.conj_ofReal]

theorem im_eq_zero_of_inv_fixed (g : ℝ → ℝ) (hg : ∀ u : ℝ, 0 < u → u⁻¹ ^ 2 * g u⁻¹ = g u) (t : ℝ) :
    (mellin (fun u : ℝ => (g u : ℂ)) (1 + t * I)).im = 0 := by
  set M := mellin (fun u : ℝ => (g u : ℂ)) (1 + t * I)
  have h1 : M = mellin (fun u : ℝ => (u : ℂ)⁻¹ ^ 2 * (g u⁻¹ : ℂ)) (1 + t * I) := by
    unfold M mellin
    refine setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
    simp only
    congr 1
    rw [← hg u hu]; push_cast; ring
  rw [inv_eq (fun u => (g u : ℂ))] at h1
  have h2 : (2 : ℂ) - (1 + t * I) = (starRingEnd ℂ) (1 + t * I) := by
    apply Complex.ext <;> simp; norm_num
  rw [h2, ← conj_mellin] at h1
  have := congrArg Complex.im h1
  rw [Complex.conj_im] at this
  linarith

end RH.Mellin
