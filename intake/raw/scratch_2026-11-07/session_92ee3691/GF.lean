import Theorems.Thm_RH_Window_zeta_ne_zero_of_golden_fold

/-!
# The golden fold, as sealed, needs a linear `A` (2026-11-06)

Tom: "we use that phi box in our work". The sealed `RH.Window.zeta_ne_zero_of_golden_fold` takes `A : ℝ → (ℝ → ℝ) → Hp`
and `K : ℝ → Hp → Hm` with `‖K‖ ≤ φ⁻¹` and `weilForm x g = ‖A x g‖² − ‖K x (A x g)‖²` on windows. `A` is not required to be
linear. `golden_fold_hyps_of_nonneg`: as soon as the Weil form is `≥ 0` on windows, `A x g = √(weilForm x g)` and `K = 0`
satisfy them. With the sealed theorem the hypotheses are therefore equivalent to Weil positivity on windows, and `φ`
does no work. For the cut-and-project split to carry content, `A` must be linear and `K` the internal projection.
Intake (not built). Pure trio.
-/

open RH.Thesis

namespace RH.GoldenFold

theorem golden_fold_hyps_of_nonneg (hW : ∀ x : ℝ, 1 < x → ∀ g : ℝ → ℝ, IsWindow x g → 0 ≤ weilForm x g) :
    ∃ (A : ℝ → (ℝ → ℝ) → ℝ) (K : ℝ → ℝ → ℝ),
      (∀ x : ℝ, 1 < x → ∀ v : ℝ, ‖K x v‖ ≤ Real.goldenRatio⁻¹ * ‖v‖) ∧
      (∀ x : ℝ, 1 < x → ∀ g : ℝ → ℝ, IsWindow x g → weilForm x g = ‖A x g‖ ^ 2 - ‖K x (A x g)‖ ^ 2) := by
  refine ⟨fun x g => Real.sqrt (weilForm x g), fun _ _ => 0, fun x _ v => ?_, fun x hx g hg => ?_⟩
  · simp only [norm_zero]; exact mul_nonneg (inv_nonneg.mpr Real.goldenRatio_pos.le) (norm_nonneg _)
  · simp only [norm_zero, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (hW x hx g hg)]; ring

/-- **The linear golden fold** (Tom: "Yes, linear fold"). A linear map `A x` from functions to a physical space `Hp`
and a linear internal map `K x : Hp → Hm` contracted by `φ⁻¹`, with the Weil form on windows equal to physical minus
internal. -/
structure LinearGoldenFold (Hp Hm : Type*) [NormedAddCommGroup Hp] [InnerProductSpace ℝ Hp]
    [NormedAddCommGroup Hm] [InnerProductSpace ℝ Hm] where
  A : ℝ → (ℝ → ℝ) →ₗ[ℝ] Hp
  K : ℝ → Hp →ₗ[ℝ] Hm
  K_contr : ∀ x : ℝ, 1 < x → ∀ v : Hp, ‖K x v‖ ≤ Real.goldenRatio⁻¹ * ‖v‖
  split : ∀ x : ℝ, 1 < x → ∀ g : ℝ → ℝ, IsWindow x g → weilForm x g = ‖A x g‖ ^ 2 - ‖K x (A x g)‖ ^ 2

/-- **A linear golden fold gives `ζ(s) ≠ 0` for `Re s > 1/2`** (the root's leaf), through the sealed golden fold. -/
theorem zeta_ne_zero_of_linearGoldenFold {Hp Hm : Type*} [NormedAddCommGroup Hp] [InnerProductSpace ℝ Hp]
    [NormedAddCommGroup Hm] [InnerProductSpace ℝ Hm] (F : LinearGoldenFold Hp Hm) :
    ∀ s : ℂ, 1 / 2 < s.re → riemannZeta s ≠ 0 :=
  RH.Window.zeta_ne_zero_of_golden_fold Hp Hm (fun x g => F.A x g) (fun x v => F.K x v) F.K_contr F.split

end RH.GoldenFold

#print axioms RH.GoldenFold.zeta_ne_zero_of_linearGoldenFold
