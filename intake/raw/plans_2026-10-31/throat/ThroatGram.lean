import Definitions.Def_RH_Thesis_WeilForm
import Theorems.Thm_RH_Thesis_Golden_archKernel_mono
import Theorems.Thm_RH_Thesis_weil_criterion_windows_proved
import Theorems.Thm_RH_Window_leaf_of_thesisRH
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# The throat Gram (2026-10-31; Tom: "try the throat gram in lean"; LIVE_PROOF §7.12.6 track K3)

The archimedean form split into a positive throat square and a negative band (`arch_split`); the negative band confined
to low frequency (`kNeg_eq_zero_of_ge`) and bounded by the zero-frequency depth (`kNeg_le`, `negBand_le`); and the door:
positive side a squared norm, negative side (negative band + prime comb) at most the photon's square ⇒ the leaf
(`zeta_ne_zero_of_throat_gram`). LSP-checked at the pin, pure trio. Intake (not built).

K3 (the window form as a Gram matrix of level vectors with a throat component) is as hard as RH itself: the level sees ζ only through its Eisenstein (photon) vector, whose data are special values of ζ, never its zeros, so an identity built from level data alone that carried level positivity onto ζ's window form would prove RH from theorems already proved; the new input must come on the throat side or in the prime comb.
-/

open RH.Thesis MeasureTheory

namespace RH.Thesis.Throat

noncomputable def kPos (τ : ℝ) : ℝ := max (archKernel τ) 0
noncomputable def kNeg (τ : ℝ) : ℝ := max (-archKernel τ) 0

lemma k_eq (τ : ℝ) : archKernel τ = kPos τ - kNeg τ := by
  unfold kPos kNeg
  rcases le_total 0 (archKernel τ) with h | h
  · rw [max_eq_left h, max_eq_right (by linarith)]; ring
  · rw [max_eq_right h, max_eq_left (by linarith)]; ring

theorem arch_split (g : ℝ → ℝ)
    (hP : IntegrableOn (fun τ => cosTransform g τ ^ 2 * kPos τ) (Set.Ioi 0))
    (hN : IntegrableOn (fun τ => cosTransform g τ ^ 2 * kNeg τ) (Set.Ioi 0)) :
    (∫ τ in Set.Ioi (0 : ℝ), cosTransform g τ ^ 2 * archKernel τ)
      = (∫ τ in Set.Ioi (0 : ℝ), cosTransform g τ ^ 2 * kPos τ)
        - ∫ τ in Set.Ioi (0 : ℝ), cosTransform g τ ^ 2 * kNeg τ := by
  rw [← integral_sub hP hN]
  congr 1; funext τ; rw [k_eq]; ring

theorem kNeg_eq_zero_of_ge {τ₁ τ : ℝ} (h0 : 0 ≤ τ₁) (hk : 0 ≤ archKernel τ₁) (hτ : τ₁ ≤ τ) : kNeg τ = 0 := by
  unfold kNeg
  have := RH.Thesis.Golden.archKernel_mono h0 hτ
  exact max_eq_right (by linarith)

theorem kNeg_le {τ : ℝ} (hτ : 0 ≤ τ) : 0 ≤ kNeg τ ∧ kNeg τ ≤ max (-archKernel 0) 0 := by
  unfold kNeg
  refine ⟨le_max_right _ _, ?_⟩
  have := RH.Thesis.Golden.archKernel_mono le_rfl hτ
  apply max_le_max _ le_rfl
  linarith

theorem negBand_le (g : ℝ → ℝ) {τ₁ : ℝ} (h0 : 0 ≤ τ₁) (hk : 0 ≤ archKernel τ₁)
    (hN : IntegrableOn (fun τ => cosTransform g τ ^ 2 * kNeg τ) (Set.Ioi 0))
    (hL : IntegrableOn (fun τ => cosTransform g τ ^ 2) (Set.Ioo 0 τ₁)) :
    (∫ τ in Set.Ioi (0 : ℝ), cosTransform g τ ^ 2 * kNeg τ)
      ≤ max (-archKernel 0) 0 * ∫ τ in Set.Ioo (0 : ℝ) τ₁, cosTransform g τ ^ 2 := by
  have hind : (∫ τ in Set.Ioi (0 : ℝ), cosTransform g τ ^ 2 * kNeg τ)
      = ∫ τ in Set.Ioi (0 : ℝ), (Set.Ioo (0 : ℝ) τ₁).indicator (fun τ => cosTransform g τ ^ 2 * kNeg τ) τ := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro τ hτ
    by_cases h : τ ∈ Set.Ioo (0 : ℝ) τ₁
    · rw [Set.indicator_of_mem h]
    · rw [Set.indicator_of_notMem h]
      simp only [Set.mem_Ioo, not_and, not_lt] at h
      show cosTransform g τ ^ 2 * kNeg τ = 0
      rw [kNeg_eq_zero_of_ge h0 hk (h hτ), mul_zero]
  have hset : Set.Ioi (0 : ℝ) ∩ Set.Ioo (0 : ℝ) τ₁ = Set.Ioo 0 τ₁ :=
    Set.inter_eq_right.mpr (fun τ hτ => hτ.1)
  have hsplit : (∫ τ in Set.Ioi (0 : ℝ), cosTransform g τ ^ 2 * kNeg τ)
      = ∫ τ in Set.Ioo (0 : ℝ) τ₁, cosTransform g τ ^ 2 * kNeg τ := by
    rw [hind, setIntegral_indicator measurableSet_Ioo, hset]
  rw [hsplit, ← integral_const_mul]
  apply setIntegral_mono_on (hN.mono_set (fun τ hτ => hτ.1)) (hL.const_mul _) measurableSet_Ioo
  intro τ hτ
  rw [mul_comm (max _ _)]
  exact mul_le_mul_of_nonneg_left (kNeg_le hτ.1.le).2 (sq_nonneg _)

theorem zeta_ne_zero_of_throat_gram (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (A : ℝ → (ℝ → ℝ) → H) (u : ℝ → H) (hu : ∀ x, 1 < x → ‖u x‖ ≤ 1)
    (hint : ∀ x, 1 < x → ∀ g, IsWindow x g →
      IntegrableOn (fun τ => cosTransform g τ ^ 2 * kPos τ) (Set.Ioi 0) ∧
      IntegrableOn (fun τ => cosTransform g τ ^ 2 * kNeg τ) (Set.Ioi 0))
    (hpos : ∀ x, 1 < x → ∀ g, IsWindow x g →
      2 * poleMoment g ^ 2 + (1 / Real.pi) * (∫ τ in Set.Ioi (0 : ℝ), cosTransform g τ ^ 2 * kPos τ) = ‖A x g‖ ^ 2)
    (hneg : ∀ x, 1 < x → ∀ g, IsWindow x g →
      (1 / Real.pi) * (∫ τ in Set.Ioi (0 : ℝ), cosTransform g τ ^ 2 * kNeg τ) + 2 * primeComb x g
        ≤ (inner ℝ (u x) (A x g)) ^ 2) :
    ∀ s : ℂ, 1 / 2 < s.re → riemannZeta s ≠ 0 := by
  apply RH.Window.leaf_of_thesisRH
  apply RH.Thesis.weil_criterion_windows_proved
  intro x hx g hg
  obtain ⟨hP, hN⟩ := hint x hx g hg
  have hcs : (inner ℝ (u x) (A x g)) ^ 2 ≤ ‖A x g‖ ^ 2 := by
    have h1 := abs_real_inner_le_norm (u x) (A x g)
    have h2 : ‖u x‖ * ‖A x g‖ ≤ ‖A x g‖ := by
      have := hu x hx
      nlinarith [norm_nonneg (A x g), norm_nonneg (u x)]
    have h3 : |inner ℝ (u x) (A x g)| ≤ ‖A x g‖ := le_trans h1 h2
    calc (inner ℝ (u x) (A x g)) ^ 2 = |inner ℝ (u x) (A x g)| ^ 2 := (sq_abs _).symm
      _ ≤ ‖A x g‖ ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h3 2
  unfold weilForm
  rw [arch_split g hP hN]
  have := hpos x hx g hg
  have := hneg x hx g hg
  nlinarith

end RH.Thesis.Throat
