-- rh-lean's own (hint H105). The photon weight of a completion of the Grassmann determinant's level kernel: on every
-- level-`x` window, photon-free or not, a completion with photon weight `c` (the hypothesis of the intake door
-- `RH.Sections.pfLevel_of_grass_completion`) gives `(2 − c) · poleMoment² ≤ weilForm`. So every window with a pole
-- moment bounds the weight of every completion from below, and a completion of weight at most `2` gives the whole
-- Weil form at that level, pole term included.
import Mathlib
import SectionsLevel
import Theorems.Thm_RH_Hammer_WeilCohnElkies_weilForm_eq_kernel_photon
import Theorems.Thm_RH_Hammer_WeilCohnElkies_integral_sq_Ex
import Theorems.Thm_RH_Hammer_WeilCohnElkies_photon_reads_pole
import Theorems.Thm_RH_Hammer_WeilCohnElkies_spectral_cossum_far
import Theorems.Thm_RH_Hammer_WeilCohnElkies_integrableOn_sq_Ex
import Theorems.Thm_RH_Hammer_WeilCohnElkies_integrableOn_sq_cossum
import Theorems.Thm_RH_Hammer_WeilCohnElkies_integrableOn_sq_Kx

set_option autoImplicit false
noncomputable section

namespace RH.Sections

open RH.Thesis RH.Hammer.WeilCohnElkies MeasureTheory

/-- **A completion's photon weight against the whole form.** For `x > 1`: if frequencies `s_j > log x` with weights
`d_j` and a photon weight `c` make `archKernel τ − 2 Re (eulerDet'/eulerDet)(1/2 + iτ) + Σ_j d_j cos(τ s_j)
+ c · photonK (log x) τ` nonnegative for every `τ > 0`, then `(2 − c) · poleMoment g² ≤ weilForm x g` for every
level-`x` window `g`, with or without pole moment.
Proof path: the hypothesis is the one input of the door `pfLevel_of_grass_completion` at level `x`; this says what it
forces off the photon-free windows, where the far frequencies read nothing and the photon kernel reads the pole. -/
theorem weilForm_ge_of_grass_completion {x : ℝ} (hx : 1 < x) {M : ℕ} (d s : Fin M → ℝ)
    (hs : ∀ j, Real.log x < s j) (c : ℝ)
    (h : ∀ τ : ℝ, 0 < τ → 0 ≤ archKernel τ - 2 * (logDeriv (eulerDet (primesLe x)) ((1 / 2 : ℂ) + τ * Complex.I)).re
      + ∑ j, d j * Real.cos (τ * s j) + c * photonK (Real.log x) τ)
    {g : ℝ → ℝ} (hg : IsWindow x g) :
    (2 - c) * poleMoment g ^ 2 ≤ weilForm x g := by
  have hE : ∀ τ : ℝ, 0 < τ → 0 ≤ Ex x τ + ∑ j, d j * Real.cos (τ * s j) + c * photonK (Real.log x) τ := by
    intro τ hτ
    rw [Ex_eq_archKernel_sub_logDeriv]
    exact h τ hτ
  set D : ℝ → ℝ := fun τ => ∑ j, d j * Real.cos (τ * s j) with hDdef
  have hK := integrableOn_sq_Ex hg
  have hD := integrableOn_sq_cossum hg d s
  have hD0 := spectral_cossum_far hg d s hs
  obtain ⟨hP, hP0⟩ := photon_reads_pole hg (le_refl (Real.log x))
  have hsum : ∫ τ in Set.Ioi (0:ℝ), cosTransform g τ ^ 2 * (Ex x τ + D τ + c * photonK (Real.log x) τ)
      = (∫ τ in Set.Ioi (0:ℝ), cosTransform g τ ^ 2 * Ex x τ)
        + (∫ τ in Set.Ioi (0:ℝ), cosTransform g τ ^ 2 * D τ)
        + c * ∫ τ in Set.Ioi (0:ℝ), cosTransform g τ ^ 2 * photonK (Real.log x) τ := by
    have h3 : IntegrableOn (fun τ => cosTransform g τ ^ 2 * Ex x τ + cosTransform g τ ^ 2 * D τ) (Set.Ioi 0) :=
      hK.add hD
    have h4 : IntegrableOn (fun τ => c * (cosTransform g τ ^ 2 * photonK (Real.log x) τ)) (Set.Ioi 0) :=
      hP.const_mul c
    calc ∫ τ in Set.Ioi (0:ℝ), cosTransform g τ ^ 2 * (Ex x τ + D τ + c * photonK (Real.log x) τ)
        = ∫ τ in Set.Ioi (0:ℝ), ((cosTransform g τ ^ 2 * Ex x τ + cosTransform g τ ^ 2 * D τ)
            + c * (cosTransform g τ ^ 2 * photonK (Real.log x) τ)) := by congr 1; ext τ; ring
      _ = (∫ τ in Set.Ioi (0:ℝ), (cosTransform g τ ^ 2 * Ex x τ + cosTransform g τ ^ 2 * D τ))
            + ∫ τ in Set.Ioi (0:ℝ), c * (cosTransform g τ ^ 2 * photonK (Real.log x) τ) := integral_add h3 h4
      _ = _ := by rw [integral_add hK hD, integral_const_mul]
  have hnn : 0 ≤ ∫ τ in Set.Ioi (0:ℝ), cosTransform g τ ^ 2 * (Ex x τ + D τ + c * photonK (Real.log x) τ) :=
    setIntegral_nonneg measurableSet_Ioi fun τ hτ => mul_nonneg (sq_nonneg _) (hE τ hτ)
  rw [hsum, hD0, hP0, integral_sq_Ex hx hg] at hnn
  have hKx := integrableOn_sq_Kx hg
  have hsplit : ∫ τ in Set.Ioi (0:ℝ), cosTransform g τ ^ 2 * (Kx x τ + 2 * photonK (Real.log x) τ)
      = (∫ τ in Set.Ioi (0:ℝ), cosTransform g τ ^ 2 * Kx x τ)
        + 2 * ∫ τ in Set.Ioi (0:ℝ), cosTransform g τ ^ 2 * photonK (Real.log x) τ := by
    rw [← integral_const_mul, ← integral_add hKx (hP.const_mul 2)]
    congr 1; ext τ; ring
  rw [weilForm_eq_kernel_photon hg, hsplit, hP0]
  set I := ∫ τ in Set.Ioi (0:ℝ), cosTransform g τ ^ 2 * Kx x τ
  set P := poleMoment g ^ 2
  have hpi := Real.pi_pos
  have key : 1 / Real.pi * (I + 2 * (Real.pi * P)) - (2 - c) * P = (I + c * (Real.pi * P)) / Real.pi := by
    field_simp; ring
  have hq : 0 ≤ (I + c * (Real.pi * P)) / Real.pi := div_nonneg (by linarith) hpi.le
  linarith

/-- **Every window with a pole moment bounds every completion's weight from below.** Under the hypothesis of
`weilForm_ge_of_grass_completion`, `2 − weilForm x g / poleMoment g² ≤ c` for every level-`x` window `g` with
`poleMoment g ≠ 0`.
Proof path: a window whose Weil form is small against its pole moment leaves the door `pfLevel_of_grass_completion` no
photon weight below `2` by more than that ratio. -/
theorem two_sub_le_weight_of_grass_completion {x : ℝ} (hx : 1 < x) {M : ℕ} (d s : Fin M → ℝ)
    (hs : ∀ j, Real.log x < s j) (c : ℝ)
    (h : ∀ τ : ℝ, 0 < τ → 0 ≤ archKernel τ - 2 * (logDeriv (eulerDet (primesLe x)) ((1 / 2 : ℂ) + τ * Complex.I)).re
      + ∑ j, d j * Real.cos (τ * s j) + c * photonK (Real.log x) τ)
    {g : ℝ → ℝ} (hg : IsWindow x g) (hM : poleMoment g ≠ 0) :
    2 - weilForm x g / poleMoment g ^ 2 ≤ c := by
  have hb := weilForm_ge_of_grass_completion hx d s hs c h hg
  have hP : 0 < poleMoment g ^ 2 := by positivity
  have : 2 - c ≤ weilForm x g / poleMoment g ^ 2 := by
    rw [le_div_iff₀ hP]; linarith
  linarith

/-- **A completion of weight at most `2` gives the whole level.** Under the hypothesis of
`weilForm_ge_of_grass_completion` with `c ≤ 2`, `weilForm x g ≥ 0` on every level-`x` window, pole term included
(`FullLevel x`).
Proof path: the door `pfLevel_of_grass_completion` reads only photon-free windows; at weight `≤ 2` its input gives the
whole form at the level. -/
theorem fullLevel_of_grass_completion {x : ℝ} (hx : 1 < x) {M : ℕ} (d s : Fin M → ℝ)
    (hs : ∀ j, Real.log x < s j) {c : ℝ} (hc : c ≤ 2)
    (h : ∀ τ : ℝ, 0 < τ → 0 ≤ archKernel τ - 2 * (logDeriv (eulerDet (primesLe x)) ((1 / 2 : ℂ) + τ * Complex.I)).re
      + ∑ j, d j * Real.cos (τ * s j) + c * photonK (Real.log x) τ) :
    FullLevel x := by
  intro g hg
  have hb := weilForm_ge_of_grass_completion hx d s hs c h hg
  have : 0 ≤ (2 - c) * poleMoment g ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
  linarith

end RH.Sections

#print axioms RH.Sections.weilForm_ge_of_grass_completion
#print axioms RH.Sections.two_sub_le_weight_of_grass_completion
#print axioms RH.Sections.fullLevel_of_grass_completion
