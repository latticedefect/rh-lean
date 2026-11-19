-- VENDORED from intake/raw/plans_2026-11-17/additive_overdraft/PoleWeight.lean@36317760a (whole file, sealed as it is; source sha256 78f4ebba8450fe2063e821f5fb47f726f2a39126dc816d614eea09333690b20b): only the import lines are mapped to the
-- build's modules.
-- Generator: scripts/seal_whole.py. Do not edit; regenerate.
import Mathlib
import Definitions.Def_U63_SectionsLevel
import Vendor.Nov14.SectionsLevel
import Theorems.Thm_RH_Sections_prime_of_mem_primesLe
import Theorems.Thm_RH_Sections_hasMellin_grass_eulerDet
import Theorems.Thm_RH_Sections_natCast_cpow_neg_re_im
import Theorems.Thm_RH_Sections_norm_natCast_cpow_neg_lt_one
import Theorems.Thm_RH_Sections_one_sub_cpow_ne_zero
import Theorems.Thm_RH_Sections_logDeriv_eulerDet
import Theorems.Thm_RH_Sections_local_factor_eq
import Theorems.Thm_RH_Sections_Ex_eq_archKernel_sub_logDeriv
import Theorems.Thm_RH_Sections_pfLevel_of_grass_completion
import Theorems.Thm_RH_Sections_riemannHypothesis_of_grass_completions
import Definitions.Def_U63_SectionsGrassmann
import Vendor.Nov14.SectionsGrassmann
import Theorems.Thm_RH_Sections_sum_powerset_neg_one_pow_mul_prod
import Theorems.Thm_RH_Sections_sum_powerset_dvd
import Theorems.Thm_RH_Sections_xi_nonneg
import Theorems.Thm_RH_Sections_summable_xi
import Theorems.Thm_RH_Sections_periodized_mul
import Theorems.Thm_RH_Sections_grass_periodized
import Theorems.Thm_RH_Sections_grass_periodized_eq
import Theorems.Thm_RH_Sections_roughTail_le
import Theorems.Thm_RH_Sections_grass_poleTerm
import Theorems.Thm_RH_Sections_grass_sub
import Theorems.Thm_RH_Sections_grass_periodizedReg
import Theorems.Thm_RH_Sections_grass_mem_sections
import Theorems.Thm_RH_Sections_hasMellin_finset_sum
import Theorems.Thm_RH_Sections_natCast_prod_cpow
import Theorems.Thm_RH_Sections_hasMellin_grass
import Theorems.Thm_RH_Sections_hasMellin_grass_sub_xi
import Theorems.Thm_RH_Sections_euler_error_le
import Theorems.Thm_RH_Sections_zeta_ne_zero_of_grass_close
import Definitions.Def_U63_Sections
import Vendor.Nov14.Sections
import Theorems.Thm_RH_Sections_mellinConvergent_dilate
import Theorems.Thm_RH_Sections_hasMellin_dilate_periodizedReg
import Theorems.Thm_RH_Sections_hasMellin_section_of_zeta_eq_zero
import Theorems.Thm_RH_Sections_wt_pos
import Theorems.Thm_RH_Sections_dualK_Ioc
import Theorems.Thm_RH_Sections_dualK_Ioi
import Theorems.Thm_RH_Sections_integrableOn_dualK_Ioc
import Theorems.Thm_RH_Sections_integral_dualK_Ioc
import Theorems.Thm_RH_Sections_integrableOn_dualK_Ioi
import Theorems.Thm_RH_Sections_integral_dualK_Ioi
import Theorems.Thm_RH_Sections_integrableOn_dualK
import Theorems.Thm_RH_Sections_integral_dualK
import Theorems.Thm_RH_Sections_mass_pos
import Theorems.Thm_RH_Sections_pointwise_le
import Theorems.Thm_RH_Sections_sq_le_of_forall
import Theorems.Thm_RH_Sections_mellin_bound
import Theorems.Thm_RH_Sections_zeta_ne_zero_of_close
import Theorems.Thm_RH_Sections_zeta_ne_zero_of_approx
import Theorems.Thm_RH_Sections_riemannHypothesis_of_approx
import Theorems.Thm_RH_Sections_riemannHypothesis_of_approx_xi
import Theorems.Thm_RH_Sections_tame_zero
import Theorems.Thm_RH_Sections_Tame_add
import Theorems.Thm_RH_Sections_Tame_smul
import Theorems.Thm_RH_Sections_Tame_dilate
import Theorems.Thm_RH_Sections_measurable_wt
import Theorems.Thm_RH_Sections_wt_le
import Theorems.Thm_RH_Sections_Tame_finiteNorm
import Theorems.Thm_RH_Sections_isBigO_exp_neg_mul_sq
import Theorems.Thm_RH_Sections_periodizedReg_eq
import Theorems.Thm_RH_Sections_tame_periodizedReg
import Theorems.Thm_RH_Sections_tame_xi
import Theorems.Thm_RH_Sections_tame_of_mem_sections
import Theorems.Thm_RH_Sections_finiteNorm_section_sub_xi
import Theorems.Thm_RH_Sections_zeta_ne_zero_of_section_close_xi
import Theorems.Thm_RH_Sections_riemannHypothesis_of_dist_xi
import Theorems.Thm_RH_Hammer_WeilCohnElkies_weilForm_eq_kernel_photon
import Theorems.Thm_RH_Hammer_WeilCohnElkies_integral_sq_Ex
import Theorems.Thm_RH_Hammer_WeilCohnElkies_photon_reads_pole
import Theorems.Thm_RH_Hammer_WeilCohnElkies_spectral_cossum_far
import Theorems.Thm_RH_Hammer_WeilCohnElkies_integrableOn_sq_Ex
import Theorems.Thm_RH_Hammer_WeilCohnElkies_integrableOn_sq_cossum
import Theorems.Thm_RH_Hammer_WeilCohnElkies_integrableOn_sq_Kx
import Theorems.Thm_RH_Hammer_WeilCohnElkies_fullLevel_succ_of_domination
import Theorems.Thm_RH_Thesis_Transfer_pfLevel_mono
import Theorems.Thm_RH_LevelThree_Band_Wire_riemannHypothesis_of_pfLevel_ge_four

/-!
# The photon weight of a completion, and the grass ladder door

A completion of the Grassmann determinant's level kernel at level `x` with photon weight `c` (the hypothesis of the door
`pfLevel_of_grass_completion`) gives `(2 − c) · poleMoment g² ≤ weilForm x g` on every level-`x` window `g`, photon-free or
not (`weilForm_ge_of_grass_completion`). So every window with a pole moment bounds the weight of every completion from
below (`two_sub_le_weight_of_grass_completion`), and a completion of weight at most `2` gives the whole Weil form at that
level, pole term included (`fullLevel_of_grass_completion`). The door `riemannHypothesis_of_grass_ladder` starts the
Cohn–Elkies domination ladder at such a level and gives the Riemann hypothesis.
-/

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

/-- **The grass ladder door.** At one integer level `n₀ ≥ 2`, a completion of the Grassmann determinant's level kernel with
photon weight `c ≤ 2` (far frequencies `s_j > log n₀`), and at every integer level `n ≥ n₀` a domination of the stretched
level-`n` kernel by the level-`(n + 1)` kernel up to far cosine terms (the hypothesis of `fullLevel_succ_of_domination`),
give Mathlib's `RiemannHypothesis`.
Proof path: the completion gives the whole Weil form at level `n₀` (`fullLevel_of_grass_completion`), each domination
carries it one level up, the whole form at a level gives its photon-free part, positivity passes down to every level
`≥ 4` (`pfLevel_mono`), and `riemannHypothesis_of_pfLevel_ge_four` closes. The route's open inputs are the dominations at
every level, with the base given by one completion instead of by a domination. -/
theorem riemannHypothesis_of_grass_ladder {n₀ : ℕ} (hn₀ : 2 ≤ n₀) {M : ℕ} (d s : Fin M → ℝ)
    (hs : ∀ j, Real.log (n₀ : ℝ) < s j) {c : ℝ} (hc : c ≤ 2)
    (h : ∀ τ : ℝ, 0 < τ → 0 ≤ archKernel τ
      - 2 * (logDeriv (eulerDet (primesLe (n₀ : ℝ))) ((1 / 2 : ℂ) + τ * Complex.I)).re
      + ∑ j, d j * Real.cos (τ * s j) + c * photonK (Real.log (n₀ : ℝ)) τ)
    (hdom : ∀ n : ℕ, n₀ ≤ n → ∃ ε : ℝ, ε ≤ 1 ∧ ∃ J : ℕ, ∃ e r : Fin J → ℝ,
      (∀ j, Real.log ((n : ℝ) + 1) < r j) ∧ ∀ τ, 0 < τ →
      (1 - ε) * (Kx n (Real.log ((n : ℝ) + 1) / Real.log n * τ)
        + 2 * photonK (Real.log n) (Real.log ((n : ℝ) + 1) / Real.log n * τ))
      ≤ Kx ((n : ℝ) + 1) τ + 2 * photonK (Real.log ((n : ℝ) + 1)) τ + ∑ j, e j * Real.cos (τ * r j)) :
    _root_.RiemannHypothesis := by
  have hfull : ∀ n : ℕ, n₀ ≤ n → FullLevel (n : ℝ) := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => exact fullLevel_of_grass_completion (by exact_mod_cast (show 1 < n₀ by omega)) d s hs hc h
    | succ k hk ih =>
      obtain ⟨ε, hε, J, e, r, hr, hd⟩ := hdom k hk
      have := fullLevel_succ_of_domination (by omega : 2 ≤ k) ih hε e r hr hd
      simpa using this
  refine RH.LevelThree.Band.Wire.riemannHypothesis_of_pfLevel_ge_four (fun n hn => ?_)
  have hP : RH.Thesis.Transfer.PFLevel ((max n n₀ : ℕ) : ℝ) := fun g hg _ => hfull _ (le_max_right _ _) g hg
  exact RH.Thesis.Transfer.pfLevel_mono (by exact_mod_cast (show 1 < n by omega))
    (by exact_mod_cast le_max_left n n₀) hP

end RH.Sections

#print axioms RH.Sections.weilForm_ge_of_grass_completion
#print axioms RH.Sections.two_sub_le_weight_of_grass_completion
#print axioms RH.Sections.fullLevel_of_grass_completion
#print axioms RH.Sections.riemannHypothesis_of_grass_ladder
