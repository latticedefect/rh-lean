import Definitions.Def_RH_Thesis_Transfer
import Theorems.Thm_RH_Thesis_LevyEnergy_autocorr_eq_spectral_real
import Theorems.Thm_RH_Thesis_CC_integrable_cosTransform_sq
import Theorems.Thm_RH_ConnectWeil_archWin_all
import Theorems.Thm_RH_Thesis_CC_exists_Qpre
import Theorems.Thm_RH_Thesis_CC_cosTransform_Q
import Theorems.Thm_RH_Thesis_CC_window_hasCompactSupport
import Vendor.Nov01.ConnectWeil
import Theorems.Thm_RH_Stitch_B2_photonFree_le_two
import Theorems.Thm_RH_Thesis_PhotonFree_zeta_ne_zero_of_photonFree
import Theorems.Thm_RH_riemann_hypothesis_of_zeta_ne_zero
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.NumberTheory.SumPrimeReciprocals
import Vendor.Nov01.WeilBridge
import Definitions.Def_RH_HodgeRealisation
import Theorems.Thm_RH_HodgeRealisation_rh_of_hodgeRealisation
import Mathlib.LinearAlgebra.Projection
import Theorems.Thm_RH_Thesis_Golden_cosTransform_dilate
import Theorems.Thm_RH_Plans_DigammaFix_ArchLogSharp_archKernel_ge_log_sharp
import Theorems.Thm_RH_Plans_DigammaFix_ArchLogSharp_archKernel_le_log_sharp

/-! # The Weil analogue of the Cohn–Elkies magic function

Viazovska's sphere-packing proof is a positivity certificate: a function whose Fourier side has the right signs.  The Weil
analogue at level `x`: a cosine sum `η(τ) = Σ cᵢ cos(tᵢ τ)` whose frequencies `tᵢ` all lie beyond the support of a level-`x`
window's autocorrelation (`tᵢ > log x`), so `∫ ĥ² η = 0` for every level-`x` window, and which lifts the photon-free kernel
`(τ² + ¼)² K_x(τ)` to `≥ 0`.  Then photon-free positivity holds at level `x`. -/

open RH.Thesis MeasureTheory
open scoped ArithmeticFunction

/-- The level-`x` Weil kernel: Weil's archimedean kernel minus the prime comb, as a function of the frequency. -/
noncomputable def Kx (x τ : ℝ) : ℝ :=
  archKernel τ - 2 * ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, Λ n / Real.sqrt n * Real.cos (τ * Real.log n)

/-- **A Weil magic function at level `x`.** -/
structure WeilMagic (x : ℝ) where
  N : ℕ
  c : Fin N → ℝ
  t : Fin N → ℝ
  far : ∀ i, Real.log x < t i
  lift : ∀ τ, 0 < τ → 0 ≤ (τ ^ 2 + 1 / 4) ^ 2 * Kx x τ + ∑ i, c i * Real.cos (τ * t i)

lemma autocorr_eq_zero_of_far {x t : ℝ} {g : ℝ → ℝ} (hg : IsWindow x g) (ht : Real.log x < t) :
    autocorr g t = 0 := by
  unfold autocorr
  have : (fun w => g w * g (w + t)) = fun _ => 0 := by
    funext w
    by_cases h1 : Real.log x / 2 < |w|
    · rw [hg.support w h1, zero_mul]
    · have : Real.log x / 2 < |w + t| := by
        rw [not_lt] at h1
        have := (abs_le.mp h1).1
        exact lt_of_lt_of_le (by linarith) (le_abs_self _)
      rw [hg.support (w + t) this, mul_zero]
  rw [this, integral_zero]

lemma spectral_cos_far {x t : ℝ} {h : ℝ → ℝ} (hh : IsWindow x h) (ht : Real.log x < t) :
    ∫ τ in Set.Ioi (0:ℝ), cosTransform h τ ^ 2 * Real.cos (τ * t) = 0 := by
  have e := RH.Thesis.LevyEnergy.autocorr_eq_spectral_real hh t
  rw [autocorr_eq_zero_of_far hh ht] at e
  have hpi : (1 / Real.pi) ≠ 0 := by positivity
  exact (mul_eq_zero.mp e.symm).resolve_left hpi

lemma integrableOn_sq_cos {x : ℝ} {g : ℝ → ℝ} (hg : IsWindow x g) (s : ℝ) :
    IntegrableOn (fun τ => cosTransform g τ ^ 2 * Real.cos (τ * s)) (Set.Ioi 0) := by
  refine Integrable.integrableOn ?_
  refine (RH.Thesis.CC.integrable_cosTransform_sq hg).mul_bdd (c := 1) ?_ ?_
  · exact (Real.continuous_cos.comp (continuous_id.mul continuous_const)).aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun τ => by simpa using Real.abs_cos_le_one (τ * s)

/-- **Weil's form on a photon-free level-`x` window is `(1/π) ∫ ĝ² K_x`.** -/
theorem weilForm_eq_Kx {x : ℝ} {g : ℝ → ℝ} (hg : IsWindow x g) (hM : poleMoment g = 0) :
    weilForm x g = (1 / Real.pi) * ∫ τ in Set.Ioi (0:ℝ), cosTransform g τ ^ 2 * Kx x τ := by
  have hA := RH.ConnectWeil.archWin_all x g hg
  set S := Finset.Icc 1 ⌊x⌋₊
  have hP : primeComb x g = (1 / Real.pi) * ∑ n ∈ S, Λ n / Real.sqrt n *
      ∫ τ in Set.Ioi (0:ℝ), cosTransform g τ ^ 2 * Real.cos (τ * Real.log n) := by
    unfold primeComb
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun n _ => ?_
    rw [RH.Thesis.LevyEnergy.autocorr_eq_spectral_real hg]; ring
  have hint : ∀ n ∈ S, IntegrableOn
      (fun τ => cosTransform g τ ^ 2 * (Λ n / Real.sqrt n * Real.cos (τ * Real.log n))) (Set.Ioi 0) := by
    intro n _
    have := (integrableOn_sq_cos hg (Real.log n)).const_mul (Λ n / Real.sqrt n)
    refine MeasureTheory.IntegrableOn.congr_fun this (fun τ _ => by ring) measurableSet_Ioi
  have hsum : ∫ τ in Set.Ioi (0:ℝ), cosTransform g τ ^ 2 *
      ∑ n ∈ S, Λ n / Real.sqrt n * Real.cos (τ * Real.log n)
      = ∑ n ∈ S, Λ n / Real.sqrt n * ∫ τ in Set.Ioi (0:ℝ), cosTransform g τ ^ 2 * Real.cos (τ * Real.log n) := by
    simp_rw [Finset.mul_sum]
    rw [integral_finsetSum S hint]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [← integral_const_mul]; congr 1; ext τ; ring
  have hIs : IntegrableOn (fun τ => cosTransform g τ ^ 2 *
      (2 * ∑ n ∈ S, Λ n / Real.sqrt n * Real.cos (τ * Real.log n))) (Set.Ioi 0) := by
    have := (integrable_finsetSum S hint).const_mul 2
    refine MeasureTheory.IntegrableOn.congr_fun this (fun τ _ => ?_) measurableSet_Ioi
    simp only [Finset.mul_sum]; refine Finset.sum_congr rfl fun n _ => by ring
  unfold weilForm Kx
  rw [hM, hP]
  simp_rw [mul_sub]
  rw [integral_sub hA hIs]
  have e2 : ∫ τ in Set.Ioi (0:ℝ), cosTransform g τ ^ 2 * (2 * ∑ n ∈ S, Λ n / Real.sqrt n * Real.cos (τ * Real.log n))
      = 2 * ∫ τ in Set.Ioi (0:ℝ), cosTransform g τ ^ 2 * ∑ n ∈ S, Λ n / Real.sqrt n * Real.cos (τ * Real.log n) := by
    rw [← integral_const_mul]; congr 1; ext τ; ring
  rw [e2, hsum]; ring

/-- **The Weil–Cohn–Elkies theorem: a magic function at level `x` gives photon-free positivity at level `x`.** -/
theorem pfLevel_of_magic {x : ℝ} (hx : 1 < x) (M : WeilMagic x) : RH.Thesis.Transfer.PFLevel x := by
  intro g hg hM
  obtain ⟨h, hh, hgh⟩ := RH.Thesis.CC.exists_Qpre hx hg hM
  have hc : HasCompactSupport h := RH.Thesis.CC.window_hasCompactSupport hh
  have hghat : ∀ τ, cosTransform g τ = (τ ^ 2 + 1 / 4) * cosTransform h τ := by
    intro τ
    have : g = fun w => h w / 4 - deriv (deriv h) w := funext hgh
    rw [this]; exact RH.Thesis.CC.cosTransform_Q hh.smooth hc τ
  rw [weilForm_eq_Kx hg hM]
  refine mul_nonneg (by positivity) ?_
  -- rewrite ĝ² K = ĥ² ((τ²+¼)² K + η) − ĥ² η, and ∫ ĥ² η = 0
  set η : ℝ → ℝ := fun τ => ∑ i, M.c i * Real.cos (τ * M.t i)
  have hηint : IntegrableOn (fun τ => cosTransform h τ ^ 2 * η τ) (Set.Ioi 0) := by
    have := integrable_finsetSum (Finset.univ : Finset (Fin M.N))
      (fun i _ => (integrableOn_sq_cos hh (M.t i)).const_mul (M.c i))
    refine MeasureTheory.IntegrableOn.congr_fun this (fun τ _ => ?_) measurableSet_Ioi
    simp only [η, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
  have hη0 : ∫ τ in Set.Ioi (0:ℝ), cosTransform h τ ^ 2 * η τ = 0 := by
    have hs : ∀ i ∈ (Finset.univ : Finset (Fin M.N)), IntegrableOn
        (fun τ => cosTransform h τ ^ 2 * (M.c i * Real.cos (τ * M.t i))) (Set.Ioi 0) := fun i _ =>
      MeasureTheory.IntegrableOn.congr_fun ((integrableOn_sq_cos hh (M.t i)).const_mul (M.c i)) (fun τ _ => by ring) measurableSet_Ioi
    simp only [η, Finset.mul_sum]
    rw [integral_finsetSum _ hs]
    refine Finset.sum_eq_zero fun i _ => ?_
    have : ∫ τ in Set.Ioi (0:ℝ), cosTransform h τ ^ 2 * (M.c i * Real.cos (τ * M.t i))
        = M.c i * ∫ τ in Set.Ioi (0:ℝ), cosTransform h τ ^ 2 * Real.cos (τ * M.t i) := by
      rw [← integral_const_mul]; congr 1; ext τ; ring
    rw [this, spectral_cos_far hh (M.far i), mul_zero]
  have hGK : IntegrableOn (fun τ => cosTransform g τ ^ 2 * Kx x τ) (Set.Ioi 0) := by
    have hA := RH.ConnectWeil.archWin_all x g hg
    have hP : IntegrableOn (fun τ => cosTransform g τ ^ 2 *
        (2 * ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, Λ n / Real.sqrt n * Real.cos (τ * Real.log n))) (Set.Ioi 0) := by
      refine MeasureTheory.IntegrableOn.congr_fun (integrable_finsetSum (Finset.Icc 1 ⌊x⌋₊) (fun n _ =>
        (integrableOn_sq_cos hg (Real.log n)).const_mul (2 * (Λ n / Real.sqrt n))))
        (fun τ _ => ?_) measurableSet_Ioi
      simp only [Finset.mul_sum]; refine Finset.sum_congr rfl fun n _ => by ring
    exact MeasureTheory.IntegrableOn.congr_fun (hA.sub hP) (fun τ _ => by simp only [Pi.sub_apply, Kx]; ring) measurableSet_Ioi
  have hsplit : ∫ τ in Set.Ioi (0:ℝ), cosTransform g τ ^ 2 * Kx x τ
      = (∫ τ in Set.Ioi (0:ℝ), cosTransform h τ ^ 2 * ((τ ^ 2 + 1 / 4) ^ 2 * Kx x τ + η τ))
        - ∫ τ in Set.Ioi (0:ℝ), cosTransform h τ ^ 2 * η τ := by
    have hL : IntegrableOn (fun τ => cosTransform h τ ^ 2 * ((τ ^ 2 + 1 / 4) ^ 2 * Kx x τ)) (Set.Ioi 0) :=
      MeasureTheory.IntegrableOn.congr_fun hGK (fun τ _ => by rw [hghat]; ring) measurableSet_Ioi
    have e1 : ∫ τ in Set.Ioi (0:ℝ), cosTransform g τ ^ 2 * Kx x τ
        = ∫ τ in Set.Ioi (0:ℝ), cosTransform h τ ^ 2 * ((τ ^ 2 + 1 / 4) ^ 2 * Kx x τ) :=
      setIntegral_congr_fun measurableSet_Ioi (fun τ _ => by rw [hghat]; ring)
    have e2 : ∫ τ in Set.Ioi (0:ℝ), cosTransform h τ ^ 2 * ((τ ^ 2 + 1 / 4) ^ 2 * Kx x τ + η τ)
        = (∫ τ in Set.Ioi (0:ℝ), cosTransform h τ ^ 2 * ((τ ^ 2 + 1 / 4) ^ 2 * Kx x τ))
          + ∫ τ in Set.Ioi (0:ℝ), cosTransform h τ ^ 2 * η τ := by
      rw [← integral_add hL hηint]; congr 1; ext τ; ring
    rw [e1]; exact eq_sub_of_add_eq e2.symm
  rw [hsplit, hη0, sub_zero]
  refine setIntegral_nonneg measurableSet_Ioi fun τ hτ => ?_
  exact mul_nonneg (sq_nonneg _) (M.lift τ hτ)



/-! ## The density (Laplace-transform) form: frequencies spread continuously beyond `log x` -/

/-- **A Weil magic density at level `x`**: `η(τ) = ∫_{t > log x} ρ(t) cos(τ t) dt`, the form Viazovska's magic function
takes (a Laplace transform in the modular variable).  `meas` is the measurability of `η` (automatic for concrete `ρ`). -/
structure WeilMagicD (x : ℝ) where
  ρ : ℝ → ℝ
  int : IntegrableOn ρ (Set.Ioi (Real.log x))
  meas : AEStronglyMeasurable (fun τ => ∫ t in Set.Ioi (Real.log x), ρ t * Real.cos (τ * t))
    (volume.restrict (Set.Ioi 0))
  lift : ∀ τ, 0 < τ → 0 ≤ (τ ^ 2 + 1 / 4) ^ 2 * Kx x τ + ∫ t in Set.Ioi (Real.log x), ρ t * Real.cos (τ * t)

/-- **Windows cannot see frequencies beyond their reach (Fubini form).** -/
lemma spectral_density_far {x : ℝ} {h : ℝ → ℝ} (hh : IsWindow x h) {ρ : ℝ → ℝ}
    (hρ : IntegrableOn ρ (Set.Ioi (Real.log x))) :
    ∫ τ in Set.Ioi (0:ℝ), cosTransform h τ ^ 2 * ∫ t in Set.Ioi (Real.log x), ρ t * Real.cos (τ * t) = 0 := by
  set L := Real.log x
  have hc : Continuous (cosTransform h) := RH.ConnectWeil.cosTransform_continuous hh
  have hsq : Integrable (fun τ => cosTransform h τ ^ 2) (volume.restrict (Set.Ioi 0)) :=
    (RH.Thesis.CC.integrable_cosTransform_sq hh).integrableOn
  have hprod : Integrable (Function.uncurry fun (τ t : ℝ) => cosTransform h τ ^ 2 * (ρ t * Real.cos (τ * t)))
      ((volume.restrict (Set.Ioi 0)).prod (volume.restrict (Set.Ioi L))) := by
    have hdom : Integrable (fun p : ℝ × ℝ => cosTransform h p.1 ^ 2 * |ρ p.2|)
        ((volume.restrict (Set.Ioi 0)).prod (volume.restrict (Set.Ioi L))) := hsq.mul_prod hρ.abs
    refine hdom.mono' ?_ (Filter.Eventually.of_forall fun p => ?_)
    · have h1 : AEStronglyMeasurable (fun p : ℝ × ℝ => cosTransform h p.1 ^ 2 * Real.cos (p.1 * p.2))
          ((volume.restrict (Set.Ioi 0)).prod (volume.restrict (Set.Ioi L))) :=
        ((hc.comp continuous_fst).pow 2 |>.mul (Real.continuous_cos.comp
          (continuous_fst.mul continuous_snd))).aestronglyMeasurable
      have h2 : AEStronglyMeasurable (fun p : ℝ × ℝ => ρ p.2)
          ((volume.restrict (Set.Ioi 0)).prod (volume.restrict (Set.Ioi L))) := hρ.1.comp_snd
      refine (h1.mul h2).congr (Filter.Eventually.of_forall fun p => ?_)
      dsimp [Function.uncurry]; ring
    · dsimp [Function.uncurry]
      rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg _)]
      have : |Real.cos (p.1 * p.2)| ≤ 1 := Real.abs_cos_le_one _
      have h0 : 0 ≤ cosTransform h p.1 ^ 2 := sq_nonneg _
      have h3 : 0 ≤ |ρ p.2| := abs_nonneg _
      nlinarith [mul_le_mul_of_nonneg_left this h3]
  have hswap := MeasureTheory.integral_integral_swap hprod
  have lhs : ∫ τ in Set.Ioi (0:ℝ), cosTransform h τ ^ 2 * ∫ t in Set.Ioi L, ρ t * Real.cos (τ * t)
      = ∫ τ in Set.Ioi (0:ℝ), ∫ t in Set.Ioi L, cosTransform h τ ^ 2 * (ρ t * Real.cos (τ * t)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun τ _ => ?_
    rw [integral_const_mul]
  rw [lhs, hswap]
  refine (setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_).trans (integral_zero _ _)
  have : ∫ τ in Set.Ioi (0:ℝ), cosTransform h τ ^ 2 * (ρ t * Real.cos (τ * t))
      = ρ t * ∫ τ in Set.Ioi (0:ℝ), cosTransform h τ ^ 2 * Real.cos (τ * t) := by
    rw [← integral_const_mul]; congr 1; ext τ; ring
  rw [this, spectral_cos_far hh ht, mul_zero]

/-- **Weil–Cohn–Elkies, density form: a magic density at level `x` gives photon-free positivity at level `x`.** -/
theorem pfLevel_of_magicD {x : ℝ} (hx : 1 < x) (M : WeilMagicD x) : RH.Thesis.Transfer.PFLevel x := by
  intro g hg hM
  obtain ⟨h, hh, hgh⟩ := RH.Thesis.CC.exists_Qpre hx hg hM
  have hc : HasCompactSupport h := RH.Thesis.CC.window_hasCompactSupport hh
  have hghat : ∀ τ, cosTransform g τ = (τ ^ 2 + 1 / 4) * cosTransform h τ := by
    intro τ
    have : g = fun w => h w / 4 - deriv (deriv h) w := funext hgh
    rw [this]; exact RH.Thesis.CC.cosTransform_Q hh.smooth hc τ
  rw [weilForm_eq_Kx hg hM]
  refine mul_nonneg (by positivity) ?_
  set L := Real.log x
  set η : ℝ → ℝ := fun τ => ∫ t in Set.Ioi L, M.ρ t * Real.cos (τ * t)
  have hb : ∀ τ, ‖η τ‖ ≤ ∫ t in Set.Ioi L, |M.ρ t| := by
    intro τ
    refine (norm_integral_le_integral_norm _).trans ?_
    refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun t => norm_nonneg _) M.int.abs
      (Filter.Eventually.of_forall fun t => ?_)
    show ‖M.ρ t * Real.cos (τ * t)‖ ≤ |M.ρ t|
    rw [Real.norm_eq_abs, abs_mul]
    have := Real.abs_cos_le_one (τ * t)
    nlinarith [abs_nonneg (M.ρ t)]
  have hηint : IntegrableOn (fun τ => cosTransform h τ ^ 2 * η τ) (Set.Ioi 0) :=
    (RH.Thesis.CC.integrable_cosTransform_sq hh).integrableOn.mul_bdd (c := ∫ t in Set.Ioi L, |M.ρ t|) M.meas
      (Filter.Eventually.of_forall hb)
  have hη0 : ∫ τ in Set.Ioi (0:ℝ), cosTransform h τ ^ 2 * η τ = 0 := spectral_density_far hh M.int
  have hGK : IntegrableOn (fun τ => cosTransform g τ ^ 2 * Kx x τ) (Set.Ioi 0) := by
    have hA := RH.ConnectWeil.archWin_all x g hg
    have hP : IntegrableOn (fun τ => cosTransform g τ ^ 2 *
        (2 * ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, Λ n / Real.sqrt n * Real.cos (τ * Real.log n))) (Set.Ioi 0) := by
      refine MeasureTheory.IntegrableOn.congr_fun (integrable_finsetSum (Finset.Icc 1 ⌊x⌋₊) (fun n _ =>
        (integrableOn_sq_cos hg (Real.log n)).const_mul (2 * (Λ n / Real.sqrt n))))
        (fun τ _ => ?_) measurableSet_Ioi
      simp only [Finset.mul_sum]; refine Finset.sum_congr rfl fun n _ => by ring
    exact MeasureTheory.IntegrableOn.congr_fun (hA.sub hP) (fun τ _ => by simp only [Pi.sub_apply, Kx]; ring) measurableSet_Ioi
  have hL : IntegrableOn (fun τ => cosTransform h τ ^ 2 * ((τ ^ 2 + 1 / 4) ^ 2 * Kx x τ)) (Set.Ioi 0) :=
    MeasureTheory.IntegrableOn.congr_fun hGK (fun τ _ => by rw [hghat]; ring) measurableSet_Ioi
  have e1 : ∫ τ in Set.Ioi (0:ℝ), cosTransform g τ ^ 2 * Kx x τ
      = ∫ τ in Set.Ioi (0:ℝ), cosTransform h τ ^ 2 * ((τ ^ 2 + 1 / 4) ^ 2 * Kx x τ) :=
    setIntegral_congr_fun measurableSet_Ioi (fun τ _ => by rw [hghat]; ring)
  have e2 : ∫ τ in Set.Ioi (0:ℝ), cosTransform h τ ^ 2 * ((τ ^ 2 + 1 / 4) ^ 2 * Kx x τ + η τ)
      = (∫ τ in Set.Ioi (0:ℝ), cosTransform h τ ^ 2 * ((τ ^ 2 + 1 / 4) ^ 2 * Kx x τ))
        + ∫ τ in Set.Ioi (0:ℝ), cosTransform h τ ^ 2 * η τ := by
    rw [← integral_add hL hηint]; congr 1; ext τ; ring
  rw [e1, show (∫ τ in Set.Ioi (0:ℝ), cosTransform h τ ^ 2 * ((τ ^ 2 + 1 / 4) ^ 2 * Kx x τ))
      = ∫ τ in Set.Ioi (0:ℝ), cosTransform h τ ^ 2 * ((τ ^ 2 + 1 / 4) ^ 2 * Kx x τ + η τ) by
    rw [e2, hη0, add_zero]]
  refine setIntegral_nonneg measurableSet_Ioi fun τ hτ => ?_
  exact mul_nonneg (sq_nonneg _) (M.lift τ hτ)

#print axioms pfLevel_of_magic
#print axioms pfLevel_of_magicD


/-! ## Orbits at full strength: invisible frequencies on both sides of the Q-map

A cosine at frequency `s > log x` is invisible to the level-`x` window `g` itself (`spectral_cos_far hg`), not only to its
Q-preimage `h`. So it may enter *inside* the photon-free weight, at the scale of `K_x`: the prime-power orbits beyond the
level, `cos(τ log m)` for `m > x`, with **free** coefficients `d` (the natural ones `−2Λ(m)/√m` turn `K_x` into `K_y`). -/

lemma integrableOn_sq_cossum {x : ℝ} {g : ℝ → ℝ} (hg : IsWindow x g) {N : ℕ} (c t : Fin N → ℝ) :
    IntegrableOn (fun τ => cosTransform g τ ^ 2 * ∑ i, c i * Real.cos (τ * t i)) (Set.Ioi 0) := by
  have := integrable_finsetSum (Finset.univ : Finset (Fin N))
    (fun i _ => (integrableOn_sq_cos hg (t i)).const_mul (c i))
  refine MeasureTheory.IntegrableOn.congr_fun this (fun τ _ => ?_) measurableSet_Ioi
  simp only [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring

lemma spectral_cossum_far {x : ℝ} {g : ℝ → ℝ} (hg : IsWindow x g) {N : ℕ} (c t : Fin N → ℝ)
    (ht : ∀ i, Real.log x < t i) :
    ∫ τ in Set.Ioi (0:ℝ), cosTransform g τ ^ 2 * ∑ i, c i * Real.cos (τ * t i) = 0 := by
  have hs : ∀ i ∈ (Finset.univ : Finset (Fin N)), IntegrableOn
      (fun τ => cosTransform g τ ^ 2 * (c i * Real.cos (τ * t i))) (Set.Ioi 0) := fun i _ =>
    MeasureTheory.IntegrableOn.congr_fun ((integrableOn_sq_cos hg (t i)).const_mul (c i)) (fun τ _ => by ring)
      measurableSet_Ioi
  simp only [Finset.mul_sum]
  rw [integral_finsetSum _ hs]
  refine Finset.sum_eq_zero fun i _ => ?_
  have : ∫ τ in Set.Ioi (0:ℝ), cosTransform g τ ^ 2 * (c i * Real.cos (τ * t i))
      = c i * ∫ τ in Set.Ioi (0:ℝ), cosTransform g τ ^ 2 * Real.cos (τ * t i) := by
    rw [← integral_const_mul]; congr 1; ext τ; ring
  rw [this, spectral_cos_far hg (ht i), mul_zero]

lemma integrableOn_sq_Kx {x : ℝ} {g : ℝ → ℝ} (hg : IsWindow x g) :
    IntegrableOn (fun τ => cosTransform g τ ^ 2 * Kx x τ) (Set.Ioi 0) := by
  have hA := RH.ConnectWeil.archWin_all x g hg
  have hP : IntegrableOn (fun τ => cosTransform g τ ^ 2 *
      (2 * ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, Λ n / Real.sqrt n * Real.cos (τ * Real.log n))) (Set.Ioi 0) := by
    refine MeasureTheory.IntegrableOn.congr_fun (integrable_finsetSum (Finset.Icc 1 ⌊x⌋₊) (fun n _ =>
      (integrableOn_sq_cos hg (Real.log n)).const_mul (2 * (Λ n / Real.sqrt n))))
      (fun τ _ => ?_) measurableSet_Ioi
    simp only [Finset.mul_sum]; refine Finset.sum_congr rfl fun n _ => by ring
  exact MeasureTheory.IntegrableOn.congr_fun (hA.sub hP) (fun τ _ => by simp only [Pi.sub_apply, Kx]; ring)
    measurableSet_Ioi

/-- **A two-sided Weil magic certificate at level `x`**: orbit frequencies `s` at full strength inside the photon-free
weight (coefficients `d`, any sign) and frequencies `t` outside it (coefficients `c`), all beyond `log x`. -/
structure WeilMagic2 (x : ℝ) where
  M : ℕ
  d : Fin M → ℝ
  s : Fin M → ℝ
  farS : ∀ j, Real.log x < s j
  N : ℕ
  c : Fin N → ℝ
  t : Fin N → ℝ
  farT : ∀ i, Real.log x < t i
  lift : ∀ τ, 0 < τ → 0 ≤ (τ ^ 2 + 1 / 4) ^ 2 * (Kx x τ + ∑ j, d j * Real.cos (τ * s j))
    + ∑ i, c i * Real.cos (τ * t i)

/-- **The two-sided Weil–Cohn–Elkies theorem.** -/
theorem pfLevel_of_magic2 {x : ℝ} (hx : 1 < x) (C : WeilMagic2 x) : RH.Thesis.Transfer.PFLevel x := by
  intro g hg hM
  obtain ⟨h, hh, hgh⟩ := RH.Thesis.CC.exists_Qpre hx hg hM
  have hc : HasCompactSupport h := RH.Thesis.CC.window_hasCompactSupport hh
  have hghat : ∀ τ, cosTransform g τ = (τ ^ 2 + 1 / 4) * cosTransform h τ := by
    intro τ
    have : g = fun w => h w / 4 - deriv (deriv h) w := funext hgh
    rw [this]; exact RH.Thesis.CC.cosTransform_Q hh.smooth hc τ
  rw [weilForm_eq_Kx hg hM]
  refine mul_nonneg (by positivity) ?_
  set D : ℝ → ℝ := fun τ => ∑ j, C.d j * Real.cos (τ * C.s j)
  set η : ℝ → ℝ := fun τ => ∑ i, C.c i * Real.cos (τ * C.t i)
  have hK := integrableOn_sq_Kx hg
  have hD := integrableOn_sq_cossum hg C.d C.s
  have hD0 := spectral_cossum_far hg C.d C.s C.farS
  have hη := integrableOn_sq_cossum hh C.c C.t
  have hη0 := spectral_cossum_far hh C.c C.t C.farT
  -- step 1: adding D is free on g
  have s1 : ∫ τ in Set.Ioi (0:ℝ), cosTransform g τ ^ 2 * Kx x τ
      = ∫ τ in Set.Ioi (0:ℝ), cosTransform g τ ^ 2 * (Kx x τ + D τ) := by
    have : ∫ τ in Set.Ioi (0:ℝ), cosTransform g τ ^ 2 * (Kx x τ + D τ)
        = (∫ τ in Set.Ioi (0:ℝ), cosTransform g τ ^ 2 * Kx x τ) + ∫ τ in Set.Ioi (0:ℝ), cosTransform g τ ^ 2 * D τ := by
      rw [← integral_add hK hD]; congr 1; ext τ; ring
    rw [this, hD0, add_zero]
  -- step 2: through the Q-map
  have hKD : IntegrableOn (fun τ => cosTransform g τ ^ 2 * (Kx x τ + D τ)) (Set.Ioi 0) :=
    MeasureTheory.IntegrableOn.congr_fun (hK.add hD) (fun τ _ => by simp only [Pi.add_apply]; ring) measurableSet_Ioi
  have hL : IntegrableOn (fun τ => cosTransform h τ ^ 2 * ((τ ^ 2 + 1 / 4) ^ 2 * (Kx x τ + D τ))) (Set.Ioi 0) :=
    MeasureTheory.IntegrableOn.congr_fun hKD (fun τ _ => by rw [hghat]; ring) measurableSet_Ioi
  have s2 : ∫ τ in Set.Ioi (0:ℝ), cosTransform g τ ^ 2 * (Kx x τ + D τ)
      = ∫ τ in Set.Ioi (0:ℝ), cosTransform h τ ^ 2 * ((τ ^ 2 + 1 / 4) ^ 2 * (Kx x τ + D τ)) :=
    setIntegral_congr_fun measurableSet_Ioi (fun τ _ => by rw [hghat]; ring)
  -- step 3: adding η is free on h
  have s3 : ∫ τ in Set.Ioi (0:ℝ), cosTransform h τ ^ 2 * ((τ ^ 2 + 1 / 4) ^ 2 * (Kx x τ + D τ))
      = ∫ τ in Set.Ioi (0:ℝ), cosTransform h τ ^ 2 * ((τ ^ 2 + 1 / 4) ^ 2 * (Kx x τ + D τ) + η τ) := by
    have : ∫ τ in Set.Ioi (0:ℝ), cosTransform h τ ^ 2 * ((τ ^ 2 + 1 / 4) ^ 2 * (Kx x τ + D τ) + η τ)
        = (∫ τ in Set.Ioi (0:ℝ), cosTransform h τ ^ 2 * ((τ ^ 2 + 1 / 4) ^ 2 * (Kx x τ + D τ)))
          + ∫ τ in Set.Ioi (0:ℝ), cosTransform h τ ^ 2 * η τ := by
      rw [← integral_add hL hη]; congr 1; ext τ; ring
    rw [this, hη0, add_zero]
  rw [s1, s2, s3]
  refine setIntegral_nonneg measurableSet_Ioi fun τ hτ => ?_
  exact mul_nonneg (sq_nonneg _) (C.lift τ hτ)

#print axioms pfLevel_of_magic2


/-- **RH in the sphere-packing form**: a two-sided magic certificate at every level beyond the sealed base `x ≤ 2`
proves Mathlib's `RiemannHypothesis`. -/
theorem riemannHypothesis_of_magic2 (H : ∀ x : ℝ, 2 < x → Nonempty (WeilMagic2 x)) : _root_.RiemannHypothesis := by
  apply RH.riemann_hypothesis_of_zeta_ne_zero
  apply RH.Thesis.PhotonFree.zeta_ne_zero_of_photonFree
  intro x hx g hg hM
  rcases le_or_gt x 2 with h2 | h2
  · exact RH.Stitch.B2.photonFree_le_two x hx h2 g hg hM
  · exact pfLevel_of_magic2 hx (H x h2).some g hg hM

#print axioms riemannHypothesis_of_magic2


/-! ## Each prime as its whole local factor: the Euler-completed kernel

On level-`x` windows every power `p^k > x` is invisible, so each prime `p ≤ x` may enter Weil's kernel through its whole
tower, which is the Poisson kernel `log p · (1 − P_{p^{−1/2}}(τ log p))` (`hasSum_tower`).  The completed kernel
`E_x = k + Σ_{p ≤ x} log p (1 − P_{p^{−1/2}}(τ log p)) = 2 Re (Λ_x'/Λ_x)(½ + iτ)`, `Λ_x = Γ_ℝ ∏_{p ≤ x} (1 − p^{−s})^{−1}`,
gives the same form as `K_x` on every level-`x` window. -/

section EulerCompleted
open Finset

/-- The Poisson kernel. -/
noncomputable def poissonK (r θ : ℝ) : ℝ := (1 - r ^ 2) / (1 - 2 * r * Real.cos θ + r ^ 2)

lemma poisson_denom_pos {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) (θ : ℝ) : 0 < 1 - 2 * r * Real.cos θ + r ^ 2 := by
  have hc := Real.cos_le_one θ
  nlinarith [sq_nonneg (r - 1)]

/-- **The local factor is positive** (`0 ≤ r < 1`), and squeezed between `(1−r)/(1+r)` and `(1+r)/(1−r)`. -/
theorem poissonK_pos {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) (θ : ℝ) : 0 < poissonK r θ :=
  div_pos (by nlinarith) (poisson_denom_pos h0 h1 θ)

theorem poissonK_le {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) (θ : ℝ) : poissonK r θ ≤ (1 + r) / (1 - r) := by
  unfold poissonK
  have hd := poisson_denom_pos h0 h1 θ
  rw [div_le_div_iff₀ hd (by linarith)]
  have hc := Real.cos_le_one θ
  nlinarith [mul_nonneg (mul_nonneg h0 (by linarith : (0:ℝ) ≤ 1 + r)) (by linarith : (0:ℝ) ≤ 1 - Real.cos θ)]

theorem le_poissonK {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) (θ : ℝ) : (1 - r) / (1 + r) ≤ poissonK r θ := by
  unfold poissonK
  have hd := poisson_denom_pos h0 h1 θ
  rw [div_le_div_iff₀ (by linarith) hd]
  have hc := Real.neg_one_le_cos θ
  nlinarith [mul_nonneg (mul_nonneg h0 (by linarith : (0:ℝ) ≤ 1 - r)) (by linarith : (0:ℝ) ≤ 1 + Real.cos θ)]

/-- **The tower identity**: `1 + 2 Σ_{k≥1} r^k cos(kθ) = P_r(θ)` for `0 ≤ r < 1`. -/
theorem hasSum_tower {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) (θ : ℝ) :
    HasSum (fun k : ℕ => r ^ (k + 1) * Real.cos ((k + 1 : ℕ) * θ)) ((poissonK r θ - 1) / 2) := by
  set z : ℂ := (r : ℂ) * Complex.exp (θ * Complex.I)
  have hz : ‖z‖ < 1 := by
    simp only [z, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg h0]; exact h1
  have hg := (hasSum_geometric_of_norm_lt_one hz).mul_left z
  have hre := Complex.hasSum_re hg
  have hterm : ∀ k : ℕ, (z * z ^ k).re = r ^ (k + 1) * Real.cos ((k + 1 : ℕ) * θ) := by
    intro k
    rw [← pow_succ']
    simp only [z, mul_pow, ← Complex.exp_nat_mul]
    rw [show ((k + 1 : ℕ) : ℂ) * (θ * Complex.I) = (((k + 1 : ℕ) : ℝ) * θ : ℝ) * Complex.I by push_cast; ring]
    rw [← Complex.ofReal_pow, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
  simp only [hterm] at hre
  convert hre using 1
  -- (z (1 − z)⁻¹).re = (P − 1)/2
  have hd := poisson_denom_pos h0 h1 θ
  have hne : (1 : ℂ) - z ≠ 0 := by
    intro h
    have h' : z = 1 := (sub_eq_zero.mp h).symm
    rw [h', norm_one] at hz; exact lt_irrefl _ hz
  have hzre : z.re = r * Real.cos θ := by simp [z, Complex.exp_ofReal_mul_I_re]
  have hzim : z.im = r * Real.sin θ := by simp [z, Complex.exp_ofReal_mul_I_im]
  rw [Complex.mul_re, Complex.inv_re, Complex.inv_im, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, hzre, hzim]
  have hs := Real.sin_sq_add_cos_sq θ
  have hden : (1 - r * Real.cos θ) * (1 - r * Real.cos θ) + (0 - r * Real.sin θ) * (0 - r * Real.sin θ)
      = 1 - 2 * r * Real.cos θ + r ^ 2 := by nlinarith
  rw [hden]
  unfold poissonK
  have hD : (1 - r * 2 * Real.cos θ + r ^ 2) ≠ 0 := by nlinarith
  field_simp
  linear_combination (2 * r ^ 2) * hs


lemma vonMangoldt_eq_double_sum {M n : ℕ} (hn1 : 1 ≤ n) (hnM : n ≤ M) :
    Λ n = ∑ p ∈ (Icc 1 M).filter Nat.Prime, ∑ k ∈ Icc 1 M, if p ^ k = n then Real.log p else 0 := by
  by_cases h : IsPrimePow n
  · obtain ⟨p₀, k₀, hp₀, hk₀, rfl⟩ := h
    have hp₀' : p₀.Prime := Nat.prime_iff.mpr hp₀
    have hp₀2 := hp₀'.two_le
    have hle : p₀ ≤ p₀ ^ k₀ := Nat.le_self_pow hk₀.ne' p₀
    have hkle : k₀ ≤ M := le_trans (Nat.lt_pow_self (by omega)).le hnM
    rw [ArithmeticFunction.vonMangoldt_apply_pow hk₀.ne', ArithmeticFunction.vonMangoldt_apply_prime hp₀']
    rw [sum_eq_single p₀]
    · rw [sum_eq_single k₀]
      · simp
      · intro k _ hk
        rw [if_neg]
        intro heq
        exact hk (Nat.pow_right_injective hp₀2 heq)
      · intro hk; exact absurd (mem_Icc.mpr ⟨hk₀, hkle⟩) hk
    · intro p hp hne
      refine sum_eq_zero fun k hk => ?_
      rw [if_neg]
      intro heq
      have hpP : p.Prime := (mem_filter.mp hp).2
      have hk1 : k ≠ 0 := by have := (mem_Icc.mp hk).1; omega
      have hdvd : p ∣ p₀ ^ k₀ := heq ▸ dvd_pow_self p hk1
      exact hne ((Nat.prime_dvd_prime_iff_eq hpP hp₀').mp (hpP.dvd_of_dvd_pow hdvd))
    · intro hp
      exact absurd (mem_filter.mpr ⟨mem_Icc.mpr ⟨hp₀'.one_lt.le, le_trans hle hnM⟩, hp₀'⟩) hp
  · rw [ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr h]
    symm
    refine sum_eq_zero fun p hp => sum_eq_zero fun k hk => ?_
    rw [if_neg]
    intro heq
    have hpP : p.Prime := (mem_filter.mp hp).2
    have hk1 : 0 < k := (mem_Icc.mp hk).1
    exact h ⟨p, k, Nat.prime_iff.mp hpP, hk1, heq⟩

/-- **The von Mangoldt sum regrouped by primes**: `Σ_{n ≤ M} Λ(n) F(n) = Σ_{p ≤ M} Σ_{k} [p^k ≤ M] log p · F(p^k)`. -/
lemma vonMangoldt_regroup (M : ℕ) (F : ℕ → ℝ) :
    ∑ n ∈ Icc 1 M, Λ n * F n =
      ∑ p ∈ (Icc 1 M).filter Nat.Prime, ∑ k ∈ Icc 1 M, if p ^ k ≤ M then Real.log p * F (p ^ k) else 0 := by
  have h1 : ∀ n ∈ Icc 1 M, Λ n * F n =
      ∑ p ∈ (Icc 1 M).filter Nat.Prime, ∑ k ∈ Icc 1 M, if p ^ k = n then Real.log p * F n else 0 := by
    intro n hn
    rw [vonMangoldt_eq_double_sum (mem_Icc.mp hn).1 (mem_Icc.mp hn).2, sum_mul]
    refine sum_congr rfl fun p _ => ?_
    rw [sum_mul]
    refine sum_congr rfl fun k _ => ?_
    split_ifs <;> simp
  rw [sum_congr rfl h1, sum_comm]
  refine sum_congr rfl fun p hp => ?_
  rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  have hpP : p.Prime := (mem_filter.mp hp).2
  have h1le : 1 ≤ p ^ k := Nat.one_le_pow _ _ hpP.pos
  have : ∀ n ∈ Icc 1 M, (if p ^ k = n then Real.log p * F n else 0) =
      if p ^ k = n then Real.log p * F (p ^ k) else 0 := by
    intro n _; split_ifs with h <;> simp [h]
  rw [sum_congr rfl this, sum_ite_eq]
  simp only [mem_Icc, h1le, true_and]



end EulerCompleted

section EulerCompleted2
open Finset

lemma sqrt_pow_eq' (x : ℝ) (hx : 0 ≤ x) (k : ℕ) : Real.sqrt (x ^ k) = Real.sqrt x ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, Real.sqrt_mul (pow_nonneg hx k), ih, pow_succ]

/-- What the prime comb reads at `n`: `n^{−1/2} ∫ ĝ² cos(τ log n)`. -/
noncomputable def combRead (g : ℝ → ℝ) (n : ℕ) : ℝ :=
  1 / Real.sqrt n * ∫ τ in Set.Ioi (0:ℝ), cosTransform g τ ^ 2 * Real.cos (τ * Real.log n)

lemma combRead_far {x : ℝ} (hx : 1 < x) {g : ℝ → ℝ} (hg : IsWindow x g) {n : ℕ} (hn : ⌊x⌋₊ < n) :
    combRead g n = 0 := by
  unfold combRead
  have hxn : x < (n : ℝ) := lt_of_lt_of_le (Nat.lt_floor_add_one x) (by exact_mod_cast hn)
  rw [spectral_cos_far hg (Real.log_lt_log (by linarith) hxn), mul_zero]

/-- **One prime's whole tower, integrated**: only the visible powers `p^k ≤ x` survive. -/
lemma tower_integral {x : ℝ} (hx : 1 < x) {g : ℝ → ℝ} (hg : IsWindow x g) {p : ℕ} (hp : p.Prime) :
    ∫ τ in Set.Ioi (0:ℝ), cosTransform g τ ^ 2 * (Real.log p * (1 - poissonK (1 / Real.sqrt p) (τ * Real.log p)))
      = -2 * ∑ k ∈ Icc 1 ⌊x⌋₊, if p ^ k ≤ ⌊x⌋₊ then Real.log p * combRead g (p ^ k) else 0 := by
  set M := ⌊x⌋₊
  set r : ℝ := 1 / Real.sqrt p with hr
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hsq : 1 < Real.sqrt p := by
    rw [show (1:ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_lt_sqrt (by norm_num) hp1
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r < 1 := by rw [hr, div_lt_one (by linarith)]; exact hsq
  set L := Real.log p
  have hL : 0 < L := Real.log_pos hp1
  -- the integrand as a series
  set F : ℕ → ℝ → ℝ := fun k τ => cosTransform g τ ^ 2 * (-2 * L * r ^ (k + 1)) * Real.cos (τ * (((k + 1 : ℕ) : ℝ) * L))
  have hpt : ∀ τ, cosTransform g τ ^ 2 * (L * (1 - poissonK r (τ * L))) = ∑' k : ℕ, F k τ := by
    intro τ
    have h := ((hasSum_tower hr0 hr1 (τ * L)).mul_left (cosTransform g τ ^ 2 * (-2 * L))).tsum_eq
    have hF : (fun k : ℕ => F k τ) = fun k : ℕ =>
        cosTransform g τ ^ 2 * (-2 * L) * (r ^ (k + 1) * Real.cos (((k + 1 : ℕ) : ℝ) * (τ * L))) := by
      funext k; simp only [F]; rw [show τ * (((k + 1 : ℕ) : ℝ) * L) = ((k + 1 : ℕ) : ℝ) * (τ * L) by ring]; ring
    rw [hF, h]; ring
  have hint : ∀ k, Integrable (F k) (volume.restrict (Set.Ioi 0)) := by
    intro k
    have := (integrableOn_sq_cos hg (((k + 1 : ℕ) : ℝ) * L)).const_mul (-2 * L * r ^ (k + 1))
    refine MeasureTheory.IntegrableOn.congr_fun this (fun τ _ => by simp only [F]; ring) measurableSet_Ioi
  set C := ∫ τ in Set.Ioi (0:ℝ), cosTransform g τ ^ 2
  have hsqint : IntegrableOn (fun τ => cosTransform g τ ^ 2) (Set.Ioi 0) :=
    (RH.Thesis.CC.integrable_cosTransform_sq hg).integrableOn
  have hnorm : ∀ k, ∫ τ in Set.Ioi (0:ℝ), ‖F k τ‖ ≤ 2 * L * r ^ (k + 1) * C := by
    intro k
    rw [← integral_const_mul]
    refine integral_mono (hint k).norm (hsqint.const_mul _) fun τ => ?_
    simp only [F, norm_mul, Real.norm_eq_abs, abs_neg, abs_two, abs_of_pos hL,
      abs_of_nonneg (pow_nonneg hr0 (k + 1)), abs_sq]
    have := Real.abs_cos_le_one (τ * (((k + 1 : ℕ) : ℝ) * L))
    have h3 : 0 ≤ cosTransform g τ ^ 2 * (2 * L * r ^ (k + 1)) := by positivity
    nlinarith
  have hsum : Summable fun k => ∫ τ in Set.Ioi (0:ℝ), ‖F k τ‖ := by
    refine Summable.of_nonneg_of_le (fun k => integral_nonneg fun τ => norm_nonneg _) hnorm ?_
    have := (summable_geometric_of_lt_one hr0 hr1).mul_left (2 * L * r * C)
    refine this.congr fun k => ?_
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi (fun τ _ => hpt τ)]
  rw [← integral_tsum_of_summable_integral_norm hint hsum]
  -- each term
  have hterm : ∀ k : ℕ, ∫ τ in Set.Ioi (0:ℝ), F k τ = -2 * (L * combRead g (p ^ (k + 1))) := by
    intro k
    have e : ∫ τ in Set.Ioi (0:ℝ), F k τ = (-2 * L * r ^ (k + 1)) *
        ∫ τ in Set.Ioi (0:ℝ), cosTransform g τ ^ 2 * Real.cos (τ * (((k + 1 : ℕ) : ℝ) * L)) := by
      rw [← integral_const_mul]; congr 1; ext τ; simp only [F]; ring
    rw [e]
    unfold combRead
    have hlog : Real.log (((p ^ (k + 1) : ℕ) : ℝ)) = ((k + 1 : ℕ) : ℝ) * L := by
      push_cast; rw [Real.log_pow]; push_cast; ring
    have hsqrt : 1 / Real.sqrt (((p ^ (k + 1) : ℕ) : ℝ)) = r ^ (k + 1) := by
      push_cast; rw [sqrt_pow_eq' _ (Nat.cast_nonneg p), hr, one_div_pow]
    rw [hlog, hsqrt]; ring
  simp_rw [hterm]
  rw [tsum_mul_left]
  congr 1
  rw [tsum_eq_sum (s := range M)]
  · rw [Finset.range_eq_Ico, Finset.sum_Ico_add' (fun k => L * combRead g (p ^ k)) 0 M 1]
    rw [show Icc 1 M = Ico (0 + 1) (M + 1) by ext k; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega]
    refine sum_congr rfl fun k _ => ?_
    split_ifs with h
    · rfl
    · rw [combRead_far hx hg (by omega), mul_zero]
  · intro k hk
    have hkM : M ≤ k := by simpa using hk
    have : k + 1 < p ^ (k + 1) := Nat.lt_pow_self hp.one_lt
    rw [combRead_far hx hg (by omega), mul_zero]

#print axioms tower_integral

/-- **The Euler-completed level-`x` kernel**: the archimedean place plus each prime `p ≤ x` as its whole local factor,
`E_x(τ) = k(τ) + Σ_{p ≤ x} log p · (1 − P_{p^{−1/2}}(τ log p)) = 2 Re (Λ_x'/Λ_x)(½ + iτ)`. -/
noncomputable def Ex (x τ : ℝ) : ℝ :=
  archKernel τ + ∑ p ∈ (Icc 1 ⌊x⌋₊).filter Nat.Prime, Real.log p * (1 - poissonK (1 / Real.sqrt p) (τ * Real.log p))

lemma integrableOn_sq_tower {x : ℝ} {g : ℝ → ℝ} (hg : IsWindow x g) {p : ℕ} (hp : p.Prime) :
    IntegrableOn (fun τ => cosTransform g τ ^ 2 * (Real.log p * (1 - poissonK (1 / Real.sqrt p) (τ * Real.log p))))
      (Set.Ioi 0) := by
  set r : ℝ := 1 / Real.sqrt p with hr
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hsq : 1 < Real.sqrt p := by
    rw [show (1:ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_lt_sqrt (by norm_num) hp1
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r < 1 := by rw [hr, div_lt_one (by linarith)]; exact hsq
  have hL : 0 < Real.log p := Real.log_pos hp1
  refine Integrable.integrableOn ?_
  refine (RH.Thesis.CC.integrable_cosTransform_sq hg).mul_bdd
    (c := Real.log p * (1 + (1 + r) / (1 - r))) ?_ ?_
  · have hc : Continuous fun τ : ℝ => poissonK r (τ * Real.log p) := by
      unfold poissonK
      exact continuous_const.div (by fun_prop) (fun τ => (poisson_denom_pos hr0 hr1 _).ne')
    exact (continuous_const.mul (continuous_const.sub hc)).aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun τ => ?_
    have h1 := poissonK_pos hr0 hr1 (τ * Real.log p)
    have h2 := poissonK_le hr0 hr1 (τ * Real.log p)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos hL]
    refine mul_le_mul_of_nonneg_left ?_ hL.le
    rw [abs_le]; constructor <;> linarith

/-- **On every level-`x` window the Euler-completed kernel reads the same form as `K_x`.** -/
theorem integral_sq_Ex {x : ℝ} (hx : 1 < x) {g : ℝ → ℝ} (hg : IsWindow x g) :
    ∫ τ in Set.Ioi (0:ℝ), cosTransform g τ ^ 2 * Ex x τ = ∫ τ in Set.Ioi (0:ℝ), cosTransform g τ ^ 2 * Kx x τ := by
  set M := ⌊x⌋₊
  set P := (Icc 1 M).filter Nat.Prime
  have hA := RH.ConnectWeil.archWin_all x g hg
  have hT : ∀ p ∈ P, IntegrableOn (fun τ => cosTransform g τ ^ 2 *
      (Real.log p * (1 - poissonK (1 / Real.sqrt p) (τ * Real.log p)))) (Set.Ioi 0) :=
    fun p hp => integrableOn_sq_tower hg (mem_filter.mp hp).2
  -- left side
  have eL : ∫ τ in Set.Ioi (0:ℝ), cosTransform g τ ^ 2 * Ex x τ
      = (∫ τ in Set.Ioi (0:ℝ), cosTransform g τ ^ 2 * archKernel τ)
        + ∑ p ∈ P, ∫ τ in Set.Ioi (0:ℝ), cosTransform g τ ^ 2 *
            (Real.log p * (1 - poissonK (1 / Real.sqrt p) (τ * Real.log p))) := by
    rw [← integral_finsetSum P hT, ← integral_add hA (integrable_finsetSum P hT)]
    congr 1; ext τ; simp only [Ex, mul_add, Finset.mul_sum]; rfl
  rw [eL]
  rw [Finset.sum_congr rfl (fun p hp => tower_integral hx hg (mem_filter.mp hp).2)]
  rw [← Finset.mul_sum, ← vonMangoldt_regroup M (combRead g)]
  -- right side
  set S := Icc 1 M
  have hint : ∀ n ∈ S, IntegrableOn
      (fun τ => cosTransform g τ ^ 2 * (Λ n / Real.sqrt n * Real.cos (τ * Real.log n))) (Set.Ioi 0) := by
    intro n _
    refine MeasureTheory.IntegrableOn.congr_fun ((integrableOn_sq_cos hg (Real.log n)).const_mul (Λ n / Real.sqrt n))
      (fun τ _ => by ring) measurableSet_Ioi
  have hIs : IntegrableOn (fun τ => cosTransform g τ ^ 2 *
      (2 * ∑ n ∈ S, Λ n / Real.sqrt n * Real.cos (τ * Real.log n))) (Set.Ioi 0) := by
    refine MeasureTheory.IntegrableOn.congr_fun ((integrable_finsetSum S hint).const_mul 2) (fun τ _ => ?_)
      measurableSet_Ioi
    simp only [Finset.mul_sum]; refine Finset.sum_congr rfl fun n _ => by ring
  have eR : ∫ τ in Set.Ioi (0:ℝ), cosTransform g τ ^ 2 * Kx x τ
      = (∫ τ in Set.Ioi (0:ℝ), cosTransform g τ ^ 2 * archKernel τ)
        - 2 * ∑ n ∈ S, Λ n * combRead g n := by
    have e1 : ∫ τ in Set.Ioi (0:ℝ), cosTransform g τ ^ 2 * Kx x τ
        = (∫ τ in Set.Ioi (0:ℝ), cosTransform g τ ^ 2 * archKernel τ)
          - ∫ τ in Set.Ioi (0:ℝ), cosTransform g τ ^ 2 * (2 * ∑ n ∈ S, Λ n / Real.sqrt n * Real.cos (τ * Real.log n)) := by
      rw [← integral_sub hA hIs]; congr 1; ext τ; simp only [Kx]; ring
    rw [e1]
    congr 1
    have e2 : (fun τ => cosTransform g τ ^ 2 * (2 * ∑ n ∈ S, Λ n / Real.sqrt n * Real.cos (τ * Real.log n)))
        = fun τ => 2 * ∑ n ∈ S, cosTransform g τ ^ 2 * (Λ n / Real.sqrt n * Real.cos (τ * Real.log n)) := by
      funext τ; rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ => by ring
    rw [e2, integral_const_mul, integral_finsetSum S hint]
    congr 1
    refine Finset.sum_congr rfl fun n _ => ?_
    unfold combRead
    rw [← integral_const_mul, ← integral_const_mul]; congr 1; ext τ; ring
  rw [eR]; ring

#print axioms integral_sq_Ex

lemma integrableOn_sq_Ex {x : ℝ} {g : ℝ → ℝ} (hg : IsWindow x g) :
    IntegrableOn (fun τ => cosTransform g τ ^ 2 * Ex x τ) (Set.Ioi 0) := by
  have hA := RH.ConnectWeil.archWin_all x g hg
  have hT := integrable_finsetSum ((Icc 1 ⌊x⌋₊).filter Nat.Prime)
    (fun p hp => integrableOn_sq_tower hg (mem_filter.mp hp).2)
  refine MeasureTheory.IntegrableOn.congr_fun (hA.add hT) (fun τ _ => ?_) measurableSet_Ioi
  simp only [Pi.add_apply, Ex, mul_add, Finset.mul_sum]

/-- **A Weil magic certificate on the Euler-completed kernel**: every prime `p ≤ x` enters as its whole local factor;
the remaining freedom is the frequencies beyond `log x`, inside (`d`) and outside (`c`) the photon-free weight. -/
structure WeilMagicE (x : ℝ) where
  M : ℕ
  d : Fin M → ℝ
  s : Fin M → ℝ
  farS : ∀ j, Real.log x < s j
  N : ℕ
  c : Fin N → ℝ
  t : Fin N → ℝ
  farT : ∀ i, Real.log x < t i
  lift : ∀ τ, 0 < τ → 0 ≤ (τ ^ 2 + 1 / 4) ^ 2 * (Ex x τ + ∑ j, d j * Real.cos (τ * s j))
    + ∑ i, c i * Real.cos (τ * t i)

theorem pfLevel_of_magicE {x : ℝ} (hx : 1 < x) (C : WeilMagicE x) : RH.Thesis.Transfer.PFLevel x := by
  intro g hg hM
  obtain ⟨h, hh, hgh⟩ := RH.Thesis.CC.exists_Qpre hx hg hM
  have hc : HasCompactSupport h := RH.Thesis.CC.window_hasCompactSupport hh
  have hghat : ∀ τ, cosTransform g τ = (τ ^ 2 + 1 / 4) * cosTransform h τ := by
    intro τ
    have : g = fun w => h w / 4 - deriv (deriv h) w := funext hgh
    rw [this]; exact RH.Thesis.CC.cosTransform_Q hh.smooth hc τ
  rw [weilForm_eq_Kx hg hM, ← integral_sq_Ex hx hg]
  refine mul_nonneg (by positivity) ?_
  set D : ℝ → ℝ := fun τ => ∑ j, C.d j * Real.cos (τ * C.s j)
  set η : ℝ → ℝ := fun τ => ∑ i, C.c i * Real.cos (τ * C.t i)
  have hK := integrableOn_sq_Ex hg
  have hD := integrableOn_sq_cossum hg C.d C.s
  have hD0 := spectral_cossum_far hg C.d C.s C.farS
  have hη := integrableOn_sq_cossum hh C.c C.t
  have hη0 := spectral_cossum_far hh C.c C.t C.farT
  have s1 : ∫ τ in Set.Ioi (0:ℝ), cosTransform g τ ^ 2 * Ex x τ
      = ∫ τ in Set.Ioi (0:ℝ), cosTransform g τ ^ 2 * (Ex x τ + D τ) := by
    have : ∫ τ in Set.Ioi (0:ℝ), cosTransform g τ ^ 2 * (Ex x τ + D τ)
        = (∫ τ in Set.Ioi (0:ℝ), cosTransform g τ ^ 2 * Ex x τ) + ∫ τ in Set.Ioi (0:ℝ), cosTransform g τ ^ 2 * D τ := by
      rw [← integral_add hK hD]; congr 1; ext τ; ring
    rw [this, hD0, add_zero]
  have hKD : IntegrableOn (fun τ => cosTransform g τ ^ 2 * (Ex x τ + D τ)) (Set.Ioi 0) :=
    MeasureTheory.IntegrableOn.congr_fun (hK.add hD) (fun τ _ => by simp only [Pi.add_apply]; ring) measurableSet_Ioi
  have hL : IntegrableOn (fun τ => cosTransform h τ ^ 2 * ((τ ^ 2 + 1 / 4) ^ 2 * (Ex x τ + D τ))) (Set.Ioi 0) :=
    MeasureTheory.IntegrableOn.congr_fun hKD (fun τ _ => by rw [hghat]; ring) measurableSet_Ioi
  have s2 : ∫ τ in Set.Ioi (0:ℝ), cosTransform g τ ^ 2 * (Ex x τ + D τ)
      = ∫ τ in Set.Ioi (0:ℝ), cosTransform h τ ^ 2 * ((τ ^ 2 + 1 / 4) ^ 2 * (Ex x τ + D τ)) :=
    setIntegral_congr_fun measurableSet_Ioi (fun τ _ => by rw [hghat]; ring)
  have s3 : ∫ τ in Set.Ioi (0:ℝ), cosTransform h τ ^ 2 * ((τ ^ 2 + 1 / 4) ^ 2 * (Ex x τ + D τ))
      = ∫ τ in Set.Ioi (0:ℝ), cosTransform h τ ^ 2 * ((τ ^ 2 + 1 / 4) ^ 2 * (Ex x τ + D τ) + η τ) := by
    have : ∫ τ in Set.Ioi (0:ℝ), cosTransform h τ ^ 2 * ((τ ^ 2 + 1 / 4) ^ 2 * (Ex x τ + D τ) + η τ)
        = (∫ τ in Set.Ioi (0:ℝ), cosTransform h τ ^ 2 * ((τ ^ 2 + 1 / 4) ^ 2 * (Ex x τ + D τ)))
          + ∫ τ in Set.Ioi (0:ℝ), cosTransform h τ ^ 2 * η τ := by
      rw [← integral_add hL hη]; congr 1; ext τ; ring
    rw [this, hη0, add_zero]
  rw [s1, s2, s3]
  refine setIntegral_nonneg measurableSet_Ioi fun τ hτ => ?_
  exact mul_nonneg (sq_nonneg _) (C.lift τ hτ)

/-- **RH from the Euler-completed certificates.** -/
theorem riemannHypothesis_of_magicE (H : ∀ x : ℝ, 2 < x → Nonempty (WeilMagicE x)) : _root_.RiemannHypothesis := by
  apply RH.riemann_hypothesis_of_zeta_ne_zero
  apply RH.Thesis.PhotonFree.zeta_ne_zero_of_photonFree
  intro x hx g hg hM
  rcases le_or_gt x 2 with h2 | h2
  · exact RH.Stitch.B2.photonFree_le_two x hx h2 g hg hM
  · exact pfLevel_of_magicE hx (H x h2).some g hg hM

#print axioms pfLevel_of_magicE
#print axioms riemannHypothesis_of_magicE

/-- **The coherent mode at `τ = 0`**: every phase `τ log p` vanishes at once, every local factor sits at its maximum
`P_r(0) = (1 + r)/(1 − r)`, and the completed kernel is `k(0) − Σ_{p ≤ x} 2 log p/(√p − 1)`. -/
theorem Ex_zero (x : ℝ) :
    Ex x 0 = archKernel 0 - ∑ p ∈ (Icc 1 ⌊x⌋₊).filter Nat.Prime, 2 * Real.log p / (Real.sqrt p - 1) := by
  unfold Ex
  rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun p hp => ?_
  have hpP : p.Prime := (mem_filter.mp hp).2
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hpP.one_lt
  have hsq : 1 < Real.sqrt p := by
    rw [show (1:ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_lt_sqrt (by norm_num) hp1
  have hs0 : 0 < Real.sqrt p := by linarith
  unfold poissonK
  rw [zero_mul, Real.cos_zero, mul_one]
  have h1 : Real.sqrt p - 1 ≠ 0 := by linarith
  have h2 : 1 - 2 * (1 / Real.sqrt p) + (1 / Real.sqrt p) ^ 2 ≠ 0 := by
    have : 1 - 2 * (1 / Real.sqrt p) + (1 / Real.sqrt p) ^ 2 = ((Real.sqrt p - 1) / Real.sqrt p) ^ 2 := by
      field_simp; ring
    rw [this]; positivity
  have hP : (1 - (1 / Real.sqrt p) ^ 2) / (1 - 2 * (1 / Real.sqrt p) + (1 / Real.sqrt p) ^ 2)
      = (Real.sqrt p + 1) / (Real.sqrt p - 1) := by
    rw [div_eq_div_iff h2 h1]
    field_simp
    ring
  rw [hP, show (1:ℝ) - (Real.sqrt p + 1) / (Real.sqrt p - 1) = -2 / (Real.sqrt p - 1) by
    field_simp; ring]
  ring

/-- **The Euler explosion at `τ = 0`**: the coherent mode of the completed kernel diverges to `−∞` with the level,
because `Σ 1/p` diverges. Every certificate's glue must pay `(1/16)|E_x(0) + D(0)|` there. -/
theorem Ex_zero_tendsto_atBot : Filter.Tendsto (fun N : ℕ => Ex N 0) Filter.atTop Filter.atBot := by
  have hdiv := (not_summable_iff_tendsto_nat_atTop_of_nonneg (f := Set.indicator {p | p.Prime}
    (fun n : ℕ => (1 : ℝ) / n)) (fun n => Set.indicator_nonneg (fun n _ => by positivity) n)).mp
    not_summable_one_div_on_primes
  have hS : ∀ N : ℕ, ∑ i ∈ Finset.range (N + 1), Set.indicator {p | p.Prime} (fun n : ℕ => (1 : ℝ) / n) i
      ≤ ∑ p ∈ (Icc 1 N).filter Nat.Prime, 2 * Real.log p / (Real.sqrt p - 1) := by
    intro N
    have e : ∑ i ∈ Finset.range (N + 1), Set.indicator {p | p.Prime} (fun n : ℕ => (1 : ℝ) / n) i
        = ∑ p ∈ (Icc 1 N).filter Nat.Prime, (1 : ℝ) / p := by
      rw [Finset.sum_indicator_eq_sum_filter]
      congr 1
      ext n; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨⟨h2.one_lt.le, by omega⟩, h2⟩
      · rintro ⟨⟨_, h2⟩, h3⟩; exact ⟨by omega, h3⟩
    rw [e]
    refine Finset.sum_le_sum fun p hp => ?_
    have hpP : p.Prime := (mem_filter.mp hp).2
    have hp1 : (1 : ℝ) < p := by exact_mod_cast hpP.one_lt
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hpP.two_le
    have hsq : 1 < Real.sqrt p := by
      rw [show (1:ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_lt_sqrt (by norm_num) hp1
    have hsqle : Real.sqrt p ≤ p := by
      rw [Real.sqrt_le_left (by linarith)]; nlinarith
    have hlog : Real.log 2 ≤ Real.log p := Real.log_le_log (by norm_num) hp2
    have hl2 : (1 : ℝ) / 2 < Real.log 2 := by
      have := Real.log_two_gt_d9; linarith
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  rw [Filter.tendsto_atBot]
  intro B
  have hev := (Filter.tendsto_atTop.mp hdiv) (archKernel 0 - B)
  rw [Filter.eventually_atTop] at hev ⊢
  obtain ⟨N₀, hN₀⟩ := hev
  refine ⟨N₀, fun N hN => ?_⟩
  have h1 := hN₀ (N + 1) (by omega)
  have h2 := hS N
  rw [Ex_zero, Nat.floor_natCast]
  linarith

#print axioms Ex_zero
#print axioms Ex_zero_tendsto_atBot

end EulerCompleted2


/-! ## The photon kernel: the pole's profile in frequency is invisible to photon-free windows

`Π_L(τ) = ∫_{−L}^{L} cosh(t/2) cos(τt) dt` is a bump of height `4 sinh(L/2) ≈ 2√x` and width `≈ 1/L` at `τ = 0` (`L = log x`):
the prime number theorem's main term `Σ_{n ≤ x} Λ(n)/√n ≈ 2√x` in frequency.  On a level-`x` window it reads
`π · poleMoment²`, so on photon-free windows it reads `0`, and a certificate may add it with any coefficient: it cancels the
coherent mode `E_x(0) → −∞` (`Ex_zero_tendsto_atBot`), leaving the error term `(ψ(x) − x)/√x` at `τ = 0`. -/

section Photon

/-- The photon kernel. -/
noncomputable def photonK (L τ : ℝ) : ℝ := ∫ t in Set.Icc (-L) L, Real.cosh (t / 2) * Real.cos (τ * t)

/-- **Fubini, any set of lags**: `∫ ĝ² · ∫_S ρ cos = π ∫_S ρ A_g`, with the product integrable. -/
lemma spectral_density_set {x : ℝ} {g : ℝ → ℝ} (hg : IsWindow x g) {ρ : ℝ → ℝ} {S : Set ℝ}
    (hρ : IntegrableOn ρ S) :
    IntegrableOn (fun τ => cosTransform g τ ^ 2 * ∫ t in S, ρ t * Real.cos (τ * t)) (Set.Ioi 0) ∧
    ∫ τ in Set.Ioi (0:ℝ), cosTransform g τ ^ 2 * ∫ t in S, ρ t * Real.cos (τ * t)
      = Real.pi * ∫ t in S, ρ t * autocorr g t := by
  have hc : Continuous (cosTransform g) := RH.ConnectWeil.cosTransform_continuous hg
  have hsq : Integrable (fun τ => cosTransform g τ ^ 2) (volume.restrict (Set.Ioi 0)) :=
    (RH.Thesis.CC.integrable_cosTransform_sq hg).integrableOn
  have hprod : Integrable (Function.uncurry fun (τ t : ℝ) => cosTransform g τ ^ 2 * (ρ t * Real.cos (τ * t)))
      ((volume.restrict (Set.Ioi 0)).prod (volume.restrict S)) := by
    have hdom : Integrable (fun p : ℝ × ℝ => cosTransform g p.1 ^ 2 * |ρ p.2|)
        ((volume.restrict (Set.Ioi 0)).prod (volume.restrict S)) := hsq.mul_prod hρ.abs
    refine hdom.mono' ?_ (Filter.Eventually.of_forall fun p => ?_)
    · have h1 : AEStronglyMeasurable (fun p : ℝ × ℝ => cosTransform g p.1 ^ 2 * Real.cos (p.1 * p.2))
          ((volume.restrict (Set.Ioi 0)).prod (volume.restrict S)) :=
        ((hc.comp continuous_fst).pow 2 |>.mul (Real.continuous_cos.comp
          (continuous_fst.mul continuous_snd))).aestronglyMeasurable
      have h2 : AEStronglyMeasurable (fun p : ℝ × ℝ => ρ p.2)
          ((volume.restrict (Set.Ioi 0)).prod (volume.restrict S)) := hρ.1.comp_snd
      refine (h1.mul h2).congr (Filter.Eventually.of_forall fun p => ?_)
      dsimp [Function.uncurry]; ring
    · dsimp [Function.uncurry]
      rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg _)]
      have : |Real.cos (p.1 * p.2)| ≤ 1 := Real.abs_cos_le_one _
      have h0 : 0 ≤ cosTransform g p.1 ^ 2 := sq_nonneg _
      have h3 : 0 ≤ |ρ p.2| := abs_nonneg _
      nlinarith [mul_le_mul_of_nonneg_left this h3]
  have hfun : (fun τ => cosTransform g τ ^ 2 * ∫ t in S, ρ t * Real.cos (τ * t))
      = fun τ => ∫ t in S, cosTransform g τ ^ 2 * (ρ t * Real.cos (τ * t)) := by
    funext τ; rw [integral_const_mul]
  refine ⟨?_, ?_⟩
  · rw [hfun]; exact hprod.integral_prod_left
  · rw [hfun, MeasureTheory.integral_integral_swap hprod, ← integral_const_mul]
    congr 1; ext t
    have e := RH.Thesis.LevyEnergy.autocorr_eq_spectral_real hg t
    have : ∫ τ in Set.Ioi (0:ℝ), cosTransform g τ ^ 2 * (ρ t * Real.cos (τ * t))
        = ρ t * ∫ τ in Set.Ioi (0:ℝ), cosTransform g τ ^ 2 * Real.cos (τ * t) := by
      rw [← integral_const_mul]; congr 1; ext τ; ring
    rw [this, e]
    field_simp
    congr 2; ext τ; rw [mul_comm t τ]

/-- **The photon kernel reads the pole**: on a level-`x` window, `∫ ĝ² Π_L = π · poleMoment²` for every `L ≥ log x`. -/
theorem photon_reads_pole {x : ℝ} {g : ℝ → ℝ} (hg : IsWindow x g) {L : ℝ} (hL : Real.log x ≤ L) :
    IntegrableOn (fun τ => cosTransform g τ ^ 2 * photonK L τ) (Set.Ioi 0) ∧
    ∫ τ in Set.Ioi (0:ℝ), cosTransform g τ ^ 2 * photonK L τ = Real.pi * poleMoment g ^ 2 := by
  have hρ : IntegrableOn (fun t : ℝ => Real.cosh (t / 2)) (Set.Icc (-L) L) :=
    (Real.continuous_cosh.comp (continuous_id.div_const 2)).integrableOn_Icc
  obtain ⟨hI, e⟩ := spectral_density_set hg hρ
  refine ⟨hI, ?_⟩
  unfold photonK
  rw [e]
  congr 1
  -- the lags beyond `log x` carry nothing
  have hzero : ∀ t, t ∉ Set.Icc (-L) L → Real.cosh (t / 2) * autocorr g t = 0 := by
    intro t ht
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at ht
    rcases ht with ht | ht
    · rw [← RH.ConnectLeeYang.autocorr_neg_of_even hg.even t,
        autocorr_eq_zero_of_far hg (by linarith), mul_zero]
    · rw [autocorr_eq_zero_of_far hg (by linarith), mul_zero]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hzero]
  -- the pole term
  have hP := RH.ConnectLeeYang.poleTerm_conv hg
  unfold RH.WeilParity.poleTerm at hP
  have hconv : ∀ u, RH.WeilParity.conv g g u * (Real.exp (u / 2) + Real.exp (-u / 2))
      = 2 * (Real.cosh (u / 2) * autocorr g u) := by
    intro u
    rw [RH.ConnectLeeYang.conv_eq_autocorr hg.even u, Real.cosh_eq]
    rw [show -(u / 2) = -u / 2 by ring]; ring
  simp_rw [hconv] at hP
  rw [integral_const_mul] at hP
  linarith

#print axioms photon_reads_pole

/-- **A photon certificate on the Euler-completed kernel** (no Q-map): the pole's own profile `c · Π_{log x}` cancels the
primes' coherent mode, and the frequencies beyond `log x` (`d`) glue the rest. -/
structure WeilMagicP (x : ℝ) where
  M : ℕ
  d : Fin M → ℝ
  s : Fin M → ℝ
  farS : ∀ j, Real.log x < s j
  c : ℝ
  lift : ∀ τ, 0 < τ → 0 ≤ Ex x τ + ∑ j, d j * Real.cos (τ * s j) + c * photonK (Real.log x) τ

theorem pfLevel_of_magicP {x : ℝ} (hx : 1 < x) (C : WeilMagicP x) : RH.Thesis.Transfer.PFLevel x := by
  intro g hg hM
  rw [weilForm_eq_Kx hg hM, ← integral_sq_Ex hx hg]
  refine mul_nonneg (by positivity) ?_
  set D : ℝ → ℝ := fun τ => ∑ j, C.d j * Real.cos (τ * C.s j)
  have hK := integrableOn_sq_Ex hg
  have hD := integrableOn_sq_cossum hg C.d C.s
  have hD0 := spectral_cossum_far hg C.d C.s C.farS
  obtain ⟨hP, hP0⟩ := photon_reads_pole hg (le_refl (Real.log x))
  have hpm : poleMoment g = 0 := hM
  rw [hpm] at hP0
  have hsum : ∫ τ in Set.Ioi (0:ℝ), cosTransform g τ ^ 2 * (Ex x τ + D τ + C.c * photonK (Real.log x) τ)
      = (∫ τ in Set.Ioi (0:ℝ), cosTransform g τ ^ 2 * Ex x τ)
        + (∫ τ in Set.Ioi (0:ℝ), cosTransform g τ ^ 2 * D τ)
        + C.c * ∫ τ in Set.Ioi (0:ℝ), cosTransform g τ ^ 2 * photonK (Real.log x) τ := by
    have h3 : IntegrableOn (fun τ => cosTransform g τ ^ 2 * Ex x τ + cosTransform g τ ^ 2 * D τ) (Set.Ioi 0) :=
      hK.add hD
    have h4 : IntegrableOn (fun τ => C.c * (cosTransform g τ ^ 2 * photonK (Real.log x) τ)) (Set.Ioi 0) :=
      hP.const_mul C.c
    calc ∫ τ in Set.Ioi (0:ℝ), cosTransform g τ ^ 2 * (Ex x τ + D τ + C.c * photonK (Real.log x) τ)
        = ∫ τ in Set.Ioi (0:ℝ), ((cosTransform g τ ^ 2 * Ex x τ + cosTransform g τ ^ 2 * D τ)
            + C.c * (cosTransform g τ ^ 2 * photonK (Real.log x) τ)) := by congr 1; ext τ; ring
      _ = (∫ τ in Set.Ioi (0:ℝ), (cosTransform g τ ^ 2 * Ex x τ + cosTransform g τ ^ 2 * D τ))
            + ∫ τ in Set.Ioi (0:ℝ), C.c * (cosTransform g τ ^ 2 * photonK (Real.log x) τ) := integral_add h3 h4
      _ = _ := by rw [integral_add hK hD, integral_const_mul]
  have : ∫ τ in Set.Ioi (0:ℝ), cosTransform g τ ^ 2 * Ex x τ
      = ∫ τ in Set.Ioi (0:ℝ), cosTransform g τ ^ 2 * (Ex x τ + D τ + C.c * photonK (Real.log x) τ) := by
    rw [hsum, hD0, hP0]; ring
  rw [this]
  refine setIntegral_nonneg measurableSet_Ioi fun τ hτ => ?_
  exact mul_nonneg (sq_nonneg _) (C.lift τ hτ)

theorem riemannHypothesis_of_magicP (H : ∀ x : ℝ, 2 < x → Nonempty (WeilMagicP x)) : _root_.RiemannHypothesis := by
  apply RH.riemann_hypothesis_of_zeta_ne_zero
  apply RH.Thesis.PhotonFree.zeta_ne_zero_of_photonFree
  intro x hx g hg hM
  rcases le_or_gt x 2 with h2 | h2
  · exact RH.Stitch.B2.photonFree_le_two x hx h2 g hg hM
  · exact pfLevel_of_magicP hx (H x h2).some g hg hM

#print axioms pfLevel_of_magicP
#print axioms riemannHypothesis_of_magicP

lemma photonK_zero {L : ℝ} (hL : 0 ≤ L) : photonK L 0 = 4 * Real.sinh (L / 2) := by
  unfold photonK
  simp only [zero_mul, Real.cos_zero, mul_one]
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith)]
  have hd : ∀ t ∈ Set.uIcc (-L) L, HasDerivAt (fun t => 2 * Real.sinh (t / 2)) (Real.cosh (t / 2)) t := by
    intro t _
    have := ((Real.hasDerivAt_sinh (t / 2)).comp t ((hasDerivAt_id t).div_const 2)).const_mul 2
    simpa [Function.comp_def, mul_comm, mul_left_comm, mul_assoc] using this
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((Real.continuous_cosh.comp (continuous_id.div_const 2)).intervalIntegrable _ _)]
  rw [show -L / 2 = -(L / 2) by ring, Real.sinh_neg]; ring

/-- **The `τ = 0` slice of a photon certificate is Chebyshev's error.** With the photon at weight 2, the primes' coherent
mode `−2 Σ_{n ≤ x} Λ(n)/√n ≈ −4√x` is cancelled by the pole's `+4(√x − 1/√x)`, and what is left is
`k(0) − 2 (Σ_{n ≤ x} Λ(n)/√n − 2(√x − 1/√x))`: the prime number theorem's error at `x`, on the `n^{−1/2}` scale. -/
theorem chebyshev_slice {x : ℝ} (hx : 1 < x) :
    Kx x 0 + 2 * photonK (Real.log x) 0
      = archKernel 0 - 2 * (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, Λ n / Real.sqrt n - 2 * (Real.sqrt x - 1 / Real.sqrt x)) := by
  have hlx : 0 ≤ Real.log x := (Real.log_pos hx).le
  rw [photonK_zero hlx]
  have hsq : Real.exp (Real.log x / 2) = Real.sqrt x := by
    have h1 : Real.exp (Real.log x / 2) ^ 2 = x := by
      rw [← Real.exp_nat_mul]; push_cast
      rw [show (2:ℝ) * (Real.log x / 2) = Real.log x by ring, Real.exp_log (by linarith)]
    conv_rhs => rw [← h1]
    rw [Real.sqrt_sq (Real.exp_pos _).le]
  have hsinh : Real.sinh (Real.log x / 2) = (Real.sqrt x - 1 / Real.sqrt x) / 2 := by
    rw [Real.sinh_eq, Real.exp_neg, hsq, one_div]
  rw [hsinh]
  unfold Kx
  simp only [zero_mul, Real.cos_zero, mul_one]
  ring

#print axioms chebyshev_slice

/-- **The whole Weil form, pole included, is one kernel**: for every level-`x` window (photon-free or not),
`weilForm x g = (1/π) ∫ ĝ² (K_x + 2 Π_{log x})`. The photon is no longer a constraint on windows; it is a term. -/
theorem weilForm_eq_kernel_photon {x : ℝ} {g : ℝ → ℝ} (hg : IsWindow x g) :
    weilForm x g = (1 / Real.pi) * ∫ τ in Set.Ioi (0:ℝ),
      cosTransform g τ ^ 2 * (Kx x τ + 2 * photonK (Real.log x) τ) := by
  obtain ⟨hP, hP0⟩ := photon_reads_pole hg (le_refl (Real.log x))
  have hK := integrableOn_sq_Kx hg
  -- weilForm without the photon-free hypothesis
  have hA := RH.ConnectWeil.archWin_all x g hg
  set S := Finset.Icc 1 ⌊x⌋₊
  have hint : ∀ n ∈ S, IntegrableOn
      (fun τ => cosTransform g τ ^ 2 * (Λ n / Real.sqrt n * Real.cos (τ * Real.log n))) (Set.Ioi 0) := by
    intro n _
    exact MeasureTheory.IntegrableOn.congr_fun ((integrableOn_sq_cos hg (Real.log n)).const_mul (Λ n / Real.sqrt n))
      (fun τ _ => by ring) measurableSet_Ioi
  have hPc : primeComb x g = (1 / Real.pi) * ∑ n ∈ S, Λ n / Real.sqrt n *
      ∫ τ in Set.Ioi (0:ℝ), cosTransform g τ ^ 2 * Real.cos (τ * Real.log n) := by
    unfold primeComb
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun n _ => ?_
    rw [RH.Thesis.LevyEnergy.autocorr_eq_spectral_real hg]; ring
  have hKint : ∫ τ in Set.Ioi (0:ℝ), cosTransform g τ ^ 2 * Kx x τ
      = (∫ τ in Set.Ioi (0:ℝ), cosTransform g τ ^ 2 * archKernel τ)
        - 2 * ∑ n ∈ S, Λ n / Real.sqrt n * ∫ τ in Set.Ioi (0:ℝ), cosTransform g τ ^ 2 * Real.cos (τ * Real.log n) := by
    have hIs : IntegrableOn (fun τ => cosTransform g τ ^ 2 *
        (2 * ∑ n ∈ S, Λ n / Real.sqrt n * Real.cos (τ * Real.log n))) (Set.Ioi 0) := by
      refine MeasureTheory.IntegrableOn.congr_fun ((integrable_finsetSum S hint).const_mul 2) (fun τ _ => ?_)
        measurableSet_Ioi
      simp only [Finset.mul_sum]; refine Finset.sum_congr rfl fun n _ => by ring
    have e1 : ∫ τ in Set.Ioi (0:ℝ), cosTransform g τ ^ 2 * Kx x τ
        = (∫ τ in Set.Ioi (0:ℝ), cosTransform g τ ^ 2 * archKernel τ)
          - ∫ τ in Set.Ioi (0:ℝ), cosTransform g τ ^ 2 * (2 * ∑ n ∈ S, Λ n / Real.sqrt n * Real.cos (τ * Real.log n)) := by
      rw [← integral_sub hA hIs]; congr 1; ext τ; simp only [Kx]; ring
    rw [e1]; congr 1
    have e2 : (fun τ => cosTransform g τ ^ 2 * (2 * ∑ n ∈ S, Λ n / Real.sqrt n * Real.cos (τ * Real.log n)))
        = fun τ => 2 * ∑ n ∈ S, cosTransform g τ ^ 2 * (Λ n / Real.sqrt n * Real.cos (τ * Real.log n)) := by
      funext τ; rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ => by ring
    rw [e2, integral_const_mul, integral_finsetSum S hint]
    congr 1; refine Finset.sum_congr rfl fun n _ => ?_
    rw [← integral_const_mul]; congr 1; ext τ; ring
  have hsplit : ∫ τ in Set.Ioi (0:ℝ), cosTransform g τ ^ 2 * (Kx x τ + 2 * photonK (Real.log x) τ)
      = (∫ τ in Set.Ioi (0:ℝ), cosTransform g τ ^ 2 * Kx x τ)
        + 2 * ∫ τ in Set.Ioi (0:ℝ), cosTransform g τ ^ 2 * photonK (Real.log x) τ := by
    rw [← integral_const_mul, ← integral_add hK (hP.const_mul 2)]; congr 1; ext τ; ring
  rw [hsplit, hKint, hP0]
  unfold weilForm
  rw [hPc]
  field_simp
  ring

#print axioms weilForm_eq_kernel_photon

/-- Full Weil positivity at level `x`: every level-`x` window, pole included. -/
def FullLevel (x : ℝ) : Prop := ∀ g : ℝ → ℝ, IsWindow x g → 0 ≤ weilForm x g

/-- **The recursive step, kernel form.** If at level `x` the full kernel `K_x + 2Π_{log x}` dominates `(1 − ε)` times
a kernel `M` whose form is already known nonnegative on level-`x` windows, up to frequencies invisible to level-`x`
windows (`D`), then the full form is nonnegative at level `x`. -/
theorem fullLevel_of_domination {x ε : ℝ} (hε : ε ≤ 1) {M : ℝ → ℝ}
    (hM : ∀ g, IsWindow x g → IntegrableOn (fun τ => cosTransform g τ ^ 2 * M τ) (Set.Ioi 0) ∧
      0 ≤ ∫ τ in Set.Ioi (0:ℝ), cosTransform g τ ^ 2 * M τ)
    {J : ℕ} (d s : Fin J → ℝ) (hs : ∀ j, Real.log x < s j)
    (hdom : ∀ τ, 0 < τ → (1 - ε) * M τ ≤ Kx x τ + 2 * photonK (Real.log x) τ + ∑ j, d j * Real.cos (τ * s j)) :
    FullLevel x := by
  intro g hg
  rw [weilForm_eq_kernel_photon hg]
  refine mul_nonneg (by positivity) ?_
  obtain ⟨hMi, hM0⟩ := hM g hg
  obtain ⟨hP, -⟩ := photon_reads_pole hg (le_refl (Real.log x))
  have hK := integrableOn_sq_Kx hg
  have hD := integrableOn_sq_cossum hg d s
  have hD0 := spectral_cossum_far hg d s hs
  have hKP : IntegrableOn (fun τ => cosTransform g τ ^ 2 * (Kx x τ + 2 * photonK (Real.log x) τ)) (Set.Ioi 0) :=
    MeasureTheory.IntegrableOn.congr_fun (hK.add (hP.const_mul 2)) (fun τ _ => by simp only [Pi.add_apply]; ring)
      measurableSet_Ioi
  have e : ∫ τ in Set.Ioi (0:ℝ), cosTransform g τ ^ 2 * (Kx x τ + 2 * photonK (Real.log x) τ)
      = ∫ τ in Set.Ioi (0:ℝ), cosTransform g τ ^ 2 *
          (Kx x τ + 2 * photonK (Real.log x) τ + ∑ j, d j * Real.cos (τ * s j)) := by
    have : ∫ τ in Set.Ioi (0:ℝ), cosTransform g τ ^ 2 *
          (Kx x τ + 2 * photonK (Real.log x) τ + ∑ j, d j * Real.cos (τ * s j))
        = (∫ τ in Set.Ioi (0:ℝ), cosTransform g τ ^ 2 * (Kx x τ + 2 * photonK (Real.log x) τ))
          + ∫ τ in Set.Ioi (0:ℝ), cosTransform g τ ^ 2 * ∑ j, d j * Real.cos (τ * s j) := by
      rw [← integral_add hKP hD]; congr 1; ext τ; ring
    rw [this, hD0, add_zero]
  rw [e]
  have hlow : (1 - ε) * ∫ τ in Set.Ioi (0:ℝ), cosTransform g τ ^ 2 * M τ
      ≤ ∫ τ in Set.Ioi (0:ℝ), cosTransform g τ ^ 2 *
          (Kx x τ + 2 * photonK (Real.log x) τ + ∑ j, d j * Real.cos (τ * s j)) := by
    rw [← integral_const_mul]
    refine setIntegral_mono_on (hMi.const_mul _) ?_ measurableSet_Ioi fun τ hτ => ?_
    · exact MeasureTheory.IntegrableOn.congr_fun (hKP.add hD) (fun τ _ => by simp only [Pi.add_apply]; ring)
        measurableSet_Ioi
    · have := mul_le_mul_of_nonneg_left (hdom τ hτ) (sq_nonneg (cosTransform g τ))
      nlinarith [this]
  have : 0 ≤ (1 - ε) * ∫ τ in Set.Ioi (0:ℝ), cosTransform g τ ^ 2 * M τ :=
    mul_nonneg (by linarith) hM0
  linarith

#print axioms fullLevel_of_domination

lemma isWindow_comp_mul {x y lam : ℝ} {g : ℝ → ℝ} (hg : IsWindow y g) (hl : 0 < lam)
    (hxy : Real.log y ≤ lam * Real.log x) : IsWindow x (fun w => g (lam * w)) where
  smooth := hg.smooth.comp (contDiff_const.mul contDiff_id)
  even := fun w => by simp only [mul_neg]; exact hg.even _
  support := fun w hw => by
    apply hg.support
    rw [abs_mul, abs_of_pos hl]
    nlinarith [abs_nonneg w]

lemma integrableOn_sq_full {x : ℝ} {g : ℝ → ℝ} (hg : IsWindow x g) :
    IntegrableOn (fun τ => cosTransform g τ ^ 2 * (Kx x τ + 2 * photonK (Real.log x) τ)) (Set.Ioi 0) :=
  MeasureTheory.IntegrableOn.congr_fun ((integrableOn_sq_Kx hg).add
    ((photon_reads_pole hg (le_refl _)).1.const_mul 2)) (fun τ _ => by simp only [Pi.add_apply]; ring) measurableSet_Ioi

/-- **The recursive step, with the induction hypothesis used.** Full positivity at level `n` and one pointwise
domination of the stretched level-`n` kernel (`λ = log(n+1)/log n`) by the level-`(n+1)` kernel, up to frequencies
beyond `log(n+1)`, give full positivity at level `n + 1`. -/
theorem fullLevel_succ_of_domination {n : ℕ} (hn : 2 ≤ n) (hH : FullLevel (n : ℝ)) {ε : ℝ} (hε : ε ≤ 1)
    {J : ℕ} (d s : Fin J → ℝ) (hs : ∀ j, Real.log ((n : ℝ) + 1) < s j)
    (hdom : ∀ τ, 0 < τ →
      (1 - ε) * (Kx n (Real.log ((n : ℝ) + 1) / Real.log n * τ)
        + 2 * photonK (Real.log n) (Real.log ((n : ℝ) + 1) / Real.log n * τ))
      ≤ Kx ((n : ℝ) + 1) τ + 2 * photonK (Real.log ((n : ℝ) + 1)) τ + ∑ j, d j * Real.cos (τ * s j)) :
    FullLevel ((n : ℝ) + 1) := by
  set lam := Real.log ((n : ℝ) + 1) / Real.log n with hlam
  have hn1 : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
  have hlogn : 0 < Real.log n := Real.log_pos hn1
  have hl : 0 < lam := div_pos (Real.log_pos (by linarith)) hlogn
  set N : ℝ → ℝ := fun u => Kx n u + 2 * photonK (Real.log n) u
  refine fullLevel_of_domination hε (M := fun τ => N (lam * τ)) ?_ d s hs hdom
  intro g hg
  set h : ℝ → ℝ := fun w => g (lam * w)
  have hh : IsWindow (n : ℝ) h := isWindow_comp_mul hg hl (by rw [hlam, div_mul_cancel₀ _ hlogn.ne'])
  have hgh : g = fun w => h (w / lam) := by funext w; simp only [h]; congr 1; field_simp
  have hhat : ∀ τ, cosTransform g τ = lam * cosTransform h (lam * τ) := by
    intro τ; rw [hgh]; exact RH.Thesis.Golden.cosTransform_dilate h hl τ
  have hpt : ∀ τ, cosTransform g τ ^ 2 * N (lam * τ) = lam ^ 2 * (cosTransform h (lam * τ) ^ 2 * N (lam * τ)) := by
    intro τ; rw [hhat]; ring
  have hIh := integrableOn_sq_full hh
  have hIc : IntegrableOn (fun τ => cosTransform h (lam * τ) ^ 2 * N (lam * τ)) (Set.Ioi 0) := by
    have := (integrableOn_Ioi_comp_mul_left_iff (fun u => cosTransform h u ^ 2 * N u) 0 hl).mpr
      (by rw [mul_zero]; exact hIh)
    exact this
  refine ⟨MeasureTheory.IntegrableOn.congr_fun (hIc.const_mul (lam ^ 2)) (fun τ _ => (hpt τ).symm)
    measurableSet_Ioi, ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioi (fun τ _ => hpt τ), integral_const_mul,
    integral_comp_mul_left_Ioi (fun u => cosTransform h u ^ 2 * N u) 0 hl, mul_zero, smul_eq_mul]
  have hW := weilForm_eq_kernel_photon hh
  have hpos := hH h hh
  have hI : 0 ≤ ∫ u in Set.Ioi (0:ℝ), cosTransform h u ^ 2 * N u := by
    rw [hW] at hpos
    have := mul_nonneg Real.pi_pos.le hpos
    rw [← mul_assoc, mul_one_div_cancel Real.pi_ne_zero, one_mul] at this
    exact this
  exact mul_nonneg (sq_nonneg _) (mul_nonneg (inv_nonneg.mpr hl.le) hI)

#print axioms fullLevel_succ_of_domination

lemma abs_photonK_le {L : ℝ} (hL : 0 ≤ L) (τ : ℝ) : |photonK L τ| ≤ 4 * Real.sinh (L / 2) := by
  rw [← photonK_zero hL]
  unfold photonK
  simp only [zero_mul, Real.cos_zero, mul_one]
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans (setIntegral_mono_on ?_ ?_ measurableSet_Icc fun t _ => ?_)
  · exact ((Real.continuous_cosh.comp (continuous_id.div_const 2)).mul
      (Real.continuous_cos.comp (continuous_const.mul continuous_id))).norm.integrableOn_Icc
  · exact (Real.continuous_cosh.comp (continuous_id.div_const 2)).integrableOn_Icc
  · rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.cosh_pos _)]
    exact mul_le_of_le_one_right (Real.cosh_pos _).le (Real.abs_cos_le_one _)

lemma abs_primeSumK_le (x τ : ℝ) :
    |∑ n ∈ Finset.Icc 1 ⌊x⌋₊, Λ n / Real.sqrt n * Real.cos (τ * Real.log n)|
      ≤ ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, Λ n / Real.sqrt n := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun n _ => ?_)
  have h0 : 0 ≤ Λ n / Real.sqrt n := div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.sqrt_nonneg _)
  rw [abs_mul, abs_of_nonneg h0]
  exact mul_le_of_le_one_right h0 (Real.abs_cos_le_one _)

/-- **The recursive inequality holds at high frequency, for every `n`, with `D = 0`.** -/
theorem step_domination_eventually {n : ℕ} (hn : 2 ≤ n) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ τ₁ : ℝ, ∀ τ, τ₁ ≤ τ →
      (1 - ε) * (Kx n (Real.log ((n : ℝ) + 1) / Real.log n * τ)
        + 2 * photonK (Real.log n) (Real.log ((n : ℝ) + 1) / Real.log n * τ))
      ≤ Kx ((n : ℝ) + 1) τ + 2 * photonK (Real.log ((n : ℝ) + 1)) τ := by
  set lam := Real.log ((n : ℝ) + 1) / Real.log n with hlam
  have hn1 : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
  have hlogn : 0 < Real.log n := Real.log_pos hn1
  have hlog1 : 0 < Real.log ((n : ℝ) + 1) := Real.log_pos (by linarith)
  have hl1 : 1 ≤ lam := by
    rw [hlam, le_div_iff₀ hlogn, one_mul]; exact Real.log_le_log (by linarith) (by linarith)
  have hl : 0 < lam := by linarith
  set B0 := ∑ m ∈ Finset.Icc 1 ⌊(n : ℝ)⌋₊, Λ m / Real.sqrt m
  set B1 := ∑ m ∈ Finset.Icc 1 ⌊(n : ℝ) + 1⌋₊, Λ m / Real.sqrt m
  set P0 := 4 * Real.sinh (Real.log n / 2)
  set P1 := 4 * Real.sinh (Real.log ((n : ℝ) + 1) / 2)
  have hB0 : 0 ≤ B0 := Finset.sum_nonneg fun m _ => div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.sqrt_nonneg _)
  have hB1 : 0 ≤ B1 := Finset.sum_nonneg fun m _ => div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.sqrt_nonneg _)
  have hP0 : 0 ≤ P0 := by have := Real.sinh_nonneg_iff.mpr (by linarith : 0 ≤ Real.log n / 2); positivity
  have hP1 : 0 ≤ P1 := by have := Real.sinh_nonneg_iff.mpr (by linarith : 0 ≤ Real.log ((n : ℝ) + 1) / 2); positivity
  set C := (12 + 2 * B0 + 2 * B1 + 2 * P0 + 2 * P1 + Real.log lam) / ε
  refine ⟨max 3 (2 * Real.pi * Real.exp C), fun τ hτ => ?_⟩
  have hτ3 : 3 ≤ τ := le_trans (le_max_left _ _) hτ
  have hτE : 2 * Real.pi * Real.exp C ≤ τ := le_trans (le_max_right _ _) hτ
  have hτpos : 0 < τ := by linarith
  have hlτ : 3 ≤ lam * τ := by nlinarith
  have hpi : 0 < 2 * Real.pi := by positivity
  set L := Real.log (τ / (2 * Real.pi))
  have hlo := RH.Plans.DigammaFix.ArchLogSharp.archKernel_ge_log_sharp hτ3
  have hhi := RH.Plans.DigammaFix.ArchLogSharp.archKernel_le_log_sharp hlτ
  have hsplit : Real.log (lam * τ / (2 * Real.pi)) = Real.log lam + L := by
    rw [mul_div_assoc, Real.log_mul hl.ne' (by positivity)]
  rw [hsplit] at hhi
  have h17a : 17 / τ ≤ 6 := by rw [div_le_iff₀ hτpos]; linarith
  have h17b : 17 / (lam * τ) ≤ 6 := by rw [div_le_iff₀ (by positivity)]; linarith
  have hL : C ≤ L := by rw [Real.le_log_iff_exp_le (by positivity), le_div_iff₀ hpi]; linarith
  have hεL : 12 + 2 * B0 + 2 * B1 + 2 * P0 + 2 * P1 + Real.log lam ≤ ε * L := by
    have := mul_le_mul_of_nonneg_left hL hε.le; rwa [mul_div_cancel₀ _ hε.ne'] at this
  have hlogl : 0 ≤ Real.log lam := Real.log_nonneg hl1
  have e0 := abs_primeSumK_le (n : ℝ) (lam * τ)
  have e1 := abs_primeSumK_le ((n : ℝ) + 1) τ
  have p0 := abs_photonK_le hlogn.le (lam * τ)
  have p1 := abs_photonK_le hlog1.le τ
  have hKn : Kx n (lam * τ) + 2 * photonK (Real.log n) (lam * τ) ≤ Real.log lam + L + 6 + 2 * B0 + 2 * P0 := by
    unfold Kx; have := abs_le.mp e0; have := abs_le.mp p0; linarith
  have hK1 : L - 6 - 2 * B1 - 2 * P1 ≤ Kx ((n : ℝ) + 1) τ + 2 * photonK (Real.log ((n : ℝ) + 1)) τ := by
    unfold Kx; have := abs_le.mp e1; have := abs_le.mp p1; linarith
  have h1e : 0 ≤ 1 - ε := by linarith
  have hA := mul_le_mul_of_nonneg_left hKn h1e
  have hLpos : 0 ≤ L := le_trans (by positivity : (0:ℝ) ≤ 12 / ε) (le_trans (by
    rw [div_le_div_iff_of_pos_right hε]; linarith) hL)
  nlinarith

#print axioms step_domination_eventually

end Photon


/-! # A positive spectral density is a Hodge realisation (the compact square, built)

If at every level `x > 1` some density `ρ_x ≥ 0` on `(0, ∞)` reads Weil's form on photon-free windows,
`weilForm x g = (1/π) ∫ ĝ² ρ_x`, then `N x = ℝ · H ⊕ {level-x windows}`, `B((a,f),(b,h)) = a b − (1/π) ∫ f̂ ĥ ρ_x`,
`H = (1, 0)`, `U g = (0, proj g)` is a `HodgeRealisation`: the photon is the ample line, `L²(ρ_x)` is the primitive part,
and the Hodge index is the positivity of `ρ_x`. A magic certificate is exactly such a `ρ_x`. -/

open RH.Thesis RH.HodgeRealisation MeasureTheory

/-- The level-`x` windows form a subspace. -/
def windowSub (x : ℝ) : Submodule ℝ (ℝ → ℝ) where
  carrier := {g | IsWindow x g}
  add_mem' := fun {f g} hf hg =>
    ⟨hf.smooth.add hg.smooth, fun w => by simp [hf.even w, hg.even w],
      fun w hw => by simp [hf.support w hw, hg.support w hw]⟩
  zero_mem' := ⟨contDiff_const, fun _ => rfl, fun _ _ => rfl⟩
  smul_mem' := fun c f hf =>
    ⟨contDiff_const.smul hf.smooth, fun w => by simp [hf.even w], fun w hw => by simp [hf.support w hw]⟩

lemma integrable_window_cos {x : ℝ} {g : ℝ → ℝ} (hg : IsWindow x g) (τ : ℝ) :
    Integrable (fun w => g w * Real.cos (τ * w)) :=
  (hg.smooth.continuous.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))).integrable_of_hasCompactSupport
    (RH.Thesis.CC.window_hasCompactSupport hg).mul_right

lemma cosTransform_add_win {x : ℝ} {f g : ℝ → ℝ} (hf : IsWindow x f) (hg : IsWindow x g) (τ : ℝ) :
    cosTransform (f + g) τ = cosTransform f τ + cosTransform g τ := by
  unfold cosTransform
  rw [← integral_add (integrable_window_cos hf τ) (integrable_window_cos hg τ)]
  congr 1; ext w; simp only [Pi.add_apply]; ring

lemma cosTransform_smul (c : ℝ) (f : ℝ → ℝ) (τ : ℝ) : cosTransform (c • f) τ = c * cosTransform f τ := by
  unfold cosTransform; rw [← integral_const_mul]; congr 1; ext w; simp only [Pi.smul_apply, smul_eq_mul]; ring

section Build
variable (ρ : ℝ → ℝ → ℝ)
  (hint : ∀ x, 1 < x → ∀ g, IsWindow x g → IntegrableOn (fun τ => cosTransform g τ ^ 2 * ρ x τ) (Set.Ioi 0))

/-- The window pairing `(1/π) ∫ f̂ ĥ ρ_x`, by polarization. -/
noncomputable def winPair (x : ℝ) (f h : ℝ → ℝ) : ℝ :=
  (1 / Real.pi) * ∫ τ in Set.Ioi (0:ℝ), cosTransform f τ * cosTransform h τ * ρ x τ

include hint in
lemma integrableOn_pair {x : ℝ} (hx : 1 < x) {f h : ℝ → ℝ} (hf : IsWindow x f) (hh : IsWindow x h) :
    IntegrableOn (fun τ => cosTransform f τ * cosTransform h τ * ρ x τ) (Set.Ioi 0) := by
  have hfh : IsWindow x (f + h) := (windowSub x).add_mem hf hh
  have e : ∀ τ, cosTransform f τ * cosTransform h τ * ρ x τ
      = (1 / 2) * (cosTransform (f + h) τ ^ 2 * ρ x τ - cosTransform f τ ^ 2 * ρ x τ
          - cosTransform h τ ^ 2 * ρ x τ) := by
    intro τ; rw [cosTransform_add_win hf hh]; ring
  refine MeasureTheory.IntegrableOn.congr_fun ((((hint x hx _ hfh).sub (hint x hx _ hf)).sub (hint x hx _ hh)).const_mul
    (1 / 2)) (fun τ _ => (e τ).symm) measurableSet_Ioi

end Build

/-- **The compact square from a positive density.** -/
theorem hodgeRealisation_of_density (ρ : ℝ → ℝ → ℝ)
    (hpos : ∀ x, 1 < x → ∀ τ, 0 < τ → 0 ≤ ρ x τ)
    (hint : ∀ x, 1 < x → ∀ g, IsWindow x g → IntegrableOn (fun τ => cosTransform g τ ^ 2 * ρ x τ) (Set.Ioi 0))
    (hW : ∀ x, 1 < x → ∀ g, IsWindow x g → poleMoment g = 0 →
      weilForm x g = (1 / Real.pi) * ∫ τ in Set.Ioi (0:ℝ), cosTransform g τ ^ 2 * ρ x τ) :
    Nonempty HodgeRealisation := by
  classical
  -- the primitive part at level x: windows (only used for x > 1; trivial otherwise)
  let W : ℝ → Submodule ℝ (ℝ → ℝ) := fun x => if 1 < x then windowSub x else ⊥
  have hWmem : ∀ x, 1 < x → ∀ v : W x, IsWindow x (v : ℝ → ℝ) := by
    intro x hx v; have := v.2; simp only [W, if_pos hx] at this; exact this
  have hWbot : ∀ x, ¬ 1 < x → ∀ v : W x, (v : ℝ → ℝ) = 0 := by
    intro x hx v; have := v.2; simp only [W, if_neg hx, Submodule.mem_bot] at this; exact this
  let P : ∀ x, W x → W x → ℝ := fun x f h =>
    if 1 < x then winPair ρ x f h else 0
  have Padd : ∀ x (f₁ f₂ h : W x), P x (f₁ + f₂) h = P x f₁ h + P x f₂ h := by
    intro x f₁ f₂ h
    by_cases hx : 1 < x
    · simp only [P, if_pos hx, winPair, Submodule.coe_add]
      rw [← mul_add, ← integral_add (integrableOn_pair ρ hint hx (hWmem x hx f₁) (hWmem x hx h))
        (integrableOn_pair ρ hint hx (hWmem x hx f₂) (hWmem x hx h))]
      congr 1; refine setIntegral_congr_fun measurableSet_Ioi fun τ _ => ?_
      rw [cosTransform_add_win (hWmem x hx f₁) (hWmem x hx f₂)]; ring
    · simp [P, if_neg hx]
  have Psmul : ∀ x (c : ℝ) (f h : W x), P x (c • f) h = c * P x f h := by
    intro x c f h
    by_cases hx : 1 < x
    · simp only [P, if_pos hx, winPair, Submodule.coe_smul]
      rw [show (∫ τ in Set.Ioi (0:ℝ), cosTransform (c • (f : ℝ → ℝ)) τ * cosTransform h τ * ρ x τ)
          = c * ∫ τ in Set.Ioi (0:ℝ), cosTransform f τ * cosTransform h τ * ρ x τ by
          rw [← integral_const_mul]; congr 1; ext τ; rw [cosTransform_smul]; ring]
      ring
    · simp [P, if_neg hx]
  have Psymm : ∀ x (f h : W x), P x f h = P x h f := by
    intro x f h
    by_cases hx : 1 < x
    · simp only [P, if_pos hx, winPair]; congr 1; congr 1; ext τ; ring
    · simp [P, if_neg hx]
  have P0l : ∀ x (h : W x), P x 0 h = 0 := by
    intro x h; have := Padd x 0 0 h; simp only [add_zero] at this; linarith
  have P0 : ∀ x (f : W x), P x f 0 = 0 := fun x f => by rw [Psymm]; exact P0l x f
  -- the bilinear form on ℝ × W x
  let B : ∀ x, LinearMap.BilinForm ℝ (ℝ × W x) := fun x =>
    LinearMap.mk₂ ℝ (fun u v => u.1 * v.1 - P x u.2 v.2)
      (fun u u' v => by simp only [Prod.fst_add, Prod.snd_add, Padd]; ring)
      (fun c u v => by simp only [Prod.smul_fst, Prod.smul_snd, Psmul, smul_eq_mul]; ring)
      (fun u v v' => by simp only [Prod.fst_add, Prod.snd_add]; rw [Psymm, Padd, Psymm x v.2, Psymm x v'.2]; ring)
      (fun c u v => by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; rw [Psymm, Psmul, Psymm]; ring)
  -- a linear projection of all functions onto the windows
  have hcompl : ∀ x, ∃ q : Submodule ℝ (ℝ → ℝ), IsCompl (W x) q := fun x => Submodule.exists_isCompl (W x)
  let q : ∀ x, Submodule ℝ (ℝ → ℝ) := fun x => (hcompl x).choose
  let proj : ∀ x, (ℝ → ℝ) →ₗ[ℝ] W x := fun x => Submodule.projectionOnto (W x) (q x) (hcompl x).choose_spec
  have hproj : ∀ x, 1 < x → ∀ g, IsWindow x g → ((proj x g : W x) : ℝ → ℝ) = g := by
    intro x hx g hg
    have hmem : g ∈ W x := by simp only [W, if_pos hx]; exact hg
    have := Submodule.projectionOnto_apply_left (hcompl x).choose_spec ⟨g, hmem⟩
    simp only [proj]; rw [this]
  refine ⟨{ N := fun x => ℝ × W x, B := B, H := fun x => (1, 0),
            U := fun x => LinearMap.inr ℝ ℝ (W x) ∘ₗ proj x,
            symm := ?_, pos := ?_, hodge := ?_, orth := ?_, weil_eq := ?_ }⟩
  · intro x _ a b
    simp only [B, LinearMap.mk₂_apply]; rw [Psymm]; ring
  · intro x _; simp only [B, LinearMap.mk₂_apply]; rw [P0]; norm_num
  · intro x hx D hD
    simp only [B, LinearMap.mk₂_apply] at hD ⊢
    have h1 : D.1 = 0 := by
      have : P x D.2 0 = 0 := by
        have := Psmul x 0 D.2 0; simp at this; rw [show (0 : W x) = (0:ℝ) • (0 : W x) by simp, Psymm, Psmul]; ring
      simpa [this] using hD
    rw [h1]
    simp only [P, if_pos hx, winPair, zero_mul, zero_sub, neg_nonpos]
    refine mul_nonneg (by positivity) (setIntegral_nonneg measurableSet_Ioi fun τ hτ => ?_)
    have := hpos x hx τ hτ
    nlinarith [sq_nonneg (cosTransform (D.2 : ℝ → ℝ) τ)]
  · intro x _ g _ _
    simp only [B, LinearMap.mk₂_apply, LinearMap.coe_comp, Function.comp_apply, LinearMap.inr_apply]
    rw [P0]; ring
  · intro x hx g hg hM
    simp only [B, LinearMap.mk₂_apply, LinearMap.coe_comp, Function.comp_apply, LinearMap.inr_apply, mul_zero,
      zero_sub, neg_neg, P, if_pos hx, winPair]
    rw [hproj x hx g hg, hW x hx g hg hM]
    congr 1; congr 1; ext τ; ring




/-- On a photon-free window a `WeilMagicP` certificate's lift reads the Weil form exactly. -/
lemma weilForm_eq_liftP {x : ℝ} (hx : 1 < x) (C : WeilMagicP x) {g : ℝ → ℝ} (hg : IsWindow x g) (hM : poleMoment g = 0) :
    weilForm x g = (1 / Real.pi) * ∫ τ in Set.Ioi (0:ℝ), cosTransform g τ ^ 2 *
      (Ex x τ + ∑ j, C.d j * Real.cos (τ * C.s j) + C.c * photonK (Real.log x) τ) := by
  rw [weilForm_eq_Kx hg hM, ← integral_sq_Ex hx hg]
  congr 1
  have hK := integrableOn_sq_Ex hg
  have hD := integrableOn_sq_cossum hg C.d C.s
  have hD0 := spectral_cossum_far hg C.d C.s C.farS
  obtain ⟨hP, hP0⟩ := photon_reads_pole hg (le_refl (Real.log x))
  rw [hM] at hP0
  have h3 : IntegrableOn (fun τ => cosTransform g τ ^ 2 * Ex x τ
      + cosTransform g τ ^ 2 * ∑ j, C.d j * Real.cos (τ * C.s j)) (Set.Ioi 0) := hK.add hD
  have h4 : IntegrableOn (fun τ => C.c * (cosTransform g τ ^ 2 * photonK (Real.log x) τ)) (Set.Ioi 0) :=
    hP.const_mul C.c
  symm
  calc ∫ τ in Set.Ioi (0:ℝ), cosTransform g τ ^ 2 *
        (Ex x τ + ∑ j, C.d j * Real.cos (τ * C.s j) + C.c * photonK (Real.log x) τ)
      = ∫ τ in Set.Ioi (0:ℝ), ((cosTransform g τ ^ 2 * Ex x τ
          + cosTransform g τ ^ 2 * ∑ j, C.d j * Real.cos (τ * C.s j))
          + C.c * (cosTransform g τ ^ 2 * photonK (Real.log x) τ)) := by congr 1; ext τ; ring
    _ = _ := by rw [integral_add h3 h4, integral_add hK hD, integral_const_mul, hD0, hP0]; ring

/-- **Certificates at every level build the compact square.** -/
theorem hodgeRealisation_of_magicP (H : ∀ x : ℝ, 1 < x → Nonempty (WeilMagicP x)) :
    Nonempty RH.HodgeRealisation.HodgeRealisation := by
  classical
  let ρ : ℝ → ℝ → ℝ := fun x τ => if h : 1 < x then
    (Ex x τ + ∑ j, (H x h).some.d j * Real.cos (τ * (H x h).some.s j)
      + (H x h).some.c * photonK (Real.log x) τ) else 0
  refine hodgeRealisation_of_density ρ ?_ ?_ ?_
  · intro x hx τ hτ; simp only [ρ, dif_pos hx]; exact (H x hx).some.lift τ hτ
  · intro x hx g hg
    simp only [ρ, dif_pos hx]
    set C := (H x hx).some
    have hK := integrableOn_sq_Ex hg
    have hD := integrableOn_sq_cossum hg C.d C.s
    have hP := (photon_reads_pole hg (le_refl (Real.log x))).1
    exact MeasureTheory.IntegrableOn.congr_fun ((hK.add hD).add (hP.const_mul C.c))
      (fun τ _ => by simp only [Pi.add_apply]; ring) measurableSet_Ioi
  · intro x hx g hg hM
    simp only [ρ, dif_pos hx]
    exact weilForm_eq_liftP hx (H x hx).some hg hM

theorem riemannHypothesis_of_magicP_hodge (H : ∀ x : ℝ, 1 < x → Nonempty (WeilMagicP x)) : _root_.RiemannHypothesis :=
  RH.HodgeRealisation.rh_of_hodgeRealisation (hodgeRealisation_of_magicP H).some

#print axioms hodgeRealisation_of_density
#print axioms hodgeRealisation_of_magicP
#print axioms riemannHypothesis_of_magicP_hodge
