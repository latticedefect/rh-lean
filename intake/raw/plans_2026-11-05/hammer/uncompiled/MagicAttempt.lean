import Definitions.Def_RH_Thesis_Transfer
import Theorems.Thm_RH_Thesis_LevyEnergy_autocorr_eq_spectral_real
import Theorems.Thm_RH_Thesis_CC_integrable_cosTransform_sq
import Theorems.Thm_RH_ConnectWeil_archWin_all
import Theorems.Thm_RH_Thesis_CC_exists_Qpre
import Theorems.Thm_RH_Thesis_CC_cosTransform_Q
import Theorems.Thm_RH_Thesis_CC_window_hasCompactSupport
import Vendor.Nov01.ConnectWeil

-- Intake (not built), 2026-11-05: scratch file work_hammer/MagicAttempt.lean of the hammer session (Tom: "hammer in lean",
-- "scratch pad is dangerous intake is our layer"), laid under namespace RH.Plans.Hammer.MagicAttempt; `#print axioms` lines dropped.
-- DOES NOT COMPILE at the pin (4 error(s) in the scratch copy, 2026-11-05): kept as material to read and rebuild.

namespace RH.Plans.Hammer.MagicAttempt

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

/-! ## Attempts: concrete magic densities at level 3 (the n = 2 rung) -/

-- Attempt 1: the zero density. Lean must prove (τ²+¼)² K₃(τ) ≥ 0 for all τ > 0.
example : RH.Thesis.Transfer.PFLevel 3 :=
  pfLevel_of_magicD (by norm_num)
    { ρ := fun _ => 0
      int := integrableOn_zero
      meas := by simpa using (aestronglyMeasurable_const : AEStronglyMeasurable (fun _ : ℝ => (0:ℝ)) _)
      lift := by
        intro τ hτ
        simp only [zero_mul, integral_zero, add_zero]
        unfold Kx
        positivity }

-- Attempt 2: a Laplace density ρ(t) = A e^{-β t} on t > log 3 (Viazovska's shape, one exponential).
example (A β : ℝ) (hβ : 0 < β) : RH.Thesis.Transfer.PFLevel 3 :=
  pfLevel_of_magicD (by norm_num)
    { ρ := fun t => A * Real.exp (-β * t)
      int := by
        have := (integrableOn_exp_mul_Ioi (a := -β) (by linarith) (Real.log 3)).const_mul A
        simpa [mul_comm] using this
      meas := by
        refine (Continuous.aestronglyMeasurable ?_)
        sorry
      lift := by
        intro τ hτ
        nlinarith [Real.exp_pos (-β * τ)] }

-- Attempt 3: the best two-exponential density from the scan (β = 8.969, 10.932; A = −9.492e7, 1e9).
example : RH.Thesis.Transfer.PFLevel 3 :=
  pfLevel_of_magicD (by norm_num)
    { ρ := fun t => (-94920000) * Real.exp (-(8969/1000) * t) + 1000000000 * Real.exp (-(10932/1000) * t)
      int := by
        refine Integrable.add ?_ ?_
        · exact (integrableOn_exp_mul_Ioi (a := -(8969/1000)) (by norm_num) (Real.log 3)).const_mul _
        · exact (integrableOn_exp_mul_Ioi (a := -(10932/1000)) (by norm_num) (Real.log 3)).const_mul _
      meas := by sorry
      lift := by
        intro τ hτ
        nlinarith [Real.exp_pos (-τ), Real.cos_le_one τ, Real.neg_one_le_cos τ] }

end RH.Plans.Hammer.MagicAttempt
