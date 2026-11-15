-- VENDORED from intake/raw/plans_2026-11-11/qi_level_four/LevelFour.lean@b64d42b5 (whole file; commit b64d42b5, plans 2026-11-11/qi level four: LevelFour): the module laid out at Gate A as Plans.Nov11.LevelFour, minus the
-- declarations frozen in ['Def_U63_LevelFour'], namespaces {} applied, node theorems renamed `_vendored`.
-- Generator: scripts/pipeline/vendor.py unit63. Do not edit; regenerate.
import Theorems.Thm_RH_Stitch_B2_autocorr_endpoint_zero
import Theorems.Thm_RH_Hammer_WeilCohnElkies_photon_reads_pole
import Theorems.Thm_RH_Hammer_WeilCohnElkies_spectral_cossum_far
import Theorems.Thm_RH_Hammer_WeilCohnElkies_integrableOn_sq_cossum
import Theorems.Thm_RH_Hammer_WeilCohnElkies_integrableOn_sq_cos
import Theorems.Thm_RH_Thesis_LevyEnergy_autocorr_eq_spectral_real
import Theorems.Thm_RH_Bet_integrableOn_sq_arch
import Theorems.Thm_RH_Thesis_CC_integrable_cosTransform_sq
import Vendor.Nov08.DedekindGaussian
import Definitions.Def_U63_DedekindGaussian
import Definitions.Def_U63_LevelFour

-- rh-lean's own. Builds on the intake `RH.Plans.DedekindGaussian` (compiled as a module by `../qi_chain/build.sh`).
/-!
# The `ℚ(i)` form at level 4 is level 3's form on wider windows

At level 4 the `ℚ(i)` prime weights `Λ(n)(1 + χ₋₄(n))` are `log 2` at `n = 2`, `0` at `n = 3` (inert: `ζ`'s term and the
twisted term cancel), and `log 2` at `n = 4`, where a level-4 window has `A_g(log 4) = 0`. So on level-4 windows the comb is
`(log 2/√2) A_g(log 2)`, as on level-3 windows, and `weilFormK 4 g` is the level-3 expression `QK g`
(`weilFormK_four`, `weilFormK_three_eq`). `PFLevelK 4` is therefore `QK ≥ 0` on pole-free windows supported in
`[−log 2, log 2]` (`pfLevelK_four_iff`).
-/

set_option autoImplicit false
noncomputable section

namespace RH.QiLevelFour

open RH.Thesis MeasureTheory RH.Plans.DedekindGaussian
open scoped ArithmeticFunction

/-- `χ₋₄(4) = 0`. -/
theorem chi4_four_vendored : chi4 4 = 0 := by
  unfold chi4; rw [ZMod.χ₄_nat_eq_if_mod_four]; norm_num




/-- On a level-4 window the `ℚ(i)` comb is `(log 2/√2) A_g(log 2)`: the prime 3 cancels (inert), the prime power 4 sits at
the window edge. Proof path: level 4 adds no prime to the `ℚ(i)` form. -/
theorem primeCombK_four_vendored {g : ℝ → ℝ} (hg : IsWindow 4 g) :
    primeComb 4 g + primeCombChi 4 g = Real.log 2 / Real.sqrt 2 * autocorr g (Real.log 2) := by
  rw [primeComb_add_primeCombChi_vendored]
  have h4 : ⌊(4 : ℝ)⌋₊ = 4 := by norm_num
  rw [h4, show Finset.Icc 1 4 = {1, 2, 3, 4} by rfl]
  have hedge : autocorr g (Real.log ((4 : ℕ) : ℝ)) = 0 := by
    have := RH.Stitch.B2.autocorr_endpoint_zero (y := 4) (by norm_num) hg
    simpa using this
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton, hedge, chi4_two_vendored, chi4_three_vendored,
    ArithmeticFunction.vonMangoldt_apply_prime Nat.prime_two]
  simp [ArithmeticFunction.vonMangoldt_apply_one]

/-- On a level-3 window the `ℚ(i)` comb is `(log 2/√2) A_g(log 2)` too. -/
theorem primeCombK_three_vendored {g : ℝ → ℝ} (hg : IsWindow 3 g) :
    primeComb 3 g + primeCombChi 3 g = Real.log 2 / Real.sqrt 2 * autocorr g (Real.log 2) := by
  rw [primeCombChi_three_vendored g hg, add_zero]
  unfold primeComb
  have h3 : ⌊(3 : ℝ)⌋₊ = 3 := by norm_num
  rw [h3, show Finset.Icc 1 3 = {1, 2, 3} by rfl]
  have hedge : autocorr g (Real.log ((3 : ℕ) : ℝ)) = 0 := by
    have := RH.Stitch.B2.autocorr_endpoint_zero (y := 3) (by norm_num) hg
    simpa using this
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton, hedge,
    ArithmeticFunction.vonMangoldt_apply_prime Nat.prime_two]
  simp [ArithmeticFunction.vonMangoldt_apply_one]

/-- `weilFormK x g = QK g` whenever the `ℚ(i)` comb at `x` is `(log 2/√2) A_g(log 2)`. -/
theorem weilFormK_eq_QK_vendored {x : ℝ} {g : ℝ → ℝ}
    (h : primeComb x g + primeCombChi x g = Real.log 2 / Real.sqrt 2 * autocorr g (Real.log 2)) :
    weilFormK x g = QK g := by
  unfold weilFormK weilFormChi weilForm QK
  linear_combination (-2 : ℝ) * h

/-- **Level 4.** On a level-4 window, `weilFormK 4 g = QK g`. Proof path: the target of a level-4 certificate. -/
theorem weilFormK_four_vendored {g : ℝ → ℝ} (hg : IsWindow 4 g) : weilFormK 4 g = QK g :=
  weilFormK_eq_QK_vendored (primeCombK_four_vendored hg)

/-- On a level-3 window, `weilFormK 3 g = QK g`: the same expression. -/
theorem weilFormK_three_eq_vendored {g : ℝ → ℝ} (hg : IsWindow 3 g) : weilFormK 3 g = QK g :=
  weilFormK_eq_QK_vendored (primeCombK_three_vendored hg)

/-- **`PFLevelK 4` is `QK ≥ 0` on pole-free level-4 windows**, those supported in `[−log 2, log 2]`. Proof path: the
statement a level-4 certificate proves. -/
theorem pfLevelK_four_iff_vendored :
    PFLevelK 4 ↔ ∀ g : ℝ → ℝ, IsWindow 4 g → poleMoment g = 0 → 0 ≤ QK g := by
  constructor
  · intro h g hg hM
    rw [← weilFormK_four_vendored hg]
    exact h g hg hM
  · intro h g hg hM
    rw [weilFormK_four_vendored hg]
    exact h g hg hM

/-! ## A dual certificate for level 4 -/




/-- On a pole-free level-4 window, `QK g = (1/π) ∫₀^∞ ĝ² K`. Proof path: the spectral form a certificate reads. -/
theorem QK_eq_spectral_vendored {g : ℝ → ℝ} (hg : IsWindow 4 g) (hM : poleMoment g = 0) :
    QK g = (1 / Real.pi) * ∫ τ in Set.Ioi (0 : ℝ), cosTransform g τ ^ 2 * KQ τ := by
  have hint1 : IntegrableOn (fun τ => cosTransform g τ ^ 2 * archKernel τ) (Set.Ioi 0) :=
    RH.Bet.integrableOn_sq_arch hg
  have hint0 : Integrable (fun τ => cosTransform g τ ^ 2) := RH.Thesis.CC.integrable_cosTransform_sq hg
  have hcont : Continuous (fun τ : ℝ => Real.pi / Real.cosh (Real.pi * τ)) :=
    continuous_const.div (Real.continuous_cosh.comp (continuous_const.mul continuous_id))
      (fun τ => (Real.cosh_pos _).ne')
  have hbdd : ∀ τ : ℝ, ‖Real.pi / Real.cosh (Real.pi * τ)‖ ≤ Real.pi := by
    intro τ
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg Real.pi_pos.le (Real.cosh_pos _).le)]
    exact div_le_self Real.pi_pos.le (Real.one_le_cosh _)
  have hint2 : IntegrableOn (fun τ => cosTransform g τ ^ 2 * (Real.pi / Real.cosh (Real.pi * τ))) (Set.Ioi 0) :=
    (hint0.mul_bdd hcont.aestronglyMeasurable (Filter.Eventually.of_forall hbdd)).integrableOn
  have hintχ : IntegrableOn (fun τ => cosTransform g τ ^ 2 * archKernelChi τ) (Set.Ioi 0) := by
    have hpt : (fun τ => cosTransform g τ ^ 2 * archKernelChi τ)
        = fun τ => cosTransform g τ ^ 2 * archKernel τ + cosTransform g τ ^ 2 * (Real.pi / Real.cosh (Real.pi * τ))
          + Real.log 4 * cosTransform g τ ^ 2 := by
      funext τ
      have := archKernelChi_sub_archKernel_vendored τ
      rw [show archKernelChi τ = archKernel τ + (Real.pi / Real.cosh (Real.pi * τ) + Real.log 4) by linarith]
      ring
    rw [hpt]
    exact (hint1.add hint2).add (hint0.integrableOn.const_mul _)
  have hintc : IntegrableOn (fun τ => cosTransform g τ ^ 2 * Real.cos (τ * Real.log 2)) (Set.Ioi 0) :=
    RH.Hammer.WeilCohnElkies.integrableOn_sq_cos hg (Real.log 2)
  have hA := RH.Thesis.LevyEnergy.autocorr_eq_spectral_real hg (Real.log 2)
  have hsplit : ∫ τ in Set.Ioi (0 : ℝ), cosTransform g τ ^ 2 * KQ τ
      = (∫ τ in Set.Ioi (0 : ℝ), cosTransform g τ ^ 2 * archKernel τ)
        + (∫ τ in Set.Ioi (0 : ℝ), cosTransform g τ ^ 2 * archKernelChi τ)
        - Real.sqrt 2 * Real.log 2 * ∫ τ in Set.Ioi (0 : ℝ), cosTransform g τ ^ 2 * Real.cos (τ * Real.log 2) := by
    have hpt : (fun τ => cosTransform g τ ^ 2 * KQ τ)
        = fun τ => (cosTransform g τ ^ 2 * archKernel τ + cosTransform g τ ^ 2 * archKernelChi τ)
          - Real.sqrt 2 * Real.log 2 * (cosTransform g τ ^ 2 * Real.cos (τ * Real.log 2)) := by
      funext τ; unfold KQ; ring
    have h12 : IntegrableOn (fun τ => cosTransform g τ ^ 2 * archKernel τ + cosTransform g τ ^ 2 * archKernelChi τ)
        (Set.Ioi 0) := hint1.add hintχ
    have h3 : IntegrableOn (fun τ => Real.sqrt 2 * Real.log 2 * (cosTransform g τ ^ 2 * Real.cos (τ * Real.log 2)))
        (Set.Ioi 0) := hintc.const_mul _
    rw [hpt, integral_sub h12 h3, integral_add hint1 hintχ, integral_const_mul]
  have hs2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hs0 : 0 < Real.sqrt 2 := by positivity
  have h2 : 2 / Real.sqrt 2 = Real.sqrt 2 := by
    rw [div_eq_iff hs0.ne']; linarith [hs2]
  unfold QK
  rw [hM, hsplit, hA]
  have : 2 * (Real.log 2 / Real.sqrt 2) = Real.sqrt 2 * Real.log 2 := by
    calc 2 * (Real.log 2 / Real.sqrt 2) = (2 / Real.sqrt 2) * Real.log 2 := by ring
      _ = Real.sqrt 2 * Real.log 2 := by rw [h2]
  linear_combination (-(1 / Real.pi) * (∫ τ in Set.Ioi (0 : ℝ), cosTransform g τ ^ 2 * Real.cos (τ * Real.log 2))) * this

/-- `ĝ² K` is integrable on `τ > 0` for a level-4 window. -/
theorem integrableOn_sq_KQ_vendored {g : ℝ → ℝ} (hg : IsWindow 4 g) :
    IntegrableOn (fun τ => cosTransform g τ ^ 2 * KQ τ) (Set.Ioi 0) := by
  have hint1 : IntegrableOn (fun τ => cosTransform g τ ^ 2 * archKernel τ) (Set.Ioi 0) :=
    RH.Bet.integrableOn_sq_arch hg
  have hint0 : Integrable (fun τ => cosTransform g τ ^ 2) := RH.Thesis.CC.integrable_cosTransform_sq hg
  have hcont : Continuous (fun τ : ℝ => Real.pi / Real.cosh (Real.pi * τ)) :=
    continuous_const.div (Real.continuous_cosh.comp (continuous_const.mul continuous_id))
      (fun τ => (Real.cosh_pos _).ne')
  have hbdd : ∀ τ : ℝ, ‖Real.pi / Real.cosh (Real.pi * τ)‖ ≤ Real.pi := by
    intro τ
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg Real.pi_pos.le (Real.cosh_pos _).le)]
    exact div_le_self Real.pi_pos.le (Real.one_le_cosh _)
  have hint2 : IntegrableOn (fun τ => cosTransform g τ ^ 2 * (Real.pi / Real.cosh (Real.pi * τ))) (Set.Ioi 0) :=
    (hint0.mul_bdd hcont.aestronglyMeasurable (Filter.Eventually.of_forall hbdd)).integrableOn
  have hintc : IntegrableOn (fun τ => cosTransform g τ ^ 2 * Real.cos (τ * Real.log 2)) (Set.Ioi 0) :=
    RH.Hammer.WeilCohnElkies.integrableOn_sq_cos hg (Real.log 2)
  have hpt : (fun τ => cosTransform g τ ^ 2 * KQ τ)
      = fun τ => ((cosTransform g τ ^ 2 * archKernel τ + cosTransform g τ ^ 2 * archKernel τ)
        + cosTransform g τ ^ 2 * (Real.pi / Real.cosh (Real.pi * τ)) + Real.log 4 * cosTransform g τ ^ 2)
        - Real.sqrt 2 * Real.log 2 * (cosTransform g τ ^ 2 * Real.cos (τ * Real.log 2)) := by
    funext τ
    have := archKernelChi_sub_archKernel_vendored τ
    unfold KQ
    rw [show archKernelChi τ = archKernel τ + (Real.pi / Real.cosh (Real.pi * τ) + Real.log 4) by linarith]
    ring
  rw [hpt]
  exact ((((hint1.add hint1).add hint2).add (hint0.integrableOn.const_mul _))).sub (hintc.const_mul _)




/-- **A certificate gives `PFLevelK 4`.** On pole-free level-4 windows the far cosines integrate to `0`
(`spectral_cossum_far`) and the photon kernel reads `π M₀² = 0` (`photon_reads_pole`), so
`QK g = (1/π) ∫ ĝ² (K + far cosines + c Π) ≥ 0`. Proof path: level 4 of the `ℚ(i)` ladder from a pointwise inequality in
one variable. -/
theorem pfLevelK_four_of_magic_vendored (C : MagicK) : PFLevelK 4 := by
  rw [pfLevelK_four_iff_vendored]
  intro g hg hM
  rw [QK_eq_spectral_vendored hg hM]
  have hlog : Real.log (4 : ℝ) ≤ Real.log 4 := le_refl _
  obtain ⟨hphI, hph⟩ := RH.Hammer.WeilCohnElkies.photon_reads_pole hg hlog
  have hfar := RH.Hammer.WeilCohnElkies.spectral_cossum_far hg C.d C.s C.far
  have hintS := RH.Hammer.WeilCohnElkies.integrableOn_sq_cossum hg C.d C.s
  have hintK := integrableOn_sq_KQ_vendored hg
  have hsum : ∫ τ in Set.Ioi (0 : ℝ), cosTransform g τ ^ 2 *
        (KQ τ + ∑ j, C.d j * Real.cos (τ * C.s j) + C.c * RH.Hammer.WeilCohnElkies.photonK (Real.log 4) τ)
      = ∫ τ in Set.Ioi (0 : ℝ), cosTransform g τ ^ 2 * KQ τ := by
    have hpt : (fun τ => cosTransform g τ ^ 2 *
          (KQ τ + ∑ j, C.d j * Real.cos (τ * C.s j) + C.c * RH.Hammer.WeilCohnElkies.photonK (Real.log 4) τ))
        = fun τ => (cosTransform g τ ^ 2 * KQ τ + cosTransform g τ ^ 2 * ∑ j, C.d j * Real.cos (τ * C.s j))
          + C.c * (cosTransform g τ ^ 2 * RH.Hammer.WeilCohnElkies.photonK (Real.log 4) τ) := by
      funext τ; ring
    have hKS : IntegrableOn (fun τ => cosTransform g τ ^ 2 * KQ τ
        + cosTransform g τ ^ 2 * ∑ j, C.d j * Real.cos (τ * C.s j)) (Set.Ioi 0) := hintK.add hintS
    have hP : IntegrableOn (fun τ => C.c * (cosTransform g τ ^ 2 * RH.Hammer.WeilCohnElkies.photonK (Real.log 4) τ))
        (Set.Ioi 0) := hphI.const_mul _
    rw [hpt, integral_add hKS hP, integral_add hintK hintS, integral_const_mul, hfar, hph, hM]
    ring
  have hnn : 0 ≤ ∫ τ in Set.Ioi (0 : ℝ), cosTransform g τ ^ 2 *
      (KQ τ + ∑ j, C.d j * Real.cos (τ * C.s j) + C.c * RH.Hammer.WeilCohnElkies.photonK (Real.log 4) τ) :=
    setIntegral_nonneg measurableSet_Ioi fun τ hτ => mul_nonneg (sq_nonneg _) (C.lift τ hτ)
  rw [hsum] at hnn
  exact mul_nonneg (by positivity) hnn




/-- **A weighted certificate gives `PFLevelK 4`.** On a pole-free level-4 window `g = h/4 − h''` with `h` a level-4
window (`exists_Qpre`, `cosTransform_Q`); the photon term reads `π M₀² = 0` against `ĝ²`, the far cosines read `0`
against `ĥ²`, so `QK g = (1/π) ∫ ĥ² · lift ≥ 0`. Proof path: level 4 of the `ℚ(i)` ladder from a pointwise inequality. -/
theorem pfLevelK_four_of_magicW_vendored (C : MagicKW) : PFLevelK 4 := by
  rw [pfLevelK_four_iff_vendored]
  intro g hg hM
  obtain ⟨h, hh, hgh⟩ := RH.Thesis.CC.exists_Qpre (by norm_num) hg hM
  have hc : HasCompactSupport h := RH.Thesis.CC.window_hasCompactSupport hh
  have hghat : ∀ τ, cosTransform g τ = (τ ^ 2 + 1 / 4) * cosTransform h τ := by
    intro τ
    have : g = fun w => h w / 4 - deriv (deriv h) w := funext hgh
    rw [this]; exact RH.Thesis.CC.cosTransform_Q hh.smooth hc τ
  rw [QK_eq_spectral_vendored hg hM]
  obtain ⟨hphI, hph⟩ := RH.Hammer.WeilCohnElkies.photon_reads_pole hg (le_refl (Real.log 4))
  have hintK := integrableOn_sq_KQ_vendored hg
  have hfar := RH.Hammer.WeilCohnElkies.spectral_cossum_far hh C.d C.s C.far
  have hintS := RH.Hammer.WeilCohnElkies.integrableOn_sq_cossum hh C.d C.s
  set P : ℝ → ℝ := fun τ => RH.Hammer.WeilCohnElkies.photonK (Real.log 4) τ with hPdef
  set S : ℝ → ℝ := fun τ => ∑ j, C.d j * Real.cos (τ * C.s j) with hSdef
  -- the photon term reads nothing against `ĝ²`
  have hKP : IntegrableOn (fun τ => cosTransform g τ ^ 2 * (KQ τ + C.c * P τ)) (Set.Ioi 0) := by
    have : IntegrableOn (fun τ => cosTransform g τ ^ 2 * KQ τ + C.c * (cosTransform g τ ^ 2 * P τ)) (Set.Ioi 0) :=
      hintK.add (hphI.const_mul _)
    refine this.congr_fun (fun τ _ => ?_) measurableSet_Ioi
    ring
  have h1 : ∫ τ in Set.Ioi (0 : ℝ), cosTransform g τ ^ 2 * (KQ τ + C.c * P τ)
      = ∫ τ in Set.Ioi (0 : ℝ), cosTransform g τ ^ 2 * KQ τ := by
    have hpt : (fun τ => cosTransform g τ ^ 2 * (KQ τ + C.c * P τ))
        = fun τ => cosTransform g τ ^ 2 * KQ τ + C.c * (cosTransform g τ ^ 2 * P τ) := by
      funext τ; ring
    have hP' : IntegrableOn (fun τ => C.c * (cosTransform g τ ^ 2 * P τ)) (Set.Ioi 0) := hphI.const_mul _
    rw [hpt, integral_add hintK hP', integral_const_mul, hph, hM]
    ring
  -- `ĝ² (K + cΠ) = ĥ² · lift − ĥ² · S`
  have hLint : IntegrableOn (fun τ => cosTransform h τ ^ 2 *
      ((τ ^ 2 + 1 / 4) ^ 2 * (KQ τ + C.c * P τ) + S τ)) (Set.Ioi 0) := by
    have : IntegrableOn (fun τ => cosTransform g τ ^ 2 * (KQ τ + C.c * P τ) + cosTransform h τ ^ 2 * S τ)
        (Set.Ioi 0) := hKP.add hintS
    refine this.congr_fun (fun τ _ => ?_) measurableSet_Ioi
    simp only [hghat τ]; ring
  have h2 : ∫ τ in Set.Ioi (0 : ℝ), cosTransform g τ ^ 2 * (KQ τ + C.c * P τ)
      = ∫ τ in Set.Ioi (0 : ℝ), cosTransform h τ ^ 2 * ((τ ^ 2 + 1 / 4) ^ 2 * (KQ τ + C.c * P τ) + S τ) := by
    have hpt : (fun τ => cosTransform g τ ^ 2 * (KQ τ + C.c * P τ))
        = fun τ => cosTransform h τ ^ 2 * ((τ ^ 2 + 1 / 4) ^ 2 * (KQ τ + C.c * P τ) + S τ)
          - cosTransform h τ ^ 2 * S τ := by
      funext τ; rw [hghat τ]; ring
    rw [hpt, integral_sub hLint hintS]
    have : ∫ τ in Set.Ioi (0 : ℝ), cosTransform h τ ^ 2 * S τ = 0 := hfar
    rw [this, sub_zero]
  have hnn : 0 ≤ ∫ τ in Set.Ioi (0 : ℝ), cosTransform h τ ^ 2 *
      ((τ ^ 2 + 1 / 4) ^ 2 * (KQ τ + C.c * P τ) + S τ) :=
    setIntegral_nonneg measurableSet_Ioi fun τ hτ => mul_nonneg (sq_nonneg _) (C.lift τ hτ)
  rw [← h1, h2]
  exact mul_nonneg (by positivity) hnn

end RH.QiLevelFour

#print axioms RH.QiLevelFour.integrableOn_sq_KQ_vendored
#print axioms RH.QiLevelFour.pfLevelK_four_of_magicW_vendored

#print axioms RH.QiLevelFour.QK_eq_spectral_vendored
#print axioms RH.QiLevelFour.pfLevelK_four_of_magic_vendored
#print axioms RH.QiLevelFour.chi4_four_vendored
#print axioms RH.QiLevelFour.primeCombK_four_vendored
#print axioms RH.QiLevelFour.primeCombK_three_vendored
#print axioms RH.QiLevelFour.weilFormK_eq_QK_vendored
#print axioms RH.QiLevelFour.weilFormK_four_vendored
#print axioms RH.QiLevelFour.weilFormK_three_eq_vendored
#print axioms RH.QiLevelFour.pfLevelK_four_iff_vendored
