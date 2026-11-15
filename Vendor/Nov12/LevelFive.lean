-- VENDORED from intake/raw/plans_2026-11-12/qi_level_five/LevelFive.lean@b64d42b5 (whole file; commit b64d42b5, plans 2026-11-12/qi level five: LevelFive): the module laid out at Gate A as Plans.Nov12.LevelFive, minus the
-- declarations frozen in ['Def_U63_LevelFive'], namespaces {} applied, node theorems renamed `_vendored`.
-- Generator: scripts/pipeline/vendor.py unit63. Do not edit; regenerate.
import Vendor.Nov11.LevelFour
import Definitions.Def_U63_LevelFive
import Definitions.Def_U63_LevelFour

-- rh-lean's own. Builds on the intake module `LevelFour` (compiled into .lake/intake_build by
-- `/usr/bin/python3 scripts/intake_graph.py build`).
/-!
# The `ℚ(i)` form at level 5, and a weighted dual certificate for it

At level 5 the `ℚ(i)` prime weights `Λ(n)(1 + χ₋₄(n))` are `log 2` at `n = 2`, `0` at the inert `n = 3`, `log 2` at
`n = 4 = 2²` (`χ₋₄(4) = 0`) and `2 log 5` at the split prime `5`, where a level-5 window has `A_g(log 5) = 0`. So on
level-5 windows the comb is `(log 2/√2) A_g(log 2) + (log 2/2) A_g(log 4)` and `weilFormK 5 g = QK g − log 2 · A_g(log 4)`
(`weilFormK_five`). In spectral form the kernel is level 4's `KQ` minus `log 2 · cos(τ log 4)` (`QK5_eq_spectral`); a
weighted dual certificate with frequencies beyond `log 5` and the photon kernel `Π_{log 5}` gives `PFLevelK 5`
(`pfLevelK_five_of_magicW`).
-/

set_option autoImplicit false
noncomputable section

namespace RH.QiLevelFive

open RH.Thesis MeasureTheory RH.Plans.DedekindGaussian RH.QiLevelFour
open scoped ArithmeticFunction

/-- `χ₋₄(5) = 1`: 5 splits in `ℚ(i)`. -/
theorem chi4_five_vendored : chi4 5 = 1 := by
  unfold chi4; rw [ZMod.χ₄_nat_eq_if_mod_four]; norm_num

/-- `Λ(4) = log 2`. -/
theorem vonMangoldt_four_vendored : Λ 4 = Real.log 2 := by
  rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ArithmeticFunction.vonMangoldt_apply_pow (by norm_num),
    ArithmeticFunction.vonMangoldt_apply_prime Nat.prime_two]
  norm_num




/-- On a level-5 window the `ℚ(i)` comb is `(log 2/√2) A_g(log 2) + (log 2/2) A_g(log 4)`: the prime 3 cancels (inert),
the prime power 4 enters with weight `log 2`, the split prime 5 sits at the window edge. Proof path: the prime terms of
level 5 of the `ℚ(i)` ladder. -/
theorem primeCombK_five_vendored {g : ℝ → ℝ} (hg : IsWindow 5 g) :
    primeComb 5 g + primeCombChi 5 g
      = Real.log 2 / Real.sqrt 2 * autocorr g (Real.log 2) + Real.log 2 / 2 * autocorr g (Real.log 4) := by
  rw [primeComb_add_primeCombChi_vendored]
  have h5 : ⌊(5 : ℝ)⌋₊ = 5 := by norm_num
  rw [h5, show Finset.Icc 1 5 = {1, 2, 3, 4, 5} by rfl]
  have hedge : autocorr g (Real.log ((5 : ℕ) : ℝ)) = 0 := by
    have := RH.Stitch.B2.autocorr_endpoint_zero (y := 5) (by norm_num) hg
    simpa using this
  have hs4 : Real.sqrt ((4 : ℕ) : ℝ) = 2 := by
    rw [show ((4 : ℕ) : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton, hedge, chi4_two_vendored, chi4_three_vendored, chi4_four_vendored, hs4,
    vonMangoldt_four_vendored, ArithmeticFunction.vonMangoldt_apply_prime Nat.prime_two]
  simp [ArithmeticFunction.vonMangoldt_apply_one]

/-- `weilFormK x g = QK5 g` whenever the `ℚ(i)` comb at `x` is the level-5 comb. -/
theorem weilFormK_eq_QK5_vendored {x : ℝ} {g : ℝ → ℝ}
    (h : primeComb x g + primeCombChi x g
      = Real.log 2 / Real.sqrt 2 * autocorr g (Real.log 2) + Real.log 2 / 2 * autocorr g (Real.log 4)) :
    weilFormK x g = QK5 g := by
  unfold weilFormK weilFormChi weilForm QK5 QK
  linear_combination (-2 : ℝ) * h

/-- **Level 5.** On a level-5 window, `weilFormK 5 g = QK5 g`. Proof path: the target of a level-5 certificate. -/
theorem weilFormK_five_vendored {g : ℝ → ℝ} (hg : IsWindow 5 g) : weilFormK 5 g = QK5 g :=
  weilFormK_eq_QK5_vendored (primeCombK_five_vendored hg)

/-- **`PFLevelK 5` is `QK5 ≥ 0` on pole-free level-5 windows.** Proof path: the statement a level-5 certificate proves. -/
theorem pfLevelK_five_iff_vendored :
    PFLevelK 5 ↔ ∀ g : ℝ → ℝ, IsWindow 5 g → poleMoment g = 0 → 0 ≤ QK5 g := by
  constructor
  · intro h g hg hM
    rw [← weilFormK_five_vendored hg]
    exact h g hg hM
  · intro h g hg hM
    rw [weilFormK_five_vendored hg]
    exact h g hg hM

/-! ## The spectral form -/

/-- `ĝ² K` is integrable on `τ > 0` for a window of any level (level 4's `KQ`). -/
theorem integrableOn_sq_KQ_gen_vendored {x : ℝ} {g : ℝ → ℝ} (hg : IsWindow x g) :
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

/-- On a pole-free window of any level, `QK g = (1/π) ∫₀^∞ ĝ² KQ` (level 4's `QK_eq_spectral`, whose proof uses the level
only through lemmas that hold at every level). -/
theorem QK_eq_spectral_gen_vendored {x : ℝ} {g : ℝ → ℝ} (hg : IsWindow x g) (hM : poleMoment g = 0) :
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




/-- `ĝ² K₅` is integrable on `τ > 0` for a level-5 window. -/
theorem integrableOn_sq_KQ5_vendored {g : ℝ → ℝ} (hg : IsWindow 5 g) :
    IntegrableOn (fun τ => cosTransform g τ ^ 2 * KQ5 τ) (Set.Ioi 0) := by
  have hK := integrableOn_sq_KQ_gen_vendored hg
  have hc := RH.Hammer.WeilCohnElkies.integrableOn_sq_cos hg (Real.log 4)
  have : IntegrableOn (fun τ => cosTransform g τ ^ 2 * KQ τ
      - Real.log 2 * (cosTransform g τ ^ 2 * Real.cos (τ * Real.log 4))) (Set.Ioi 0) := hK.sub (hc.const_mul _)
  refine this.congr_fun (fun τ _ => ?_) measurableSet_Ioi
  unfold KQ5; ring

/-- On a pole-free level-5 window, `QK5 g = (1/π) ∫₀^∞ ĝ² K₅`. Proof path: the spectral form a certificate reads. -/
theorem QK5_eq_spectral_vendored {g : ℝ → ℝ} (hg : IsWindow 5 g) (hM : poleMoment g = 0) :
    QK5 g = (1 / Real.pi) * ∫ τ in Set.Ioi (0 : ℝ), cosTransform g τ ^ 2 * KQ5 τ := by
  have hK := integrableOn_sq_KQ_gen_vendored hg
  have hc := RH.Hammer.WeilCohnElkies.integrableOn_sq_cos hg (Real.log 4)
  have hA := RH.Thesis.LevyEnergy.autocorr_eq_spectral_real hg (Real.log 4)
  have hsplit : ∫ τ in Set.Ioi (0 : ℝ), cosTransform g τ ^ 2 * KQ5 τ
      = (∫ τ in Set.Ioi (0 : ℝ), cosTransform g τ ^ 2 * KQ τ)
        - Real.log 2 * ∫ τ in Set.Ioi (0 : ℝ), cosTransform g τ ^ 2 * Real.cos (τ * Real.log 4) := by
    have hpt : (fun τ => cosTransform g τ ^ 2 * KQ5 τ)
        = fun τ => cosTransform g τ ^ 2 * KQ τ - Real.log 2 * (cosTransform g τ ^ 2 * Real.cos (τ * Real.log 4)) := by
      funext τ; unfold KQ5; ring
    rw [hpt, integral_sub hK (hc.const_mul _), integral_const_mul]
  unfold QK5
  rw [QK_eq_spectral_gen_vendored hg hM, hsplit, hA]
  ring

/-! ## A weighted dual certificate for level 5 -/




/-- **A weighted certificate gives `PFLevelK 5`.** On a pole-free level-5 window `g = h/4 − h''` with `h` a level-5
window (`exists_Qpre`, `cosTransform_Q`); the photon term reads `π M₀² = 0` against `ĝ²`, the far cosines read `0`
against `ĥ²`, so `QK5 g = (1/π) ∫ ĥ² · lift ≥ 0`. Proof path: level 5 of the `ℚ(i)` ladder from a pointwise inequality. -/
theorem pfLevelK_five_of_magicW_vendored (C : MagicKW5) : PFLevelK 5 := by
  rw [pfLevelK_five_iff_vendored]
  intro g hg hM
  obtain ⟨h, hh, hgh⟩ := RH.Thesis.CC.exists_Qpre (by norm_num) hg hM
  have hc : HasCompactSupport h := RH.Thesis.CC.window_hasCompactSupport hh
  have hghat : ∀ τ, cosTransform g τ = (τ ^ 2 + 1 / 4) * cosTransform h τ := by
    intro τ
    have : g = fun w => h w / 4 - deriv (deriv h) w := funext hgh
    rw [this]; exact RH.Thesis.CC.cosTransform_Q hh.smooth hc τ
  rw [QK5_eq_spectral_vendored hg hM]
  obtain ⟨hphI, hph⟩ := RH.Hammer.WeilCohnElkies.photon_reads_pole hg (le_refl (Real.log 5))
  have hintK := integrableOn_sq_KQ5_vendored hg
  have hfar := RH.Hammer.WeilCohnElkies.spectral_cossum_far hh C.d C.s C.far
  have hintS := RH.Hammer.WeilCohnElkies.integrableOn_sq_cossum hh C.d C.s
  set P : ℝ → ℝ := fun τ => RH.Hammer.WeilCohnElkies.photonK (Real.log 5) τ with hPdef
  set S : ℝ → ℝ := fun τ => ∑ j, C.d j * Real.cos (τ * C.s j) with hSdef
  have hKP : IntegrableOn (fun τ => cosTransform g τ ^ 2 * (KQ5 τ + C.c * P τ)) (Set.Ioi 0) := by
    have : IntegrableOn (fun τ => cosTransform g τ ^ 2 * KQ5 τ + C.c * (cosTransform g τ ^ 2 * P τ)) (Set.Ioi 0) :=
      hintK.add (hphI.const_mul _)
    refine this.congr_fun (fun τ _ => ?_) measurableSet_Ioi
    ring
  have h1 : ∫ τ in Set.Ioi (0 : ℝ), cosTransform g τ ^ 2 * (KQ5 τ + C.c * P τ)
      = ∫ τ in Set.Ioi (0 : ℝ), cosTransform g τ ^ 2 * KQ5 τ := by
    have hpt : (fun τ => cosTransform g τ ^ 2 * (KQ5 τ + C.c * P τ))
        = fun τ => cosTransform g τ ^ 2 * KQ5 τ + C.c * (cosTransform g τ ^ 2 * P τ) := by
      funext τ; ring
    have hP' : IntegrableOn (fun τ => C.c * (cosTransform g τ ^ 2 * P τ)) (Set.Ioi 0) := hphI.const_mul _
    rw [hpt, integral_add hintK hP', integral_const_mul, hph, hM]
    ring
  have hLint : IntegrableOn (fun τ => cosTransform h τ ^ 2 *
      ((τ ^ 2 + 1 / 4) ^ 2 * (KQ5 τ + C.c * P τ) + S τ)) (Set.Ioi 0) := by
    have : IntegrableOn (fun τ => cosTransform g τ ^ 2 * (KQ5 τ + C.c * P τ) + cosTransform h τ ^ 2 * S τ)
        (Set.Ioi 0) := hKP.add hintS
    refine this.congr_fun (fun τ _ => ?_) measurableSet_Ioi
    simp only [hghat τ]; ring
  have h2 : ∫ τ in Set.Ioi (0 : ℝ), cosTransform g τ ^ 2 * (KQ5 τ + C.c * P τ)
      = ∫ τ in Set.Ioi (0 : ℝ), cosTransform h τ ^ 2 * ((τ ^ 2 + 1 / 4) ^ 2 * (KQ5 τ + C.c * P τ) + S τ) := by
    have hpt : (fun τ => cosTransform g τ ^ 2 * (KQ5 τ + C.c * P τ))
        = fun τ => cosTransform h τ ^ 2 * ((τ ^ 2 + 1 / 4) ^ 2 * (KQ5 τ + C.c * P τ) + S τ)
          - cosTransform h τ ^ 2 * S τ := by
      funext τ; rw [hghat τ]; ring
    rw [hpt, integral_sub hLint hintS]
    have : ∫ τ in Set.Ioi (0 : ℝ), cosTransform h τ ^ 2 * S τ = 0 := hfar
    rw [this, sub_zero]
  have hnn : 0 ≤ ∫ τ in Set.Ioi (0 : ℝ), cosTransform h τ ^ 2 *
      ((τ ^ 2 + 1 / 4) ^ 2 * (KQ5 τ + C.c * P τ) + S τ) :=
    setIntegral_nonneg measurableSet_Ioi fun τ hτ => mul_nonneg (sq_nonneg _) (C.lift τ hτ)
  rw [← h1, h2]
  exact mul_nonneg (by positivity) hnn

end RH.QiLevelFive

#print axioms RH.QiLevelFive.chi4_five_vendored
#print axioms RH.QiLevelFive.vonMangoldt_four_vendored
#print axioms RH.QiLevelFive.primeCombK_five_vendored
#print axioms RH.QiLevelFive.weilFormK_eq_QK5_vendored
#print axioms RH.QiLevelFive.weilFormK_five_vendored
#print axioms RH.QiLevelFive.pfLevelK_five_iff_vendored
#print axioms RH.QiLevelFive.integrableOn_sq_KQ_gen_vendored
#print axioms RH.QiLevelFive.QK_eq_spectral_gen_vendored
#print axioms RH.QiLevelFive.integrableOn_sq_KQ5_vendored
#print axioms RH.QiLevelFive.QK5_eq_spectral_vendored
#print axioms RH.QiLevelFive.pfLevelK_five_of_magicW_vendored
