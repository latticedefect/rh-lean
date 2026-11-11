-- rh-lean's own. Builds on the intake `RH.Plans.DedekindGaussian` (`../../plans_2026-11-08/dedekind_gaussian/`, compiled
-- as a module by `build.sh`) and the sealed statements imported below.
import Theorems.Thm_RH_Thesis_Transfer_weilForm_eq_of_le
import Theorems.Thm_RH_Hammer_WeilCohnElkies_autocorr_eq_zero_of_far
import Theorems.Thm_RH_LevelThree_KernelBlock_pfLevel_three_kernel
import Theorems.Thm_RH_Thesis_Base_plancherel_window
import Theorems.Thm_RH_Thesis_Base_integrable_mul_cont
import Theorems.Thm_RH_Thesis_CC_integrable_cosTransform_sq
import Theorems.Thm_RH_Bet_integrableOn_sq_arch
import Theorems.Thm_RH_Hammer_StripCS_autocorr_le_edge
import Theorems.Thm_RH_Companion_isWindow_continuous
import Theorems.Thm_RH_Thesis_Xi_xi_zero_iff
import Theorems.Thm_RH_Thesis_xiZero_im_ne_zero
import Theorems.Thm_RH_Connections_thesisRH_iff_rh
import DedekindGaussian

/-!
# The ℚ(i) route's chain

The Weil form of `ζ_{ℚ(i)} = ζ · L(·, χ₋₄)` is `weilFormK = weilForm + weilFormChi` and its photon-free positivity at a
level is `PFLevelK` (`RH.Plans.DedekindGaussian`). This file builds the chain from the levels to RH:

* `pfLevelK_mono`: positivity at a level gives it at every lower level.
* `weilFormK_three_ge`: on a pole-free level-3 window, `weilFormK 3 g ≥ 2 weilForm 3 g + (2 − √2) log 2 · ‖g‖²`; with the
  sealed level-3 theorem, **`pfLevelK_three`** (unconditional) and the gap `gapK_three`.
* `pfLevelK_succ_of_K3`: the transfer step from a gap at level `n` and the gap-absorption inequality K3.
* `WeilCriterionK` (the one stated hypothesis: an off-line zero of `ζ` gives a negative pole-free window of the `ℚ(i)`
  form) and the doors `riemannHypothesis_of_pfLevelK`, `riemannHypothesis_of_pfLevelK_ge_four`.
-/

set_option autoImplicit false
noncomputable section

namespace RH.QiChain

open RH.Thesis MeasureTheory RH.Plans.DedekindGaussian
open scoped ArithmeticFunction

/-! ## Monotonicity -/

/-- For a window at level `y ≤ x`, the twisted comb at `x` is the one at `y`: the extra terms read `A_g(log n) = 0`.
Proof path: the `ℚ(i)` form of a window does not depend on the level above its support. -/
theorem primeCombChi_eq_of_le {x y : ℝ} (hy : 1 < y) (hyx : y ≤ x) {g : ℝ → ℝ} (hg : IsWindow y g) :
    primeCombChi x g = primeCombChi y g := by
  unfold primeCombChi
  symm
  apply Finset.sum_subset
  · intro n hn
    simp only [Finset.mem_Icc] at hn ⊢
    exact ⟨hn.1, hn.2.trans (Nat.floor_mono hyx)⟩
  · intro n hnx hny
    simp only [Finset.mem_Icc, not_and, not_le] at hnx hny
    have hlt : ⌊y⌋₊ < n := hny hnx.1
    have hyn : y < (n : ℝ) := by
      have h1 := Nat.lt_floor_add_one y
      have h2 : ((⌊y⌋₊ : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast hlt
      linarith
    have hlog : Real.log y < Real.log (n : ℝ) := Real.log_lt_log (by linarith) hyn
    rw [RH.Hammer.WeilCohnElkies.autocorr_eq_zero_of_far hg hlog, mul_zero]

/-- For a window at level `y ≤ x`, `weilFormK x g = weilFormK y g`. Proof path: monotonicity of `PFLevelK`. -/
theorem weilFormK_eq_of_le {x y : ℝ} (hy : 1 < y) (hyx : y ≤ x) {g : ℝ → ℝ} (hg : IsWindow y g) :
    weilFormK x g = weilFormK y g := by
  unfold weilFormK weilFormChi
  rw [RH.Thesis.Transfer.weilForm_eq_of_le hy hyx hg, primeCombChi_eq_of_le hy hyx hg]

/-- `PFLevelK x` gives `PFLevelK y` for `1 < y ≤ x`. Proof path: the door needs the integer levels only. -/
theorem pfLevelK_mono {x y : ℝ} (hy : 1 < y) (hyx : y ≤ x) (h : PFLevelK x) : PFLevelK y := by
  intro g hg hM
  have hgx : IsWindow x g := ⟨hg.smooth, hg.even, fun w hw => hg.support w (by
    have := Real.log_le_log (by linarith) hyx; linarith)⟩
  rw [← weilFormK_eq_of_le hy hyx hg]
  exact h g hgx hM

/-! ## Level 3 -/

/-- On a level-3 window, `ζ`'s comb is `(log 2 / √2) · A_g(log 2)`. Proof path: the level-3 identity. -/
theorem primeComb_three {g : ℝ → ℝ} (hg : IsWindow 3 g) :
    primeComb 3 g = Real.log 2 / Real.sqrt 2 * autocorr g (Real.log 2) := by
  unfold primeComb
  have h3 : ⌊(3 : ℝ)⌋₊ = 3 := by norm_num
  rw [h3, show Finset.Icc 1 3 = {1, 2, 3} by rfl]
  have hedge : autocorr g (Real.log ((3 : ℕ) : ℝ)) = 0 := by
    have := RH.Stitch.B2.autocorr_endpoint_zero (y := 3) (by norm_num) hg
    simpa using this
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton, hedge,
    ArithmeticFunction.vonMangoldt_apply_prime Nat.prime_two]
  simp [ArithmeticFunction.vonMangoldt_apply_one]

/-- A window's square is integrable. -/
theorem integrable_sq_window {x : ℝ} {g : ℝ → ℝ} (hg : IsWindow x g) : Integrable (fun w => g w ^ 2) := by
  have := RH.Thesis.Base.integrable_mul_cont hg (RH.Companion.isWindow_continuous hg)
  simpa [sq] using this

/-- `|A_g(t)| ≤ ‖g‖²`. Proof path: the level-3 bound absorbs the `A_g(log 2)` term. -/
theorem abs_autocorr_le {x : ℝ} {g : ℝ → ℝ} (hg : IsWindow x g) (t : ℝ) : |autocorr g t| ≤ ∫ w, g w ^ 2 := by
  refine (RH.Hammer.StripCS.autocorr_le_edge hg t).trans ?_
  rw [integral_indicator measurableSet_Icc]
  exact setIntegral_le_integral (integrable_sq_window hg) (Filter.Eventually.of_forall fun w => sq_nonneg (g w))

/-- **The level-3 bound.** On a pole-free level-3 window, `2 weilForm 3 g + (2 − √2) log 2 · ‖g‖² ≤ weilFormK 3 g`.
Proof path: the base of the `ℚ(i)` ladder, from the kernel identity `k_χ − k = π sech(πτ) + log 4`, Plancherel and
`|A_g(log 2)| ≤ ‖g‖²`. -/
theorem weilFormK_three_ge {g : ℝ → ℝ} (hg : IsWindow 3 g) (hM : poleMoment g = 0) :
    2 * weilForm 3 g + (2 - Real.sqrt 2) * Real.log 2 * ∫ w, g w ^ 2 ≤ weilFormK 3 g := by
  set N := ∫ w, g w ^ 2 with hN
  set A := autocorr g (Real.log 2) with hAdef
  set I := ∫ τ in Set.Ioi (0 : ℝ), cosTransform g τ ^ 2 * archKernel τ with hI
  set S := ∫ τ in Set.Ioi (0 : ℝ), cosTransform g τ ^ 2 * (Real.pi / Real.cosh (Real.pi * τ)) with hS
  set P := ∫ τ in Set.Ioi (0 : ℝ), cosTransform g τ ^ 2 with hP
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
  have hsplit : ∫ τ in Set.Ioi (0 : ℝ), cosTransform g τ ^ 2 * archKernelChi τ = I + S + Real.log 4 * P := by
    have hpt : ∀ τ, cosTransform g τ ^ 2 * archKernelChi τ
        = cosTransform g τ ^ 2 * archKernel τ + cosTransform g τ ^ 2 * (Real.pi / Real.cosh (Real.pi * τ))
          + Real.log 4 * cosTransform g τ ^ 2 := by
      intro τ
      have := archKernelChi_sub_archKernel τ
      rw [show archKernelChi τ = archKernel τ + (Real.pi / Real.cosh (Real.pi * τ) + Real.log 4) by linarith]
      ring
    simp_rw [hpt]
    have h12 : IntegrableOn (fun τ => cosTransform g τ ^ 2 * archKernel τ
        + cosTransform g τ ^ 2 * (Real.pi / Real.cosh (Real.pi * τ))) (Set.Ioi 0) := hint1.add hint2
    have h3 : IntegrableOn (fun τ => Real.log 4 * cosTransform g τ ^ 2) (Set.Ioi 0) :=
      hint0.integrableOn.const_mul _
    rw [integral_add h12 h3, integral_add hint1 hint2, integral_const_mul]
  have hPl : P = Real.pi * N := RH.Thesis.Base.plancherel_window hg
  have hS0 : 0 ≤ S := setIntegral_nonneg measurableSet_Ioi fun τ _ =>
    mul_nonneg (sq_nonneg _) (div_nonneg Real.pi_pos.le (Real.cosh_pos _).le)
  have hW : weilForm 3 g = (1 / Real.pi) * I - 2 * primeComb 3 g := by
    unfold weilForm
    rw [hM]
    ring
  have hK : weilFormK 3 g = weilForm 3 g + (1 / Real.pi) * (I + S + Real.log 4 * P) := by
    rw [weilFormK_three g hg, hsplit]
  have hpc : primeComb 3 g = Real.log 2 / Real.sqrt 2 * A := primeComb_three hg
  have hAb : |A| ≤ N := abs_autocorr_le hg (Real.log 2)
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
  have hs2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hs0 : 0 < Real.sqrt 2 := by positivity
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hpi : 0 < Real.pi := Real.pi_pos
  have hcomb : 2 * (Real.log 2 / Real.sqrt 2 * A) = Real.sqrt 2 * Real.log 2 * A := by
    have h2 : 2 / Real.sqrt 2 = Real.sqrt 2 := by
      rw [div_eq_iff hs0.ne']
      linarith [hs2]
    calc 2 * (Real.log 2 / Real.sqrt 2 * A) = (2 / Real.sqrt 2) * Real.log 2 * A := by ring
      _ = Real.sqrt 2 * Real.log 2 * A := by rw [h2]
  have hlow : -(Real.sqrt 2 * Real.log 2 * N) ≤ Real.sqrt 2 * Real.log 2 * A := by
    have := (abs_le.mp hAb).1
    have hc : 0 ≤ Real.sqrt 2 * Real.log 2 := by positivity
    nlinarith
  have hSpi : 0 ≤ (1 / Real.pi) * S := mul_nonneg (by positivity) hS0
  have hPpi : (1 / Real.pi) * (Real.log 4 * P) = 2 * Real.log 2 * N := by
    rw [hPl, hlog4]
    field_simp
  have hIpi : (1 / Real.pi) * I = weilForm 3 g + 2 * primeComb 3 g := by linarith [hW]
  have hexp : weilFormK 3 g
      = 2 * weilForm 3 g + Real.sqrt 2 * Real.log 2 * A + (1 / Real.pi) * S + 2 * Real.log 2 * N := by
    rw [hK, mul_add, mul_add, hIpi, hPpi, hpc, ← hcomb]
    ring
  rw [hexp]
  nlinarith

/-- **`PFLevelK 3`, unconditionally.** Photon-free positivity of the `ℚ(i)` form at level 3, from the level-3 bound and
the sealed `RH.LevelThree.KernelBlock.pfLevel_three_kernel`. Proof path: the base of the `ℚ(i)` ladder. -/
theorem pfLevelK_three : PFLevelK 3 := by
  intro g hg hM
  have h1 := weilFormK_three_ge hg hM
  have h2 := RH.LevelThree.KernelBlock.pfLevel_three_kernel g hg hM
  have h3 : 0 ≤ ∫ w, g w ^ 2 := integral_nonneg fun _ => sq_nonneg _
  have hs : Real.sqrt 2 < 2 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
  have h4 : 0 ≤ (2 - Real.sqrt 2) * Real.log 2 :=
    mul_nonneg (by linarith) (Real.log_nonneg (by norm_num))
  nlinarith

/-! ## Gaps and the transfer step -/

/-- A gap `λ` for the `ℚ(i)` form at level `x`: `λ ‖g‖² ≤ weilFormK x g` on pole-free windows. -/
def GapK (x lam : ℝ) : Prop :=
  ∀ g : ℝ → ℝ, IsWindow x g → poleMoment g = 0 → lam * ∫ w, g w ^ 2 ≤ weilFormK x g

/-- **The gap at level 3**: `λ = (2 − √2) log 2 ≈ 0.406`. Proof path: the margin the first transfer step starts from. -/
theorem gapK_three : GapK 3 ((2 - Real.sqrt 2) * Real.log 2) := by
  intro g hg hM
  have h1 := weilFormK_three_ge hg hM
  have h2 := RH.LevelThree.KernelBlock.pfLevel_three_kernel g hg hM
  linarith

/-- A nonnegative gap gives positivity. -/
theorem pfLevelK_of_gapK {x lam : ℝ} (hlam : 0 ≤ lam) (h : GapK x lam) : PFLevelK x := fun g hg hM =>
  le_trans (mul_nonneg hlam (integral_nonneg fun _ => sq_nonneg _)) (h g hg hM)

/-- K3 at step `n` with gap `λ` (gap absorption): every pole-free window `g` at level `n + 1` has a pole-free window `h`
at level `n` with `weilFormK n h − λ ‖h‖² ≤ weilFormK (n + 1) g`. -/
def K3Step (n lam : ℝ) : Prop :=
  ∀ g : ℝ → ℝ, IsWindow (n + 1) g → poleMoment g = 0 →
    ∃ h : ℝ → ℝ, IsWindow n h ∧ poleMoment h = 0 ∧ weilFormK n h - lam * ∫ w, h w ^ 2 ≤ weilFormK (n + 1) g

/-- **The transfer step.** A gap `λ` at level `n` and K3 at step `n` with the same `λ` give `PFLevelK (n + 1)`. Proof
path: the `ℚ(i)` analogue of the widening step; its input K3 is measured to hold at steps 2–4 and to fail from step 5
(`compute/receipts/2026-11-08_dedekind_transfer`). -/
theorem pfLevelK_succ_of_K3 {n lam : ℝ} (hgap : GapK n lam) (hK3 : K3Step n lam) : PFLevelK (n + 1) := by
  intro g hg hM
  obtain ⟨h, hh, hhM, hle⟩ := hK3 g hg hM
  have := hgap h hh hhM
  linarith

/-! ## The door -/

/-- **The Weil criterion for `ζ_{ℚ(i)}` on `ζ`'s zeros**: an off-line zero `ρ` of `ξ` gives a pole-free window `G` at some
level `x > 1` with `weilFormK x G < 0`. For `ζ`'s own form this is the sealed
`RH.Thesis.PhotonFree.exists_photonFree_window_neg`; for `ζ_{ℚ(i)}` it follows from the explicit formula of `L(·, χ₋₄)`. -/
def WeilCriterionK : Prop :=
  ∀ ρ : ℂ, RH.Thesis.Xi.xi ρ = 0 → ρ.re ≠ 1 / 2 → ρ.im ≠ 0 →
    ∃ x : ℝ, 1 < x ∧ ∃ G : ℝ → ℝ, IsWindow x G ∧ poleMoment G = 0 ∧ weilFormK x G < 0

/-- `WeilCriterionK` and `PFLevelK` at every level give the thesis RH. Proof path: the `ℚ(i)` door. -/
theorem thesisRH_of_pfLevelK (hW : WeilCriterionK) (hPF : ∀ x : ℝ, 1 < x → PFLevelK x) :
    RH.Thesis.RiemannHypothesis := by
  intro s hs
  by_contra hne
  have hxi : RH.Thesis.Xi.xi s = 0 := (RH.Thesis.Xi.xi_zero_iff s).mpr hs
  obtain ⟨x, hx, G, hG, hG0, hneg⟩ := hW s hxi hne (RH.Thesis.xiZero_im_ne_zero hxi)
  have := hPF x hx G hG hG0
  linarith

/-- **The `ℚ(i)` door.** `WeilCriterionK` and `PFLevelK` at every level give Mathlib's RH. Proof path: the route's door;
its open inputs are `WeilCriterionK` (classical) and the levels. -/
theorem riemannHypothesis_of_pfLevelK (hW : WeilCriterionK) (hPF : ∀ x : ℝ, 1 < x → PFLevelK x) :
    _root_.RiemannHypothesis :=
  RH.Connections.thesisRH_iff_rh.mp (thesisRH_of_pfLevelK hW hPF)

/-- **The `ℚ(i)` door from level 4.** Level 3 is proved (`pfLevelK_three`), so `WeilCriterionK` and `PFLevelK n` at every
integer `n ≥ 4` give Mathlib's RH. Proof path: the route's door with every proved level discharged. -/
theorem riemannHypothesis_of_pfLevelK_ge_four (hW : WeilCriterionK) (hPF : ∀ n : ℕ, 4 ≤ n → PFLevelK n) :
    _root_.RiemannHypothesis := by
  refine riemannHypothesis_of_pfLevelK hW fun x hx => ?_
  rcases le_or_gt x 3 with h3 | h3
  · exact pfLevelK_mono hx h3 pfLevelK_three
  · have hn : 4 ≤ ⌈x⌉₊ := by
      have : 3 < ⌈x⌉₊ := Nat.lt_ceil.mpr (by exact_mod_cast h3)
      omega
    exact pfLevelK_mono hx (Nat.le_ceil x) (hPF _ hn)

end RH.QiChain

#print axioms RH.QiChain.primeCombChi_eq_of_le
#print axioms RH.QiChain.weilFormK_eq_of_le
#print axioms RH.QiChain.pfLevelK_mono
#print axioms RH.QiChain.primeComb_three
#print axioms RH.QiChain.integrable_sq_window
#print axioms RH.QiChain.abs_autocorr_le
#print axioms RH.QiChain.weilFormK_three_ge
#print axioms RH.QiChain.pfLevelK_three
#print axioms RH.QiChain.gapK_three
#print axioms RH.QiChain.pfLevelK_of_gapK
#print axioms RH.QiChain.pfLevelK_succ_of_K3
#print axioms RH.QiChain.thesisRH_of_pfLevelK
#print axioms RH.QiChain.riemannHypothesis_of_pfLevelK
#print axioms RH.QiChain.riemannHypothesis_of_pfLevelK_ge_four
