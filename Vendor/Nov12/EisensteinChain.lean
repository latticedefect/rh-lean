-- VENDORED from intake/raw/plans_2026-11-12/eisenstein_chain/EisensteinChain.lean@b64d42b5 (whole file; commit b64d42b5, plans 2026-11-12/eisenstein chain: EisensteinChain): the module laid out at Gate A as Plans.Nov12.EisensteinChain, minus the
-- declarations frozen in ['Def_U63_EisensteinChain'], namespaces {} applied, node theorems renamed `_vendored`.
-- Generator: scripts/pipeline/vendor.py unit63. Do not edit; regenerate.
import Vendor.Nov11.QiChain
import Theorems.Thm_RH_Stitch_B2_photonFree_le_two
import Definitions.Def_RH_PhotonSector_Leta0
import Definitions.Def_U63_EisensteinChain
import Definitions.Def_U63_QiChain

-- rh-lean's own. Applies the sealed `RH.Stitch.B2.photonFree_le_two`, `RH.Stitch.B2.autocorr_endpoint_zero`,
-- `RH.Thesis.Transfer.weilForm_eq_of_le`, `RH.Hammer.WeilCohnElkies.autocorr_eq_zero_of_far`, `RH.Bet.integrableOn_sq_arch`,
-- `RH.Thesis.CC.integrable_cosTransform_sq`, `RH.Thesis.Base.plancherel_window`, `RH.Thesis.Xi.xi_zero_iff`,
-- `RH.Thesis.xiZero_im_ne_zero`, `RH.Connections.thesisRH_iff_rh`, `RH.riemann_hypothesis_of_zeta_ne_zero`, the sealed
-- definition `RH.PhotonSector.Leta0`, and the intake `RH.Plans.DedekindGaussian.re_digamma_three_quarters_sub_one_quarter`
-- (modules `DedekindGaussian`, `QiChain` in `.lake/intake_build/`).
/-!
# The `ℚ(√−3)` route's chain

`ζ_{ℚ(√−3)} = ζ · L(·, χ₋₃)`, the field of the modular group's order-3 cycle and the October work's photon target `L(η₀)`,
built as the `ℚ(i)` route (`RH.QiChain`) is: the form, monotonicity, the low levels, and the door with the Weil criterion of
`ζ_{ℚ(√−3)}` as its one stated hypothesis. Measured on the ladder: `compute/receipts/2026-11-12_rung_minus3`.
-/

namespace RH.EisChain

open RH.Thesis MeasureTheory
open scoped ArithmeticFunction






















/-! ## The kernel difference and the prime weights -/

/-- `k_χ − k = π sech(πτ) + log 3 > 0`: the archimedean kernel of `L(·, χ₋₃)` exceeds `ζ`'s at every frequency. On the route it
is what makes the low levels positive with a gap. -/
theorem archKernelChi3_sub_archKernel_vendored (τ : ℝ) :
    archKernelChi3 τ - archKernel τ = Real.pi / Real.cosh (Real.pi * τ) + Real.log 3 := by
  unfold archKernelChi3 RH.LPMargin.archOdd archKernel
  have := RH.Plans.DedekindGaussian.re_digamma_three_quarters_sub_one_quarter_vendored τ
  linarith

/-- `χ₋₃(2) = −1`: the prime 2 is inert in `ℚ(√−3)`, so its weight `Λ(2)(1 + χ₋₃(2))` is `0`. -/
theorem chi3_two_vendored : chi3 2 = -1 := by unfold chi3; norm_num

/-- The `ℚ(√−3)` prime weights are nonnegative: `Λ(n)(1 + χ₋₃(n)) ∈ {0, Λ(n), 2Λ(n)}`. -/
theorem weightE_nonneg_vendored (n : ℕ) : 0 ≤ Λ n * (1 + chi3 n) := by
  have hΛ : 0 ≤ Λ n := ArithmeticFunction.vonMangoldt_nonneg
  unfold chi3
  split_ifs <;> nlinarith

/-! ## Monotonicity -/

/-- For a window at level `y ≤ x`, the twisted comb at `x` is the one at `y`. Proof path: the `ℚ(√−3)` form of a window does
not depend on the level above its support. -/
theorem primeCombChi3_eq_of_le_vendored {x y : ℝ} (hy : 1 < y) (hyx : y ≤ x) {g : ℝ → ℝ} (hg : IsWindow y g) :
    primeCombChi3 x g = primeCombChi3 y g := by
  unfold primeCombChi3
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

/-- For a window at level `y ≤ x`, `weilFormE x g = weilFormE y g`. Proof path: monotonicity of `PFLevelE`. -/
theorem weilFormE_eq_of_le_vendored {x y : ℝ} (hy : 1 < y) (hyx : y ≤ x) {g : ℝ → ℝ} (hg : IsWindow y g) :
    weilFormE x g = weilFormE y g := by
  unfold weilFormE weilFormChi3
  rw [RH.Thesis.Transfer.weilForm_eq_of_le hy hyx hg, primeCombChi3_eq_of_le_vendored hy hyx hg]

/-- A window at level `y ≤ x` is a window at level `x`. -/
theorem isWindow_mono_vendored {x y : ℝ} (hy : 1 < y) (hyx : y ≤ x) {g : ℝ → ℝ} (hg : IsWindow y g) : IsWindow x g :=
  ⟨hg.smooth, hg.even, fun w hw => hg.support w (by have := Real.log_le_log (by linarith) hyx; linarith)⟩

/-- `PFLevelE x` gives `PFLevelE y` for `1 < y ≤ x`. Proof path: the door needs the integer levels only. -/
theorem pfLevelE_mono_vendored {x y : ℝ} (hy : 1 < y) (hyx : y ≤ x) (h : PFLevelE x) : PFLevelE y := by
  intro g hg hM
  rw [← weilFormE_eq_of_le_vendored hy hyx hg]
  exact h g (isWindow_mono_vendored hy hyx hg) hM

/-! ## Level 2: the form is archimedean, and positive with gap `log 3` -/

/-- On a level-2 window both combs vanish: `Λ(1) = 0` and `A_g(log 2) = 0` at the support edge. -/
theorem combs_two_vendored {g : ℝ → ℝ} (hg : IsWindow 2 g) : primeComb 2 g = 0 ∧ primeCombChi3 2 g = 0 := by
  have h2 : ⌊(2 : ℝ)⌋₊ = 2 := by norm_num
  have hedge : autocorr g (Real.log ((2 : ℕ) : ℝ)) = 0 := by
    have := RH.Stitch.B2.autocorr_endpoint_zero (y := 2) (by norm_num) hg
    simpa using this
  refine ⟨?_, ?_⟩
  · unfold primeComb
    rw [h2, show Finset.Icc 1 2 = {1, 2} by rfl, Finset.sum_insert (by decide), Finset.sum_singleton, hedge]
    simp [ArithmeticFunction.vonMangoldt_apply_one]
  · unfold primeCombChi3
    rw [h2, show Finset.Icc 1 2 = {1, 2} by rfl, Finset.sum_insert (by decide), Finset.sum_singleton, hedge]
    simp [ArithmeticFunction.vonMangoldt_apply_one]

/-- **The level-2 bound.** On a pole-free level-2 window, `2 weilForm 2 g + log 3 · ‖g‖² ≤ weilFormE 2 g`. Proof path: the base of
the `ℚ(√−3)` ladder, from the kernel identity `k_χ − k = π sech(πτ) + log 3` and Plancherel. -/
theorem weilFormE_two_ge_vendored {g : ℝ → ℝ} (hg : IsWindow 2 g) (hM : poleMoment g = 0) :
    2 * weilForm 2 g + Real.log 3 * ∫ w, g w ^ 2 ≤ weilFormE 2 g := by
  set N := ∫ w, g w ^ 2 with hN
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
  have hsplit : ∫ τ in Set.Ioi (0 : ℝ), cosTransform g τ ^ 2 * archKernelChi3 τ = I + S + Real.log 3 * P := by
    have hpt : ∀ τ, cosTransform g τ ^ 2 * archKernelChi3 τ
        = cosTransform g τ ^ 2 * archKernel τ + cosTransform g τ ^ 2 * (Real.pi / Real.cosh (Real.pi * τ))
          + Real.log 3 * cosTransform g τ ^ 2 := by
      intro τ
      have := archKernelChi3_sub_archKernel_vendored τ
      rw [show archKernelChi3 τ = archKernel τ + (Real.pi / Real.cosh (Real.pi * τ) + Real.log 3) by linarith]
      ring
    simp_rw [hpt]
    have h12 : IntegrableOn (fun τ => cosTransform g τ ^ 2 * archKernel τ
        + cosTransform g τ ^ 2 * (Real.pi / Real.cosh (Real.pi * τ))) (Set.Ioi 0) := hint1.add hint2
    have h3 : IntegrableOn (fun τ => Real.log 3 * cosTransform g τ ^ 2) (Set.Ioi 0) :=
      hint0.integrableOn.const_mul _
    rw [integral_add h12 h3, integral_add hint1 hint2, integral_const_mul]
  have hPl : P = Real.pi * N := RH.Thesis.Base.plancherel_window hg
  have hS0 : 0 ≤ S := setIntegral_nonneg measurableSet_Ioi fun τ _ =>
    mul_nonneg (sq_nonneg _) (div_nonneg Real.pi_pos.le (Real.cosh_pos _).le)
  obtain ⟨hc1, hc2⟩ := combs_two_vendored hg
  have hW : weilForm 2 g = (1 / Real.pi) * I := by
    unfold weilForm
    rw [hM, hc1]
    ring
  have hE : weilFormE 2 g = weilForm 2 g + (1 / Real.pi) * (I + S + Real.log 3 * P) := by
    unfold weilFormE weilFormChi3
    rw [hsplit, hc2]
    ring
  have hpi : 0 < Real.pi := Real.pi_pos
  have hSpi : 0 ≤ (1 / Real.pi) * S := mul_nonneg (by positivity) hS0
  have hPpi : (1 / Real.pi) * (Real.log 3 * P) = Real.log 3 * N := by
    rw [hPl]
    field_simp
  have hexp : weilFormE 2 g = 2 * weilForm 2 g + (1 / Real.pi) * S + Real.log 3 * N := by
    rw [hE, mul_add, mul_add, ← hW, hPpi]
    ring
  rw [hexp]
  linarith

/-- **The gap at every level `≤ 2`**: `λ = log 3`. Proof path: the margin the `ℚ(√−3)` ladder starts from, with the 
`RH.Stitch.B2.photonFree_le_two`. -/
theorem gapE_le_two_vendored {x : ℝ} (hx : 1 < x) (hx2 : x ≤ 2) : GapE x (Real.log 3) := by
  intro g hg hM
  have hg2 : IsWindow 2 g := isWindow_mono_vendored hx hx2 hg
  have h1 := weilFormE_two_ge_vendored hg2 hM
  have h2 := RH.Stitch.B2.photonFree_le_two 2 (by norm_num) le_rfl g hg2 hM
  rw [weilFormE_eq_of_le_vendored hx hx2 hg] at h1
  linarith

/-- **`PFLevelE x` for every `1 < x ≤ 2`, unconditionally.** Proof path: the base of the `ℚ(√−3)` ladder. -/
theorem pfLevelE_le_two_vendored {x : ℝ} (hx : 1 < x) (hx2 : x ≤ 2) : PFLevelE x := fun g hg hM =>
  le_trans (mul_nonneg (Real.log_nonneg (by norm_num)) (integral_nonneg fun _ => sq_nonneg _)) (gapE_le_two_vendored hx hx2 g hg hM)

/-! ## Level 3: the inert prime 2 leaves no prime term -/

/-- On a level-3 window the two combs cancel: the only prime power read is 2, inert (`χ₋₃(2) = −1`), and `A_g(log 3) = 0` at
the edge. So `ζ_{ℚ(√−3)}`'s level-3 form is archimedean: it is the level at which the route's first certificate is needed. -/
theorem combs_three_cancel_vendored {g : ℝ → ℝ} (hg : IsWindow 3 g) : primeComb 3 g + primeCombChi3 3 g = 0 := by
  have h3 : ⌊(3 : ℝ)⌋₊ = 3 := by norm_num
  have hedge : autocorr g (Real.log ((3 : ℕ) : ℝ)) = 0 := by
    have := RH.Stitch.B2.autocorr_endpoint_zero (y := 3) (by norm_num) hg
    simpa using this
  unfold primeComb primeCombChi3
  rw [h3, show Finset.Icc 1 3 = {1, 2, 3} by rfl]
  simp only [Finset.sum_insert (show (1 : ℕ) ∉ ({2, 3} : Finset ℕ) by decide),
    Finset.sum_insert (show (2 : ℕ) ∉ ({3} : Finset ℕ) by decide), Finset.sum_singleton, hedge, chi3_two_vendored,
    ArithmeticFunction.vonMangoldt_apply_one]
  ring

/-! ## The door -/




/-- `WeilCriterionE` and `PFLevelE` at every level give the thesis RH. Proof path: the `ℚ(√−3)` door. -/
theorem thesisRH_of_pfLevelE_vendored (hW : WeilCriterionE) (hPF : ∀ x : ℝ, 1 < x → PFLevelE x) :
    RH.Thesis.RiemannHypothesis := by
  intro s hs
  by_contra hne
  have hxi : RH.Thesis.Xi.xi s = 0 := (RH.Thesis.Xi.xi_zero_iff s).mpr hs
  obtain ⟨x, hx, G, hG, hG0, hneg⟩ := hW s hxi hne (RH.Thesis.xiZero_im_ne_zero hxi)
  have := hPF x hx G hG hG0
  linarith

/-- **The `ℚ(√−3)` door.** `WeilCriterionE` and `PFLevelE` at every level give Mathlib's RH. Proof path: the route's door; its
open inputs are `WeilCriterionE` (classical) and the levels. -/
theorem riemannHypothesis_of_pfLevelE_vendored (hW : WeilCriterionE) (hPF : ∀ x : ℝ, 1 < x → PFLevelE x) :
    _root_.RiemannHypothesis :=
  RH.Connections.thesisRH_iff_rh.mp (thesisRH_of_pfLevelE_vendored hW hPF)

/-- **The `ℚ(√−3)` door from level 3.** Levels `≤ 2` hold (`pfLevelE_le_two`), so `WeilCriterionE` and `PFLevelE n` at
every integer `n ≥ 3` give Mathlib's RH. Proof path: the route's door with every shown level discharged. -/
theorem riemannHypothesis_of_pfLevelE_ge_three_vendored (hW : WeilCriterionE) (hPF : ∀ n : ℕ, 3 ≤ n → PFLevelE n) :
    _root_.RiemannHypothesis := by
  refine riemannHypothesis_of_pfLevelE_vendored hW fun x hx => ?_
  rcases le_or_gt x 2 with h2 | h2
  · exact pfLevelE_le_two_vendored hx h2
  · have hn : 3 ≤ ⌈x⌉₊ := by
      have : 2 < ⌈x⌉₊ := Nat.lt_ceil.mpr (by exact_mod_cast h2)
      omega
    exact pfLevelE_mono_vendored hx (Nat.le_ceil x) (hPF _ hn)

/-- Every zero of `ζ` is a zero of `L(η₀) = ζ · L(·, χ₋₃)` (the `RH.PhotonSector.Leta0`): a zero-free `L(η₀)` on
`Re s > ½` gives Mathlib's RH. Proof path: the `ℚ(√−3)` route lands on the `RH.riemann_hypothesis_of_zeta_ne_zero`. -/
theorem riemannHypothesis_of_Leta0_ne_zero_vendored (h : ∀ s : ℂ, 1 / 2 < s.re → RH.PhotonSector.Leta0 s ≠ 0) :
    _root_.RiemannHypothesis :=
  RH.riemann_hypothesis_of_zeta_ne_zero fun s hs => left_ne_zero_of_mul (h s hs)

end RH.EisChain

#print axioms RH.EisChain.archKernelChi3_sub_archKernel_vendored
#print axioms RH.EisChain.weightE_nonneg_vendored
#print axioms RH.EisChain.pfLevelE_mono_vendored
#print axioms RH.EisChain.weilFormE_two_ge_vendored
#print axioms RH.EisChain.gapE_le_two_vendored
#print axioms RH.EisChain.pfLevelE_le_two_vendored
#print axioms RH.EisChain.combs_three_cancel_vendored
#print axioms RH.EisChain.riemannHypothesis_of_pfLevelE_ge_three_vendored
#print axioms RH.EisChain.riemannHypothesis_of_Leta0_ne_zero_vendored
