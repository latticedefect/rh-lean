import OAI.Bridge.PhotonWallBox
import OAI.Bridge.PhotonLevelSignal
import Mathlib.NumberTheory.Real.GoldenRatio

/-!
# The window tail, eventually: each fixed box (2026-10-21)

`LeeYangPrimes.TailSubordinate` asks for every level `k`, on boxes whose height grows with the level's window `N_k`.
That is more than RH needs: an early level with a stray zero in its box would falsify it. Here the input is weakened
to the local form Hurwitz uses. **Each fixed box is eventually fine.**

The route goes through `HalfConnect`'s window bound, which quantifies "for each `x`, eventually in `k`". So the box
height can depend on `x` alone (`Y² ≥ 5 log x`), not on `N_k`.

* `window_at` (**proved**): for any `G` bounded on `Re w = 3`, a `G̃` analytic on `[½ + ω, 3] × [T − Y, T + Y]`, equal to
  `G` on `Re w = 3` and bounded by `M e^{(Im w − T)²/2}`, gives `‖x^c · mellinInv(Gaussian · G)(x)‖ ≤ B x^{½+c+ω}` for
  every `1 ≤ x` with `5 log x ≤ Y²`. Same rectangle shift as `PhotonWallBox`, with the box tied to `x`.
* `TailEventually`: for each `ω ∈ (0, 1]` one `M`; for each box height `Y`, eventually in `k`, the level's reciprocal
  extends analytically over `[½ + ω, 3] × [−Y, Y]` (the photon pole at `s = 1` becomes a zero) and is bounded by
  `M e^{(Im w)²/2}` there.
* `TailGolden`, `tailEventually_of_golden` (**proved**): the input is only needed on box heights `φⁿ`; boxes are
  nested (`box_mono`), so the golden ladder gives every height.
* `riemannHypothesis_of_tailEventually`, `riemannHypothesis_of_tailGolden` (**proved**): `TailEventually` on the photon levels gives RH, through
  `PhotonLevelSignal.riemannHypothesis_of_photonLevels`, `HalfConnect` and OpenAI's chain at `½`.

`TailEventually` is the input. For a fixed box it is what uniform convergence on compacts gives once `L(η₀)` has no zeros
there (the front). So it is RH for `ζ·L(χ₋₃)` in its weakest local form. The constructed levels are
`PhotonLevelCM.photonLevels`; `PhotonLevelsRH` discharges their level hypotheses.
-/

namespace OAI

noncomputable section
open Filter Topology Complex MeasureTheory
open scoped Real

namespace Bridge.TailEventually
open SevenEighths SevenEighths.HeckeFamily Bridge.CMShift Bridge.PhotonRenorm Bridge.PhotonWallBox
  Bridge.HalfConnect Bridge.PhotonLevelSignal Bridge.PhotonLevels Bridge.PhotonEta0

section Generic
variable (G : ℂ → ℂ) (c T : ℝ)

theorem norm_line_three_g {x C₃ : ℝ} (hx : 1 ≤ x) (h3 : ∀ y : ℝ, ‖G (((3 : ℝ) : ℂ) + y * I)‖ ≤ C₃)
    (y : ℝ) :
    ‖shiftedIntegrand G c T x (((3 : ℝ) : ℂ) + y * I)‖ ≤
      x ^ (3 + c) * K₀ * C₃ * Real.exp (-((y - T) ^ 2)) := by
  have hx0 : 0 < x := by linarith
  rw [norm_shiftedIntegrand _ c T 3 y hx0]
  have h1 : Real.exp (((3 : ℝ) - 5 / 6) ^ 2) = K₀ := by unfold K₀; norm_num
  rw [h1]
  gcongr
  · exact mul_nonneg (Real.rpow_nonneg hx0.le _) K₀_pos.le
  · exact h3 y

theorem integrable_line_three_g {x C₃ : ℝ} (hx : 1 ≤ x)
    (hmeas : Measurable fun y : ℝ => G (((3 : ℝ) : ℂ) + y * I))
    (h3 : ∀ y : ℝ, ‖G (((3 : ℝ) : ℂ) + y * I)‖ ≤ C₃) :
    Integrable fun y : ℝ => shiftedIntegrand G c T x (((3 : ℝ) : ℂ) + y * I) := by
  have hx0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
  have hg : Integrable fun y : ℝ => x ^ (3 + c) * K₀ * C₃ * Real.exp (-((y - T) ^ 2)) := by
    have h := (integrable_exp_neg_mul_sq (b := 1) one_pos).comp_sub_right T
    refine (h.const_mul (x ^ (3 + c) * K₀ * C₃)).congr (Eventually.of_forall fun y => ?_)
    simp only [neg_mul, one_mul]
  have hA : Continuous (fun y : ℝ => (x : ℂ) ^ ((((3 : ℝ) : ℂ) + y * I) + (c : ℂ)) *
      Complex.exp (((((3 : ℝ) : ℂ) + y * I) - 5 / 6 - I * T) ^ 2)) := by
    refine Continuous.mul ?_ (by fun_prop)
    exact Continuous.const_cpow (by fun_prop) (Or.inl hx0)
  have hm : AEStronglyMeasurable (fun y : ℝ => shiftedIntegrand G c T x (((3 : ℝ) : ℂ) + y * I)) volume :=
    (hA.measurable.mul hmeas).aestronglyMeasurable
  exact hg.mono' hm (Eventually.of_forall fun y => norm_line_three_g G c T hx h3 y)

theorem norm_tail_g {x Y C₃ : ℝ} (hx : 1 ≤ x) (hY : 0 ≤ Y) (hC₃ : 0 ≤ C₃)
    (h3 : ∀ y : ℝ, ‖G (((3 : ℝ) : ℂ) + y * I)‖ ≤ C₃) :
    ‖∫ y : ℝ, (Set.Ioc (T - Y) (T + Y))ᶜ.indicator
        (fun y => shiftedIntegrand G c T x (((3 : ℝ) : ℂ) + y * I)) y‖ ≤
      x ^ (3 + c) * K₀ * C₃ * Real.exp (-(Y ^ 2 / 2)) * √(2 * π) := by
  have hx0 : 0 < x := by linarith
  have h0 : 0 ≤ x ^ (3 + c) * K₀ * C₃ :=
    mul_nonneg (mul_nonneg (Real.rpow_nonneg hx0.le _) K₀_pos.le) hC₃
  have hC : 0 ≤ x ^ (3 + c) * K₀ * C₃ * Real.exp (-(Y ^ 2 / 2)) := mul_nonneg h0 (Real.exp_pos _).le
  have hmaj : Integrable fun y : ℝ => x ^ (3 + c) * K₀ * C₃ * Real.exp (-(Y ^ 2 / 2)) *
      Real.exp (-((y - T) ^ 2 / 2)) := (integrable_gauss_half T).const_mul _
  refine (norm_integral_le_of_norm_le hmaj (Eventually.of_forall fun y => ?_)).trans ?_
  · by_cases hy : y ∈ (Set.Ioc (T - Y) (T + Y))ᶜ
    · rw [Set.indicator_of_mem hy]
      refine (norm_line_three_g G c T hx h3 y).trans ?_
      have hfar : Y ^ 2 ≤ (y - T) ^ 2 := by
        simp only [Set.mem_compl_iff, Set.mem_Ioc, not_and_or, not_lt, not_le] at hy
        rcases hy with h | h <;> nlinarith
      have he : Real.exp (-((y - T) ^ 2)) ≤
          Real.exp (-(Y ^ 2 / 2)) * Real.exp (-((y - T) ^ 2 / 2)) := by
        rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
      calc x ^ (3 + c) * K₀ * C₃ * Real.exp (-((y - T) ^ 2))
          ≤ x ^ (3 + c) * K₀ * C₃ * (Real.exp (-(Y ^ 2 / 2)) * Real.exp (-((y - T) ^ 2 / 2))) :=
            mul_le_mul_of_nonneg_left he h0
        _ = _ := by ring
    · rw [Set.indicator_of_notMem hy, norm_zero]
      exact mul_nonneg hC (Real.exp_pos _).le
  · rw [integral_const_mul, integral_gauss_half]

/-- The window constant with line-3 bound `C₃`. -/
def boundG (M C₃ : ℝ) : ℝ := (1 / (2 * π)) * K₀ * (M * √(2 * π) + 6 * M + C₃ * √(2 * π))

theorem boundG_nonneg {M C₃ : ℝ} (hM : 0 ≤ M) (hC₃ : 0 ≤ C₃) : 0 ≤ boundG M C₃ := by
  have := K₀_pos; unfold boundG; positivity

/-- **The window bound at one `x`, from one box tied to `x`.** -/
theorem window_at (ω : ℝ) (hω : 0 < ω) (hω1 : ω ≤ 1) {x Y M C₃ : ℝ} (hx : 1 ≤ x) (hY : 0 ≤ Y)
    (hYx : 5 * Real.log x ≤ Y ^ 2) (hM : 0 ≤ M) (hC₃ : 0 ≤ C₃)
    (hmeas : Measurable fun y : ℝ => G (((3 : ℝ) : ℂ) + y * I))
    (h3 : ∀ y : ℝ, ‖G (((3 : ℝ) : ℂ) + y * I)‖ ≤ C₃)
    (Gt : ℂ → ℂ) (hGt : DifferentiableOn ℂ Gt (box (1 / 2 + ω) T Y))
    (hGe : ∀ y : ℝ, Gt (((3 : ℝ) : ℂ) + y * I) = G (((3 : ℝ) : ℂ) + y * I))
    (hbd : ∀ w ∈ box (1 / 2 + ω) T Y, ‖Gt w‖ ≤ M * Real.exp ((w.im - T) ^ 2 / 2)) :
    ‖(x : ℂ) ^ (c : ℂ) * mellinInv (-3) (fun s => Complex.exp ((-s - 5 / 6 - I * T) ^ 2) * G (-s)) x‖ ≤
      boundG M C₃ * x ^ ((1 / 2 : ℝ) + c + ω) := by
  set a := 1 / 2 + ω with ha_def
  have ha : 1 / 2 ≤ a := by linarith
  have ha3 : a ≤ 3 := by linarith
  have hx0 : 0 < x := by linarith
  have key := line_rep_shift G c T 3 x hx0
  set g3 : ℝ → ℂ := fun y => shiftedIntegrand G c T x (((3 : ℝ) : ℂ) + y * I)
  have hint := integrable_line_three_g G c T hx hmeas h3
  have hsplit : (∫ y : ℝ, g3 y) = (∫ y in (T - Y)..(T + Y), g3 y) +
      ∫ y : ℝ, (Set.Ioc (T - Y) (T + Y))ᶜ.indicator g3 y := by
    have e := Set.indicator_self_add_compl (Set.Ioc (T - Y) (T + Y)) g3
    calc (∫ y : ℝ, g3 y)
        = ∫ y : ℝ, ((Set.Ioc (T - Y) (T + Y)).indicator g3 y +
            (Set.Ioc (T - Y) (T + Y))ᶜ.indicator g3 y) := by
          congr 1; funext y; exact (congrFun e y).symm
      _ = (∫ y : ℝ, (Set.Ioc (T - Y) (T + Y)).indicator g3 y) +
            ∫ y : ℝ, (Set.Ioc (T - Y) (T + Y))ᶜ.indicator g3 y :=
          integral_add (hint.indicator measurableSet_Ioc) (hint.indicator measurableSet_Ioc.compl)
      _ = _ := by
          rw [integral_indicator measurableSet_Ioc, intervalIntegral.integral_of_le (by linarith)]
  have hmidEq : (∫ y in (T - Y)..(T + Y), g3 y) =
      ∫ y in (T - Y)..(T + Y), shiftedIntegrand Gt c T x (((3 : ℝ) : ℂ) + y * I) := by
    congr 1; funext y; simp only [g3, shiftedIntegrand, hGe y]
  have hdiff : DifferentiableOn ℂ (shiftedIntegrand Gt c T x) (box a T Y) := by
    have hx0' : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx0.ne'
    have hA : Differentiable ℂ fun w : ℂ => (x : ℂ) ^ (w + (c : ℂ)) *
        Complex.exp ((w - 5 / 6 - I * T) ^ 2) := by
      refine Differentiable.mul ?_ (by fun_prop)
      exact Differentiable.const_cpow (by fun_prop) (Or.inl hx0')
    exact hA.differentiableOn.mul hGt
  have hmid := norm_middle_le _ hdiff
  have hL := norm_left (c := c) (T := T) Gt hx ha ha3 hY hM hbd
  have hH₁ := norm_edge (c := c) (T := T) (x := x) Gt hx ha ha3 hM hbd (y := T - Y) (Or.inl rfl)
  have hH₂ := norm_edge (c := c) (T := T) (x := x) Gt hx ha ha3 hM hbd (y := T + Y) (Or.inr rfl)
  have htail := norm_tail_g G c T (Y := Y) hx hY hC₃ h3
  have hdecay : x ^ (3 + c) * Real.exp (-(Y ^ 2 / 2)) ≤ x ^ (a + c) := by
    have hsplitx : x ^ (3 + c) = x ^ (a + c) * x ^ (3 - a) := by
      rw [← Real.rpow_add hx0]; ring_nf
    have hlog0 : 0 ≤ Real.log x := Real.log_nonneg hx
    have hxa : x ^ (3 - a) ≤ Real.exp (Y ^ 2 / 2) := by
      rw [Real.rpow_def_of_pos hx0]
      apply Real.exp_le_exp.mpr
      nlinarith
    rw [hsplitx, mul_assoc]
    have hxa' : x ^ (3 - a) * Real.exp (-(Y ^ 2 / 2)) ≤ 1 := by
      calc x ^ (3 - a) * Real.exp (-(Y ^ 2 / 2)) ≤ Real.exp (Y ^ 2 / 2) * Real.exp (-(Y ^ 2 / 2)) :=
            mul_le_mul_of_nonneg_right hxa (Real.exp_pos _).le
        _ = 1 := by rw [← Real.exp_add]; simp
    calc x ^ (a + c) * (x ^ (3 - a) * Real.exp (-(Y ^ 2 / 2))) ≤ x ^ (a + c) * 1 :=
          mul_le_mul_of_nonneg_left hxa' (Real.rpow_nonneg hx0.le _)
      _ = x ^ (a + c) := mul_one _
  rw [key, norm_mul]
  have hpi : ‖(1 / (2 * Real.pi) : ℂ)‖ = 1 / (2 * π) := by
    rw [norm_div, norm_one, norm_mul, Complex.norm_two, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le]
  rw [hpi]
  have htot : ‖∫ y : ℝ, g3 y‖ ≤ x ^ (a + c) * K₀ * (M * √(2 * π) + 6 * M + C₃ * √(2 * π)) := by
    rw [hsplit, hmidEq]
    refine (norm_add_le _ _).trans ?_
    have hK := K₀_pos
    have hs : 0 ≤ √(2 * π) := Real.sqrt_nonneg _
    have e1 : x ^ (3 + c) * K₀ * M * Real.exp (-(Y ^ 2 / 2)) ≤ x ^ (a + c) * K₀ * M := by
      have := mul_le_mul_of_nonneg_right hdecay (mul_nonneg hK.le hM)
      nlinarith [this]
    have e2 : x ^ (3 + c) * K₀ * C₃ * Real.exp (-(Y ^ 2 / 2)) * √(2 * π) ≤
        x ^ (a + c) * K₀ * C₃ * √(2 * π) := by
      have h15 : 0 ≤ K₀ * C₃ * √(2 * π) := by positivity
      have := mul_le_mul_of_nonneg_right hdecay h15
      nlinarith [this]
    calc ‖∫ y in (T - Y)..(T + Y), shiftedIntegrand Gt c T x (((3 : ℝ) : ℂ) + y * I)‖ +
          ‖∫ y : ℝ, (Set.Ioc (T - Y) (T + Y))ᶜ.indicator g3 y‖
        ≤ (x ^ (a + c) * K₀ * M * √(2 * π) +
            3 * (x ^ (3 + c) * K₀ * M * Real.exp (-(Y ^ 2 / 2))) +
            3 * (x ^ (3 + c) * K₀ * M * Real.exp (-(Y ^ 2 / 2)))) +
          x ^ (3 + c) * K₀ * C₃ * Real.exp (-(Y ^ 2 / 2)) * √(2 * π) := by
          gcongr
          exact hmid.trans (by gcongr)
      _ ≤ (x ^ (a + c) * K₀ * M * √(2 * π) + 3 * (x ^ (a + c) * K₀ * M) +
            3 * (x ^ (a + c) * K₀ * M)) + x ^ (a + c) * K₀ * C₃ * √(2 * π) := by
          gcongr
      _ = x ^ (a + c) * K₀ * (M * √(2 * π) + 6 * M + C₃ * √(2 * π)) := by ring
  have hexp : x ^ (a + c) = x ^ ((1 / 2 : ℝ) + c + ω) := by rw [ha_def]; ring_nf
  calc 1 / (2 * π) * ‖∫ y : ℝ, g3 y‖
      ≤ 1 / (2 * π) * (x ^ (a + c) * K₀ * (M * √(2 * π) + 6 * M + C₃ * √(2 * π))) :=
        mul_le_mul_of_nonneg_left htot (by positivity)
    _ = boundG M C₃ * x ^ ((1 / 2 : ℝ) + c + ω) := by rw [boundG, hexp]; ring

end Generic

/-! ## The levels -/

section Levels
variable (levels : ℕ → PhotonLevel photonTargetEta0)

/-- **The window tail, eventually.** For each `ω ∈ (0, 1]` one `M`; for each box height `Y`, eventually in `k`, the
level's reciprocal extends analytically over `[½ + ω, 3] × [−Y, Y]` and is bounded by `M e^{(Im w)²/2}` there. -/
def TailEventually : Prop :=
  ∀ ω : ℝ, 0 < ω → ω ≤ 1 → ∃ M : ℝ, 0 ≤ M ∧ ∀ Y : ℝ, 0 ≤ Y → ∀ᶠ k in atTop, ∃ Gt : ℂ → ℂ,
    DifferentiableOn ℂ Gt (box (1 / 2 + ω) 0 Y) ∧
    (∀ y : ℝ, Gt (((3 : ℝ) : ℂ) + y * I) = ((levels k).R (((3 : ℝ) : ℂ) + y * I))⁻¹) ∧
    ∀ w ∈ box (1 / 2 + ω) 0 Y, ‖Gt w‖ ≤ M * Real.exp (w.im ^ 2 / 2)

/-- **RH from the window tail, eventually**, through `HalfConnect` and OpenAI's chain at `½`. -/
theorem riemannHypothesis_of_tailEventually {A α : ℝ} (hα : α < 2)
    (hS : ∀ k n, 1 ≤ n → ‖(levels k).S n‖ ≤ A * (n : ℝ) ^ α)
    (hN : Tendsto (fun k => (levels k).N) atTop atTop)
    (hq : Tendsto (fun k => (levels k).q) atTop atTop)
    (htail : TailEventually levels) : RiemannHypothesis := by
  apply riemannHypothesis_of_photonLevels levels hα hS hN hq
  intro ω hω
  set ω' := min ω 1
  have hω'0 : 0 < ω' := lt_min hω one_pos
  have hω'1 : ω' ≤ 1 := min_le_right _ _
  obtain ⟨M, hM, hMY⟩ := htail ω' hω'0 hω'1
  have hβ := bound_three_pos
  set C₃ : ℝ := 2 * HeckeReciprocalBound.bound 3
  have hC₃ : 0 ≤ C₃ := by positivity
  refine ⟨boundG M C₃, 1, one_pos, fun x hx => ?_⟩
  set Y : ℝ := √(5 * Real.log x)
  have hY : 0 ≤ Y := Real.sqrt_nonneg _
  have hYx : 5 * Real.log x ≤ Y ^ 2 := by
    rw [Real.sq_sqrt (mul_nonneg (by norm_num) (Real.log_nonneg hx))]
  filter_upwards [hMY Y hY, eventually_line_bound levels hα hS hN hq] with k hk hline
  obtain ⟨Gt, hGt, hGe, hGb⟩ := hk
  have h3 : ∀ y : ℝ, ‖((levels k).R (((3 : ℝ) : ℂ) + y * I))⁻¹‖ ≤ C₃ := fun y =>
    hline _ (by simp)
  have hmeas : Measurable fun y : ℝ => ((levels k).R (((3 : ℝ) : ℂ) + y * I))⁻¹ :=
    (line_continuous (levels k) hα (hS k)).measurable.inv
  have hw := window_at (fun s => ((levels k).R s)⁻¹) 0 0 ω' hω'0 hω'1 hx hY hYx hM hC₃ hmeas h3
    Gt (by simpa using hGt) hGe (fun w hw => by simpa using hGb w hw)
  refine hw.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hx (by linarith [min_le_left ω 1])) (boundG_nonneg hM hC₃))

/-- Boxes are nested in their height. -/
theorem box_mono {a T Y Y' : ℝ} (hY : 0 ≤ Y) (hYY : Y ≤ Y') : box a T Y ⊆ box a T Y' := by
  intro w hw
  rw [box, Complex.mem_reProdIm] at hw ⊢
  refine ⟨hw.1, ?_⟩
  have h1 : Set.uIcc (T - Y) (T + Y) ⊆ Set.uIcc (T - Y') (T + Y') := by
    rw [Set.uIcc_of_le (by linarith), Set.uIcc_of_le (by linarith)]
    exact Set.Icc_subset_Icc (by linarith) (by linarith)
  exact h1 hw.2

/-- **The golden ladder.** The window-tail input on box heights `φⁿ` only. -/
def TailGolden : Prop :=
  ∀ ω : ℝ, 0 < ω → ω ≤ 1 → ∃ M : ℝ, 0 ≤ M ∧ ∀ n : ℕ, ∀ᶠ k in atTop, ∃ Gt : ℂ → ℂ,
    DifferentiableOn ℂ Gt (box (1 / 2 + ω) 0 (Real.goldenRatio ^ n)) ∧
    (∀ y : ℝ, Gt (((3 : ℝ) : ℂ) + y * I) = ((levels k).R (((3 : ℝ) : ℂ) + y * I))⁻¹) ∧
    ∀ w ∈ box (1 / 2 + ω) 0 (Real.goldenRatio ^ n), ‖Gt w‖ ≤ M * Real.exp (w.im ^ 2 / 2)

/-- **The golden ladder suffices:** heights `φⁿ` give every height, by nesting. -/
theorem tailEventually_of_golden (h : TailGolden levels) : TailEventually levels := by
  intro ω hω hω1
  obtain ⟨M, hM, hn⟩ := h ω hω hω1
  refine ⟨M, hM, fun Y hY => ?_⟩
  obtain ⟨n, hnY⟩ := pow_unbounded_of_one_lt Y Real.one_lt_goldenRatio
  filter_upwards [hn n] with k hk
  obtain ⟨Gt, hGt, hGe, hGb⟩ := hk
  have hsub := box_mono (a := 1 / 2 + ω) (T := 0) hY hnY.le
  exact ⟨Gt, hGt.mono hsub, hGe, fun w hw => hGb w (hsub hw)⟩

/-- **RH from the golden ladder of boxes.** -/
theorem riemannHypothesis_of_tailGolden {A α : ℝ} (hα : α < 2)
    (hS : ∀ k n, 1 ≤ n → ‖(levels k).S n‖ ≤ A * (n : ℝ) ^ α)
    (hN : Tendsto (fun k => (levels k).N) atTop atTop)
    (hq : Tendsto (fun k => (levels k).q) atTop atTop)
    (h : TailGolden levels) : RiemannHypothesis :=
  riemannHypothesis_of_tailEventually levels hα hS hN hq (tailEventually_of_golden levels h)

end Levels

end Bridge.TailEventually

end

end OAI

#print axioms OAI.Bridge.TailEventually.window_at
#print axioms OAI.Bridge.TailEventually.riemannHypothesis_of_tailEventually
#print axioms OAI.Bridge.TailEventually.riemannHypothesis_of_tailGolden
