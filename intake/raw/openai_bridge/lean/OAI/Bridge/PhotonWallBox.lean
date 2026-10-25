import OAI.Bridge.RHTie

/-!
# The photon wall from a zero-free box and a bound on the box (2026-10-20)

`RHTie.PhotonWall` is the one input of the chain from the renormalized photon levels to `RiemannHypothesis`. This
file reduces it to two statements about each level, by a rectangle contour shift.

At level `k`, the signal is `(1/2π) ∫ f(3 + iy) dy`, with `f(w) = x^{w+c} e^{(w − 5/6 − iT)²} G_k(w)` and
`G_k = E/R_k`. Take the box `[½ + ω, 3] × [T − Y, T + Y]` with `Y² ≥ 5 log N_k`. On `x ≤ N_k`:
* **the tail** of `Re w = 3` outside the box costs `x^{3+c} e^{−Y²/2} ≤ x^{½+c+ω}` (`norm_tail`);
* **Cauchy on the box** moves the middle of `Re w = 3` to the left edge `Re w = ½ + ω`, plus the two horizontal
  edges (`norm_middle_le`). This needs **(i)**: a function `G̃_k`, analytic on the box and equal to `E/R_k` on
  `Re w = 3`. That says `R_k` has no zeros in the box. Its pole at `s = 1` (the photon) is allowed: it is a zero of
  `G̃_k`. (`R_k` itself cannot be analytic there; `PoleCheck`.)
* the **horizontal edges** cost `x^{3+c} e^{−Y²/2}` (`norm_edge`) and the **left edge** gives `x^{½+c+ω}`
  (`norm_left`). Both need **(ii)**: `‖G̃_k(w)‖ ≤ M e^{(Im w − T)²/2}` on the box, with `M` independent of `k`.

`level_window` (**proved**): (i) and (ii) at level `k` give `WindowBoundShift k c T ω B 1` with
`B = (K₀/2π)(M√(2π) + 6M + (15/δ)√(2π))`, `K₀ = e^{(13/6)²}`.

`photonWall_of_boxes`, `riemannHypothesis_of_boxes` (**proved**): (i) and (ii) for every level, with `Y_k = √(5 log N_k)`
and one `M` for each `ω ∈ (0, 1]`, give `PhotonWall` and so `RiemannHypothesis`. Standard axioms only.

Data (`PHOTON_RESULTS.md`): (i) is the zero count in `[0.55, 1.5] × [0.5, 20]` (6 → 3 → 0 as `p` grows). (ii) is the
flat `max R(½)` (1.32–1.40, `p` = 5003 … 100019).
-/

namespace OAI

noncomputable section
open Filter Topology Complex MeasureTheory
open scoped Real

namespace Bridge.PhotonWallBox
open SevenEighths SevenEighths.HeckeFamily Bridge.CMShift Bridge.PhotonRenorm Bridge.PhotonSignal Bridge.RHTie

/-- The box `[a, 3] × [T − Y, T + Y]`. -/
def box (a T Y : ℝ) : Set ℂ := Set.uIcc a 3 ×ℂ Set.uIcc (T - Y) (T + Y)

/-- The constant `K₀ = e^{(13/6)²}`. -/
def K₀ : ℝ := Real.exp ((13 / 6 : ℝ) ^ 2)

theorem K₀_pos : 0 < K₀ := Real.exp_pos _

theorem exp_half_mul (u : ℝ) : Real.exp (u / 2) * Real.exp (-u) = Real.exp (-(u / 2)) := by
  rw [← Real.exp_add]; ring_nf

theorem exp_sq_le_K₀ {σ : ℝ} (h1 : 1 / 2 ≤ σ) (h2 : σ ≤ 3) : Real.exp ((σ - 5 / 6) ^ 2) ≤ K₀ :=
  Real.exp_le_exp.mpr (by nlinarith)

theorem mem_box {a T Y σ y : ℝ} (hσ : σ ∈ Set.Icc a 3) (hy : y ∈ Set.uIcc (T - Y) (T + Y)) :
    (σ : ℂ) + y * I ∈ box a T Y := by
  rw [box, Complex.mem_reProdIm]
  refine ⟨?_, ?_⟩
  · simpa using Set.Icc_subset_uIcc hσ
  · simpa using hy

/-- `∫ e^{−(y − T)²/2} dy = √(2π)`. -/
theorem integral_gauss_half (T : ℝ) : ∫ y : ℝ, Real.exp (-((y - T) ^ 2 / 2)) = √(2 * π) := by
  have h := integral_gaussian (1 / 2)
  have e : (fun y : ℝ => Real.exp (-((y - T) ^ 2 / 2))) =
      fun y => (fun u : ℝ => Real.exp (-(1 / 2) * u ^ 2)) (y - T) := by
    funext y; congr 1; ring
  rw [e, integral_sub_right_eq_self (fun u : ℝ => Real.exp (-(1 / 2) * u ^ 2)) T, h]
  congr 1; ring

theorem integrable_gauss_half (T : ℝ) : Integrable fun y : ℝ => Real.exp (-((y - T) ^ 2 / 2)) := by
  have h := (integrable_exp_neg_mul_sq (b := 1 / 2) (by norm_num)).comp_sub_right T
  refine h.congr (Eventually.of_forall fun y => ?_)
  simp only; congr 1; ring

section Level
variable (P : PhotonSignalTower) (k : ℕ) (c T : ℝ)

/-- The level-`k` integrand. -/
abbrev f (x : ℝ) : ℂ → ℂ := shiftedIntegrand (P.G k) c T x

/-- **On `Re w = 3`.** -/
theorem norm_line_three {x : ℝ} (hx : 1 ≤ x) (y : ℝ) :
    ‖f P k c T x (((3 : ℝ) : ℂ) + y * I)‖ ≤
      x ^ (3 + c) * K₀ * (15 / P.δ) * Real.exp (-((y - T) ^ 2)) := by
  have hx0 : 0 < x := by linarith
  rw [f, norm_shiftedIntegrand _ c T 3 y hx0]
  have hG := P.norm_G_le k (s := ((3 : ℝ) : ℂ) + y * I) (by simp)
  have h1 : Real.exp (((3 : ℝ) - 5 / 6) ^ 2) = K₀ := by unfold K₀; norm_num
  rw [h1]
  gcongr
  exact mul_nonneg (Real.rpow_nonneg hx0.le _) K₀_pos.le

theorem continuous_line_three {x : ℝ} (hx : 0 < x) :
    Continuous fun y : ℝ => f P k c T x (((3 : ℝ) : ℂ) + y * I) := by
  have hre : ∀ y : ℝ, (((3 : ℝ) : ℂ) + y * I).re = 3 := fun y => by simp
  have hR : Continuous fun y : ℝ => P.R k (((3 : ℝ) : ℂ) + y * I) := by
    simpa using P.line_continuous k
  have hEc : Continuous fun y : ℝ => E (((3 : ℝ) : ℂ) + y * I) :=
    E_differentiable.continuous.comp (by fun_prop)
  have hG : Continuous fun y : ℝ => P.G k (((3 : ℝ) : ℂ) + y * I) := by
    unfold PhotonSignalTower.G
    exact hEc.div hR fun y => norm_pos_iff.mp (P.δ_pos.trans_le (P.line_lower k _ (hre y)))
  have hx0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  have hA : Continuous (fun y : ℝ => (x : ℂ) ^ ((((3 : ℝ) : ℂ) + y * I) + (c : ℂ)) *
      Complex.exp (((((3 : ℝ) : ℂ) + y * I) - 5 / 6 - I * T) ^ 2)) := by
    refine Continuous.mul ?_ (by fun_prop)
    exact Continuous.const_cpow (by fun_prop) (Or.inl hx0)
  exact hA.mul hG

theorem integrable_line_three {x : ℝ} (hx : 1 ≤ x) :
    Integrable fun y : ℝ => f P k c T x (((3 : ℝ) : ℂ) + y * I) := by
  have hg : Integrable fun y : ℝ => x ^ (3 + c) * K₀ * (15 / P.δ) * Real.exp (-((y - T) ^ 2)) := by
    have h := (integrable_exp_neg_mul_sq (b := 1) one_pos).comp_sub_right T
    refine (h.const_mul (x ^ (3 + c) * K₀ * (15 / P.δ))).congr (Eventually.of_forall fun y => ?_)
    simp only [neg_mul, one_mul]
  exact hg.mono' (continuous_line_three P k c T (by linarith)).aestronglyMeasurable
    (Eventually.of_forall fun y => norm_line_three P k c T hx y)

/-- **The tail of `Re w = 3` outside the box.** -/
theorem norm_tail {x Y : ℝ} (hx : 1 ≤ x) (hY : 0 ≤ Y) :
    ‖∫ y : ℝ, (Set.Ioc (T - Y) (T + Y))ᶜ.indicator
        (fun y => f P k c T x (((3 : ℝ) : ℂ) + y * I)) y‖ ≤
      x ^ (3 + c) * K₀ * (15 / P.δ) * Real.exp (-(Y ^ 2 / 2)) * √(2 * π) := by
  have hC : 0 ≤ x ^ (3 + c) * K₀ * (15 / P.δ) * Real.exp (-(Y ^ 2 / 2)) := by
    have := P.δ_pos
    have := K₀_pos
    positivity
  have hmaj : Integrable fun y : ℝ => x ^ (3 + c) * K₀ * (15 / P.δ) * Real.exp (-(Y ^ 2 / 2)) *
      Real.exp (-((y - T) ^ 2 / 2)) := (integrable_gauss_half T).const_mul _
  refine (norm_integral_le_of_norm_le hmaj (Eventually.of_forall fun y => ?_)).trans ?_
  · by_cases hy : y ∈ (Set.Ioc (T - Y) (T + Y))ᶜ
    · rw [Set.indicator_of_mem hy]
      refine (norm_line_three P k c T hx y).trans ?_
      have hfar : Y ^ 2 ≤ (y - T) ^ 2 := by
        simp only [Set.mem_compl_iff, Set.mem_Ioc, not_and_or, not_lt, not_le] at hy
        rcases hy with h | h <;> nlinarith
      have he : Real.exp (-((y - T) ^ 2)) ≤
          Real.exp (-(Y ^ 2 / 2)) * Real.exp (-((y - T) ^ 2 / 2)) := by
        rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
      have h0 : 0 ≤ x ^ (3 + c) * K₀ * (15 / P.δ) := by
        have := P.δ_pos; have := K₀_pos; positivity
      calc x ^ (3 + c) * K₀ * (15 / P.δ) * Real.exp (-((y - T) ^ 2))
          ≤ x ^ (3 + c) * K₀ * (15 / P.δ) * (Real.exp (-(Y ^ 2 / 2)) *
              Real.exp (-((y - T) ^ 2 / 2))) := mul_le_mul_of_nonneg_left he h0
        _ = _ := by ring
    · rw [Set.indicator_of_notMem hy, norm_zero]
      exact mul_nonneg hC (Real.exp_pos _).le
  · rw [integral_const_mul, integral_gauss_half]

variable {P k c T}

/-- **Cauchy on the box.** -/
theorem norm_middle_le (F : ℂ → ℂ) {a Y : ℝ}
    (hdiff : DifferentiableOn ℂ F (box a T Y)) :
    ‖∫ y in (T - Y)..(T + Y), F (((3 : ℝ) : ℂ) + y * I)‖ ≤
      ‖∫ y in (T - Y)..(T + Y), F ((a : ℂ) + y * I)‖ +
        ‖∫ σ in a..3, F ((σ : ℂ) + ((T - Y : ℝ) : ℂ) * I)‖ +
        ‖∫ σ in a..3, F ((σ : ℂ) + ((T + Y : ℝ) : ℂ) * I)‖ := by
  have h := Complex.integral_boundary_rect_eq_zero_of_differentiableOn F
    ⟨a, T - Y⟩ ⟨3, T + Y⟩ hdiff
  simp only [smul_eq_mul] at h
  set R := ∫ y in (T - Y)..(T + Y), F (((3 : ℝ) : ℂ) + y * I)
  set L := ∫ y in (T - Y)..(T + Y), F ((a : ℂ) + y * I)
  set H₁ := ∫ σ in a..3, F ((σ : ℂ) + ((T - Y : ℝ) : ℂ) * I)
  set H₂ := ∫ σ in a..3, F ((σ : ℂ) + ((T + Y : ℝ) : ℂ) * I)
  have h' : H₁ - H₂ + I * R - I * L = 0 := h
  have hRL : I * (R - L) = H₂ - H₁ := by linear_combination h'
  have hn : ‖R - L‖ = ‖H₂ - H₁‖ := by
    rw [← hRL, norm_mul, Complex.norm_I, one_mul]
  calc ‖R‖ = ‖L + (R - L)‖ := by rw [add_sub_cancel]
    _ ≤ ‖L‖ + ‖R - L‖ := norm_add_le _ _
    _ = ‖L‖ + ‖H₂ - H₁‖ := by rw [hn]
    _ ≤ ‖L‖ + (‖H₂‖ + ‖H₁‖) := by gcongr; exact norm_sub_le _ _
    _ = ‖L‖ + ‖H₁‖ + ‖H₂‖ := by ring

/-- **A horizontal edge.** -/
theorem norm_edge (Gt : ℂ → ℂ) {x a Y M : ℝ} (hx : 1 ≤ x) (ha : 1 / 2 ≤ a) (ha3 : a ≤ 3) (hM : 0 ≤ M)
    (hbd : ∀ w ∈ box a T Y, ‖Gt w‖ ≤ M * Real.exp ((w.im - T) ^ 2 / 2))
    {y : ℝ} (hy : y = T - Y ∨ y = T + Y) :
    ‖∫ σ in a..3, shiftedIntegrand Gt c T x ((σ : ℂ) + (y : ℂ) * I)‖ ≤
      3 * (x ^ (3 + c) * K₀ * M * Real.exp (-(Y ^ 2 / 2))) := by
  have hx0 : 0 < x := by linarith
  have hyT : (y - T) ^ 2 = Y ^ 2 := by rcases hy with rfl | rfl <;> ring
  have hymem : y ∈ Set.uIcc (T - Y) (T + Y) := by
    rcases hy with rfl | rfl
    · exact Set.left_mem_uIcc
    · exact Set.right_mem_uIcc
  have hpt : ∀ σ ∈ Set.uIoc a 3, ‖shiftedIntegrand Gt c T x ((σ : ℂ) + (y : ℂ) * I)‖ ≤
      x ^ (3 + c) * K₀ * M * Real.exp (-(Y ^ 2 / 2)) := by
    intro σ hσ
    rw [Set.uIoc_of_le ha3] at hσ
    have hσ' : σ ∈ Set.Icc a 3 := ⟨hσ.1.le, hσ.2⟩
    rw [norm_shiftedIntegrand _ c T σ y hx0]
    have hG := hbd _ (mem_box hσ' hymem)
    simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero, add_zero,
      zero_add] at hG
    rw [hyT] at hG ⊢
    have hxs : x ^ (σ + c) ≤ x ^ (3 + c) := Real.rpow_le_rpow_of_exponent_le hx (by linarith [hσ.2])
    have hK := exp_sq_le_K₀ (by linarith [hσ.1]) hσ.2
    calc x ^ (σ + c) * Real.exp ((σ - 5 / 6) ^ 2) * ‖Gt ((σ : ℂ) + (y : ℂ) * I)‖ *
          Real.exp (-Y ^ 2)
        ≤ x ^ (3 + c) * K₀ * (M * Real.exp (Y ^ 2 / 2)) * Real.exp (-Y ^ 2) := by
          gcongr
          exact mul_nonneg (Real.rpow_nonneg hx0.le _) K₀_pos.le
      _ = x ^ (3 + c) * K₀ * M * (Real.exp (Y ^ 2 / 2) * Real.exp (-(Y ^ 2))) := by ring
      _ = x ^ (3 + c) * K₀ * M * Real.exp (-(Y ^ 2 / 2)) := by rw [exp_half_mul]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const hpt).trans ?_
  have h0 : 0 ≤ x ^ (3 + c) * K₀ * M * Real.exp (-(Y ^ 2 / 2)) := by
    have := K₀_pos; positivity
  rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ 3 - a)]
  nlinarith

/-- **The left edge `Re w = a`.** -/
theorem norm_left (Gt : ℂ → ℂ) {x a Y M : ℝ} (hx : 1 ≤ x) (ha : 1 / 2 ≤ a) (ha3 : a ≤ 3) (hY : 0 ≤ Y)
    (hM : 0 ≤ M) (hbd : ∀ w ∈ box a T Y, ‖Gt w‖ ≤ M * Real.exp ((w.im - T) ^ 2 / 2)) :
    ‖∫ y in (T - Y)..(T + Y), shiftedIntegrand Gt c T x ((a : ℂ) + y * I)‖ ≤
      x ^ (a + c) * K₀ * M * √(2 * π) := by
  have hx0 : 0 < x := by linarith
  have hle : T - Y ≤ T + Y := by linarith
  set g : ℝ → ℝ := fun y => x ^ (a + c) * K₀ * M * Real.exp (-((y - T) ^ 2 / 2))
  have hgi : Integrable g := (integrable_gauss_half T).const_mul _
  have hpt : ∀ᵐ y : ℝ, y ∈ Set.Ioc (T - Y) (T + Y) →
      ‖shiftedIntegrand Gt c T x ((a : ℂ) + y * I)‖ ≤ g y := by
    refine Eventually.of_forall fun y hy => ?_
    have hymem : y ∈ Set.uIcc (T - Y) (T + Y) := by
      rw [Set.uIcc_of_le hle]; exact ⟨hy.1.le, hy.2⟩
    rw [norm_shiftedIntegrand _ c T a y hx0]
    have hG := hbd _ (mem_box ⟨le_rfl, ha3⟩ hymem)
    simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero, add_zero,
      zero_add] at hG
    have hK := exp_sq_le_K₀ ha ha3
    calc x ^ (a + c) * Real.exp ((a - 5 / 6) ^ 2) * ‖Gt ((a : ℂ) + y * I)‖ *
          Real.exp (-((y - T) ^ 2))
        ≤ x ^ (a + c) * K₀ * (M * Real.exp ((y - T) ^ 2 / 2)) * Real.exp (-((y - T) ^ 2)) := by
          gcongr
          exact mul_nonneg (Real.rpow_nonneg hx0.le _) K₀_pos.le
      _ = x ^ (a + c) * K₀ * M * (Real.exp ((y - T) ^ 2 / 2) * Real.exp (-((y - T) ^ 2))) := by ring
      _ = g y := by simp only [g]; rw [exp_half_mul]
  refine (intervalIntegral.norm_integral_le_of_norm_le hle hpt hgi.intervalIntegrable).trans ?_
  have hg0 : 0 ≤ᵐ[volume] g := Eventually.of_forall fun y => by
    have := K₀_pos; simp only [g, Pi.zero_apply]; positivity
  rw [intervalIntegral.integral_of_le hle]
  refine (setIntegral_le_integral hgi hg0).trans (le_of_eq ?_)
  simp only [g]
  rw [integral_const_mul, integral_gauss_half]

end Level

/-- The window constant. -/
def bound (M δ : ℝ) : ℝ := (1 / (2 * π)) * K₀ * (M * √(2 * π) + 6 * M + (15 / δ) * √(2 * π))

/-- **One level: (i) and (ii) on the box give the window bound at `½ + ω`.** -/
theorem level_window (P : PhotonSignalTower) (k : ℕ) (c T ω : ℝ) (hω : 0 < ω) (hω1 : ω ≤ 1)
    {Y M : ℝ} (hY : 0 ≤ Y) (hYN : 5 * Real.log (P.N k) ≤ Y ^ 2) (hM : 0 ≤ M)
    (Gt : ℂ → ℂ) (hGt : DifferentiableOn ℂ Gt (box (1 / 2 + ω) T Y))
    (hGe : ∀ y : ℝ, Gt (((3 : ℝ) : ℂ) + y * I) = P.G k (((3 : ℝ) : ℂ) + y * I))
    (hbd : ∀ w ∈ box (1 / 2 + ω) T Y, ‖Gt w‖ ≤ M * Real.exp ((w.im - T) ^ 2 / 2)) :
    P.WindowBoundShift k c T ω (bound M P.δ) 1 := by
  intro x hx hxN
  set a := 1 / 2 + ω with ha_def
  have ha : 1 / 2 ≤ a := by linarith
  have ha3 : a ≤ 3 := by linarith
  have hx0 : 0 < x := by linarith
  -- the signal on `Re w = 3`
  have key : P.photonSignalShift k c T x = (1 / (2 * Real.pi) : ℂ) *
      ∫ y : ℝ, f P k c T x (((3 : ℝ) : ℂ) + y * I) :=
    line_rep_shift (P.G k) c T 3 x hx0
  -- split off the box
  set g3 : ℝ → ℂ := fun y => f P k c T x (((3 : ℝ) : ℂ) + y * I)
  have hint := integrable_line_three P k c T hx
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
  -- the middle of `Re w = 3` through `G̃`
  have hmidEq : (∫ y in (T - Y)..(T + Y), g3 y) =
      ∫ y in (T - Y)..(T + Y), shiftedIntegrand Gt c T x (((3 : ℝ) : ℂ) + y * I) := by
    congr 1; funext y; simp only [g3, f, shiftedIntegrand, hGe y]
  -- differentiability on the box, from (i)
  have hdiff : DifferentiableOn ℂ (shiftedIntegrand Gt c T x) (box a T Y) := by
    have hx0' : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx0.ne'
    have hA : Differentiable ℂ fun w : ℂ => (x : ℂ) ^ (w + (c : ℂ)) *
        Complex.exp ((w - 5 / 6 - I * T) ^ 2) := by
      refine Differentiable.mul ?_ (by fun_prop)
      exact Differentiable.const_cpow (by fun_prop) (Or.inl hx0')
    exact hA.differentiableOn.mul hGt
  -- the pieces
  have hmid := norm_middle_le _ hdiff
  have hL := norm_left (c := c) (T := T) Gt hx ha ha3 hY hM hbd
  have hH₁ := norm_edge (c := c) (T := T) (x := x) Gt hx ha ha3 hM hbd (y := T - Y) (Or.inl rfl)
  have hH₂ := norm_edge (c := c) (T := T) (x := x) Gt hx ha ha3 hM hbd (y := T + Y) (Or.inr rfl)
  have htail := norm_tail P k c T hx hY
  -- `x^{3+c} e^{−Y²/2} ≤ x^{a+c}` on the window
  have hdecay : x ^ (3 + c) * Real.exp (-(Y ^ 2 / 2)) ≤ x ^ (a + c) := by
    have hsplitx : x ^ (3 + c) = x ^ (a + c) * x ^ (3 - a) := by
      rw [← Real.rpow_add hx0]; ring_nf
    have hlog : Real.log x ≤ Real.log (P.N k) := Real.log_le_log hx0 hxN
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
  -- assemble
  rw [key, norm_mul]
  have hpi : ‖(1 / (2 * Real.pi) : ℂ)‖ = 1 / (2 * π) := by
    rw [norm_div, norm_one, norm_mul, Complex.norm_two, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le]
  rw [hpi]
  have htot : ‖∫ y : ℝ, g3 y‖ ≤ x ^ (a + c) * K₀ * (M * √(2 * π) + 6 * M + (15 / P.δ) * √(2 * π)) := by
    rw [hsplit, hmidEq]
    refine (norm_add_le _ _).trans ?_
    have hK := K₀_pos
    have hδ := P.δ_pos
    have hs : 0 ≤ √(2 * π) := Real.sqrt_nonneg _
    have e1 : x ^ (3 + c) * K₀ * M * Real.exp (-(Y ^ 2 / 2)) ≤ x ^ (a + c) * K₀ * M := by
      have := mul_le_mul_of_nonneg_right hdecay (mul_nonneg hK.le hM)
      nlinarith [this]
    have e2 : x ^ (3 + c) * K₀ * (15 / P.δ) * Real.exp (-(Y ^ 2 / 2)) * √(2 * π) ≤
        x ^ (a + c) * K₀ * (15 / P.δ) * √(2 * π) := by
      have h15 : 0 ≤ K₀ * (15 / P.δ) * √(2 * π) := by positivity
      have := mul_le_mul_of_nonneg_right hdecay h15
      nlinarith [this]
    calc ‖∫ y in (T - Y)..(T + Y), shiftedIntegrand Gt c T x (((3 : ℝ) : ℂ) + y * I)‖ +
          ‖∫ y : ℝ, (Set.Ioc (T - Y) (T + Y))ᶜ.indicator g3 y‖
        ≤ (x ^ (a + c) * K₀ * M * √(2 * π) +
            3 * (x ^ (3 + c) * K₀ * M * Real.exp (-(Y ^ 2 / 2))) +
            3 * (x ^ (3 + c) * K₀ * M * Real.exp (-(Y ^ 2 / 2)))) +
          x ^ (3 + c) * K₀ * (15 / P.δ) * Real.exp (-(Y ^ 2 / 2)) * √(2 * π) := by
          gcongr
          exact hmid.trans (by gcongr)
      _ ≤ (x ^ (a + c) * K₀ * M * √(2 * π) + 3 * (x ^ (a + c) * K₀ * M) +
            3 * (x ^ (a + c) * K₀ * M)) + x ^ (a + c) * K₀ * (15 / P.δ) * √(2 * π) := by
          gcongr
      _ = x ^ (a + c) * K₀ * (M * √(2 * π) + 6 * M + (15 / P.δ) * √(2 * π)) := by ring
  have hexp : x ^ (a + c) = x ^ ((1 / 2 : ℝ) + c + ω) := by rw [ha_def]; ring_nf
  calc 1 / (2 * π) * ‖∫ y : ℝ, g3 y‖
      ≤ 1 / (2 * π) * (x ^ (a + c) * K₀ * (M * √(2 * π) + 6 * M + (15 / P.δ) * √(2 * π))) :=
        mul_le_mul_of_nonneg_left htot (by positivity)
    _ = bound M P.δ * x ^ ((1 / 2 : ℝ) + c + ω) := by rw [bound, hexp]; ring

/-- The visible height at level `k`: `Y_k = √(5 log N_k)`. -/
def height (P : PhotonSignalTower) (k : ℕ) : ℝ := √(5 * Real.log (P.N k))

theorem height_sq (P : PhotonSignalTower) (k : ℕ) : 5 * Real.log (P.N k) ≤ height P k ^ 2 := by
  rw [height, Real.sq_sqrt (mul_nonneg (by norm_num) (Real.log_natCast_nonneg _))]

/-- **(i) and (ii) for every level give the photon wall.** For each `ω ∈ (0, 1]` and each level `k` there is a
`G̃_k`, analytic on the box `[½ + ω, 3] × [−Y_k, Y_k]` and equal to `E/R_k` on `Re w = 3`. That is (i): `R_k` has no zeros
in the box, and its pole at `s = 1` (the photon) is a zero of `G̃_k`. And `‖G̃_k(w)‖ ≤ M e^{(Im w)²/2}` there, with one
`M` for all `k`. That is (ii). -/
theorem photonWall_of_boxes (P : PhotonSignalTower) (c : ℝ)
    (hbox : ∀ ω : ℝ, 0 < ω → ω ≤ 1 → ∃ M : ℝ, 0 ≤ M ∧ ∀ k, ∃ Gt : ℂ → ℂ,
      DifferentiableOn ℂ Gt (box (1 / 2 + ω) 0 (height P k)) ∧
      (∀ y : ℝ, Gt (((3 : ℝ) : ℂ) + y * I) = P.G k (((3 : ℝ) : ℂ) + y * I)) ∧
      ∀ w ∈ box (1 / 2 + ω) 0 (height P k), ‖Gt w‖ ≤ M * Real.exp (w.im ^ 2 / 2)) :
    PhotonWall P c := by
  intro ω hω
  set ω' := min ω 1 with hω'
  have hω'0 : 0 < ω' := lt_min hω one_pos
  have hω'1 : ω' ≤ 1 := min_le_right _ _
  obtain ⟨M, hM, hMb⟩ := hbox ω' hω'0 hω'1
  refine ⟨bound M P.δ, 1, one_pos, fun k x hx hxN => ?_⟩
  obtain ⟨Gt, hGt, hGe, hGb⟩ := hMb k
  have hw := level_window P k c 0 ω' hω'0 hω'1 (Real.sqrt_nonneg _) (height_sq P k) hM
    Gt hGt hGe (fun w hw => by simpa using hGb w hw) x hx hxN
  refine hw.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hx (by linarith [min_le_left ω 1])) ?_)
  have := K₀_pos; have := P.δ_pos
  unfold bound; positivity

/-- **RH from (i) and (ii) on the photon levels**, through `RHTie` and OpenAI's chain. -/
theorem riemannHypothesis_of_boxes (P : PhotonSignalTower) (c : ℝ)
    (hbox : ∀ ω : ℝ, 0 < ω → ω ≤ 1 → ∃ M : ℝ, 0 ≤ M ∧ ∀ k, ∃ Gt : ℂ → ℂ,
      DifferentiableOn ℂ Gt (box (1 / 2 + ω) 0 (height P k)) ∧
      (∀ y : ℝ, Gt (((3 : ℝ) : ℂ) + y * I) = P.G k (((3 : ℝ) : ℂ) + y * I)) ∧
      ∀ w ∈ box (1 / 2 + ω) 0 (height P k), ‖Gt w‖ ≤ M * Real.exp (w.im ^ 2 / 2)) :
    RiemannHypothesis :=
  riemannHypothesis_of_photonWall P c (photonWall_of_boxes P c hbox)

end Bridge.PhotonWallBox

end

end OAI

#print axioms OAI.Bridge.PhotonWallBox.level_window
#print axioms OAI.Bridge.PhotonWallBox.photonWall_of_boxes
#print axioms OAI.Bridge.PhotonWallBox.riemannHypothesis_of_boxes
