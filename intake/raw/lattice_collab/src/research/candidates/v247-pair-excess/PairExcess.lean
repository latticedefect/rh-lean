import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
V247: the pair-excess kernel bound (V246 Lemma L1).

For real `δ`, `u ≠ 0`, `L > 0` with `|δ| * L ≤ 1`,
`|Re[k(δ,u,L) + k(-δ,u,L) - 2 k(0,u,L)]| ≤ 36 δ² L min(L², 1/u²)`,
where `k(δ,u,L) = (exp((δ+iu)L) - 1)/((δ+iu)² L)`.

This is a statement about the displayed kernel only. It is not an explicit
formula, not Theorem N and not a statement about zeta zeros.
-/

noncomputable section

open Complex

namespace DesertTargetAudit.V247

/-- The kernel `k δ u L = (exp((δ + i u) L) - 1) / ((δ + i u)² L)`, with explicit casts. -/
def pairKernel (δ u L : ℝ) : ℂ :=
  (Complex.exp (((δ : ℂ) + Complex.I * (u : ℂ)) * (L : ℂ)) - 1) /
    ((((δ : ℂ) + Complex.I * (u : ℂ)) ^ 2) * (L : ℂ))

/-- The normalized kernel `f w = (exp w - 1) / w²`. -/
def normKernel (w : ℂ) : ℂ := (Complex.exp w - 1) / w ^ 2

/-- First derivative of `normKernel` away from `0`. -/
def normKernel1 (w : ℂ) : ℂ := Complex.exp w / w ^ 2 - 2 * (Complex.exp w - 1) / w ^ 3

/-- Second derivative of `normKernel` away from `0`. -/
def normKernel2 (w : ℂ) : ℂ :=
  Complex.exp w * (1 / w ^ 2 - 4 / w ^ 3 + 6 / w ^ 4) - 6 / w ^ 4

/-- The entire part `F w = (exp w - 1 - w) / w² = f w - 1/w`. -/
def entirePart (w : ℂ) : ℂ := (Complex.exp w - 1 - w) / w ^ 2

/-- First derivative of `entirePart` away from `0`. -/
def entirePart1 (w : ℂ) : ℂ :=
  (Complex.exp w - 1) / w ^ 2 - 2 * (Complex.exp w - 1 - w) / w ^ 3

/-- Second derivative of `entirePart` away from `0`. -/
def entirePart2 (w : ℂ) : ℂ :=
  Complex.exp w / w ^ 2 - 4 * (Complex.exp w - 1) / w ^ 3 + 6 * (Complex.exp w - 1 - w) / w ^ 4

/-- The real-axis second difference of `g` along the horizontal line `Im = b`. -/
def secondDiff (g : ℂ → ℂ) (a b : ℝ) : ℂ :=
  g ((a : ℂ) + I * (b : ℂ)) + g (((-a : ℝ) : ℂ) + I * (b : ℂ)) - 2 * g (((0 : ℝ) : ℂ) + I * (b : ℂ))

/-! ### Complex derivatives -/

theorem hasDerivAt_sq' (w : ℂ) : HasDerivAt (fun w : ℂ => w ^ 2) (2 * w) w := by
  simpa using hasDerivAt_pow 2 w

theorem hasDerivAt_cube (w : ℂ) : HasDerivAt (fun w : ℂ => w ^ 3) (3 * w ^ 2) w := by
  simpa using hasDerivAt_pow 3 w

theorem hasDerivAt_normKernel {w : ℂ} (hw : w ≠ 0) :
    HasDerivAt normKernel (normKernel1 w) w := by
  have h1 : HasDerivAt (fun w => Complex.exp w - 1) (Complex.exp w) w :=
    (Complex.hasDerivAt_exp w).sub_const 1
  have := h1.div (hasDerivAt_sq' w) (pow_ne_zero 2 hw)
  convert this using 1
  unfold normKernel1
  field_simp

theorem hasDerivAt_normKernel1 {w : ℂ} (hw : w ≠ 0) :
    HasDerivAt normKernel1 (normKernel2 w) w := by
  have h1 : HasDerivAt (fun w => Complex.exp w - 1) (Complex.exp w) w :=
    (Complex.hasDerivAt_exp w).sub_const 1
  have hA := (Complex.hasDerivAt_exp w).div (hasDerivAt_sq' w) (pow_ne_zero 2 hw)
  have hB := (h1.const_mul 2).div (hasDerivAt_cube w) (pow_ne_zero 3 hw)
  have := hA.sub hB
  convert this using 1
  unfold normKernel2
  field_simp
  ring

theorem hasDerivAt_entirePart {w : ℂ} (hw : w ≠ 0) :
    HasDerivAt entirePart (entirePart1 w) w := by
  have h1 : HasDerivAt (fun w => Complex.exp w - 1 - w) (Complex.exp w - 1) w :=
    ((Complex.hasDerivAt_exp w).sub_const 1).sub (hasDerivAt_id w)
  have := h1.div (hasDerivAt_sq' w) (pow_ne_zero 2 hw)
  convert this using 1
  unfold entirePart1
  field_simp

theorem hasDerivAt_entirePart1 {w : ℂ} (hw : w ≠ 0) :
    HasDerivAt entirePart1 (entirePart2 w) w := by
  have h1 : HasDerivAt (fun w => Complex.exp w - 1) (Complex.exp w) w :=
    (Complex.hasDerivAt_exp w).sub_const 1
  have h2 : HasDerivAt (fun w => Complex.exp w - 1 - w) (Complex.exp w - 1) w :=
    ((Complex.hasDerivAt_exp w).sub_const 1).sub (hasDerivAt_id w)
  have hA := h1.div (hasDerivAt_sq' w) (pow_ne_zero 2 hw)
  have hB := (h2.const_mul 2).div (hasDerivAt_cube w) (pow_ne_zero 3 hw)
  have := hA.sub hB
  convert this using 1
  unfold entirePart2
  field_simp
  ring

/-! ### Real second differences -/

theorem line_ne_zero (x : ℝ) {b : ℝ} (hb : b ≠ 0) : (x : ℂ) + I * (b : ℂ) ≠ 0 := by
  intro h
  apply hb
  simpa using congrArg Complex.im h

theorem hasDerivAt_line {g g1 : ℂ → ℂ} (b : ℝ)
    (h : ∀ x : ℝ, HasDerivAt g (g1 ((x : ℂ) + I * (b : ℂ))) ((x : ℂ) + I * (b : ℂ)))
    (x : ℝ) :
    HasDerivAt (fun y : ℝ => g ((y : ℂ) + I * (b : ℂ))) (g1 ((x : ℂ) + I * (b : ℂ))) x :=
  (HasDerivAt.comp_add_const (x : ℂ) (I * (b : ℂ)) (h x)).comp_ofReal

/-- A sharp second-difference bound: `‖φ a + φ (-a) - 2 φ 0‖ ≤ M a²`
whenever `‖φ''‖ ≤ M` on `[-|a|, |a|]`. -/
theorem secondDiff_norm_le (φ φ' φ'' : ℝ → ℂ) (a M : ℝ)
    (h1 : ∀ x, HasDerivAt φ (φ' x) x) (h2 : ∀ x, HasDerivAt φ' (φ'' x) x)
    (hM : ∀ x, |x| ≤ |a| → ‖φ'' x‖ ≤ M) :
    ‖φ a + φ (-a) - 2 * φ 0‖ ≤ M * a ^ 2 := by
  have key : ∀ r, 0 ≤ r → r ≤ |a| → ‖φ r + φ (-r) - 2 * φ 0‖ ≤ M * r ^ 2 := by
    intro r hr hra
    set ψ : ℝ → ℂ := fun x => φ x + φ (-x) - 2 * φ 0 with hψdef
    set ψ' : ℝ → ℂ := fun x => φ' x - φ' (-x) with hψ'def
    have hψ : ∀ x, HasDerivAt ψ (ψ' x) x := by
      intro x
      have hneg : HasDerivAt (fun x => φ (-x)) (-(φ' (-x))) x := by
        have := (h1 (-x)).scomp x (hasDerivAt_neg x)
        simpa using this
      have := ((h1 x).add hneg).sub_const (2 * φ 0)
      simpa [ψ, ψ', sub_eq_add_neg] using this
    have hbound : ∀ x ∈ Set.Ico 0 r, ‖ψ' x‖ ≤ 2 * M * x := by
      intro x hx
      have hseg := norm_image_sub_le_of_norm_deriv_le_segment' (f := φ') (f' := φ'')
        (a := -x) (b := x) (C := M)
        (fun y _ => (h2 y).hasDerivWithinAt)
        (fun y hy => hM y (by
          rw [abs_le]
          constructor <;> linarith [hy.1, hy.2, hx.2])) x
        ⟨by linarith [hx.1], le_rfl⟩
      have : ‖ψ' x‖ = ‖φ' x - φ' (-x)‖ := rfl
      rw [this]
      linarith
    have hB : ∀ x, HasDerivAt (fun x : ℝ => M * x ^ 2) (2 * M * x) x := by
      intro x
      have := (hasDerivAt_pow 2 x).const_mul M
      convert this using 1
      simp
      ring
    have := image_norm_le_of_norm_deriv_right_le_deriv_boundary (f := ψ) (a := 0) (b := r)
      (f' := ψ') (fun x _ => (hψ x).continuousAt.continuousWithinAt)
      (fun x _ => (hψ x).hasDerivWithinAt) (B := fun x => M * x ^ 2)
      (B' := fun x => 2 * M * x) (by simp [ψ]; ring) hB hbound ⟨hr, le_rfl⟩
    simpa [ψ] using this
  rcases le_total 0 a with ha | ha
  · exact key a ha (le_of_eq (abs_of_nonneg ha).symm)
  · have := key (-a) (by linarith) (by rw [abs_of_nonpos ha])
    rw [neg_neg, add_comm (φ (-a))] at this
    simpa [neg_sq] using this

/-- The second difference of `g` along `Im = b`, bounded by its second derivative. -/
theorem secondDiff_norm_le_of_deriv {g g1 g2 : ℂ → ℂ} (a b M : ℝ) (hb : b ≠ 0)
    (hg : ∀ w : ℂ, w ≠ 0 → HasDerivAt g (g1 w) w)
    (hg1 : ∀ w : ℂ, w ≠ 0 → HasDerivAt g1 (g2 w) w)
    (hM : ∀ x : ℝ, |x| ≤ |a| → ‖g2 ((x : ℂ) + I * (b : ℂ))‖ ≤ M) :
    ‖secondDiff g a b‖ ≤ M * a ^ 2 := by
  have := secondDiff_norm_le (fun y : ℝ => g ((y : ℂ) + I * (b : ℂ)))
    (fun y : ℝ => g1 ((y : ℂ) + I * (b : ℂ))) (fun y : ℝ => g2 ((y : ℂ) + I * (b : ℂ))) a M
    (hasDerivAt_line b (fun x => hg _ (line_ne_zero x hb)))
    (hasDerivAt_line b (fun x => hg1 _ (line_ne_zero x hb))) hM
  simpa [secondDiff] using this

/-! ### Second-derivative bounds on the two regimes -/

/-- Large ordinate: `‖f''(x + i b)‖ ≤ 36 / b²` for `|x| ≤ 1 ≤ |b|` (here `11 e + 6 < 36`). -/
theorem normKernel2_norm_le {x b : ℝ} (hx : |x| ≤ 1) (hb : 1 ≤ |b|) :
    ‖normKernel2 ((x : ℂ) + I * (b : ℂ))‖ ≤ 36 / b ^ 2 := by
  set w : ℂ := (x : ℂ) + I * (b : ℂ) with hw
  have hre : w.re = x := by simp [w]
  have him : w.im = b := by simp [w]
  set r := ‖w‖ with hrdef
  have hbr : |b| ≤ r := by rw [← him]; exact Complex.abs_im_le_norm w
  have hr1 : 1 ≤ r := hb.trans hbr
  have hr0 : 0 < r := by linarith
  have hexp : ‖Complex.exp w‖ ≤ Real.exp 1 := by
    rw [Complex.norm_exp, hre]
    exact Real.exp_le_exp.mpr (le_of_abs_le hx)
  have he : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  have hsum : ‖1 / w ^ 2 - 4 / w ^ 3 + 6 / w ^ 4‖ ≤ 1 / r ^ 2 + 4 / r ^ 3 + 6 / r ^ 4 := by
    calc ‖1 / w ^ 2 - 4 / w ^ 3 + 6 / w ^ 4‖
        ≤ ‖1 / w ^ 2 - 4 / w ^ 3‖ + ‖6 / w ^ 4‖ := norm_add_le _ _
      _ ≤ ‖1 / w ^ 2‖ + ‖4 / w ^ 3‖ + ‖6 / w ^ 4‖ := by
          gcongr; exact norm_sub_le _ _
      _ = 1 / r ^ 2 + 4 / r ^ 3 + 6 / r ^ 4 := by
          simp only [norm_div, norm_pow, norm_one, r]
          norm_num
  have hmain : ‖normKernel2 w‖ ≤ Real.exp 1 * (1 / r ^ 2 + 4 / r ^ 3 + 6 / r ^ 4) + 6 / r ^ 4 := by
    unfold normKernel2
    calc ‖Complex.exp w * (1 / w ^ 2 - 4 / w ^ 3 + 6 / w ^ 4) - 6 / w ^ 4‖
        ≤ ‖Complex.exp w * (1 / w ^ 2 - 4 / w ^ 3 + 6 / w ^ 4)‖ + ‖6 / w ^ 4‖ := norm_sub_le _ _
      _ = ‖Complex.exp w‖ * ‖1 / w ^ 2 - 4 / w ^ 3 + 6 / w ^ 4‖ + 6 / r ^ 4 := by
          rw [norm_mul]
          simp only [norm_div, norm_pow, r]
          norm_num
      _ ≤ Real.exp 1 * (1 / r ^ 2 + 4 / r ^ 3 + 6 / r ^ 4) + 6 / r ^ 4 := by
          gcongr
  -- reduce to `s = 1/r² ≤ 1/b²` with `1/r³, 1/r⁴ ≤ s`
  have h3 : 1 / r ^ 3 ≤ 1 / r ^ 2 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ hr1 (by norm_num))
  have h4 : 1 / r ^ 4 ≤ 1 / r ^ 2 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ hr1 (by norm_num))
  have hb2 : b ^ 2 ≤ r ^ 2 := by
    rw [← sq_abs b]
    exact pow_le_pow_left₀ (abs_nonneg b) hbr 2
  have hb0 : 0 < b ^ 2 := by
    rw [← sq_abs b]; positivity
  have h2 : 1 / r ^ 2 ≤ 1 / b ^ 2 := one_div_le_one_div_of_le hb0 hb2
  have hs0 : 0 ≤ 1 / r ^ 2 := by positivity
  have hexp0 : 0 ≤ Real.exp 1 := (Real.exp_pos 1).le
  calc ‖normKernel2 w‖ ≤ Real.exp 1 * (1 / r ^ 2 + 4 / r ^ 3 + 6 / r ^ 4) + 6 / r ^ 4 := hmain
    _ ≤ Real.exp 1 * (11 * (1 / r ^ 2)) + 6 * (1 / r ^ 2) := by
        have : 1 / r ^ 2 + 4 / r ^ 3 + 6 / r ^ 4 ≤ 11 * (1 / r ^ 2) := by
          have e3 : 4 / r ^ 3 = 4 * (1 / r ^ 3) := by ring
          have e4 : 6 / r ^ 4 = 6 * (1 / r ^ 4) := by ring
          rw [e3, e4]; linarith
        have h6 : 6 / r ^ 4 ≤ 6 * (1 / r ^ 2) := by
          have e4 : 6 / r ^ 4 = 6 * (1 / r ^ 4) := by ring
          rw [e4]; linarith
        exact add_le_add (mul_le_mul_of_nonneg_left this hexp0) h6
    _ = (11 * Real.exp 1 + 6) * (1 / r ^ 2) := by ring
    _ ≤ 36 * (1 / b ^ 2) := by
        apply mul_le_mul (by linarith) h2 hs0 (by norm_num)
    _ = 36 / b ^ 2 := by ring

/-- The cubic Taylor polynomial of `exp`. -/
theorem exp_taylor_four (w : ℂ) :
    ∑ m ∈ Finset.range 4, w ^ m / (m.factorial : ℂ) = 1 + w + w ^ 2 / 2 + w ^ 3 / 6 := by
  simp [Finset.sum_range_succ, Nat.factorial]

/-- `F''` written with the fourth Taylor remainder of `exp`, which removes the
apparent singularity at `0`. -/
theorem entirePart2_eq {w : ℂ} (hw : w ≠ 0) :
    entirePart2 w = (Complex.exp w - (1 + w + w ^ 2 / 2 + w ^ 3 / 6)) * (w ^ 2 - 4 * w + 6) / w ^ 4
      + (w - 1) / 6 := by
  unfold entirePart2
  field_simp
  ring

/-- Small ordinate: `‖F''(x + i b)‖ ≤ 2` for `|x| ≤ 1`, `|b| ≤ 1`, `b ≠ 0`. -/
theorem entirePart2_norm_le {x b : ℝ} (hx : |x| ≤ 1) (hb : |b| ≤ 1) (hb0 : b ≠ 0) :
    ‖entirePart2 ((x : ℂ) + I * (b : ℂ))‖ ≤ 2 := by
  set w : ℂ := (x : ℂ) + I * (b : ℂ) with hw
  have hw0 : w ≠ 0 := line_ne_zero x hb0
  have hre : w.re = x := by simp [w]
  have him : w.im = b := by simp [w]
  set r := ‖w‖ with hrdef
  have hr0 : 0 < r := norm_pos_iff.mpr hw0
  have hr2 : r ≤ 2 := by
    have := Complex.norm_le_abs_re_add_abs_im w
    rw [hre, him] at this
    linarith
  have hE : ‖Complex.exp w - (1 + w + w ^ 2 / 2 + w ^ 3 / 6)‖ ≤ r ^ 4 / 12 := by
    have h := Complex.exp_bound' (x := w) (n := 4) (by
      show r / ((Nat.succ 4 : ℕ) : ℝ) ≤ 1 / 2
      norm_num
      linarith)
    rw [exp_taylor_four] at h
    have hf : ((Nat.factorial 4 : ℕ) : ℝ) = 24 := by norm_num [Nat.factorial]
    rw [hf] at h
    calc _ ≤ r ^ 4 / 24 * 2 := h
      _ = r ^ 4 / 12 := by ring
  have hP : ‖w ^ 2 - 4 * w + 6‖ ≤ r ^ 2 + 4 * r + 6 := by
    calc ‖w ^ 2 - 4 * w + 6‖ ≤ ‖w ^ 2 - 4 * w‖ + ‖(6 : ℂ)‖ := norm_add_le _ _
      _ ≤ ‖w ^ 2‖ + ‖4 * w‖ + ‖(6 : ℂ)‖ := by gcongr; exact norm_sub_le _ _
      _ = r ^ 2 + 4 * r + 6 := by
          simp only [norm_pow, norm_mul, r]
          norm_num
  have hQ : ‖(w - 1) / 6‖ ≤ (r + 1) / 6 := by
    rw [norm_div]
    have : ‖w - 1‖ ≤ r + 1 := by
      calc ‖w - 1‖ ≤ ‖w‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
        _ = r + 1 := by simp [r]
    have h6 : ‖(6 : ℂ)‖ = 6 := by norm_num
    rw [h6]
    gcongr
  rw [entirePart2_eq hw0]
  have hfirst : ‖(Complex.exp w - (1 + w + w ^ 2 / 2 + w ^ 3 / 6)) * (w ^ 2 - 4 * w + 6) / w ^ 4‖
      ≤ (r ^ 2 + 4 * r + 6) / 12 := by
    rw [norm_div, norm_mul, norm_pow]
    have hr4 : 0 < r ^ 4 := by positivity
    rw [div_le_iff₀ hr4]
    calc ‖Complex.exp w - (1 + w + w ^ 2 / 2 + w ^ 3 / 6)‖ * ‖w ^ 2 - 4 * w + 6‖
        ≤ (r ^ 4 / 12) * (r ^ 2 + 4 * r + 6) := by
          apply mul_le_mul hE hP (norm_nonneg _) (by positivity)
      _ = (r ^ 2 + 4 * r + 6) / 12 * r ^ 4 := by ring
  calc ‖(Complex.exp w - (1 + w + w ^ 2 / 2 + w ^ 3 / 6)) * (w ^ 2 - 4 * w + 6) / w ^ 4
        + (w - 1) / 6‖
      ≤ ‖(Complex.exp w - (1 + w + w ^ 2 / 2 + w ^ 3 / 6)) * (w ^ 2 - 4 * w + 6) / w ^ 4‖
        + ‖(w - 1) / 6‖ := norm_add_le _ _
    _ ≤ (r ^ 2 + 4 * r + 6) / 12 + (r + 1) / 6 := add_le_add hfirst hQ
    _ ≤ 2 := by nlinarith

/-! ### The normalized pair excess -/

/-- On a nonzero point, `f = F + 1/w`. -/
theorem normKernel_eq {w : ℂ} (hw : w ≠ 0) : normKernel w = entirePart w + 1 / w := by
  unfold normKernel entirePart
  field_simp
  ring

/-- The reciprocal parts have real second difference exactly `0`. -/
theorem reciprocal_secondDiff_re (a b : ℝ) : (secondDiff (fun w => 1 / w) a b).re = 0 := by
  simp [secondDiff, Complex.normSq_apply]
  ring

theorem secondDiff_normKernel_re {a b : ℝ} (hb : b ≠ 0) :
    (secondDiff normKernel a b).re = (secondDiff entirePart a b).re := by
  have hsplit : secondDiff normKernel a b =
      secondDiff entirePart a b + secondDiff (fun w => 1 / w) a b := by
    unfold secondDiff
    rw [normKernel_eq (line_ne_zero a hb), normKernel_eq (line_ne_zero (-a) hb),
      normKernel_eq (line_ne_zero 0 hb)]
    ring
  rw [hsplit, Complex.add_re, reciprocal_secondDiff_re, add_zero]

/-- Normalized form of Lemma L1: with `a = δ L`, `b = u L`,
`|Re[f(a+ib) + f(-a+ib) - 2 f(ib)]| ≤ 36 a² min(1, 1/b²)`. -/
theorem normPairExcess_re_le (a b : ℝ) (ha : |a| ≤ 1) (hb : b ≠ 0) :
    |(secondDiff normKernel a b).re| ≤ 36 * a ^ 2 * min 1 (1 / b ^ 2) := by
  have hb0 : 0 < b ^ 2 := by positivity
  by_cases hb1 : 1 ≤ |b|
  · have hb2 : 1 ≤ b ^ 2 := by
      rw [← sq_abs b]; nlinarith
    have hmin : min 1 (1 / b ^ 2) = 1 / b ^ 2 := by
      apply min_eq_right
      rw [div_le_one hb0]; exact hb2
    have hnorm := secondDiff_norm_le_of_deriv (g := normKernel) (g1 := normKernel1)
      (g2 := normKernel2) a b (36 / b ^ 2) hb (fun w hw => hasDerivAt_normKernel hw)
      (fun w hw => hasDerivAt_normKernel1 hw)
      (fun x hx => normKernel2_norm_le (hx.trans ha) hb1)
    rw [hmin]
    calc |(secondDiff normKernel a b).re| ≤ ‖secondDiff normKernel a b‖ := Complex.abs_re_le_norm _
      _ ≤ 36 / b ^ 2 * a ^ 2 := hnorm
      _ = 36 * a ^ 2 * (1 / b ^ 2) := by ring
  · have hb1' : |b| ≤ 1 := (lt_of_not_ge hb1).le
    have hmin : min 1 (1 / b ^ 2) = 1 := by
      apply min_eq_left
      rw [le_div_iff₀ hb0, one_mul]
      rw [← sq_abs b]
      nlinarith [abs_nonneg b]
    have hnorm := secondDiff_norm_le_of_deriv (g := entirePart) (g1 := entirePart1)
      (g2 := entirePart2) a b 2 hb (fun w hw => hasDerivAt_entirePart hw)
      (fun w hw => hasDerivAt_entirePart1 hw)
      (fun x hx => entirePart2_norm_le (hx.trans ha) hb1' hb)
    rw [hmin, secondDiff_normKernel_re hb]
    calc |(secondDiff entirePart a b).re| ≤ ‖secondDiff entirePart a b‖ := Complex.abs_re_le_norm _
      _ ≤ 2 * a ^ 2 := hnorm
      _ ≤ 36 * a ^ 2 * 1 := by nlinarith [sq_nonneg a]

/-! ### Back to the kernel `k` -/

theorem pairKernel_eq (x u L : ℝ) (hu : u ≠ 0) (hL : L ≠ 0) :
    pairKernel x u L = (L : ℂ) * normKernel (((x * L : ℝ) : ℂ) + I * ((u * L : ℝ) : ℂ)) := by
  have hz : (x : ℂ) + I * (u : ℂ) ≠ 0 := line_ne_zero x hu
  have hL' : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL
  have hsc : ((x * L : ℝ) : ℂ) + I * ((u * L : ℝ) : ℂ) = ((x : ℂ) + I * (u : ℂ)) * (L : ℂ) := by
    push_cast; ring
  rw [hsc]
  unfold pairKernel normKernel
  field_simp

theorem pairKernel_secondDiff (δ u L : ℝ) (hu : u ≠ 0) (hL : L ≠ 0) :
    pairKernel δ u L + pairKernel (-δ) u L - 2 * pairKernel 0 u L =
      (L : ℂ) * secondDiff normKernel (δ * L) (u * L) := by
  rw [pairKernel_eq δ u L hu hL, pairKernel_eq (-δ) u L hu hL, pairKernel_eq 0 u L hu hL]
  unfold secondDiff
  rw [show (-δ) * L = -(δ * L) by ring, zero_mul]
  ring

/-- **V246 Lemma L1 (pair excess).** For real `δ`, `u ≠ 0` and `L > 0` with `|δ| L ≤ 1`,
`|Re[k(δ,u,L) + k(-δ,u,L) - 2 k(0,u,L)]| ≤ 36 δ² L min(L², 1/u²)`. -/
theorem pairExcess_re_le (δ u L : ℝ) (hL : 0 < L) (hδ : |δ| * L ≤ 1) (hu : u ≠ 0) :
    |(pairKernel δ u L + pairKernel (-δ) u L - 2 * pairKernel 0 u L).re|
      ≤ 36 * δ ^ 2 * L * min (L ^ 2) (1 / u ^ 2) := by
  have hL0 : L ≠ 0 := hL.ne'
  rw [pairKernel_secondDiff δ u L hu hL0, Complex.re_ofReal_mul, abs_mul, abs_of_pos hL]
  have ha : |δ * L| ≤ 1 := by rw [abs_mul, abs_of_pos hL]; exact hδ
  have hb : u * L ≠ 0 := mul_ne_zero hu hL0
  have hnorm := normPairExcess_re_le (δ * L) (u * L) ha hb
  have hmin : L ^ 2 * min 1 (1 / (u * L) ^ 2) = min (L ^ 2) (1 / u ^ 2) := by
    rw [mul_min_of_nonneg _ _ (sq_nonneg L)]
    congr 1
    · ring
    · field_simp
  calc L * |(secondDiff normKernel (δ * L) (u * L)).re|
      ≤ L * (36 * (δ * L) ^ 2 * min 1 (1 / (u * L) ^ 2)) :=
        mul_le_mul_of_nonneg_left hnorm hL.le
    _ = 36 * δ ^ 2 * L * (L ^ 2 * min 1 (1 / (u * L) ^ 2)) := by ring
    _ = 36 * δ ^ 2 * L * min (L ^ 2) (1 / u ^ 2) := by rw [hmin]

end DesertTargetAudit.V247
