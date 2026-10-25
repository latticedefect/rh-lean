import OAI.Bridge.CMLevels

/-!
# Complex time: un-hiding the zeros in OpenAI's signal (2026-10-20)

OpenAI's amplitude is `exp((s − 5/6)²) · H(s) · 1/L(η, s)`. On the line `s = σ + it`, a zero at height
`γ` enters the signal with weight about `e^{−γ²}`: the Gaussian centred at `5/6` hides it. Moving the
centre to `5/6 + iT` un-hides the zeros near height `T`. Numerically (`TIGHTEN_RESULTS.md`), the tower's
shifted signal then has growth exponent tending to `½`. Its bound at `½` is flat across levels
(`N^{0.007}`), and every tighter bound grows.

* `amplitude_eulerShift`: **the shift is an Euler factor.** Because
  `(s − 5/6 − iT)² = (s − 5/6)² − 2iT(s − 5/6) − T²`, the shifted amplitude is OpenAI's own `amplitude`
  with `H_T(s) = exp(−2iT(s − 5/6) − T²)`. So `shiftedSignal η c T = signal η H_T c`, in OpenAI's own
  variable, and `shiftedSignal_zero` gives OpenAI's signal at `T = 0`.
* `shiftedSignal_translate`: **complex time.** The shifted signal is `x^{iT}` times the signal of
  `1/L(η, s + iT)`. The shift by `iT` is a translation of the vertical contour.
* `levelSignalShift`, `WindowBoundShift`: the finite-level versions. `riemannHypothesis_of_shifted_levels`:
  shifted window bounds at the levels give RH. The `T = 0` case is `CMLevels.riemannHypothesis_of_levels`.
  The `T ≠ 0` cases are the ones where the bound is visible in computation.
-/

namespace OAI

noncomputable section
open Filter Topology Complex MeasureTheory
open scoped Real

namespace Bridge.CMShift
open SevenEighths SevenEighths.HeckeFamily SevenEighths.HeckeSignal Bridge.CMWindow Bridge.CMTower
open Bridge.CMLevels

/-- **The complex-time shift as an Euler factor:** `H_T(s) = exp(−2iT(s − 5/6) − T²)`. -/
def eulerShift (T : ℝ) (s : ℂ) : ℂ := Complex.exp (-2 * I * T * (s - 5 / 6) - (T : ℂ) ^ 2)

theorem eulerShift_zero : eulerShift 0 = fun _ => (1 : ℂ) := by
  funext s; simp [eulerShift]

/-- **The shifted amplitude is OpenAI's amplitude with `H = H_T`.** -/
theorem amplitude_eulerShift (η : Character) (T : ℝ) (s : ℂ) :
    amplitude η (eulerShift T) s =
      Complex.exp ((s - 5 / 6 - I * T) ^ 2) * HeckeReciprocal.reciprocal η s := by
  unfold amplitude quotient eulerShift
  rw [← mul_assoc, ← Complex.exp_add]
  congr 2
  have hI : I ^ 2 = -1 := Complex.I_sq
  linear_combination (-(T : ℂ) ^ 2) * hI

/-- OpenAI's signal with the Gaussian centred at `5/6 + iT`. -/
def shiftedSignal (η : Character) (c T : ℝ) : ℝ → ℂ := signal η (eulerShift T) c

theorem shiftedSignal_zero (η : Character) (c : ℝ) :
    shiftedSignal η c 0 = signal η (fun _ => (1 : ℂ)) c := by
  rw [shiftedSignal, eulerShift_zero]

/-- The signal of `s ↦ R(s)` with OpenAI's Gaussian, for any `R`. -/
def signalOf (R : ℂ → ℂ) (c x : ℝ) : ℂ :=
  (x : ℂ) ^ (c : ℂ) * mellinInv (-2) (fun s => Complex.exp ((-s - 5 / 6) ^ 2) * R (-s)) x

/-- **Complex time.** The shifted signal is `x^{iT}` times the signal of `1/L(η, s + iT)`. -/
theorem shiftedSignal_translate (η : Character) (c T : ℝ) {x : ℝ} (hx : 0 < x) :
    shiftedSignal η c T x =
      (x : ℂ) ^ (I * T) * signalOf (fun w => HeckeReciprocal.reciprocal η (w + I * T)) c x := by
  have hx0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  set R := HeckeReciprocal.reciprocal η with hR
  -- the shifted integrand on Re w = 2
  set F : ℝ → ℂ := fun y => (x : ℂ) ^ (-(((-2 : ℝ) : ℂ) + (y : ℂ) * I)) •
      (Complex.exp ((-(((-2 : ℝ) : ℂ) + (y : ℂ) * I) - 5 / 6 - I * T) ^ 2) *
        R (-(((-2 : ℝ) : ℂ) + (y : ℂ) * I))) with hF
  have hinv : (x : ℂ) ^ (-(I * T)) * (x : ℂ) ^ (I * T) = 1 := by
    rw [← Complex.cpow_add _ _ hx0]; simp
  -- translating the contour by `T` turns the unshifted integrand at `w + iT` into `F`
  have hpt : ∀ y : ℝ, (x : ℂ) ^ (-(((-2 : ℝ) : ℂ) + (y : ℂ) * I)) •
      (Complex.exp ((-(((-2 : ℝ) : ℂ) + (y : ℂ) * I) - 5 / 6) ^ 2) *
        R (-(((-2 : ℝ) : ℂ) + (y : ℂ) * I) + I * T)) = (x : ℂ) ^ (-(I * T)) * F (y - T) := by
    intro y
    have e1 : -(((-2 : ℝ) : ℂ) + (((y - T : ℝ)) : ℂ) * I) =
        -(((-2 : ℝ) : ℂ) + (y : ℂ) * I) + I * T := by push_cast; ring
    have e3 : -(((-2 : ℝ) : ℂ) + (y : ℂ) * I) + I * T - 5 / 6 - I * T =
        -(((-2 : ℝ) : ℂ) + (y : ℂ) * I) - 5 / 6 := by ring
    simp only [hF, smul_eq_mul]
    rw [e1, e3, Complex.cpow_add _ _ hx0]
    calc _ = ((x : ℂ) ^ (-(I * T)) * (x : ℂ) ^ (I * T)) *
          ((x : ℂ) ^ (-(((-2 : ℝ) : ℂ) + (y : ℂ) * I)) *
            (Complex.exp ((-(((-2 : ℝ) : ℂ) + (y : ℂ) * I) - 5 / 6) ^ 2) *
              R (-(((-2 : ℝ) : ℂ) + (y : ℂ) * I) + I * T))) := by rw [hinv, one_mul]
      _ = _ := by ring
  have hint : (∫ y : ℝ, (x : ℂ) ^ (-(((-2 : ℝ) : ℂ) + (y : ℂ) * I)) •
      (Complex.exp ((-(((-2 : ℝ) : ℂ) + (y : ℂ) * I) - 5 / 6) ^ 2) *
        R (-(((-2 : ℝ) : ℂ) + (y : ℂ) * I) + I * T))) = (x : ℂ) ^ (-(I * T)) * ∫ y : ℝ, F y := by
    rw [show (fun y : ℝ => (x : ℂ) ^ (-(((-2 : ℝ) : ℂ) + (y : ℂ) * I)) •
        (Complex.exp ((-(((-2 : ℝ) : ℂ) + (y : ℂ) * I) - 5 / 6) ^ 2) *
          R (-(((-2 : ℝ) : ℂ) + (y : ℂ) * I) + I * T))) = fun y => (x : ℂ) ^ (-(I * T)) * F (y - T)
        from funext hpt, integral_const_mul, integral_sub_right_eq_self]
  unfold shiftedSignal signal signalOf mellinInv
  simp only [amplitude_eulerShift]
  rw [hint]
  simp only [hF, Complex.real_smul]
  calc _ = ((x : ℂ) ^ (-(I * T)) * (x : ℂ) ^ (I * T)) * ((x : ℂ) ^ (c : ℂ) *
        (((1 / (2 * Real.pi) : ℝ) : ℂ) * ∫ y : ℝ, (x : ℂ) ^ (-(((-2 : ℝ) : ℂ) + (y : ℂ) * I)) •
          (Complex.exp ((-(((-2 : ℝ) : ℂ) + (y : ℂ) * I) - 5 / 6 - I * T) ^ 2) *
            R (-(((-2 : ℝ) : ℂ) + (y : ℂ) * I))))) := by rw [hinv, one_mul]
    _ = _ := by ring

/-! ## The finite levels, shifted -/

variable {η : Character}

/-- The level's own signal with the Gaussian centred at `5/6 + iT`. -/
def levelSignalShift (L : LevelOf η) (σ₀ c T x : ℝ) : ℂ :=
  (x : ℂ) ^ (c : ℂ) * mellinInv (-σ₀)
    (fun s => Complex.exp ((-s - 5 / 6 - I * T) ^ 2) * (L.c⁻¹ * LSeries L.coeff (-s))⁻¹) x

theorem levelSignalShift_zero (L : LevelOf η) (σ₀ c x : ℝ) :
    levelSignalShift L σ₀ c 0 x = levelSignal L σ₀ c x := by
  simp [levelSignalShift, levelSignal]

/-- **The shifted finite-level target:** the level's shifted signal is `O(x^{½+c+ω})` on its window. -/
def WindowBoundShift (L : LevelOf η) (σ₀ c T ω B X : ℝ) : Prop :=
  ∀ x : ℝ, X ≤ x → x ≤ L.N → ‖levelSignalShift L σ₀ c T x‖ ≤ B * x ^ ((1 / 2 : ℝ) + c + ω)

/-! ### Helpers for `levelSignalShift_tendsto` -/

section ShiftHelpers

open MeasureTheory SevenEighths.Continuation

/-- The contour integrand with the Gaussian centred at `5/6 + iT`. -/
def shiftedIntegrand (G : ℂ → ℂ) (c T Z : ℝ) (s : ℂ) : ℂ :=
  (Z : ℂ) ^ (s + (c : ℂ)) * Complex.exp ((s - 5 / 6 - I * T) ^ 2) * G s

theorem norm_shiftedIntegrand (G : ℂ → ℂ) (c T x y : ℝ) {Z : ℝ} (hZ : 0 < Z) :
    ‖shiftedIntegrand G c T Z ((x : ℂ) + y * I)‖ =
      Z ^ (x + c) * Real.exp ((x - 5 / 6) ^ 2) * ‖G ((x : ℂ) + y * I)‖ *
        Real.exp (-((y - T) ^ 2)) := by
  unfold shiftedIntegrand
  rw [norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hZ, Complex.norm_exp]
  have hre : ((((x : ℂ) + y * I) - 5 / 6 - I * T) ^ 2).re = (x - 5 / 6) ^ 2 - (y - T) ^ 2 := by
    simp [pow_two]
  rw [hre, Real.exp_sub]
  simp only [add_re, ofReal_re, mul_re, ofReal_im, I_re, mul_zero, zero_mul, sub_self,
    add_zero, Real.exp_neg]
  ring

/-- A vertical-line representation of `x^c · mellinInv (-σ) (Gaussian_T · G)`. -/
theorem line_rep_shift (G : ℂ → ℂ) (c T σ x : ℝ) (hx : 0 < x) :
    (x : ℂ) ^ (c : ℂ) *
        mellinInv (-σ) (fun s => Complex.exp ((-s - 5 / 6 - I * T) ^ 2) * G (-s)) x =
      (1 / (2 * Real.pi) : ℂ) *
        ∫ y : ℝ, shiftedIntegrand G c T x ((σ : ℂ) + y * Complex.I) := by
  unfold mellinInv
  simp only [smul_eq_mul, Complex.real_smul, Complex.ofReal_div, Complex.ofReal_mul,
    Complex.ofReal_ofNat, Complex.ofReal_one]
  rw [mul_left_comm, ← integral_const_mul]
  congr 1
  rw [← integral_neg_eq_self]
  apply integral_congr_ae
  filter_upwards [] with y
  unfold shiftedIntegrand
  have he : -(((-σ : ℝ) : ℂ) + (-y : ℝ) * Complex.I) = (σ : ℂ) + y * Complex.I := by
    push_cast; ring
  rw [he, ← mul_assoc, ← Complex.cpow_add]
  · ring_nf
  · exact Complex.ofReal_ne_zero.mpr hx.ne'

/-- Contour shift with a Gaussian centred at height `T`. -/
theorem vertical_integral_eq_of_shifted_gaussian_bound (F : ℂ → ℂ) {a b C T : ℝ} (hab : a ≤ b)
    (hhol : DifferentiableOn ℂ F {s : ℂ | a ≤ s.re ∧ s.re ≤ b})
    (hbound : ∀ x ∈ Set.Icc a b, ∀ y : ℝ,
      ‖F ((x : ℂ) + y * I)‖ ≤ C * Real.exp (-((y - T) ^ 2))) :
    (∫ y : ℝ, F ((a : ℂ) + y * I)) = ∫ y : ℝ, F ((b : ℂ) + y * I) := by
  have hpt : ∀ u : ℝ, ∀ y : ℝ, (fun s : ℂ => F (s + (T : ℂ) * I)) ((u : ℂ) + y * I) =
      F ((u : ℂ) + ((y + T : ℝ) : ℂ) * I) := by
    intro u y; simp only; congr 1; push_cast; ring
  have h := vertical_integral_eq_of_gaussian_bound (fun s : ℂ => F (s + (T : ℂ) * I))
    (a := a) (b := b) (C := C) hab ?_ ?_
  · have e : ∀ u : ℝ, (∫ y : ℝ, (fun s : ℂ => F (s + (T : ℂ) * I)) ((u : ℂ) + y * I)) =
        ∫ y : ℝ, F ((u : ℂ) + y * I) := by
      intro u
      simp_rw [hpt u]
      exact integral_add_right_eq_self (fun y : ℝ => F ((u : ℂ) + y * I)) T
    rwa [e, e] at h
  · refine hhol.comp ((differentiable_id.add_const _).differentiableOn) ?_
    intro z hz
    simpa using hz
  · intro x hx y
    have e : (x : ℂ) + y * I + (T : ℂ) * I = (x : ℂ) + ((y + T : ℝ) : ℂ) * I := by
      push_cast; ring
    show ‖F ((x : ℂ) + y * I + (T : ℂ) * I)‖ ≤ _
    rw [e]
    simpa using hbound x hx (y + T)

/-- **OpenAI's shifted signal on the line `Re w = B ≥ 2`**, for every `x > 0`. -/
theorem shiftedSignal_eq_line (η : Character) (c T B : ℝ) (hB : 2 ≤ B) {x : ℝ} (hx : 0 < x) :
    shiftedSignal η c T x = (1 / (2 * Real.pi) : ℂ) *
      ∫ y : ℝ, shiftedIntegrand (HeckeReciprocal.reciprocal η) c T x ((B : ℂ) + y * I) := by
  have h2 : shiftedSignal η c T x = (1 / (2 * Real.pi) : ℂ) *
      ∫ y : ℝ, shiftedIntegrand (HeckeReciprocal.reciprocal η) c T x (((2 : ℝ) : ℂ) + y * I) := by
    unfold shiftedSignal signal
    simp only [amplitude_eulerShift]
    exact line_rep_shift (HeckeReciprocal.reciprocal η) c T 2 x hx
  rw [h2]
  congr 1
  apply vertical_integral_eq_of_shifted_gaussian_bound (T := T)
    (C := max (x ^ (2 + c)) (x ^ (B + c)) * Real.exp ((B - 5 / 6) ^ 2) *
      HeckeReciprocalBound.bound 2) _ hB
  · intro z hz
    have hz1 : 1 < z.re := by linarith [hz.1]
    have hd : DifferentiableAt ℂ (HeckeReciprocal.reciprocal η) z :=
      HeckeReciprocal.reciprocal_differentiableAt η (lt_of_le_of_lt HeckeZeroSupremum.beta_le_one hz1)
    unfold shiftedIntegrand
    apply DifferentiableAt.differentiableWithinAt
    refine DifferentiableAt.mul (DifferentiableAt.mul ?_ ?_) hd
    · exact ((differentiable_id.add_const (c : ℂ)).const_cpow
        (Or.inl (Complex.ofReal_ne_zero.mpr hx.ne'))).differentiableAt
    · exact (((differentiable_id.sub_const (5 / 6 : ℂ)).sub_const (I * (T : ℂ))).pow 2).cexp.differentiableAt
  · intro a ha y
    rw [norm_shiftedIntegrand _ _ _ _ _ hx]
    have hxpow : x ^ (a + c) ≤ max (x ^ (2 + c)) (x ^ (B + c)) := by
      rcases le_total x 1 with h | h
      · exact le_max_of_le_left (Real.rpow_le_rpow_of_exponent_ge hx h (by linarith [ha.1]))
      · exact le_max_of_le_right (Real.rpow_le_rpow_of_exponent_le h (by linarith [ha.2]))
    have hexp : Real.exp ((a - 5 / 6) ^ 2) ≤ Real.exp ((B - 5 / 6) ^ 2) := by
      apply Real.exp_le_exp.mpr
      nlinarith [ha.1, ha.2]
    have hrec := HeckeReciprocalBound.reciprocal_norm_le η (σ := 2) (by norm_num)
      (s := (a : ℂ) + y * I) (by simpa using ha.1)
    apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
    apply mul_le_mul _ hrec (norm_nonneg _)
      (mul_nonneg (le_trans (Real.rpow_nonneg hx.le _) (le_max_left _ _)) (Real.exp_pos _).le)
    exact mul_le_mul hxpow hexp (Real.exp_pos _).le
      (le_trans (Real.rpow_nonneg hx.le _) (le_max_left _ _))

/-- **The tower's shifted contour integrals converge** (dominated convergence in `Im w`). -/
theorem tower_integral_tendsto (T : Tower η) {σ₀ : ℝ} (hσ : T.κ + 1 < σ₀) (h2 : 2 ≤ σ₀)
    (c t : ℝ) {x : ℝ} (hx : 0 < x) :
    Tendsto (fun k => ∫ y : ℝ, shiftedIntegrand (fun s => (T.c⁻¹ * LSeries (T.S k) s)⁻¹) c t x
        ((σ₀ : ℂ) + y * I)) atTop
      (𝓝 (∫ y : ℝ, shiftedIntegrand (HeckeReciprocal.reciprocal η) c t x ((σ₀ : ℂ) + y * I))) := by
  have hx0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  obtain ⟨M, hM⟩ := inverse_bound T hσ h2
  refine tendsto_integral_filter_of_dominated_convergence
    (fun y : ℝ => (x ^ (σ₀ + c) * Real.exp ((σ₀ - 5 / 6) ^ 2) * M) * Real.exp (-((y - t) ^ 2)))
    ?_ ?_ ?_ ?_
  · refine Eventually.of_forall (fun k => ?_)
    have hab : LSeries.abscissaOfAbsConv (T.S k) ≤ ((T.κ + 1 : ℝ) : EReal) :=
      LSeries.abscissaOfAbsConv_le_of_le_const_mul_rpow ⟨T.C, fun n _ => T.bound k n⟩
    have hcont : Continuous (fun y : ℝ => LSeries (T.S k) ((σ₀ : ℂ) + y * I)) := by
      rw [continuous_iff_continuousAt]
      intro y
      have hlt : LSeries.abscissaOfAbsConv (T.S k) < (((σ₀ : ℂ) + y * I).re : EReal) := by
        refine lt_of_le_of_lt hab (EReal.coe_lt_coe_iff.mpr ?_)
        simpa using hσ
      have hd : DifferentiableAt ℂ (LSeries (T.S k)) ((σ₀ : ℂ) + y * I) :=
        (LSeries_hasDerivAt hlt).differentiableAt
      exact hd.continuousAt.comp (f := fun v : ℝ => (σ₀ : ℂ) + v * I)
        (by fun_prop : Continuous (fun v : ℝ => (σ₀ : ℂ) + v * I)).continuousAt
    have hm : Measurable (fun y : ℝ => (T.c⁻¹ * LSeries (T.S k) ((σ₀ : ℂ) + y * I))⁻¹) :=
      (continuous_const.mul hcont).measurable.inv
    have hA : Continuous (fun y : ℝ => (x : ℂ) ^ (((σ₀ : ℂ) + y * I) + (c : ℂ)) *
        Complex.exp ((((σ₀ : ℂ) + y * I) - 5 / 6 - I * t) ^ 2)) := by
      refine Continuous.mul ?_ (by fun_prop)
      exact Continuous.const_cpow (by fun_prop) (Or.inl hx0)
    exact (hA.measurable.mul hm).aestronglyMeasurable
  · filter_upwards [hM] with k hk
    refine Eventually.of_forall (fun y => ?_)
    rw [norm_shiftedIntegrand _ _ _ _ _ hx]
    have hk' := hk ((σ₀ : ℂ) + y * I) (by simp)
    have e1 : 0 ≤ x ^ (σ₀ + c) * Real.exp ((σ₀ - 5 / 6) ^ 2) :=
      mul_nonneg (Real.rpow_nonneg hx.le _) (Real.exp_pos _).le
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hk' e1)
      (Real.exp_pos _).le
  · have hg : Integrable (fun y : ℝ => (x ^ (σ₀ + c) * Real.exp ((σ₀ - 5 / 6) ^ 2) * M) *
        Real.exp (-((y - t) ^ 2))) := by
      have h0 : Integrable (fun y : ℝ => Real.exp (-(y ^ 2))) := by
        simpa using integrable_exp_neg_mul_sq (b := 1) (by norm_num)
      exact (h0.comp_sub_right t).const_mul _
    exact hg
  · refine Eventually.of_forall (fun y => ?_)
    have h := (inverse_tendsto T (s := (σ₀ : ℂ) + y * I) (by simpa using hσ)
      (by simpa using (by linarith : 1 < σ₀))).const_mul
      ((x : ℂ) ^ (((σ₀ : ℂ) + y * I) + (c : ℂ)) *
        Complex.exp ((((σ₀ : ℂ) + y * I) - 5 / 6 - I * t) ^ 2))
    simpa [shiftedIntegrand] using h

end ShiftHelpers

/-- **Open: the levels' shifted signals converge to OpenAI's shifted signal**, at every complex time `T`.
The `T = 0` case is `CMLevels.towerSignal_eq_levelSignal` together with `CMTower.towerSignal_tendsto`. -/
theorem levelSignalShift_tendsto (levels : ℕ → LevelOf η) (hc : ∀ k, (levels k).c = 6)
    (hN : Tendsto (fun k => (levels k).N) atTop atTop) (c T : ℝ) {x : ℝ} (hx : 0 < x) :
    Tendsto (fun k => levelSignalShift (levels k) 3 c T x) atTop (𝓝 (shiftedSignal η c T x)) := by
  have hσ : (towerOfLevels levels 6 (by norm_num) hc hN).κ + 1 < (3 : ℝ) := by
    show (3 / 2 : ℝ) + 1 < 3; norm_num
  have key : ∀ k, levelSignalShift (levels k) 3 c T x = (1 / (2 * Real.pi) : ℂ) *
      ∫ y : ℝ, shiftedIntegrand
        (fun s => ((towerOfLevels levels 6 (by norm_num) hc hN).c⁻¹ *
          LSeries ((towerOfLevels levels 6 (by norm_num) hc hN).S k) s)⁻¹) c T x
        (((3 : ℝ) : ℂ) + y * I) := by
    intro k
    have h := line_rep_shift (fun s => ((towerOfLevels levels 6 (by norm_num) hc hN).c⁻¹ *
      LSeries ((towerOfLevels levels 6 (by norm_num) hc hN).S k) s)⁻¹) c T 3 x hx
    unfold levelSignalShift
    rw [hc k]
    exact h
  rw [shiftedSignal_eq_line η c T 3 (by norm_num) hx]
  exact ((tower_integral_tendsto (towerOfLevels levels 6 (by norm_num) hc hN) hσ (by norm_num)
    c T hx).const_mul _).congr (fun k => (key k).symm)

theorem windowBoundShift_zero {L : LevelOf η} {σ₀ c ω B X : ℝ} (h : WindowBoundShift L σ₀ c 0 ω B X) :
    WindowBound L σ₀ c ω B X := fun x hx hxN => by
  simpa only [levelSignalShift_zero] using h x hx hxN

/-- **RH from the shifted finite levels.** -/
theorem riemannHypothesis_of_shifted_levels (c : ℝ)
    (levels : ∀ η : Character, FiniteFourier.IsPrimitiveOnIdeals η.residue → ℕ → LevelOf η)
    (hc : ∀ η hp k, (levels η hp k).c = 6)
    (hN : ∀ η hp, Tendsto (fun k => (levels η hp k).N) atTop atTop)
    (hwin : ∀ η hp, ∀ T : ℝ, ∀ ω : ℝ, 0 < ω → ∃ B X : ℝ, 0 < X ∧
      ∀ k, WindowBoundShift (levels η hp k) 3 c T ω B X) :
    RiemannHypothesis :=
  riemannHypothesis_of_levels c levels hc hN fun η hp ω hω => by
    obtain ⟨B, X, hX, h⟩ := hwin η hp 0 ω hω
    exact ⟨B, X, hX, fun k => windowBoundShift_zero (h k)⟩

end Bridge.CMShift

end

end OAI

#print axioms OAI.Bridge.CMShift.amplitude_eulerShift
#print axioms OAI.Bridge.CMShift.shiftedSignal_zero
#print axioms OAI.Bridge.CMShift.shiftedSignal_translate
#print axioms OAI.Bridge.CMShift.levelSignalShift_zero
#print axioms OAI.Bridge.CMShift.riemannHypothesis_of_shifted_levels

#print axioms OAI.Bridge.CMShift.levelSignalShift_tendsto
