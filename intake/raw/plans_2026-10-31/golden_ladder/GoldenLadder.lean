import Definitions.Def_RH_Thesis_PhotonFree
import Theorems.Thm_RH_Thesis_PhotonFree_zeta_ne_zero_of_photonFree
import Theorems.Thm_RH_Thesis_Golden_archEnergy_dilate
import Mathlib.NumberTheory.Real.GoldenRatio
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# The golden (Fibonacci) ladder (2026-10-31; Tom: "try the fibonacci induction in lean", "the sign could be flipped")

On the frozen `Def_RH_Thesis_WeilForm` / `Def_RH_Thesis_PhotonFree`, checked through the Lean LSP at the pin (pure trio):
* `zeta_ne_zero_of_golden_induction`: photon-free positivity at a base `x₀ > 1` plus the golden step
  `PFLevel x → PFLevel (x^φ)` give the leaf (the ladder `x₀^(φⁿ)` is unbounded; positivity carries down).
* `isWindow_shrink`, `moment_shrink` (`M_c(g(φ·)) = φ⁻¹ M_{c/φ}(g)`), `doubly_golden_not_closed`,
  `golden_orbit_of_closed`: a photon condition closed under the step contains the whole orbit `φ^{-k}`.
* `autocorr_dilate`, `primeComb_dilate`, `poleMoment_dilate` and `golden_step_of_comb`: positivity of `h` at level `x`
  and the comb comparison `M₁² − φM_φ² + (1/2π)(∫ĥ²k − ∫ĥ²k(·/φ)) ≤ combAt 1 x h − combAt φ (x^φ) h` give positivity
  of `h(·/φ)` at level `x^φ`.
* `moment_eq_cosh`, `moment_bounds`, `photon_term_le`: on nonnegative windows `M₁² − φM_φ² ≤ (cosh²(log x/4) − φ)(∫g)²`.
* `autocorr_bounds`, `combAt_bounds`: `0 ≤ A_g ≤ M∫g`, `0 ≤ combAt ≤ M (∫g) S(y)` for `0 ≤ g ≤ M`.
Intake (not built).
-/

open RH.Thesis RH.Thesis.PhotonFree MeasureTheory Filter

namespace RH.Thesis.Fib

/-- Photon-free positivity at one level `x`. -/
def PFLevel (x : ℝ) : Prop :=
  ∀ g : ℝ → ℝ, IsWindow x g → poleMoment g = 0 → 0 ≤ weilForm x g

lemma autocorr_eq_zero {y : ℝ} {g : ℝ → ℝ} (hg : IsWindow y g) {t : ℝ} (ht : Real.log y < |t|) :
    autocorr g t = 0 := by
  unfold autocorr
  have key : (fun w => g w * g (w + t)) = fun _ => (0 : ℝ) := by
    funext w
    by_cases h : Real.log y / 2 < |w|
    · rw [hg.support w h]; ring
    · push_neg at h
      have h2 : Real.log y / 2 < |w + t| := by
        have h1 := abs_sub_abs_le_abs_sub t (w + t)
        have e1 : t - (w + t) = -w := by ring
        rw [e1, abs_neg] at h1
        linarith
      rw [hg.support (w + t) h2]; ring
  rw [key]; simp

lemma weilForm_eq_of_le {x y : ℝ} (hy : 1 < y) (hyx : y ≤ x) {g : ℝ → ℝ} (hg : IsWindow y g) :
    weilForm x g = weilForm y g := by
  have hP : primeComb x g = primeComb y g := by
    unfold primeComb
    symm
    apply Finset.sum_subset
    · intro n hn
      simp only [Finset.mem_Icc] at hn ⊢
      exact ⟨hn.1, le_trans hn.2 (Nat.floor_le_floor hyx)⟩
    · intro n hn hn'
      simp only [Finset.mem_Icc, not_and, not_le] at hn hn'
      have hny : y < (n : ℝ) := Nat.lt_of_floor_lt (hn' hn.1)
      have hlog : Real.log y < |Real.log n| := by
        have h0 : 0 < Real.log n := Real.log_pos (by linarith)
        rw [abs_of_pos h0]
        exact Real.log_lt_log (by linarith) hny
      rw [autocorr_eq_zero hg hlog, mul_zero]
  unfold weilForm; rw [hP]

lemma pfLevel_mono {x y : ℝ} (hy : 1 < y) (hyx : y ≤ x) (h : PFLevel x) : PFLevel y := by
  intro g hg hM
  have hgx : IsWindow x g := ⟨hg.smooth, hg.even, fun w hw => hg.support w (by
    have := Real.log_le_log (by linarith) hyx; linarith)⟩
  rw [← weilForm_eq_of_le hy hyx hg]
  exact h g hgx hM

/-- **The golden induction.** -/
theorem photonFree_of_golden_induction {x₀ : ℝ} (hx₀ : 1 < x₀) (hbase : PFLevel x₀)
    (hstep : ∀ x : ℝ, x₀ ≤ x → PFLevel x → PFLevel (x ^ Real.goldenRatio)) :
    PhotonFreePositivity := by
  have hφ : 1 < Real.goldenRatio := Real.one_lt_goldenRatio
  let lev : ℕ → ℝ := fun n => x₀ ^ (Real.goldenRatio ^ n)
  have hlev_ge : ∀ n, x₀ ≤ lev n := fun n =>
    Real.self_le_rpow_of_one_le hx₀.le (one_le_pow₀ hφ.le)
  have hlev : ∀ n, PFLevel (lev n) := by
    intro n
    induction n with
    | zero => simpa [lev] using hbase
    | succ n ih =>
      have := hstep (lev n) (hlev_ge n) ih
      simp only [lev] at this ⊢
      rw [← Real.rpow_mul (by linarith), ← pow_succ] at this
      exact this
  have hunb : ∀ y : ℝ, ∃ n, y ≤ lev n := by
    intro y
    have hl : 0 < Real.log x₀ := Real.log_pos hx₀
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (Real.log (max y 1) / Real.log x₀) hφ
    refine ⟨n, ?_⟩
    have h1 : Real.log (max y 1) ≤ Real.goldenRatio ^ n * Real.log x₀ := by
      rw [div_lt_iff₀ hl] at hn; linarith
    have h2 : max y 1 ≤ lev n := by
      simp only [lev]
      rw [← Real.exp_log (by positivity : (0 : ℝ) < max y 1), Real.rpow_def_of_pos (by linarith)]
      exact Real.exp_le_exp.mpr (by linarith)
    exact le_trans (le_max_left _ _) h2
  intro x hx g hg hM
  obtain ⟨n, hn⟩ := hunb x
  exact pfLevel_mono hx hn (hlev n) g hg hM

/-- **The leaf from the golden induction.** -/
theorem zeta_ne_zero_of_golden_induction {x₀ : ℝ} (hx₀ : 1 < x₀) (hbase : PFLevel x₀)
    (hstep : ∀ x : ℝ, x₀ ≤ x → PFLevel x → PFLevel (x ^ Real.goldenRatio)) :
    ∀ s : ℂ, 1 / 2 < s.re → riemannZeta s ≠ 0 :=
  zeta_ne_zero_of_photonFree (photonFree_of_golden_induction hx₀ hbase hstep)

/-- Shrinking a level-`x^φ` window by `φ` gives a level-`x` window. -/
lemma isWindow_shrink {x : ℝ} (hx : 1 < x) {g : ℝ → ℝ} (hg : IsWindow (x ^ Real.goldenRatio) g) :
    IsWindow x (fun w => g (Real.goldenRatio * w)) where
  smooth := hg.smooth.comp (contDiff_const.mul contDiff_id)
  even := fun w => by simp only [mul_neg, hg.even]
  support := fun w hw => by
    apply hg.support
    rw [Real.log_rpow (by linarith), abs_mul, abs_of_pos Real.goldenRatio_pos]
    have := Real.goldenRatio_pos
    nlinarith

/-- The moment at rate `c`: `M_c(g) = ∫ g(w) e^{−c w / 2}` (`M_1` is the pole moment). -/
noncomputable def moment (c : ℝ) (g : ℝ → ℝ) : ℝ := ∫ w, g w * Real.exp (-(c * w) / 2)

/-- **The golden shrink moves every moment by `1/φ`.** -/
lemma moment_shrink (c : ℝ) (g : ℝ → ℝ) :
    moment c (fun w => g (Real.goldenRatio * w)) = Real.goldenRatio⁻¹ * moment (c / Real.goldenRatio) g := by
  unfold moment
  have h := Measure.integral_comp_mul_left
    (fun u : ℝ => g u * Real.exp (-(c / Real.goldenRatio * u) / 2)) Real.goldenRatio
  rw [abs_of_pos (inv_pos.mpr Real.goldenRatio_pos), smul_eq_mul] at h
  rw [← h]
  congr 1; funext w
  congr 2
  field_simp

/-- **The doubly golden rate set is not closed under the step.** -/
theorem doubly_golden_not_closed :
    (1 / Real.goldenRatio) / Real.goldenRatio ∉ ({1, 1 / Real.goldenRatio} : Set ℝ) := by
  have hφ := Real.one_lt_goldenRatio
  have hφ0 := Real.goldenRatio_pos
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
  constructor
  · intro h
    rw [div_div, div_eq_one_iff_eq (by positivity)] at h
    nlinarith
  · intro h
    rw [div_eq_iff hφ0.ne'] at h
    have hx : 0 < 1 / Real.goldenRatio := by positivity
    nlinarith

/-- **A closed rate set containing `1` contains the golden orbit `φ^{-k}`.** -/
theorem golden_orbit_of_closed (S : Set ℝ) (h1 : (1 : ℝ) ∈ S)
    (hcl : ∀ c ∈ S, c / Real.goldenRatio ∈ S) (k : ℕ) : (Real.goldenRatio ^ k)⁻¹ ∈ S := by
  induction k with
  | zero => simpa using h1
  | succ k ih =>
    have := hcl _ ih
    rwa [show (Real.goldenRatio ^ (k + 1))⁻¹ = (Real.goldenRatio ^ k)⁻¹ / Real.goldenRatio by
      rw [pow_succ, mul_inv, div_eq_mul_inv]]

/-- The comb with the primes at `log n / λ`. -/
noncomputable def combAt (lam y : ℝ) (h : ℝ → ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 ⌊y⌋₊, ArithmeticFunction.vonMangoldt n / Real.sqrt n * autocorr h (Real.log n / lam)

/-- **Stretching a window stretches its autocorrelation.** -/
theorem autocorr_dilate (h : ℝ → ℝ) {lam : ℝ} (hl : 0 < lam) (t : ℝ) :
    autocorr (fun w => h (w / lam)) t = lam * autocorr h (t / lam) := by
  unfold autocorr
  have key := Measure.integral_comp_div (fun u : ℝ => h u * h (u + t / lam)) lam
  have hfun : (fun w : ℝ => h (w / lam) * h ((w + t) / lam))
      = fun w : ℝ => h (w / lam) * h (w / lam + t / lam) := by
    funext w; congr 2; field_simp
  rw [hfun, key, abs_of_pos hl, smul_eq_mul]

/-- **The comb of a stretched window** puts the primes at `log n / λ`. -/
theorem primeComb_dilate (h : ℝ → ℝ) {lam : ℝ} (hl : 0 < lam) (y : ℝ) :
    primeComb y (fun w => h (w / lam)) = lam * combAt lam y h := by
  unfold primeComb combAt
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n _
  rw [autocorr_dilate h hl]
  ring

theorem primeComb_eq_combAt_one (y : ℝ) (h : ℝ → ℝ) : primeComb y h = combAt 1 y h := by
  unfold primeComb combAt; simp

/-- **The photon of a stretched window.** -/
theorem poleMoment_dilate (h : ℝ → ℝ) {lam : ℝ} (hl : 0 < lam) :
    poleMoment (fun w => h (w / lam)) = lam * moment lam h := by
  unfold poleMoment moment
  have key := Measure.integral_comp_div (fun u : ℝ => h u * Real.exp (-(lam * u) / 2)) lam
  have hfun : (fun w : ℝ => h (w / lam) * Real.exp (-w / 2))
      = fun w : ℝ => h (w / lam) * Real.exp (-(lam * (w / lam)) / 2) := by
    funext w; congr 2; field_simp
  rw [hfun, key, abs_of_pos hl, smul_eq_mul]

theorem poleMoment_eq_moment_one (h : ℝ → ℝ) : poleMoment h = moment 1 h := by
  unfold poleMoment moment; congr 1; funext w; ring_nf

/-- **The golden step from the comb comparison.** -/
theorem golden_step_of_comb (x : ℝ) (h : ℝ → ℝ) (hpos : 0 ≤ weilForm x h)
    (hcomp : moment 1 h ^ 2 - Real.goldenRatio * moment Real.goldenRatio h ^ 2
        + (1 / (2 * Real.pi)) * ((∫ u in Set.Ioi (0 : ℝ), cosTransform h u ^ 2 * archKernel u)
          - ∫ u in Set.Ioi (0 : ℝ), cosTransform h u ^ 2 * archKernel (u / Real.goldenRatio))
        ≤ combAt 1 x h - combAt Real.goldenRatio (x ^ Real.goldenRatio) h) :
    0 ≤ weilForm (x ^ Real.goldenRatio) (fun w => h (w / Real.goldenRatio)) := by
  have hφ := Real.goldenRatio_pos
  have hpi := Real.pi_pos
  have hE := RH.Thesis.Golden.archEnergy_dilate h hφ
  unfold RH.Thesis.Golden.archEnergy at hE
  unfold weilForm at hpos ⊢
  rw [poleMoment_dilate h hφ, primeComb_dilate h hφ, hE]
  rw [poleMoment_eq_moment_one, primeComb_eq_combAt_one] at hpos
  set A := ∫ u in Set.Ioi (0 : ℝ), cosTransform h u ^ 2 * archKernel u
  set B := ∫ u in Set.Ioi (0 : ℝ), cosTransform h u ^ 2 * archKernel (u / Real.goldenRatio)
  have key : 0 ≤ Real.goldenRatio * (2 * moment 1 h ^ 2 + 1 / Real.pi * A - 2 * combAt 1 x h) :=
    mul_nonneg hφ.le hpos
  have hsplit : (1 / (2 * Real.pi)) * (A - B) = (1 / Real.pi) * A / 2 - (1 / Real.pi) * B / 2 := by
    field_simp
  rw [hsplit] at hcomp
  nlinarith [mul_le_mul_of_nonneg_left hcomp (by linarith : (0:ℝ) ≤ 2 * Real.goldenRatio)]

lemma window_hasCompactSupport {x : ℝ} {g : ℝ → ℝ} (hg : IsWindow x g) : HasCompactSupport g := by
  apply HasCompactSupport.intro (isCompact_Icc (a := -(Real.log x / 2)) (b := Real.log x / 2))
  intro w hw
  apply hg.support
  simp only [Set.mem_Icc, not_and_or, not_le] at hw
  rcases hw with h | h
  · linarith [neg_le_abs w]
  · linarith [le_abs_self w]

lemma integrable_mul_cont {x : ℝ} {g : ℝ → ℝ} (hg : IsWindow x g) {f : ℝ → ℝ} (hf : Continuous f) :
    Integrable (fun w => g w * f w) :=
  (hg.smooth.continuous.mul hf).integrable_of_hasCompactSupport ((window_hasCompactSupport hg).mul_right)

/-- **Every photon moment of an even window is a cosh-average.** -/
theorem moment_eq_cosh {x : ℝ} {g : ℝ → ℝ} (hg : IsWindow x g) (c : ℝ) :
    moment c g = ∫ w, g w * Real.cosh (c * w / 2) := by
  have h1 : moment c g = ∫ w, g w * Real.exp (c * w / 2) := by
    unfold moment
    rw [← integral_neg_eq_self]
    congr 1; funext w
    rw [hg.even]; congr 1; congr 1; ring
  have hsum : 2 * moment c g = ∫ w, g w * (2 * Real.cosh (c * w / 2)) := by
    have hA := integrable_mul_cont hg (f := fun w => Real.exp (-(c * w) / 2)) (by fun_prop)
    have hB := integrable_mul_cont hg (f := fun w => Real.exp (c * w / 2)) (by fun_prop)
    have : 2 * moment c g = (∫ w, g w * Real.exp (-(c * w) / 2)) + ∫ w, g w * Real.exp (c * w / 2) := by
      rw [two_mul]; nth_rewrite 2 [h1]; rfl
    rw [this, ← integral_add hA hB]
    congr 1; funext w
    rw [Real.cosh_eq]; ring_nf
  have : ∫ w, g w * (2 * Real.cosh (c * w / 2)) = 2 * ∫ w, g w * Real.cosh (c * w / 2) := by
    rw [← integral_const_mul]; congr 1; funext w; ring
  linarith

/-- **Moment bounds for nonnegative windows.** -/
theorem moment_bounds {x : ℝ} {g : ℝ → ℝ} (hg : IsWindow x g) (hpos : ∀ w, 0 ≤ g w) {c : ℝ} (hc : 0 ≤ c) :
    (∫ w, g w) ≤ moment c g ∧ moment c g ≤ Real.cosh (c * (Real.log x / 2) / 2) * ∫ w, g w := by
  rw [moment_eq_cosh hg c]
  have hI := integrable_mul_cont hg (f := fun w => Real.cosh (c * w / 2)) (by fun_prop)
  have hI0 : Integrable g := hg.smooth.continuous.integrable_of_hasCompactSupport (window_hasCompactSupport hg)
  constructor
  · apply integral_mono hI0 hI
    intro w
    exact le_mul_of_one_le_right (hpos w) (Real.one_le_cosh _)
  · rw [← integral_const_mul]
    apply integral_mono hI (hI0.const_mul _)
    intro w
    simp only
    by_cases hw : Real.log x / 2 < |w|
    · rw [hg.support w hw]; simp
    · push_neg at hw
      rw [mul_comm (Real.cosh _)]
      apply mul_le_mul_of_nonneg_left _ (hpos w)
      rw [Real.cosh_le_cosh]
      rw [abs_div, abs_div, abs_mul, abs_mul, abs_of_nonneg hc]
      apply div_le_div_of_nonneg_right _ (by norm_num)
      apply mul_le_mul_of_nonneg_left _ hc
      calc |w| ≤ Real.log x / 2 := hw
        _ ≤ |Real.log x / 2| := le_abs_self _

/-- **The golden photon term on nonnegative windows.** -/
theorem photon_term_le {x : ℝ} {g : ℝ → ℝ} (hg : IsWindow x g) (hpos : ∀ w, 0 ≤ g w) :
    moment 1 g ^ 2 - Real.goldenRatio * moment Real.goldenRatio g ^ 2
      ≤ (Real.cosh (Real.log x / 2 / 2) ^ 2 - Real.goldenRatio) * (∫ w, g w) ^ 2 := by
  have hφ := Real.goldenRatio_pos
  obtain ⟨l1, u1⟩ := moment_bounds hg hpos (c := 1) zero_le_one
  obtain ⟨lφ, _⟩ := moment_bounds hg hpos (c := Real.goldenRatio) hφ.le
  have hI : 0 ≤ ∫ w, g w := integral_nonneg hpos
  simp only [one_mul] at u1
  have hm1 : 0 ≤ moment 1 g := le_trans hI l1
  have hsq1 : moment 1 g ^ 2 ≤ (Real.cosh (Real.log x / 2 / 2) * ∫ w, g w) ^ 2 :=
    pow_le_pow_left₀ hm1 u1 2
  have hsqφ : (∫ w, g w) ^ 2 ≤ moment Real.goldenRatio g ^ 2 := pow_le_pow_left₀ hI lφ 2
  nlinarith [mul_le_mul_of_nonneg_left hsqφ hφ.le]

/-- **Autocorrelation bounds for nonnegative windows.** -/
theorem autocorr_bounds {x : ℝ} {g : ℝ → ℝ} (hg : IsWindow x g) (hpos : ∀ w, 0 ≤ g w)
    {M : ℝ} (hM : ∀ w, g w ≤ M) (t : ℝ) :
    0 ≤ autocorr g t ∧ autocorr g t ≤ M * ∫ w, g w := by
  have hc : Continuous g := hg.smooth.continuous
  have hI0 : Integrable g := hc.integrable_of_hasCompactSupport (window_hasCompactSupport hg)
  have hI : Integrable (fun w => g w * g (w + t)) :=
    (hc.mul (hc.comp (continuous_id.add continuous_const))).integrable_of_hasCompactSupport
      ((window_hasCompactSupport hg).mul_right)
  unfold autocorr
  constructor
  · exact integral_nonneg fun w => mul_nonneg (hpos w) (hpos _)
  · rw [← integral_const_mul]
    apply integral_mono hI (hI0.const_mul M)
    intro w
    simp only
    rw [mul_comm M]
    exact mul_le_mul_of_nonneg_left (hM _) (hpos w)

/-- The comb weight `S(y) = Σ_{n ≤ y} Λ(n)/√n`. -/
noncomputable def combWeight (y : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 ⌊y⌋₊, ArithmeticFunction.vonMangoldt n / Real.sqrt n

/-- **Comb bounds for nonnegative windows.** -/
theorem combAt_bounds {x : ℝ} {g : ℝ → ℝ} (hg : IsWindow x g) (hpos : ∀ w, 0 ≤ g w)
    {M : ℝ} (hM : ∀ w, g w ≤ M) (lam y : ℝ) :
    0 ≤ combAt lam y g ∧ combAt lam y g ≤ M * (∫ w, g w) * combWeight y := by
  unfold combAt combWeight
  have hw : ∀ n : ℕ, 0 ≤ ArithmeticFunction.vonMangoldt n / Real.sqrt n :=
    fun n => div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.sqrt_nonneg _)
  constructor
  · exact Finset.sum_nonneg fun n _ => mul_nonneg (hw n) (autocorr_bounds hg hpos hM _).1
  · rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro n _
    rw [mul_comm (M * _)]
    exact mul_le_mul_of_nonneg_left (autocorr_bounds hg hpos hM _).2 (hw n)

end RH.Thesis.Fib
