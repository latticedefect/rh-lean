import Vendor.Whole.Dec13.BoostRotation.BoostRotation
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# The class–gauge bridge: a Ramanujan step against the one-link SU(2) class law

Tom, 2026-12-13: "Yes, build it".

`RH.BoostRotation` reads a Ramanujan class walk at `q` as a boost against a rotation: matter `λ = 2√q cos θ`, decay per step
`|λ|/(q + 1) ≤ sech η = 2√q/(q + 1)` at the rapidity `η = ½ log q`, and gluing `k` times at one prime gives the spin-`k/2`
character `χ_k(θ)` of `SU(2)`. Here the same characters are read on the gauge side.

* **Hecke = Clebsch–Gordan** (`clebschGordan`, `hecke_tensor`): `χ₁ χ_{k+1} = χ_{k+2} + χ_k`, the tensor rule
  `½ ⊗ (k+1)/2 = (k+2)/2 ⊕ k/2`; gluing once more at the prime acts on the harmonics by it.
* **The one-link class law** (`classWeight`): an `SU(2)` element whose class angle `θ ∈ [0, π]` has density proportional to
  `e^{2β cos θ} sin²θ`, Haar's Weyl measure `sin²θ dθ` tilted by the Wilson weight `e^{β tr U}`, `tr U = 2 cos θ`. Its
  spin-`k/2` decay ratio `decayRatio k β = ∫ χ_k w / ((k + 1) ∫ w)` (classically `I_{k+1}(2β)/I₁(2β)`, defined here by the
  integrals) obeys `|decayRatio k β| ≤ 1` (`abs_decayRatio_le_one`).
* **Strong coupling is Haar, which is Sato–Tate** (`classZ_zero`, `decayRatio_zero`): at `β = 0` the law is
  `(2/π) sin²θ dθ` and every harmonic `k ≥ 1` has ratio `0` (Weyl's orthogonality).
* **The spin-½ ratio `r1`** runs from `0` to `1`: `r1 0 = 0`, `0 ≤ r1 β ≤ 2β/3` for `β ≥ 0` (`r1_nonneg`, `r1_le`),
  `r1 β < 1` and `β (1 − r1 β) < 1` for every `β` (`r1_lt_one`, `mul_one_sub_r1_lt_one`), so `r1 β → 1` as `β → ∞`
  (`tendsto_r1_atTop`); it is continuous (`continuous_r1`) and strictly increasing (`r1_strictMono`). The two bounds are
  integrations by parts against `sin³θ e^{2β cos θ}` and `sin θ (1 − cos θ) e^{2β cos θ}`; the monotonicity is the
  symmetrised two-coupling kernel `(cos θ − cos φ)(w_b(θ) w_a(φ) − w_a(θ) w_b(φ)) ≥ 0`.
* **The bridge** (`couplingStar`, `r1_couplingStar`, `couplingStar_unique`): for every `q > 1` exactly one Wilson coupling
  `β*(q) ≥ 0` has `r1 β*(q) = sech(½ log q) = 2√q/(q + 1)`, with `3 sech η / 2 ≤ β*(q) < 1/(1 − sech η)`
  (`couplingStar_bounds`).
* **The comparison** (`gauge_slower_above`, `gauge_faster_below`): above `β*(q)` (weaker coupling) the one-link step decays
  more slowly than every Ramanujan step at `q`, `|λ|/(q + 1) ≤ sech η < r1 β'`; below it the extremal Ramanujan step
  (`|λ| = 2√q`) decays more slowly than the gauge step.

What it does not do: decide whether a class model exists for the 4D gauge theory at weak coupling (ym_gap's `ClassDefect`).
It fixes, for each `q`, the coupling past which a one-link class law cannot be matched by a Ramanujan walk at `q`.
Mathlib only, rh-lean's pin.
-/

set_option autoImplicit false

namespace RH.ClassGaugeBridge

open Real RH.BoostRotation intervalIntegral Filter Topology

/-! ## Hecke = Clebsch–Gordan -/

/-- **The tensor rule `½ ⊗ (k+1)/2 = (k+2)/2 ⊕ k/2`**: `χ₁ χ_{k+1} = χ_{k+2} + χ_k`, with `χ₁ = 2 cos θ`. This is how one
more gluing at a prime acts on the spin harmonics of a class walk. -/
theorem clebschGordan (k : ℕ) (θ : ℝ) :
    su2Char 1 θ * su2Char (k + 1) θ = su2Char (k + 2) θ + su2Char k θ := by
  rw [su2Char_one, su2Char_succ_succ]; ring

/-- **Gluing at a prime is the tensor rule on matter**: `T_p T_{p^{k+1}}` on a rotation `λ = 2√q cos θ` is
`√q^{k+2} (χ_{k+2}(θ) + χ_k(θ))`. -/
theorem hecke_tensor {q : ℝ} (hq : 0 ≤ q) (θ : ℝ) (k : ℕ) :
    heckePow q (2 * √q * cos θ) 1 * heckePow q (2 * √q * cos θ) (k + 1) =
      √q ^ (k + 2) * (su2Char (k + 2) θ + su2Char k θ) := by
  rw [heckePow_rotation hq, heckePow_rotation hq, ← clebschGordan]; ring

@[fun_prop] theorem continuous_su2Char (k : ℕ) : Continuous (su2Char k) := by
  unfold su2Char; fun_prop

/-! ## The one-link class law -/

/-- **The class law of one `SU(2)` link at coupling `β`**: on the class angle `θ`, Haar's Weyl density `sin²θ` times the
Wilson weight `e^{β tr U} = e^{2β cos θ}`. -/
noncomputable def classWeight (β θ : ℝ) : ℝ := exp (2 * β * cos θ) * sin θ ^ 2

/-- Its normalisation `∫₀^π e^{2β cos θ} sin²θ dθ`. -/
noncomputable def classZ (β : ℝ) : ℝ := ∫ θ in (0 : ℝ)..π, classWeight β θ

/-- The spin-`k/2` moment `∫₀^π χ_k(θ) e^{2β cos θ} sin²θ dθ`. -/
noncomputable def classMoment (k : ℕ) (β : ℝ) : ℝ := ∫ θ in (0 : ℝ)..π, su2Char k θ * classWeight β θ

/-- **The spin-`k/2` decay ratio of the one-link law**: `⟨χ_k⟩ / (k + 1)`, the gauge side of a class walk's harmonic at
range `k` (classically `I_{k+1}(2β)/I₁(2β)`). -/
noncomputable def decayRatio (k : ℕ) (β : ℝ) : ℝ := classMoment k β / ((k + 1) * classZ β)

/-- **The spin-½ decay ratio** `r₁(β) = ⟨2 cos θ⟩/2`, the gauge step compared with a class walk's decay per step. -/
noncomputable def r1 (β : ℝ) : ℝ := decayRatio 1 β

@[fun_prop] theorem continuous_classWeight (β : ℝ) : Continuous (classWeight β) := by
  unfold classWeight; fun_prop

theorem continuous_uncurry_classWeight : Continuous (Function.uncurry classWeight) := by
  simp only [Function.uncurry_def, classWeight]; fun_prop

theorem classWeight_nonneg (β θ : ℝ) : 0 ≤ classWeight β θ := by
  unfold classWeight; positivity

theorem classWeight_pos (β : ℝ) {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 π) : 0 < classWeight β θ := by
  unfold classWeight
  have : 0 < sin θ := sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
  positivity

private theorem ii {f : ℝ → ℝ} (hf : Continuous f) : IntervalIntegrable f MeasureTheory.volume 0 π :=
  hf.intervalIntegrable _ _

/-- The law is a positive measure at every coupling. -/
theorem classZ_pos (β : ℝ) : 0 < classZ β :=
  intervalIntegral_pos_of_pos_on (ii (continuous_classWeight β)) (fun _ hθ => classWeight_pos β hθ) pi_pos

theorem classMoment_one (β : ℝ) :
    classMoment 1 β = ∫ θ in (0 : ℝ)..π, 2 * cos θ * classWeight β θ := by
  unfold classMoment; simp only [su2Char_one]

theorem r1_eq (β : ℝ) : r1 β = classMoment 1 β / (2 * classZ β) := by
  unfold r1 decayRatio; norm_num

/-- **No harmonic exceeds its dimension on the gauge side**: `|decayRatio k β| ≤ 1`. -/
theorem abs_decayRatio_le_one (k : ℕ) (β : ℝ) : |decayRatio k β| ≤ 1 := by
  have hZ := classZ_pos β
  have hk : (0 : ℝ) < k + 1 := by positivity
  have h1 : |classMoment k β| ≤ (k + 1) * classZ β := by
    unfold classMoment classZ
    calc |∫ θ in (0 : ℝ)..π, su2Char k θ * classWeight β θ|
        ≤ ∫ θ in (0 : ℝ)..π, |su2Char k θ * classWeight β θ| :=
          abs_integral_le_integral_abs pi_pos.le
      _ ≤ ∫ θ in (0 : ℝ)..π, (k + 1) * classWeight β θ := by
          apply integral_mono_on pi_pos.le (ii (by fun_prop)) (ii (by fun_prop))
          intro θ _
          rw [abs_mul, abs_of_nonneg (classWeight_nonneg β θ)]
          exact mul_le_mul_of_nonneg_right (abs_su2Char_le k θ) (classWeight_nonneg β θ)
      _ = (k + 1) * ∫ θ in (0 : ℝ)..π, classWeight β θ := integral_const_mul _ _
  unfold decayRatio
  rw [abs_div, abs_of_pos (mul_pos hk hZ), div_le_one (mul_pos hk hZ)]
  exact h1

/-! ## Strong coupling: Haar measure, the Sato–Tate law -/

/-- At `β = 0` the law is Haar's: `∫₀^π sin²θ dθ = π/2`, so `(2/π) sin²θ dθ` is the class measure of `SU(2)`, the
Sato–Tate law of Hecke angles. -/
theorem classZ_zero : classZ 0 = π / 2 := by
  unfold classZ classWeight
  simp only [mul_zero, zero_mul, exp_zero, one_mul, integral_sin_sq, sin_pi, sin_zero, zero_mul, sub_zero]
  ring

private theorem hasDerivAt_orth (k : ℕ) (hk : 1 ≤ k) (θ : ℝ) :
    HasDerivAt (fun θ => (sin ((k : ℝ) * θ) / k - sin (((k : ℝ) + 2) * θ) / ((k : ℝ) + 2)) / 2)
      (sin (((k : ℝ) + 1) * θ) * sin θ) θ := by
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hk2 : (k : ℝ) + 2 ≠ 0 := by positivity
  have h1 := ((hasDerivAt_id θ).const_mul (k : ℝ)).sin
  have h2 := ((hasDerivAt_id θ).const_mul ((k : ℝ) + 2)).sin
  refine (((h1.div_const (k : ℝ)).sub (h2.div_const ((k : ℝ) + 2))).div_const 2).congr_deriv ?_
  simp only [id, mul_one]
  rw [show ((k : ℝ) + 1) * θ = (k : ℝ) * θ + θ by ring, show ((k : ℝ) + 2) * θ = (k : ℝ) * θ + θ + θ by ring,
    sin_add, cos_add, cos_add, sin_add]
  field_simp
  have hs := sin_sq_add_cos_sq θ
  linear_combination (-cos (↑k * θ)) * hs

/-- **At strong coupling every harmonic is silent**: for `k ≥ 1`, `decayRatio k 0 = 0` (Weyl's orthogonality
`∫₀^π χ_k sin²θ dθ = ∫₀^π sin((k + 1)θ) sin θ dθ = 0`). -/
theorem decayRatio_zero {k : ℕ} (hk : 1 ≤ k) : decayRatio k 0 = 0 := by
  have hm : classMoment k 0 = 0 := by
    unfold classMoment classWeight
    have heq : (fun θ => su2Char k θ * (exp (2 * 0 * cos θ) * sin θ ^ 2)) =
        fun θ => sin (((k : ℝ) + 1) * θ) * sin θ := by
      funext θ
      rw [← su2Char_mul_sin]; simp; ring
    rw [heq, integral_eq_sub_of_hasDerivAt (fun θ _ => hasDerivAt_orth k hk θ) (ii (by fun_prop))]
    have e1 : sin ((k : ℝ) * π) = 0 := sin_nat_mul_pi k
    have e2 : sin (((k : ℝ) + 2) * π) = 0 := by
      have := sin_nat_mul_pi (k + 2); push_cast at this; exact this
    simp [e1, e2]
  unfold decayRatio; rw [hm, zero_div]

/-! ## The spin-½ ratio: bounds by integration by parts -/

theorem hasDerivAt_F1 (β θ : ℝ) : HasDerivAt (fun θ => sin θ ^ 3 * exp (2 * β * cos θ))
    (3 * (cos θ * classWeight β θ) - 2 * β * (exp (2 * β * cos θ) * sin θ ^ 4)) θ := by
  have h1 := (hasDerivAt_sin θ).pow 3
  have h2 := ((hasDerivAt_cos θ).const_mul (2 * β)).exp
  exact (h1.mul h2).congr_deriv (by unfold classWeight; simp only [Pi.pow_apply]; push_cast; ring)

theorem hasDerivAt_F2 (β θ : ℝ) : HasDerivAt (fun θ => sin θ * (1 - cos θ) * exp (2 * β * cos θ))
    (2 * classWeight β θ - exp (2 * β * cos θ) * (1 - cos θ) -
      2 * β * ((1 - cos θ) * classWeight β θ)) θ := by
  have h1 := (hasDerivAt_sin θ).mul ((hasDerivAt_const θ (1 : ℝ)).sub (hasDerivAt_cos θ))
  have h2 := ((hasDerivAt_cos θ).const_mul (2 * β)).exp
  refine (h1.mul h2).congr_deriv ?_
  unfold classWeight
  simp only [Pi.mul_apply, Pi.sub_apply]
  linear_combination (-exp (2 * β * cos θ)) * sin_sq_add_cos_sq θ

/-- **The moment by parts**: `3 ∫ cos θ · w = 2β ∫ e^{2β cos θ} sin⁴θ`. -/
theorem moment_ibp (β : ℝ) :
    3 * (∫ θ in (0 : ℝ)..π, cos θ * classWeight β θ) =
      2 * β * ∫ θ in (0 : ℝ)..π, exp (2 * β * cos θ) * sin θ ^ 4 := by
  have h := integral_eq_sub_of_hasDerivAt (a := 0) (b := π) (fun θ _ => hasDerivAt_F1 β θ) (ii (by fun_prop))
  simp only [sin_pi, sin_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul,
    sub_self] at h
  rw [integral_sub (ii (by fun_prop)) (ii (by fun_prop)), integral_const_mul, integral_const_mul] at h
  linarith

/-- **The width by parts**: `2β ∫ (1 − cos θ) w = 2 ∫ w − ∫₀^π e^{2β cos θ}(1 − cos θ) dθ`. -/
theorem width_ibp (β : ℝ) :
    2 * β * (∫ θ in (0 : ℝ)..π, (1 - cos θ) * classWeight β θ) =
      2 * classZ β - ∫ θ in (0 : ℝ)..π, exp (2 * β * cos θ) * (1 - cos θ) := by
  have h := integral_eq_sub_of_hasDerivAt (a := 0) (b := π) (fun θ _ => hasDerivAt_F2 β θ) (ii (by fun_prop))
  simp only [sin_pi, sin_zero, zero_mul, sub_self] at h
  rw [integral_sub (ii (by fun_prop)) (ii (by fun_prop)), integral_sub (ii (by fun_prop)) (ii (by fun_prop)),
    integral_const_mul, integral_const_mul] at h
  unfold classZ; linarith

theorem classMoment_one_eq (β : ℝ) :
    classMoment 1 β = (4 * β / 3) * ∫ θ in (0 : ℝ)..π, exp (2 * β * cos θ) * sin θ ^ 4 := by
  rw [classMoment_one]
  have h : (∫ θ in (0 : ℝ)..π, 2 * cos θ * classWeight β θ) = 2 * ∫ θ in (0 : ℝ)..π, cos θ * classWeight β θ := by
    rw [← integral_const_mul]; congr 1; ext θ; ring
  rw [h]
  have := moment_ibp β
  linarith

theorem one_sub_r1 (β : ℝ) :
    1 - r1 β = (∫ θ in (0 : ℝ)..π, (1 - cos θ) * classWeight β θ) / classZ β := by
  have hZ := classZ_pos β
  have hsub : (∫ θ in (0 : ℝ)..π, (1 - cos θ) * classWeight β θ) = classZ β - (1 / 2) * classMoment 1 β := by
    rw [classMoment_one, ← integral_const_mul, classZ, ← integral_sub (ii (by fun_prop)) (ii (by fun_prop))]
    congr 1; ext θ; ring
  rw [r1_eq, hsub]
  field_simp

/-- **The gauge step never reaches the vacuum**: `r₁(β) < 1` at every coupling. -/
theorem r1_lt_one (β : ℝ) : r1 β < 1 := by
  have h : 0 < 1 - r1 β := by
    rw [one_sub_r1]
    apply div_pos _ (classZ_pos β)
    apply intervalIntegral_pos_of_pos_on (ii (by fun_prop)) _ pi_pos
    intro θ hθ
    have h1 : cos θ < 1 := by
      rw [← cos_zero]
      exact cos_lt_cos_of_nonneg_of_le_pi le_rfl hθ.2.le hθ.1
    exact mul_pos (by linarith) (classWeight_pos β hθ)
  linarith

theorem r1_eq_sin4 (β : ℝ) :
    r1 β = (2 * β / 3) * (∫ θ in (0 : ℝ)..π, exp (2 * β * cos θ) * sin θ ^ 4) / classZ β := by
  have hZ := classZ_pos β
  rw [r1_eq, classMoment_one_eq]
  field_simp
  ring

theorem integral_sin4_pos (β : ℝ) : 0 < ∫ θ in (0 : ℝ)..π, exp (2 * β * cos θ) * sin θ ^ 4 := by
  apply intervalIntegral_pos_of_pos_on (ii (by fun_prop)) _ pi_pos
  intro θ hθ
  have : 0 < sin θ := sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
  positivity

/-- **Strong coupling**: `r₁(0) = 0`. -/
theorem r1_zero : r1 0 = 0 := by
  rw [r1_eq_sin4]; simp

theorem r1_nonneg {β : ℝ} (hβ : 0 ≤ β) : 0 ≤ r1 β := by
  rw [r1_eq_sin4]
  have := integral_sin4_pos β
  have := classZ_pos β
  positivity

theorem r1_pos {β : ℝ} (hβ : 0 < β) : 0 < r1 β := by
  rw [r1_eq_sin4]
  have := integral_sin4_pos β
  have := classZ_pos β
  positivity

/-- **Near strong coupling the ratio is at most linear**: `r₁(β) ≤ 2β/3` for `β ≥ 0`. -/
theorem r1_le {β : ℝ} (hβ : 0 ≤ β) : r1 β ≤ 2 * β / 3 := by
  have hZ := classZ_pos β
  have h4 : (∫ θ in (0 : ℝ)..π, exp (2 * β * cos θ) * sin θ ^ 4) ≤ classZ β := by
    unfold classZ classWeight
    apply integral_mono_on pi_pos.le (ii (by fun_prop)) (ii (by fun_prop))
    intro θ _
    have hs : sin θ ^ 2 ≤ 1 := sin_sq_le_one θ
    have hs0 : 0 ≤ sin θ ^ 2 := sq_nonneg _
    have : sin θ ^ 4 ≤ sin θ ^ 2 := by nlinarith
    exact mul_le_mul_of_nonneg_left this (exp_pos _).le
  rw [r1_eq_sin4, div_le_iff₀ hZ]
  have : 0 ≤ 2 * β / 3 := by positivity
  nlinarith

/-- **Weak coupling, quantitatively**: `β (1 − r₁(β)) < 1` at every coupling. -/
theorem mul_one_sub_r1_lt_one (β : ℝ) : β * (1 - r1 β) < 1 := by
  have hZ := classZ_pos β
  have hK : 0 < ∫ θ in (0 : ℝ)..π, exp (2 * β * cos θ) * (1 - cos θ) := by
    apply intervalIntegral_pos_of_pos_on (ii (by fun_prop)) _ pi_pos
    intro θ hθ
    have h1 : cos θ < 1 := by
      rw [← cos_zero]
      exact cos_lt_cos_of_nonneg_of_le_pi le_rfl hθ.2.le hθ.1
    exact mul_pos (exp_pos _) (by linarith)
  have hw := width_ibp β
  rw [one_sub_r1, mul_div_assoc', div_lt_one hZ]
  linarith

theorem one_sub_inv_lt_r1 {β : ℝ} (hβ : 0 < β) : 1 - 1 / β < r1 β := by
  have := mul_one_sub_r1_lt_one β
  rw [sub_lt_comm, lt_div_iff₀ hβ]
  linarith [mul_comm β (1 - r1 β)]

/-- **Weak coupling is the vacuum**: `r₁(β) → 1` as `β → ∞`. -/
theorem tendsto_r1_atTop : Tendsto r1 atTop (𝓝 1) := by
  have h0 : Tendsto (fun β : ℝ => 1 / β) atTop (𝓝 0) :=
    (tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_id
  have hlow : Tendsto (fun β : ℝ => 1 - 1 / β) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with β hβ using (one_sub_inv_lt_r1 hβ).le
  · exact Eventually.of_forall fun β => (r1_lt_one β).le

theorem continuous_classZ : Continuous classZ :=
  continuous_parametric_intervalIntegral_of_continuous' continuous_uncurry_classWeight 0 π

theorem continuous_classMoment (k : ℕ) : Continuous (classMoment k) := by
  unfold classMoment
  apply continuous_parametric_intervalIntegral_of_continuous'
  simp only [Function.uncurry_def, classWeight]
  have := continuous_su2Char k
  fun_prop

theorem continuous_decayRatio (k : ℕ) : Continuous (decayRatio k) := by
  unfold decayRatio
  exact (continuous_classMoment k).div (continuous_const.mul continuous_classZ)
    (fun β => (mul_pos (by positivity) (classZ_pos β)).ne')

/-- **The ratio moves continuously with the coupling.** -/
theorem continuous_r1 : Continuous r1 := continuous_decayRatio 1

/-! ## Monotonicity: the symmetrised two-coupling kernel -/

/-- The kernel comparing two couplings at two angles. -/
private noncomputable def crossKernel (a b θ φ : ℝ) : ℝ :=
  (2 * cos θ - 2 * cos φ) * (classWeight b θ * classWeight a φ - classWeight a θ * classWeight b φ)

private theorem crossKernel_pos {a b θ φ : ℝ} (hab : a < b) (hθ : θ ∈ Set.Ioo 0 π) (hφ : φ ∈ Set.Ioo 0 π)
    (hne : φ ≠ θ) : 0 < crossKernel a b θ φ := by
  have hsθ : 0 < sin θ := sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
  have hsφ : 0 < sin φ := sin_pos_of_pos_of_lt_pi hφ.1 hφ.2
  have hS : 0 < sin θ ^ 2 * sin φ ^ 2 := by positivity
  have hcne : cos θ ≠ cos φ := by
    intro h
    exact hne (injOn_cos ⟨hφ.1.le, hφ.2.le⟩ ⟨hθ.1.le, hθ.2.le⟩ h.symm)
  have hform : classWeight b θ * classWeight a φ - classWeight a θ * classWeight b φ =
      (exp (2 * b * cos θ + 2 * a * cos φ) - exp (2 * a * cos θ + 2 * b * cos φ)) *
        (sin θ ^ 2 * sin φ ^ 2) := by
    unfold classWeight; rw [exp_add, exp_add]; ring
  unfold crossKernel
  rw [hform]
  rcases lt_or_gt_of_ne hcne with h | h
  · have he : exp (2 * b * cos θ + 2 * a * cos φ) < exp (2 * a * cos θ + 2 * b * cos φ) := by
      apply exp_lt_exp.2; nlinarith
    exact mul_pos_of_neg_of_neg (by linarith) (mul_neg_of_neg_of_pos (by linarith) hS)
  · have he : exp (2 * a * cos θ + 2 * b * cos φ) < exp (2 * b * cos θ + 2 * a * cos φ) := by
      apply exp_lt_exp.2; nlinarith
    exact mul_pos (by linarith) (mul_pos (by linarith) hS)

private theorem integral_crossKernel (a b θ : ℝ) :
    ∫ φ in (0 : ℝ)..π, crossKernel a b θ φ =
      2 * cos θ * classWeight b θ * classZ a - 2 * cos θ * classWeight a θ * classZ b -
        classWeight b θ * classMoment 1 a + classWeight a θ * classMoment 1 b := by
  have heq : (fun φ => crossKernel a b θ φ) = fun φ =>
      (2 * cos θ * classWeight b θ) * classWeight a φ - (2 * cos θ * classWeight a θ) * classWeight b φ -
        classWeight b θ * (2 * cos φ * classWeight a φ) + classWeight a θ * (2 * cos φ * classWeight b φ) := by
    funext φ; unfold crossKernel; ring
  rw [heq, integral_add (ii (by fun_prop)) (ii (by fun_prop)), integral_sub (ii (by fun_prop)) (ii (by fun_prop)),
    integral_sub (ii (by fun_prop)) (ii (by fun_prop)), integral_const_mul, integral_const_mul, integral_const_mul,
    integral_const_mul, classMoment_one, classMoment_one]
  rfl

private theorem integral_crossKernel_pos {a b θ : ℝ} (hab : a < b) (hθ : θ ∈ Set.Ioo 0 π) :
    0 < ∫ φ in (0 : ℝ)..π, crossKernel a b θ φ := by
  have hc : Continuous fun φ => crossKernel a b θ φ := by unfold crossKernel; fun_prop
  rw [← integral_add_adjacent_intervals (b := θ) (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)]
  apply add_pos
  · apply intervalIntegral_pos_of_pos_on (hc.intervalIntegrable _ _) _ hθ.1
    intro φ hφ
    exact crossKernel_pos hab hθ ⟨hφ.1, hφ.2.trans hθ.2⟩ hφ.2.ne
  · apply intervalIntegral_pos_of_pos_on (hc.intervalIntegrable _ _) _ hθ.2
    intro φ hφ
    exact crossKernel_pos hab hθ ⟨hθ.1.trans hφ.1, hφ.2⟩ hφ.1.ne'

/-- **The two-coupling comparison**: for `a < b`, `M₁(b) Z(a) > M₁(a) Z(b)`. -/
theorem cross_pos {a b : ℝ} (hab : a < b) : classMoment 1 a * classZ b < classMoment 1 b * classZ a := by
  have hc : Continuous fun θ => 2 * cos θ * classWeight b θ * classZ a - 2 * cos θ * classWeight a θ * classZ b -
      classWeight b θ * classMoment 1 a + classWeight a θ * classMoment 1 b := by fun_prop
  have hpos : 0 < ∫ θ in (0 : ℝ)..π, (2 * cos θ * classWeight b θ * classZ a -
      2 * cos θ * classWeight a θ * classZ b - classWeight b θ * classMoment 1 a +
        classWeight a θ * classMoment 1 b) := by
    apply intervalIntegral_pos_of_pos_on (hc.intervalIntegrable _ _) _ pi_pos
    intro θ hθ
    rw [← integral_crossKernel]
    exact integral_crossKernel_pos hab hθ
  rw [integral_add (ii (by fun_prop)) (ii (by fun_prop)), integral_sub (ii (by fun_prop)) (ii (by fun_prop)),
    integral_sub (ii (by fun_prop)) (ii (by fun_prop)), integral_mul_const, integral_mul_const, integral_mul_const,
    integral_mul_const, ← classMoment_one, ← classMoment_one] at hpos
  unfold classZ at hpos ⊢
  linarith

/-- **The gauge step's ratio strictly increases with the coupling.** -/
theorem r1_strictMono : StrictMono r1 := by
  intro a b hab
  have hZa := classZ_pos a
  have hZb := classZ_pos b
  rw [r1_eq, r1_eq, div_lt_div_iff₀ (by positivity) (by positivity)]
  have := cross_pos hab
  nlinarith

/-! ## The bridge: the coupling `β*(q)` of a Ramanujan step -/

/-- The time dilation of a step of degree `q + 1` is `2√q/(q + 1)`. -/
theorem sech_rapidity {q : ℝ} (hq : 0 < q) : 1 / cosh (rapidity q) = 2 * √q / (q + 1) := by
  rw [cosh_rapidity hq, one_div_div]

/-- Every level in `[0, 1)` is the spin-½ ratio of exactly one coupling `β ≥ 0`. -/
theorem exists_r1_eq {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1) : ∃ β, 0 ≤ β ∧ r1 β = s := by
  obtain ⟨B, hB⟩ := (tendsto_r1_atTop.eventually (lt_mem_nhds hs1)).exists_forall_of_atTop
  have hB' : 0 ≤ max B 0 := le_max_right _ _
  have hmem : s ∈ Set.Icc (r1 0) (r1 (max B 0)) := ⟨by rw [r1_zero]; exact hs0, (hB _ (le_max_left _ _)).le⟩
  obtain ⟨β, hβ, hβs⟩ := intermediate_value_Icc hB' continuous_r1.continuousOn hmem
  exact ⟨β, hβ.1, hβs⟩

/-- **The coupling of a Ramanujan step at `q`**: the Wilson coupling at which the one-link spin-½ ratio equals the time
dilation `sech(½ log q)`. -/
noncomputable def couplingStar (q : ℝ) : ℝ := sSup {β | 0 ≤ β ∧ r1 β = 1 / cosh (rapidity q)}

theorem sech_mem_Ico {q : ℝ} (hq : 1 < q) : 0 ≤ 1 / cosh (rapidity q) ∧ 1 / cosh (rapidity q) < 1 :=
  ⟨(one_div_pos.2 (cosh_pos _)).le, time_dilation_lt_one (by linarith) hq.ne'⟩

theorem couplingStar_spec {q : ℝ} (hq : 1 < q) :
    0 ≤ couplingStar q ∧ r1 (couplingStar q) = 1 / cosh (rapidity q) := by
  obtain ⟨β, hβ0, hβ⟩ := exists_r1_eq (sech_mem_Ico hq).1 (sech_mem_Ico hq).2
  have hset : {β | 0 ≤ β ∧ r1 β = 1 / cosh (rapidity q)} = {β} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    exact ⟨fun h => r1_strictMono.injective (h.2.trans hβ.symm), fun h => h ▸ ⟨hβ0, hβ⟩⟩
  unfold couplingStar
  rw [hset, csSup_singleton]
  exact ⟨hβ0, hβ⟩

/-- **The bridge**: for every `q > 1` the one-link spin-½ ratio at `β*(q) ≥ 0` is the time dilation
`sech(½ log q) = 2√q/(q + 1)`. -/
theorem r1_couplingStar {q : ℝ} (hq : 1 < q) :
    0 ≤ couplingStar q ∧ r1 (couplingStar q) = 2 * √q / (q + 1) := by
  rw [← sech_rapidity (by linarith)]
  exact couplingStar_spec hq

/-- `β*(q)` is the only such coupling. -/
theorem couplingStar_unique {q β : ℝ} (hq : 1 < q) (hβ : r1 β = 1 / cosh (rapidity q)) : β = couplingStar q :=
  r1_strictMono.injective (hβ.trans (couplingStar_spec hq).2.symm)

/-- **Where `β*(q)` sits**: `3 sech η / 2 ≤ β*(q) < 1/(1 − sech η)`, `η = ½ log q`. -/
theorem couplingStar_bounds {q : ℝ} (hq : 1 < q) :
    3 / 2 * (1 / cosh (rapidity q)) ≤ couplingStar q ∧
      couplingStar q < 1 / (1 - 1 / cosh (rapidity q)) := by
  obtain ⟨h0, hr⟩ := couplingStar_spec hq
  obtain ⟨hs0, hs1⟩ := sech_mem_Ico hq
  refine ⟨?_, ?_⟩
  · have := r1_le h0; rw [hr] at this; linarith
  · have := mul_one_sub_r1_lt_one (couplingStar q)
    rw [hr] at this
    rw [lt_div_iff₀ (by linarith)]
    exact this

/-- **Above `β*(q)` the gauge step decays more slowly than any Ramanujan step at `q`**: for `β' ≥ β*(q)` and
`|λ| ≤ 2√q`, `|λ|/(q + 1) ≤ sech η ≤ r₁(β')`, strictly on the right when `β' > β*(q)`. -/
theorem gauge_slower_above {q lam β' : ℝ} (hq : 1 < q) (hR : |lam| ≤ 2 * √q) (hβ : couplingStar q ≤ β') :
    |lam| / (q + 1) ≤ 1 / cosh (rapidity q) ∧ 1 / cosh (rapidity q) ≤ r1 β' := by
  refine ⟨decay_le_time_dilation (by linarith) hR, ?_⟩
  rw [← (couplingStar_spec hq).2]
  exact r1_strictMono.monotone hβ

theorem gauge_slower_strict {q lam β' : ℝ} (hq : 1 < q) (hR : |lam| ≤ 2 * √q) (hβ : couplingStar q < β') :
    |lam| / (q + 1) < r1 β' := by
  have h1 := decay_le_time_dilation (by linarith : 0 < q) hR
  have h2 := r1_strictMono hβ
  rw [(couplingStar_spec hq).2] at h2
  linarith

/-- **Below `β*(q)` the extremal Ramanujan step decays more slowly than the gauge step**: for `β' < β*(q)`,
`r₁(β') < 2√q/(q + 1)`, the decay of `λ = 2√q`. -/
theorem gauge_faster_below {q β' : ℝ} (hq : 1 < q) (hβ : β' < couplingStar q) :
    r1 β' < 2 * √q / (q + 1) := by
  rw [← (r1_couplingStar hq).2]
  exact r1_strictMono hβ

end RH.ClassGaugeBridge
