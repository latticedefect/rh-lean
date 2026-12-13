import Mathlib
import Vendor.Dec13.PhaseIndependence
import Theorems.Thm_RH_PhaseIndependence_algebraicIndependent_mul_const
import Theorems.Thm_RH_PhaseIndependence_algebraicIndependent_real_of_complex
import Theorems.Thm_RH_PhaseIndependence_exp_angle_mem_qbar
import Theorems.Thm_RH_PhaseIndependence_exp_log_goldenRatio_complex
import Theorems.Thm_RH_PhaseIndependence_isAlgebraic_goldenRatio
import Theorems.Thm_RH_PhaseIndependence_negI_ne_zero
import Theorems.Thm_RH_PhaseIndependence_rat_of_qbar
import Theorems.Thm_RH_PhaseIndependence_euler_bridge
import Theorems.Thm_RH_PhaseIndependence_log_goldenRatio_pos

/-!
# GoldenWick: the golden Wick pair `log φ`, `θ₅ = arccos(1/√5)` against the circle

Tom, 2026-12-13 (relayed): "Yes, send it", for the golden Wick pair of his `ym_gap` repository
(`YangMills.BisectorWick`, `YangMills.GoldenDescent`), restated here on our pin.

Unconditional:
* `tanh_log_goldenRatio`: `tanh(log φ) = 1/√5`; `cos_theta5`: `cos θ₅ = 1/√5`; so `tanh(log φ) = cos θ₅`
  (`tanh_log_goldenRatio_eq_cos_theta5`), and the same on the golden Kerr touch (`golden_kerr_touch_tanh`).
* `theta5_add_arcsin`: `θ₅ + arcsin(1/√5) = π/2` (the Wick angle and its complement); `theta5_eq_arctan_two`: `θ₅ = arctan 2`.
* `exp_theta5_mem_qbar`: `e^{iθ₅}` is algebraic, a root of `z² − (2/√5) z + 1` (the Hecke angle of `λ = 2` at `q = 5`).
* `theta5_div_pi_not_rat`: `θ₅` is not a rational multiple of `π` (else `2 cos θ₅ = 2/√5` is an algebraic integer by Mathlib's
  `Real.isIntegral_two_mul_cos_rat_mul_pi`, and its square `4/5` would be an integer); `golden_wick_linearIndependent`.

Door (OpenAI's `OAILogIndependence` as hypothesis):
* `golden_wick_of_logIndependence`: `log φ`, `θ₅`, `π` are algebraically independent over `ℚ`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.PhaseIndependence

open scoped Real Complex
open Complex

local notation "ℚ̄" => algebraicClosure ℚ ℂ

/-- The Wick partner of the golden gap: `θ₅ = arccos(1/√5)`. -/
def theta5 : ℝ := Real.arccos (1 / Real.sqrt 5)

theorem sqrt_five_pos : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)

theorem one_div_sqrt_five_mem : -1 ≤ 1 / Real.sqrt 5 ∧ 1 / Real.sqrt 5 ≤ 1 := by
  have h5 : 1 ≤ Real.sqrt 5 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt (by norm_num)
  constructor
  · have : 0 < 1 / Real.sqrt 5 := by positivity
    linarith
  · rw [div_le_one sqrt_five_pos]; exact h5

/-- **`tanh(log φ) = 1/√5`**: the golden touch's hyperbolic tangent. On the phase route: half the golden gap
`m₅ = 2 log φ` of `ym_gap` is the record's golden touch, and its `tanh` is the cosine of the Wick partner `θ₅`. -/
theorem tanh_log_goldenRatio : Real.tanh (Real.log Real.goldenRatio) = 1 / Real.sqrt 5 := by
  rw [Real.tanh_eq_sinh_div_cosh, euler_bridge.2.2.1, euler_bridge.2.2.2.1]
  have := sqrt_five_pos
  field_simp

/-- **`cos θ₅ = 1/√5`.** -/
theorem cos_theta5 : Real.cos theta5 = 1 / Real.sqrt 5 :=
  Real.cos_arccos one_div_sqrt_five_mem.1 one_div_sqrt_five_mem.2

/-- **The golden Wick pair**: `tanh(log φ) = cos θ₅`. On the phase route: the hyperbolic golden angle `log φ` and the circle
angle `θ₅` read the same number `1/√5`. -/
theorem tanh_log_goldenRatio_eq_cos_theta5 : Real.tanh (Real.log Real.goldenRatio) = Real.cos theta5 := by
  rw [tanh_log_goldenRatio, cos_theta5]

/-- **The Wick complement**: `θ₅ + arcsin(1/√5) = π/2`. -/
theorem theta5_add_arcsin : theta5 + Real.arcsin (1 / Real.sqrt 5) = π / 2 := by
  rw [theta5, Real.arcsin_eq_pi_div_two_sub_arccos]; ring

/-- `θ₅ = arctan 2`, the argument of the Gaussian integer `1 + 2i`. -/
theorem theta5_eq_arctan_two : theta5 = Real.arctan 2 := by
  have hc : Real.cos (Real.arctan 2) = 1 / Real.sqrt 5 := by
    rw [Real.cos_arctan]; norm_num
  rw [theta5, ← hc, Real.arccos_cos]
  · exact Real.arctan_nonneg.2 (by norm_num)
  · exact (Real.arctan_lt_pi_div_two _).le.trans (by linarith [Real.pi_pos])

/-- **The golden Kerr touch has `tanh = cos θ₅`**: for the Kerr hole of mass `M > 0` and spin `2M/√5`, the touch angle
`½ log(r₊/r₋)` has `tanh = 1/√5 = cos θ₅`. -/
theorem golden_kerr_touch_tanh {M : ℝ} (hM : 0 < M) :
    Real.tanh (Real.log (RH.KerrComplexTime.rp M (2 * M / Real.sqrt 5) /
        RH.KerrComplexTime.rm M (2 * M / Real.sqrt 5)) / 2) = Real.cos theta5 := by
  rw [RH.KerrComplexTime.golden_touch hM]
  exact tanh_log_goldenRatio_eq_cos_theta5

/-- **`e^{iθ₅}` is algebraic**: `2 = 2√5 cos θ₅`, so `θ₅` is the angle of the Hecke value `λ = 2` at `q = 5`, and
`e^{iθ₅}` is a root of `z² − (2/√5) z + 1`. -/
theorem exp_theta5_mem_qbar : cexp ((theta5 : ℂ) * I) ∈ ℚ̄ := by
  refine exp_angle_mem_qbar (lam := 2) (q := 5) (by norm_num) ?_ ?_ ?_
  · simpa using isAlgebraic_algebraMap (R := ℚ) (A := ℂ) (2 : ℚ)
  · simpa using isAlgebraic_algebraMap (R := ℚ) (A := ℂ) (5 : ℚ)
  · rw [cos_theta5]
    have := sqrt_five_pos
    field_simp

/-- **`θ₅` is not a rational multiple of `π`**: else `2 cos θ₅ = 2/√5` is an algebraic integer (Mathlib's
`Real.isIntegral_two_mul_cos_rat_mul_pi`), so its square `4/5`, rational, would be an integer. On the phase route: the
golden Wick angle never closes against the circle. -/
theorem theta5_div_pi_not_rat : ¬ ∃ r : ℚ, theta5 = r * π := by
  rintro ⟨r, hr⟩
  have hint := Real.isIntegral_two_mul_cos_rat_mul_pi r
  rw [← hr, cos_theta5] at hint
  have hsq : IsIntegral ℤ ((2 * (1 / Real.sqrt 5)) ^ 2) := hint.pow 2
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h45 : (2 * (1 / Real.sqrt 5)) ^ 2 = 4 / 5 := by
    rw [mul_pow, div_pow, one_pow, h5]; norm_num
  obtain ⟨k, hk⟩ : ∃ k : ℤ, (2 * (1 / Real.sqrt 5)) ^ 2 = k := by
    rw [← hsq.exists_int_iff_exists_rat]
    exact ⟨4 / 5, by rw [h45]; push_cast; ring⟩
  rw [h45] at hk
  have h4 : (4 : ℝ) = 5 * k := by linarith
  have : (4 : ℤ) = 5 * k := by exact_mod_cast h4
  omega

/-- **`θ₅/π` is irrational.** -/
theorem theta5_div_pi_irrational : Irrational (theta5 / π) := by
  rintro ⟨r, hr⟩
  exact theta5_div_pi_not_rat ⟨r, by rw [hr]; field_simp [Real.pi_ne_zero]⟩

/-- `log φ`, `iθ₅`, `iπ` are linearly independent over `ℚ`: the first is real and nonzero, the others imaginary, and
`θ₅/π` is irrational. -/
theorem golden_wick_linearIndependent :
    LinearIndependent ℚ ![((Real.log Real.goldenRatio : ℝ) : ℂ), I * (theta5 : ℂ), I * (π : ℂ)] := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, Rat.smul_def] at hg
  have hre := congrArg Complex.re hg
  have him := congrArg Complex.im hg
  simp only [add_re, add_im, mul_re, mul_im, ratCast_re, ratCast_im, ofReal_re, ofReal_im,
    I_re, I_im, zero_re, zero_im] at hre him
  have h0 : g 0 = 0 := by
    have : (g 0 : ℝ) * Real.log Real.goldenRatio = 0 := by linarith
    exact_mod_cast (mul_eq_zero.mp this).resolve_right log_goldenRatio_pos.ne'
  have him' : (g 1 : ℝ) * theta5 + (g 2 : ℝ) * π = 0 := by linarith
  have h1 : g 1 = 0 := by
    by_contra hne
    apply theta5_div_pi_not_rat
    refine ⟨-(g 2 / g 1), ?_⟩
    have hne' : (g 1 : ℝ) ≠ 0 := by exact_mod_cast hne
    push_cast
    field_simp
    linarith
  have h2 : g 2 = 0 := by
    rw [h1] at him'
    have : (g 2 : ℝ) * π = 0 := by simpa using him'
    exact_mod_cast (mul_eq_zero.mp this).resolve_right Real.pi_ne_zero
  intro i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

/-- **The golden Wick pair never closes** (door): under `OAILogIndependence`, applied to the logarithms `log φ` (of `φ`),
`iθ₅` (of `e^{iθ₅}`) and `iπ` (of `−1`), `log φ`, `θ₅` and `π` are algebraically independent over `ℚ̄`. On the phase route:
no polynomial with algebraic coefficients relates the golden touch, its Wick partner and the half-turn. -/
theorem golden_wick_qbar_of_logIndependence (h : OAILogIndependence.{0}) :
    AlgebraicIndependent ℚ̄ ![((Real.log Real.goldenRatio : ℝ) : ℂ), (theta5 : ℂ), (π : ℂ)] := by
  have hexp : ∀ i, cexp (![((Real.log Real.goldenRatio : ℝ) : ℂ), I * (theta5 : ℂ), I * (π : ℂ)] i) ∈ ℚ̄ := by
    intro i
    fin_cases i
    · rw [mem_algebraicClosure_iff]
      simpa [exp_log_goldenRatio_complex] using isAlgebraic_goldenRatio
    · simpa [mul_comm] using exp_theta5_mem_qbar
    · rw [mem_algebraicClosure_iff]
      show IsAlgebraic ℚ (cexp (I * (π : ℂ)))
      rw [mul_comm, Complex.exp_pi_mul_I]
      simpa using isAlgebraic_algebraMap (R := ℚ) (A := ℂ) (-1 : ℚ)
  have hA := h (Fin 3) _ hexp golden_wick_linearIndependent
  have hB := algebraicIndependent_mul_const hA ![1, negI, negI]
    (by intro i; fin_cases i <;> simp [negI_ne_zero])
  convert hB using 1
  funext i
  fin_cases i
  · simp
  · show (theta5 : ℂ) = algebraMap ℚ̄ ℂ negI * (I * (theta5 : ℂ))
    rw [show algebraMap ℚ̄ ℂ negI = -I from rfl]
    ring_nf
    rw [I_sq]
    ring
  · show (π : ℂ) = algebraMap ℚ̄ ℂ negI * (I * (π : ℂ))
    rw [show algebraMap ℚ̄ ℂ negI = -I from rfl]
    ring_nf
    rw [I_sq]
    ring

/-- **The golden Wick pair over `ℚ`** (door from `OAILogIndependence`): the real numbers `log φ`, `θ₅`, `π` are
algebraically independent over `ℚ`. -/
theorem golden_wick_of_logIndependence (h : OAILogIndependence.{0}) :
    AlgebraicIndependent ℚ ![Real.log Real.goldenRatio, theta5, π] := by
  refine algebraicIndependent_real_of_complex (rat_of_qbar ?_)
  convert golden_wick_qbar_of_logIndependence h using 1
  funext i
  fin_cases i <;> rfl

end RH.PhaseIndependence
