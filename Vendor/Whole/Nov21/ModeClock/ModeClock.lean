-- MOVED from intake/raw/plans_2026-11-21/mode_clock/ModeClock.lean@b75b7a677 (whole file, raw).
import Mathlib
import Theorems.Thm_RH_Counting_D_rh_iff_strip

/-!
# ModeClock: matter experiences time, the photon goes straight

Tom, 2026-11-21: "yeah it flows imaginary through time straight it doesn't experinece it.. matter experineces it".

A mode with spectral parameter `s` moves at the prime `p` by `p^(s−½)` (the record's light-cone coordinate, `RH.LightCone`):
in the prime's time `t = log p` it is the flow `t ↦ e^{(s−½)t}` (`flow`, `flow_log`). Split it into size and phase
(`flow_polar`): the size `e^{(σ−½)t}` (the boost) and the clock `γt` (the twist).

* Matter, `σ = ½`: the size stays `1` (`line_iff_unit`); the flow is all clock, and comes back with period `2π/γ`
  (`line_periodic`). It experiences time.
* Off the line the flow never repeats (`offLine_injective`); a real mode (the photon `s = 1`) has no clock at all: its flow
  stays on the positive real ray (`real_iff_ray`), a straight line, and reaches `√p` at `t = log p` (`photon_at_prime`).
  It does not experience time.
* So a flow comes back exactly on the line (`periodic_iff_line`), and RH is: every nontrivial zero's flow is a clock that
  comes back (`rh_iff_zeros_clocks`).
* Imaginary time: the flow at time `iτ` is the flow of the Wick-rotated mode `½ + i(s − ½)` at time `τ` (`flow_wick`). Wick
  rotation takes the real modes to the line and the line to the real modes (`wick_line_iff`, `wick_real_iff`): the photon
  in imaginary time is the mode `½ + i/2`, on the line (`wick_photon`). The record's `RH.KerrComplexTime.rotation_periodic`
  (in complex time the boost is a rotation) says the same at one horizon.
-/

namespace RH.ModeClock

open Real

/-- The flow of the mode `s` in the prime's time `t = log p`: `t ↦ e^{(s−½)t}`. -/
noncomputable def flow (s : ℂ) (t : ℝ) : ℂ := Complex.exp ((s - 1 / 2) * t)

/-- The mode's clock: the phase `γt` its flow has turned through by time `t`. -/
def clock (s : ℂ) (t : ℝ) : ℝ := s.im * t

/-- At `t = log p` the flow is the light-cone coordinate `p^(s−½)`. -/
theorem flow_log {p : ℝ} (hp : 0 < p) (s : ℂ) : flow s (Real.log p) = (p : ℂ) ^ (s - 1 / 2) := by
  unfold flow
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hp.ne'), ← Complex.ofReal_log hp.le, mul_comm]

/-- **Size and clock.** `e^{(s−½)t} = e^{(σ−½)t} · e^{iγt}`: the boost times the clock. -/
theorem flow_polar (s : ℂ) (t : ℝ) :
    flow s t = (Real.exp ((s.re - 1 / 2) * t) : ℂ) * Complex.exp (Complex.I * clock s t) := by
  unfold flow clock
  rw [Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  apply Complex.ext <;> simp

theorem norm_flow (s : ℂ) (t : ℝ) : ‖flow s t‖ = Real.exp ((s.re - 1 / 2) * t) := by
  unfold flow
  rw [Complex.norm_exp]
  congr 1
  simp

theorem flow_im (s : ℂ) (t : ℝ) : (flow s t).im = Real.exp ((s.re - 1 / 2) * t) * Real.sin (s.im * t) := by
  unfold flow
  rw [Complex.exp_im]
  congr 2 <;> simp

theorem flow_re (s : ℂ) (t : ℝ) : (flow s t).re = Real.exp ((s.re - 1 / 2) * t) * Real.cos (s.im * t) := by
  unfold flow
  rw [Complex.exp_re]
  congr 2 <;> simp

/-- **Matter keeps its size.** The flow stays on the unit circle exactly when the mode is on the line. -/
theorem line_iff_unit (s : ℂ) : s.re = 1 / 2 ↔ ∀ t : ℝ, ‖flow s t‖ = 1 := by
  constructor
  · intro h t
    rw [norm_flow, h, sub_self, zero_mul, Real.exp_zero]
  · intro h
    have h1 := h 1
    rw [norm_flow, mul_one, Real.exp_eq_one_iff] at h1
    linarith

theorem sub_half_of_line {s : ℂ} (hs : s.re = 1 / 2) : s - 1 / 2 = Complex.I * s.im := by
  apply Complex.ext <;> simp [hs]

/-- **Matter experiences time.** On the line, a twisting mode's flow comes back with period `2π/γ`. -/
theorem line_periodic {s : ℂ} (hs : s.re = 1 / 2) (hγ : s.im ≠ 0) : Function.Periodic (flow s) (2 * π / s.im) := by
  intro t
  have hγ' : (s.im : ℂ) ≠ 0 := by exact_mod_cast hγ
  unfold flow
  rw [sub_half_of_line hs]
  push_cast
  rw [show Complex.I * s.im * (t + 2 * π / s.im) = Complex.I * s.im * t + 2 * π * Complex.I by field_simp,
    Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

/-- **Off the line the flow never repeats.** -/
theorem offLine_injective {s : ℂ} (hs : s.re ≠ 1 / 2) : Function.Injective (flow s) := by
  intro t₁ t₂ h
  have h' := congrArg norm h
  rw [norm_flow, norm_flow, Real.exp_eq_exp] at h'
  exact mul_left_cancel₀ (sub_ne_zero.mpr hs) h'

/-- **The photon goes straight.** The flow stays on the real line exactly when the mode has no twist; then it is on the
positive ray. -/
theorem real_iff_ray (s : ℂ) : s.im = 0 ↔ ∀ t : ℝ, (flow s t).im = 0 ∧ 0 < (flow s t).re := by
  constructor
  · intro h t
    refine ⟨by rw [flow_im, h, zero_mul, Real.sin_zero, mul_zero], ?_⟩
    rw [flow_re, h, zero_mul, Real.cos_zero, mul_one]
    exact Real.exp_pos _
  · intro h
    by_contra hγ
    have h1 := (h (π / 2 / s.im)).1
    rw [flow_im, show s.im * (π / 2 / s.im) = π / 2 by field_simp, Real.sin_pi_div_two, mul_one] at h1
    exact (Real.exp_pos _).ne' h1

/-- The photon `s = 1` reaches `√p` at `t = log p`: the photon pair's horizon. -/
theorem photon_at_prime {p : ℝ} (hp : 0 < p) : flow 1 (Real.log p) = (Real.sqrt p : ℂ) := by
  unfold flow
  rw [show ((1 : ℂ) - 1 / 2) * (Real.log p : ℂ) = ((Real.log p / 2 : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_exp]
  congr 1
  rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hp]
  ring_nf

/-- **A flow comes back exactly on the line.** -/
theorem periodic_iff_line (s : ℂ) : (∃ T : ℝ, T ≠ 0 ∧ Function.Periodic (flow s) T) ↔ s.re = 1 / 2 := by
  constructor
  · rintro ⟨T, hT, hper⟩
    by_contra hs
    have := hper 0
    rw [zero_add] at this
    exact hT (offLine_injective hs this)
  · intro hs
    by_cases hγ : s.im = 0
    · refine ⟨1, one_ne_zero, fun t => ?_⟩
      unfold flow
      rw [sub_half_of_line hs, hγ]
      simp
    · exact ⟨2 * π / s.im, div_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hγ, line_periodic hs hγ⟩

/-- **Door: every zero experiences time.** RH holds iff every nontrivial zero's flow comes back. On the light-cone reading
of the Kerr / scattering route (beside `RH.LightCone.rh_iff_zeros_confined` and `RH.CrossThread.rh_iff_two_threads`). -/
theorem rh_iff_zeros_clocks :
    _root_.RiemannHypothesis ↔ ∀ ρ : ℂ, RH.Thesis.IsNontrivialZero ρ →
      ∃ T : ℝ, T ≠ 0 ∧ Function.Periodic (flow ρ) T := by
  rw [RH.Counting.D.rh_iff_strip]
  exact forall_congr' fun ρ => imp_congr_right fun _ => (periodic_iff_line ρ).symm

/-! ## Imaginary time -/

/-- Wick rotation about `½`: the mode `½ + i(s − ½)`. -/
noncomputable def wick (s : ℂ) : ℂ := 1 / 2 + Complex.I * (s - 1 / 2)

/-- **The flow in imaginary time.** The flow of `s` at time `iτ` is the flow of `wick s` at time `τ`. -/
theorem flow_wick (s : ℂ) (τ : ℝ) : Complex.exp ((s - 1 / 2) * (Complex.I * τ)) = flow (wick s) τ := by
  unfold flow wick
  congr 1
  ring

theorem wick_re (s : ℂ) : (wick s).re = 1 / 2 - s.im := by simp [wick]; ring
theorem wick_im (s : ℂ) : (wick s).im = s.re - 1 / 2 := by simp [wick]

/-- Wick rotation takes the real modes onto the line. -/
theorem wick_line_iff (s : ℂ) : (wick s).re = 1 / 2 ↔ s.im = 0 := by
  rw [wick_re]; constructor <;> intro h <;> linarith

/-- Wick rotation takes the line onto the real modes. -/
theorem wick_real_iff (s : ℂ) : (wick s).im = 0 ↔ s.re = 1 / 2 := by
  rw [wick_im]; constructor <;> intro h <;> linarith

/-- **The photon in imaginary time is on the line**, at height `½`: `wick 1 = ½ + i/2`. -/
theorem wick_photon : wick 1 = 1 / 2 + Complex.I / 2 := by
  unfold wick; ring

/-! ## Two snakes swap homes

Tom, 2026-11-21: "the birds flys away bbut the snake always finds it way home", "could be two snakes and swap homes".

A mode `s` and its functional-equation partner `1 − s̄` have the same twist `γ` and opposite boosts `±(σ − ½)`. -/

/-- The functional-equation partner `1 − s̄`. -/
def partner (s : ℂ) : ℂ := 1 - starRingEnd ℂ s

theorem partner_re (s : ℂ) : (partner s).re = 1 - s.re := by simp [partner]
theorem partner_im (s : ℂ) : (partner s).im = s.im := by simp [partner]
theorem partner_partner (s : ℂ) : partner (partner s) = s := by simp [partner]

/-- **The partner lives where the mode came from**: its flow at `t` is the mirror of the mode's flow at `−t`. -/
theorem flow_partner (s : ℂ) (t : ℝ) : flow (partner s) t = starRingEnd ℂ (flow s (-t)) := by
  unfold flow partner
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul, map_sub, map_neg, map_div₀, map_one, map_ofNat, Complex.conj_ofReal, Complex.ofReal_neg]
  ring

/-- **Together they are a pure twist**: `flow s t · flow (1 − s̄) t = e^{2iγt}`, whatever `σ`. -/
theorem pair_flow (s : ℂ) (t : ℝ) : flow s t * flow (partner s) t = Complex.exp (2 * Complex.I * s.im * t) := by
  unfold flow partner
  rw [← Complex.exp_add]
  congr 1
  have h : s - starRingEnd ℂ s = 2 * (s.im : ℂ) * Complex.I := by rw [Complex.sub_conj]; push_cast; ring
  linear_combination (t : ℂ) * h

/-- **The pair always comes home**: its flow keeps size one ... -/
theorem pair_unit (s : ℂ) (t : ℝ) : ‖flow s t * flow (partner s) t‖ = 1 := by
  rw [pair_flow, show (2 * Complex.I * s.im * t : ℂ) = ((2 * s.im * t : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

/-- ... and comes back with period `π/γ`. -/
theorem pair_periodic (s : ℂ) (hγ : s.im ≠ 0) :
    Function.Periodic (fun t : ℝ => flow s t * flow (partner s) t) (Real.pi / s.im) := by
  intro t
  have hγ' : (s.im : ℂ) ≠ 0 := by exact_mod_cast hγ
  simp only [pair_flow]
  push_cast
  rw [show 2 * Complex.I * s.im * (t + Real.pi / s.im) = 2 * Complex.I * s.im * t + 2 * Real.pi * Complex.I by
    field_simp, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

/-- **Off the line each snake alone never comes home, the pair always does.** -/
theorem offLine_pair {s : ℂ} (hs : s.re ≠ 1 / 2) :
    Function.Injective (flow s) ∧ Function.Injective (flow (partner s)) ∧
      ∀ t : ℝ, ‖flow s t * flow (partner s) t‖ = 1 := by
  refine ⟨offLine_injective hs, offLine_injective ?_, pair_unit s⟩
  rw [partner_re]
  intro h
  apply hs
  linarith

end RH.ModeClock
