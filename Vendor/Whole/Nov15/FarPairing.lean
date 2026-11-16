-- VENDORED from intake/raw/plans_2026-11-15/one_sided_riesz/FarPairing.lean@98c6da18 (whole file, sealed as it is; source sha256 1da9bb843f2cce6cd7c37481a0efe2cb75174a6aaf3ca05fd2280179132c5f81): only the import lines are mapped to the
-- build's modules.
-- Generator: scripts/seal_whole.py. Do not edit; regenerate.
-- rh-lean's own (2026-11-15; Tom: "Go on"). The Weil form's far pairing as a dilation average of `ψ(x) − x`.
-- For smooth pieces `u` on `[0, a]` and `v` on `[0, b]`, the pairing of `u` with `v` translated by `T` is, by
-- `RH.CrossPairing.weilSB_of_disjoint_kernel`, the pole and trivial-zero kernel against the cross-correlation `X(y − T)`
-- minus the primes read on it. This file: the kernel `Fk X T t = t^(-1/2) X(log t − T)` and its derivative, the supports,
-- the prime sum as a finite sum, the pole integral in the variable `t = e^y`. Compile against `.lake/intake_build`.
-- Intake only: not built, not in the DAG.
import Vendor.Whole.Nov15.CrossSmooth

set_option autoImplicit false
noncomputable section

namespace RH.OneSided

open MeasureTheory Set Filter Topology
open RH.CrossPairing RH.LevinsonStep
open scoped ArithmeticFunction

variable {a b : ℝ} {u v : ℝ → ℝ}

/-! ### Pieces and their cross-correlation -/

/-- The derivative of a piece is a piece. -/
lemma isBump_deriv (hv : IsBump 0 b v) : IsBump 0 b (deriv v) := by
  refine ⟨(contDiff_infty_iff_deriv.mp hv.smooth).2, fun w hw => ?_⟩
  have hz : v =ᶠ[𝓝 w] fun _ => (0 : ℝ) := by
    rcases hw with hw | hw
    · exact Filter.eventually_of_mem (Iio_mem_nhds hw) (fun z hz => hv.support z (Or.inl hz))
    · exact Filter.eventually_of_mem (Ioi_mem_nhds hw) (fun z hz => hv.support z (Or.inr hz))
  rw [hz.deriv_eq]
  simp

/-- Translating the right piece translates the cross-correlation. -/
lemma crossCorr_shift (u v : ℝ → ℝ) (T y : ℝ) : crossCorr u (shift T v) y = crossCorr u v (y - T) := by
  unfold crossCorr shift
  refine integral_congr_ae (Eventually.of_forall fun w => ?_)
  show u w * v (w + y - T) = u w * v (w + (y - T))
  rw [add_sub_assoc]

lemma crossCorr_zero_left (hu : IsBump 0 a u) (hv : IsBump 0 b v) {r : ℝ} (hr : r < -a) :
    crossCorr u v r = 0 :=
  crossCorr_left_zero hu hv (by linarith)

lemma crossCorr_zero_right (hu : IsBump 0 a u) (hv : IsBump 0 b v) {r : ℝ} (hr : b < r) :
    crossCorr u v r = 0 :=
  crossCorr_far_zero hu hv (by linarith)

/-! ### The kernel in the variable `t` -/

/-- The far pairing's kernel in the variable `t = e^y`: `t^(-1/2) X(log t − T)`. -/
def Fk (X : ℝ → ℝ) (T t : ℝ) : ℝ := t ^ (-(1 / 2 : ℝ)) * X (Real.log t - T)

/-- Its derivative: `t^(-3/2) (X′(log t − T) − X(log t − T)/2)`. -/
def Fk' (X X' : ℝ → ℝ) (T t : ℝ) : ℝ :=
  t ^ (-(3 / 2 : ℝ)) * (X' (Real.log t - T) - X (Real.log t - T) / 2)

lemma hasDerivAt_Fk {X X' : ℝ → ℝ} (hX : ∀ r, HasDerivAt X (X' r) r) (T : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (Fk X T) (Fk' X X' T t) t := by
  have h1 : HasDerivAt (fun t : ℝ => t ^ (-(1 / 2 : ℝ))) (-(1 / 2 : ℝ) * t ^ (-(1 / 2 : ℝ) - 1)) t :=
    Real.hasDerivAt_rpow_const (Or.inl ht.ne')
  have h2 : HasDerivAt (fun t : ℝ => X (Real.log t - T)) (X' (Real.log t - T) * t⁻¹) t :=
    (hX _).comp t ((Real.hasDerivAt_log ht.ne').sub_const T)
  have h := h1.mul h2
  have e1 : t ^ (-(1 / 2 : ℝ) - 1) = t ^ (-(3 / 2 : ℝ)) := by norm_num
  have e2 : t ^ (-(1 / 2 : ℝ)) * t⁻¹ = t ^ (-(3 / 2 : ℝ)) := by
    rw [← Real.rpow_neg_one t, ← Real.rpow_add ht]
    norm_num
  refine h.congr_deriv ?_
  unfold Fk'
  rw [e1, ← e2]
  ring

lemma continuousOn_Fk' {X X' : ℝ → ℝ} (hXc : Continuous X) (hX'c : Continuous X') (T : ℝ) :
    ContinuousOn (Fk' X X' T) (Ioi 0) := by
  have hlog : ContinuousOn (fun t : ℝ => Real.log t - T) (Ioi 0) :=
    (Real.continuousOn_log.mono (fun t ht => ne_of_gt ht)).sub continuousOn_const
  have hp : ContinuousOn (fun t : ℝ => t ^ (-(3 / 2 : ℝ))) (Ioi 0) := fun t ht =>
    (Real.continuousAt_rpow_const t _ (Or.inl (ne_of_gt ht))).continuousWithinAt
  exact hp.mul ((hX'c.comp_continuousOn hlog).sub ((hXc.comp_continuousOn hlog).div_const 2))

lemma continuousOn_Fk {X : ℝ → ℝ} (hXc : Continuous X) (T : ℝ) : ContinuousOn (Fk X T) (Ioi 0) := by
  have hlog : ContinuousOn (fun t : ℝ => Real.log t - T) (Ioi 0) :=
    (Real.continuousOn_log.mono (fun t ht => ne_of_gt ht)).sub continuousOn_const
  have hp : ContinuousOn (fun t : ℝ => t ^ (-(1 / 2 : ℝ))) (Ioi 0) := fun t ht =>
    (Real.continuousAt_rpow_const t _ (Or.inl (ne_of_gt ht))).continuousWithinAt
  exact hp.mul (hXc.comp_continuousOn hlog)

lemma measurable_Fk' {X X' : ℝ → ℝ} (hXc : Continuous X) (hX'c : Continuous X') (T : ℝ) :
    Measurable (Fk' X X' T) :=
  (measurable_id.pow_const _).mul
    ((hX'c.measurable.comp (Real.measurable_log.sub_const T)).sub
      ((hXc.measurable.comp (Real.measurable_log.sub_const T)).div_const 2))

/-! ### The prime sum is a finite sum -/

/-- If `X` vanishes right of `log D − T`, the primes read on `X(log n − T)` are a finite sum of `Fk · Λ`. -/
lemma tsum_primes_eq (X : ℝ → ℝ) (T : ℝ) {D : ℝ} (hD : 0 < D)
    (hXz : ∀ r : ℝ, Real.log D - T < r → X r = 0) :
    ∑' n : ℕ, Λ n / Real.sqrt (n : ℝ) * X (Real.log (n : ℝ) - T)
      = ∑ k ∈ Finset.Icc 1 ⌊D⌋₊, Fk X T k * Λ k := by
  rw [tsum_eq_sum (s := Finset.Icc 1 ⌊D⌋₊)]
  · refine Finset.sum_congr rfl (fun k _ => ?_)
    unfold Fk
    rw [Real.sqrt_eq_rpow, Real.rpow_neg (Nat.cast_nonneg k), div_eq_mul_inv]
    ring
  · intro n hn
    rw [Finset.mem_Icc, not_and_or] at hn
    rcases hn with hn | hn
    · have h0 : n = 0 := by omega
      simp [h0]
    · have hlt : D < (n : ℝ) := by
        have := Nat.lt_of_floor_lt (Nat.lt_of_not_le hn)
        exact this
      have hlog : Real.log D < Real.log (n : ℝ) := Real.log_lt_log hD hlt
      rw [hXz _ (by linarith), mul_zero]

/-! ### The pole integral in the variable `t = e^y` -/

/-- `∫₀^B e^{y/2} X(y − T) dy = ∫₁^{e^B} Fk X T t dt`. -/
lemma integral_pole_eq {X : ℝ → ℝ} (hXc : Continuous X) (T B : ℝ) :
    ∫ y in (0 : ℝ)..B, Real.exp (y / 2) * X (y - T) = ∫ t in (1 : ℝ)..Real.exp B, Fk X T t := by
  have h := intervalIntegral.integral_comp_mul_deriv' (f := Real.exp) (f' := Real.exp) (g := Fk X T)
    (a := 0) (b := B) (fun y _ => Real.hasDerivAt_exp y) Real.continuous_exp.continuousOn
    ((continuousOn_Fk hXc T).mono (by
      rintro t ⟨y, _, rfl⟩
      exact Real.exp_pos y))
  rw [Real.exp_zero] at h
  rw [← h]
  refine intervalIntegral.integral_congr (fun y _ => ?_)
  show Real.exp (y / 2) * X (y - T) = Fk X T (Real.exp y) * Real.exp y
  unfold Fk
  rw [Real.log_exp, ← Real.exp_mul, mul_right_comm, ← Real.exp_add]
  congr 2
  ring

end RH.OneSided

#print axioms RH.OneSided.hasDerivAt_Fk
#print axioms RH.OneSided.tsum_primes_eq
#print axioms RH.OneSided.integral_pole_eq
