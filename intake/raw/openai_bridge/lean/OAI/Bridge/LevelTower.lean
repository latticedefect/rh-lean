import OAI.Bridge.PhotonWallBox
import OAI.Bridge.PhotonLevelSignal

/-!
# The concrete photon levels as a `PhotonSignalTower` (2026-10-21)

`PhotonLevelSignal` turns the CM(−108) photon levels `P_k : PhotonLevel photonTargetEta0` into a
`HalfConnect.SignalTower` with `G_k = 1/R_k`. `PhotonWallBox` works on a `PhotonSignalTower`. This file builds that
tower from the same levels, so the box reduction applies to the actual levels.

* `norm_E_ge_three` (**proved**): `‖E(s)‖ ≥ ½` on `Re s = 3`.
* `eventually_line_lower` (**proved**): eventually `‖R_k(s)‖ ≥ 1/(2·bound(3))` on `Re s = 3`, uniformly in `Im s`.
  Same proof as `PhotonLevelSignal.eventually_line_bound`.
* `levelTower` (**defined, all fields proved**): `R_k := E · R_{k+K}`, with `K` the level from which that bound
  holds. Its `G_k = E/(E·R_{k+K}) = 1/R_{k+K}` on `Re s = 3` (`levelTower_G`).
* `riemannHypothesis_of_level_boxes` (**proved**): (i) and (ii) for the actual levels give RH, through
  `PhotonWallBox` and `RHTie`. For each `ω ∈ (0, 1]` and each level, there must be a `G̃_k` that is analytic on
  `[½ + ω, 3] × [−√(5 log N_k), √(5 log N_k)]`, equal to `1/R_k` on `Re w = 3`, and bounded by `M e^{(Im w)²/2}` there,
  with one `M` for all `k`.

Hypotheses on the levels, as in `PhotonLevelSignal`: `‖S_k(n)‖ ≤ A n^α` with `α < 2`, `N_k → ∞`, `q_k → ∞`.
-/

namespace OAI

noncomputable section
open Filter Topology Complex

namespace Bridge.LevelTower
open SevenEighths SevenEighths.HeckeFamily Bridge.Hurwitz Bridge.PhotonSector Bridge.PhotonRenorm
  Bridge.PhotonSignal Bridge.PhotonLevelSignal Bridge.PhotonLevels Bridge.PhotonEta0 Bridge.PhotonWallBox
  Bridge.RHTie

/-- On `Re s = 3`, `‖1 − aT + pT²‖ ≥ 1 − |a|p^{−3} − p·p^{−6}`. -/
theorem norm_heckePoly_ge_three (a : ℝ) {p : ℕ} (hp : 0 < p) {s : ℂ} (hs : s.re = 3) :
    1 - |a| * (p : ℝ) ^ (-(3 : ℝ)) - (p : ℝ) * ((p : ℝ) ^ (-(3 : ℝ))) ^ 2 ≤ ‖heckePoly a p s‖ := by
  have hT : ‖(p : ℂ) ^ (-s)‖ = (p : ℝ) ^ (-(3 : ℝ)) := by
    rw [Complex.norm_natCast_cpow_of_pos hp, Complex.neg_re, hs]
  set u : ℂ := (a : ℂ) * (p : ℂ) ^ (-s)
  set v : ℂ := (p : ℂ) * ((p : ℂ) ^ (-s)) ^ 2
  have hu : ‖u‖ = |a| * (p : ℝ) ^ (-(3 : ℝ)) := by
    simp only [u, norm_mul, Complex.norm_real, Real.norm_eq_abs, hT]
  have hv : ‖v‖ = (p : ℝ) * ((p : ℝ) ^ (-(3 : ℝ))) ^ 2 := by
    simp only [v, norm_mul, norm_pow, Complex.norm_natCast, hT]
  have key : (1 : ℂ) = (1 - u + v) + u - v := by ring
  have h1 : (1 : ℝ) ≤ ‖1 - u + v‖ + ‖u‖ + ‖v‖ := by
    calc (1 : ℝ) = ‖(1 : ℂ)‖ := norm_one.symm
      _ = ‖(1 - u + v) + u - v‖ := by rw [← key]
      _ ≤ ‖(1 - u + v) + u‖ + ‖v‖ := norm_sub_le _ _
      _ ≤ ‖1 - u + v‖ + ‖u‖ + ‖v‖ := by gcongr; exact norm_add_le _ _
  show _ ≤ ‖1 - u + v‖
  rw [hu, hv] at h1
  linarith

theorem rpow_neg_three (p : ℕ) : (p : ℝ) ^ (-(3 : ℝ)) = ((p : ℝ) ^ 3)⁻¹ := by
  rw [Real.rpow_neg (Nat.cast_nonneg p), show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]

/-- **`‖E(s)‖ ≥ ½` on `Re s = 3`.** -/
theorem norm_E_ge_three {s : ℂ} (hs : s.re = 3) : 1 / 2 ≤ ‖E s‖ := by
  unfold E
  rw [norm_mul]
  have h2 := norm_heckePoly_ge_three 0 (p := 2) (by norm_num) hs
  have h3 := norm_heckePoly_ge_three 1 (p := 3) (by norm_num) hs
  rw [rpow_neg_three] at h2 h3
  norm_num at h2 h3
  nlinarith [norm_nonneg (heckePoly 0 2 s), norm_nonneg (heckePoly 1 3 s)]

section Tower
variable (levels : ℕ → PhotonLevel photonTargetEta0) {A α : ℝ} (hα : α < 2)
  (hS : ∀ k n, 1 ≤ n → ‖(levels k).S n‖ ≤ A * (n : ℝ) ^ α)
  (hN : Tendsto (fun k => (levels k).N) atTop atTop)
  (hq : Tendsto (fun k => (levels k).q) atTop atTop)
include hα hS hN hq

/-- **The levels are eventually bounded below on `Re s = 3`.** -/
theorem eventually_line_lower :
    ∀ᶠ k in atTop, ∀ s : ℂ, s.re = 3 →
      (HeckeReciprocalBound.bound 3)⁻¹ / 2 ≤ ‖(levels k).R s‖ := by
  have hβ := bound_three_pos
  have hA := A_nonneg levels hS
  have hb := bEta0_bound_of_levels levels hS hN
  have hβ2 : 0 < (HeckeReciprocalBound.bound 3)⁻¹ / 2 := half_pos (inv_pos.mpr hβ)
  filter_upwards [(err_tendsto levels A α hN hq).eventually (gt_mem_nhds hβ2)] with k hk s hs
  have h1 := norm_R_sub_L_le (levels k) hα hA (hS k) hb hs
  have h2 := LFunction_eta0_lower hs
  have := norm_sub_norm_le (LFunction η₀ s) ((levels k).R s)
  rw [norm_sub_rev] at this
  linarith

/-- The level from which the lower bound holds. -/
def start : ℕ := Classical.choose (eventually_atTop.mp (eventually_line_lower levels hα hS hN hq))

theorem start_spec : ∀ k ≥ start levels hα hS hN hq, ∀ s : ℂ, s.re = 3 →
    (HeckeReciprocalBound.bound 3)⁻¹ / 2 ≤ ‖(levels k).R s‖ :=
  Classical.choose_spec (eventually_atTop.mp (eventually_line_lower levels hα hS hN hq))

/-- `R_k → L(η₀)` on `Re s = 3`. -/
theorem R_tendsto {s : ℂ} (hs : s.re = 3) :
    Tendsto (fun k => (levels k).R s) atTop (𝓝 (LFunction η₀ s)) := by
  have h0 : s ≠ 0 := by intro h; rw [h] at hs; simp at hs
  have h1 : s ≠ 1 := by intro h; rw [h] at hs; simp at hs
  have hL : LFunction η₀ s ≠ 0 := LFunction_ne_zero_of_one_lt_re η₀ (by rw [hs]; norm_num)
  have h := line_tendsto levels hα hS hN hq hs
  rw [HeckeReciprocal.reciprocal_eq_inv η₀ h0 h1] at h
  simpa using h.inv₀ (inv_ne_zero hL)

/-- **The concrete photon levels as a `PhotonSignalTower`.** -/
def levelTower : PhotonSignalTower where
  R k s := E s * (levels (k + start levels hα hS hN hq)).R s
  line_continuous k := by
    have h := line_continuous (levels (k + start levels hα hS hN hq)) hα (hS _)
    simp only [Complex.ofReal_ofNat] at h
    exact (E_differentiable.continuous.comp (by fun_prop)).mul h
  line_tendsto s hs := by
    have h := (R_tendsto levels hα hS hN hq hs).comp (tendsto_add_atTop_nat (start levels hα hS hN hq))
    have h2 := (tendsto_const_nhds (x := E s)).mul h
    simpa [Lstar, mul_comm] using h2
  δ := (HeckeReciprocalBound.bound 3)⁻¹ / 4
  δ_pos := by have := bound_three_pos; positivity
  line_lower k s hs := by
    have hR := start_spec levels hα hS hN hq (k + start levels hα hS hN hq) (Nat.le_add_left _ _) s hs
    have hE := norm_E_ge_three hs
    rw [norm_mul]
    have hβ := bound_three_pos
    have h0 : 0 ≤ (HeckeReciprocalBound.bound 3)⁻¹ / 2 := by positivity
    calc (HeckeReciprocalBound.bound 3)⁻¹ / 4 = 1 / 2 * ((HeckeReciprocalBound.bound 3)⁻¹ / 2) := by ring
      _ ≤ ‖E s‖ * ‖(levels (k + start levels hα hS hN hq)).R s‖ :=
          mul_le_mul hE hR h0 (norm_nonneg _)
  N k := (levels (k + start levels hα hS hN hq)).N
  N_tendsto := hN.comp (tendsto_add_atTop_nat _)

/-- **The tower's `G_k` is `1/R` of the level** on `Re s = 3`. -/
theorem levelTower_G (k : ℕ) {s : ℂ} (hs : s.re = 3) :
    (levelTower levels hα hS hN hq).G k s = ((levels (k + start levels hα hS hN hq)).R s)⁻¹ := by
  have hE : E s ≠ 0 := fun h => by
    have := norm_E_ge_three hs; rw [h, norm_zero] at this; norm_num at this
  show E s / (E s * (levels (k + start levels hα hS hN hq)).R s) = _
  rw [div_mul_eq_div_div, div_self hE, one_div]

/-- **RH from (i) and (ii) on the actual photon levels.** -/
theorem riemannHypothesis_of_level_boxes
    (hbox : ∀ ω : ℝ, 0 < ω → ω ≤ 1 → ∃ M : ℝ, 0 ≤ M ∧ ∀ k, ∃ Gt : ℂ → ℂ,
      DifferentiableOn ℂ Gt (box (1 / 2 + ω) 0 √(5 * Real.log (levels k).N)) ∧
      (∀ y : ℝ, Gt (((3 : ℝ) : ℂ) + y * I) = ((levels k).R (((3 : ℝ) : ℂ) + y * I))⁻¹) ∧
      ∀ w ∈ box (1 / 2 + ω) 0 √(5 * Real.log (levels k).N), ‖Gt w‖ ≤ M * Real.exp (w.im ^ 2 / 2)) :
    RiemannHypothesis := by
  refine riemannHypothesis_of_boxes (levelTower levels hα hS hN hq) 0 fun ω hω hω1 => ?_
  obtain ⟨M, hM, hk⟩ := hbox ω hω hω1
  refine ⟨M, hM, fun k => ?_⟩
  obtain ⟨Gt, hGt, hGe, hGb⟩ := hk (k + start levels hα hS hN hq)
  refine ⟨Gt, hGt, fun y => ?_, hGb⟩
  rw [hGe y, levelTower_G levels hα hS hN hq k (by simp)]

end Tower

end Bridge.LevelTower

end

end OAI

#print axioms OAI.Bridge.LevelTower.norm_E_ge_three
#print axioms OAI.Bridge.LevelTower.levelTower
#print axioms OAI.Bridge.LevelTower.riemannHypothesis_of_level_boxes
