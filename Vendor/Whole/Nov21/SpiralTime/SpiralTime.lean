-- MOVED from intake/raw/plans_2026-11-21/spiral_time/SpiralTime.lean@b75b7a677 (whole file, raw).
import Vendor.Whole.Nov07.KerrComplexTime
import Theorems.Thm_RH_LevelThree_Band_Wire_weilForm_nonneg_of_le_seven_halves
import Theorems.Thm_RH_Thesis_TheSwing_stability_iff_rh
import Theorems.Thm_RH_Connections_thesisRH_iff_rh

/-!
# SpiralTime: an external time field that is a golden spiral

Tom, 2026-11-21: "if you assume an external time feild that is phi spiral it works".

The record's Kerr time flow (`RH.KerrComplexTime.compress_window`, `compress_to_base`) rescales a window by `e^{κT}`; at rate
`κ = log φ` and integer times `n` this is the golden spiral: turn `n` multiplies the window's variable by `φⁿ` and raises the
level to the power `φ^{−n}`.

* `turn_window`: turn `n` of a window of level `x` is a window of level `x^{φ^{−n}}`.
* `turned_nonneg`: once `φⁿ ≥ log x / log 2` the turned window lies at level `≤ 2`, where every window's Weil form is
  nonnegative (the record's `weilForm_nonneg_of_le_seven_halves`): along the spiral every window reaches the proved base.
* `SpiralTransport`: the assumption that the time field carries that positivity back: if the turned window is nonnegative at
  its level, so is the window at its own.
* `riemannHypothesis_of_spiralTransport`: the assumption gives RH (with `turned_nonneg`, then `stability_iff_rh`).
* `spiralTransport_iff_rh`: and it is equivalent to RH: the golden time field works exactly as far as RH holds.

On the proof path: the time field as a door; its open input, the transport of positivity along the spiral, is RH itself.
-/

set_option autoImplicit false
noncomputable section

namespace RH.SpiralTime

open RH.Thesis RH.KerrComplexTime

/-- Turn `n` of the golden spiral on a window: `w ↦ g(φⁿ w)`. -/
def turn (n : ℕ) (g : ℝ → ℝ) : ℝ → ℝ := fun w => g (Real.goldenRatio ^ n * w)

/-- The level after turn `n`: `x^{φ^{−n}}`. -/
def turnLevel (n : ℕ) (x : ℝ) : ℝ := x ^ Real.exp (-(Real.log Real.goldenRatio * n))

theorem phi_pow_eq_exp (n : ℕ) : Real.goldenRatio ^ n = Real.exp (Real.log Real.goldenRatio * n) := by
  rw [Real.exp_mul, Real.exp_log Real.goldenRatio_pos, Real.rpow_natCast]

/-- **Turn `n` of a window is a window**, of level `x^{φ^{−n}}`. -/
theorem turn_window {x : ℝ} (hx : 0 < x) (n : ℕ) {g : ℝ → ℝ} (hg : IsWindow x g) :
    IsWindow (turnLevel n x) (turn n g) := by
  have := compress_window hx (Real.log Real.goldenRatio) n hg
  unfold turnLevel turn
  simpa [phi_pow_eq_exp] using this

/-- **Along the spiral every window reaches the proved base.** Once `log x / log 2 ≤ φⁿ`, the turned window sits at a level
`≤ 2` and its Weil form is nonnegative. -/
theorem turned_nonneg {x : ℝ} (hx : 1 < x) (n : ℕ) (hn : Real.log x / Real.log 2 ≤ Real.goldenRatio ^ n)
    {g : ℝ → ℝ} (hg : IsWindow x g) : 0 ≤ weilForm (turnLevel n x) (turn n g) := by
  have hκ : 0 < Real.log Real.goldenRatio := Real.log_pos Real.one_lt_goldenRatio
  have hlx : 0 < Real.log x / Real.log 2 := div_pos (Real.log_pos hx) (Real.log_pos (by norm_num))
  have hT : Real.log (Real.log x / Real.log 2) / Real.log Real.goldenRatio ≤ (n : ℝ) := by
    rw [div_le_iff₀ hκ]
    have := Real.log_le_log hlx hn
    rw [Real.log_pow] at this
    linarith
  obtain ⟨h1, h2⟩ := compress_level hx hκ hT
  have hw := turn_window (by linarith) n hg
  exact RH.LevelThree.Band.Wire.weilForm_nonneg_of_le_seven_halves h1 (by linarith) _ hw

/-- **The assumption: the golden time field carries positivity back.** For every window, every turn that reaches the
base: if the turned window's Weil form is nonnegative, so is the window's. -/
def SpiralTransport : Prop :=
  ∀ x : ℝ, 1 < x → ∀ g : ℝ → ℝ, IsWindow x g → ∀ n : ℕ, Real.log x / Real.log 2 ≤ Real.goldenRatio ^ n →
    0 ≤ weilForm (turnLevel n x) (turn n g) → 0 ≤ weilForm x g

/-- Some turn of the golden spiral reaches the base. -/
theorem exists_turn (y : ℝ) : ∃ n : ℕ, y ≤ Real.goldenRatio ^ n :=
  pow_unbounded_of_one_lt y Real.one_lt_goldenRatio |>.imp fun _ h => h.le

/-- **Door: the golden time field gives RH.** -/
theorem riemannHypothesis_of_spiralTransport (h : SpiralTransport) : _root_.RiemannHypothesis := by
  refine RH.Connections.thesisRH_iff_rh.1 (RH.Thesis.TheSwing.stability_iff_rh.1 fun x hx g hg => ?_)
  obtain ⟨n, hn⟩ := exists_turn (Real.log x / Real.log 2)
  exact h x hx g hg n hn (turned_nonneg hx n hn hg)

/-- **The golden time field works exactly as far as RH holds.** -/
theorem spiralTransport_iff_rh : SpiralTransport ↔ _root_.RiemannHypothesis := by
  refine ⟨riemannHypothesis_of_spiralTransport, fun hRH => ?_⟩
  have hst := RH.Thesis.TheSwing.stability_iff_rh.2 (RH.Connections.thesisRH_iff_rh.2 hRH)
  exact fun x hx g hg _ _ _ => hst x hx g hg

/-! ## In half steps

Tom, 2026-11-21: "yep but only in half steps". A half step of the spiral rescales by `φ^{1/2}` (the Kerr time flow at rate
`log φ / 2`, unit time): `w ↦ g(φ^{1/2} w)` at level `x^{φ^{−1/2}}`. The transport is asked only one half step at a time. -/

/-- The rate of a half step: `log φ / 2`. -/
def kh : ℝ := Real.log Real.goldenRatio / 2

/-- `j` half steps on a window: `w ↦ g(e^{j log φ / 2} w) = g(φ^{j/2} w)`. -/
def hstep (j : ℕ) (g : ℝ → ℝ) : ℝ → ℝ := fun w => g (Real.exp (kh * j) * w)

/-- The level after `j` half steps: `x^{φ^{−j/2}}`. -/
def hlevel (j : ℕ) (x : ℝ) : ℝ := x ^ Real.exp (-(kh * j))

theorem kh_pos : 0 < kh := div_pos (Real.log_pos Real.one_lt_goldenRatio) two_pos

theorem hstep_succ (j : ℕ) (g : ℝ → ℝ) : hstep 1 (hstep j g) = hstep (j + 1) g := by
  funext w
  simp only [hstep, Nat.cast_succ]
  congr 1
  rw [← mul_assoc, ← Real.exp_add]
  ring_nf

theorem hlevel_succ {x : ℝ} (hx : 0 < x) (j : ℕ) : hlevel 1 (hlevel j x) = hlevel (j + 1) x := by
  simp only [hlevel, Nat.cast_succ]
  rw [← Real.rpow_mul hx.le, ← Real.exp_add]
  ring_nf

theorem hlevel_gt_one {x : ℝ} (hx : 1 < x) (j : ℕ) : 1 < hlevel j x :=
  Real.one_lt_rpow hx (Real.exp_pos _)

theorem hstep_window {x : ℝ} (hx : 0 < x) (j : ℕ) {g : ℝ → ℝ} (hg : IsWindow x g) : IsWindow (hlevel j x) (hstep j g) :=
  compress_window hx kh j hg

/-- **The assumption, one half step at a time.** For every window of every level, if its half-stepped window is nonnegative at
its level, so is the window at its own. -/
def HalfStepTransport : Prop :=
  ∀ x : ℝ, 1 < x → ∀ g : ℝ → ℝ, IsWindow x g → 0 ≤ weilForm (hlevel 1 x) (hstep 1 g) → 0 ≤ weilForm x g

/-- Half steps chain: from `j + m` half steps back to `j`. -/
theorem halfStep_chain (h : HalfStepTransport) {x : ℝ} (hx : 1 < x) {g : ℝ → ℝ} (hg : IsWindow x g) (m : ℕ) :
    ∀ j : ℕ, 0 ≤ weilForm (hlevel (j + m) x) (hstep (j + m) g) → 0 ≤ weilForm (hlevel j x) (hstep j g) := by
  induction m with
  | zero => intro j hj; simpa using hj
  | succ m ih =>
    intro j hj
    have hj1 : 0 ≤ weilForm (hlevel (j + 1) x) (hstep (j + 1) g) := by
      apply ih (j + 1)
      rwa [show j + 1 + m = j + (m + 1) by ring]
    have hx0 : 0 < x := by linarith
    have := h (hlevel j x) (hlevel_gt_one hx j) (hstep j g) (hstep_window hx0 j hg)
    rw [hstep_succ, hlevel_succ hx0] at this
    exact this hj1

/-- Enough half steps reach the base. -/
theorem hstep_base {x : ℝ} (hx : 1 < x) {g : ℝ → ℝ} (hg : IsWindow x g) :
    ∃ m : ℕ, 0 ≤ weilForm (hlevel m x) (hstep m g) := by
  obtain ⟨m, hm⟩ := exists_nat_ge (Real.log (Real.log x / Real.log 2) / kh)
  refine ⟨m, ?_⟩
  obtain ⟨h1, h2⟩ := compress_level hx kh_pos hm
  exact RH.LevelThree.Band.Wire.weilForm_nonneg_of_le_seven_halves h1 (by linarith) _ (hstep_window (by linarith) m hg)

/-- **Door: the spiral in half steps gives RH.** One half step at a time, from the base back up to every window. -/
theorem riemannHypothesis_of_halfStepTransport (h : HalfStepTransport) : _root_.RiemannHypothesis := by
  refine RH.Connections.thesisRH_iff_rh.1 (RH.Thesis.TheSwing.stability_iff_rh.1 fun x hx g hg => ?_)
  obtain ⟨m, hm⟩ := hstep_base hx hg
  have h0 : hlevel 0 x = x := by simp [hlevel]
  have g0 : hstep 0 g = g := by funext w; simp [hstep]
  have := halfStep_chain h hx hg m 0 (by simpa using hm)
  rwa [h0, g0] at this

/-- **In half steps, still exactly RH.** -/
theorem halfStepTransport_iff_rh : HalfStepTransport ↔ _root_.RiemannHypothesis := by
  refine ⟨riemannHypothesis_of_halfStepTransport, fun hRH => ?_⟩
  have hst := RH.Thesis.TheSwing.stability_iff_rh.2 (RH.Connections.thesisRH_iff_rh.2 hRH)
  exact fun x hx g hg _ => hst x hx g hg

end RH.SpiralTime
