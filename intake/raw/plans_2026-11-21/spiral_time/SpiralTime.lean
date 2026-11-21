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
  nonnegative (the sealed `weilForm_nonneg_of_le_seven_halves`): along the spiral every window reaches the proved base.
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

end RH.SpiralTime
