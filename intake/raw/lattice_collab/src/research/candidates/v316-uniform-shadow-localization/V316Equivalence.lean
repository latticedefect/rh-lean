import V316Split
import OneSidedProjectedMellin

/-!
V316 (T4): for every globally fixed real `σ`, the imported literal V305 predicate
`V305.OneSidedProjectedTwoWidthBound σ` is equivalent to the same one-sided bound
on the large-sender remainder `R_{Y_η(ε)}(x, w)`, with `η(ε) = min (ε/2) (1/4)`,
`δ(ε) = ε - η(ε)` and `K_ε = 4 M0 (log 2 + 1/δ)`.

Same quantifier order, same guards `0 ≤ C`, `256 ≤ X0`, `w = 2 ∨ w = 4`, same `σ` in
both directions. Neither predicate is proved here; `LargeSenderBound 0` holds trivially,
so an existential over `σ` would be insufficient.
-/

noncomputable section
open Finset
open scoped BigOperators

namespace DesertTargetAudit.V316

/-- Cutoff exponent `η(ε) = min (ε/2) (1/4)`. -/
def etaOf (ε : ℝ) : ℝ := min (ε / 2) (1 / 4)

/-- Absorption constant `K_ε = 4 M0 (log 2 + 1/δ)`, `δ = ε - η(ε)`. -/
def absorbConst (ε : ℝ) : ℝ := 4 * V298.M0 * (Real.log 2 + 1 / (ε - etaOf ε))

/-- `L_σ`: the V305 quantifier shape with `Dtilde x w f` replaced by `R_{Y_η(ε)}(x, w)`. -/
def LargeSenderBound (σ : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C X0 : ℝ, 0 ≤ C ∧ 256 ≤ X0 ∧
    ∀ x : ℝ, X0 ≤ x → ∀ w : ℝ, (w = 2 ∨ w = 4) →
      σ * largeShadow x w (cutoff (etaOf ε) x w) ≤ C * x ^ ε

theorem etaOf_pos {ε : ℝ} (hε : 0 < ε) : 0 < etaOf ε :=
  lt_min (by linarith) (by norm_num)

theorem etaOf_le_quarter (ε : ℝ) : etaOf ε ≤ 1 / 4 := min_le_right _ _

theorem etaOf_lt {ε : ℝ} (hε : 0 < ε) : etaOf ε < ε :=
  lt_of_le_of_lt (min_le_left _ _) (by linarith)

theorem delta_pos {ε : ℝ} (hε : 0 < ε) : 0 < ε - etaOf ε := by
  have := etaOf_lt hε
  linarith

theorem absorbConst_nonneg {ε : ℝ} (hε : 0 < ε) : 0 ≤ absorbConst ε := by
  unfold absorbConst
  have hM := V298.M0_nonneg
  have hl : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hd : 0 ≤ 1 / (ε - etaOf ε) := le_of_lt (one_div_pos.mpr (delta_pos hε))
  exact mul_nonneg (mul_nonneg (by norm_num) hM) (add_nonneg hl hd)

/-- Explicit log absorption `log (2x) ≤ (log 2 + 1/δ) x^δ` for `x ≥ 1`, `δ > 0`. -/
theorem log_two_mul_le {x δ : ℝ} (hx : 1 ≤ x) (hδ : 0 < δ) :
    Real.log (2 * x) ≤ (Real.log 2 + 1 / δ) * x ^ δ := by
  have hx0 : 0 < x := by linarith
  rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hx0.ne']
  have h1 : Real.log x ≤ x ^ δ / δ := Real.log_le_rpow_div hx0.le hδ
  have h2 : 1 ≤ x ^ δ := Real.one_le_rpow hx hδ.le
  have h3 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have h4 : Real.log 2 ≤ Real.log 2 * x ^ δ := le_mul_of_one_le_right h3 h2
  calc
    _ ≤ Real.log 2 * x ^ δ + x ^ δ / δ := add_le_add h4 h1
    _ = _ := by ring

/-- `|S_{Y_η(ε)}| ≤ K_ε x^ε` for real `x ≥ 256`, both widths. -/
theorem smallShadow_cutoff_abs_le_rpow {x w ε : ℝ} (hε : 0 < ε) (hx : 256 ≤ x)
    (hw : w = 2 ∨ w = 4) :
    |smallShadow x w (cutoff (etaOf ε) x w)| ≤ absorbConst ε * x ^ ε := by
  have hx0 : 0 < x := by linarith
  have h := smallShadow_cutoff_abs_le_rpow_log (etaOf ε) hx hw
  have hlog := log_two_mul_le (by linarith : (1 : ℝ) ≤ x) (delta_pos hε)
  have hA : 0 ≤ 4 * V298.M0 * x ^ etaOf ε :=
    mul_nonneg (by linarith [V298.M0_nonneg]) (Real.rpow_nonneg hx0.le _)
  have hsum : etaOf ε + (ε - etaOf ε) = ε := by ring
  calc
    _ ≤ 4 * V298.M0 * x ^ etaOf ε * Real.log (2 * x) := h
    _ ≤ 4 * V298.M0 * x ^ etaOf ε *
          ((Real.log 2 + 1 / (ε - etaOf ε)) * x ^ (ε - etaOf ε)) :=
      mul_le_mul_of_nonneg_left hlog hA
    _ = absorbConst ε * (x ^ etaOf ε * x ^ (ε - etaOf ε)) := by
      unfold absorbConst
      ring
    _ = absorbConst ε * x ^ ε := by rw [← Real.rpow_add hx0, hsum]

/-- **(T4)** For every fixed real `σ`, the literal V305 predicate is equivalent to the
one-sided large-sender bound `L_σ`, with the same `σ`, quantifier order and guards. -/
theorem oneSided_iff_largeSender (σ : ℝ) :
    V305.OneSidedProjectedTwoWidthBound σ ↔ LargeSenderBound σ := by
  unfold V305.OneSidedProjectedTwoWidthBound LargeSenderBound
  constructor
  · intro h ε hε
    obtain ⟨C, X0, hC, hX0, hb⟩ := h ε hε
    refine ⟨C + |σ| * absorbConst ε, X0,
      add_nonneg hC (mul_nonneg (abs_nonneg σ) (absorbConst_nonneg hε)), hX0, ?_⟩
    intro x hx w hw
    have hx256 : 256 ≤ x := hX0.trans hx
    have hx0 : 0 < x := by linarith
    have hsplit := Dtilde_eq_small_add_large w hx0 (cutoff_le_top (etaOf ε) x w)
    have hS := smallShadow_cutoff_abs_le_rpow hε hx256 hw
    have hD := hb x hx w hw
    have hσS : |σ * smallShadow x w (cutoff (etaOf ε) x w)| ≤
        |σ| * (absorbConst ε * x ^ ε) := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left hS (abs_nonneg σ)
    have hneg := neg_le_abs (σ * smallShadow x w (cutoff (etaOf ε) x w))
    calc
      σ * largeShadow x w (cutoff (etaOf ε) x w) =
          σ * V298.Dtilde x w V282.f - σ * smallShadow x w (cutoff (etaOf ε) x w) := by
        rw [hsplit]
        ring
      _ ≤ C * x ^ ε + |σ| * (absorbConst ε * x ^ ε) := by linarith
      _ = (C + |σ| * absorbConst ε) * x ^ ε := by ring
  · intro h ε hε
    obtain ⟨C, X0, hC, hX0, hb⟩ := h ε hε
    refine ⟨C + |σ| * absorbConst ε, X0,
      add_nonneg hC (mul_nonneg (abs_nonneg σ) (absorbConst_nonneg hε)), hX0, ?_⟩
    intro x hx w hw
    have hx256 : 256 ≤ x := hX0.trans hx
    have hx0 : 0 < x := by linarith
    have hsplit := Dtilde_eq_small_add_large w hx0 (cutoff_le_top (etaOf ε) x w)
    have hS := smallShadow_cutoff_abs_le_rpow hε hx256 hw
    have hR := hb x hx w hw
    have hσS : |σ * smallShadow x w (cutoff (etaOf ε) x w)| ≤
        |σ| * (absorbConst ε * x ^ ε) := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left hS (abs_nonneg σ)
    have hpos := le_abs_self (σ * smallShadow x w (cutoff (etaOf ε) x w))
    calc
      σ * V298.Dtilde x w V282.f =
          σ * largeShadow x w (cutoff (etaOf ε) x w) +
            σ * smallShadow x w (cutoff (etaOf ε) x w) := by
        rw [hsplit]
        ring
      _ ≤ C * x ^ ε + |σ| * (absorbConst ε * x ^ ε) := by linarith
      _ = (C + |σ| * absorbConst ε) * x ^ ε := by ring

/-- Guard documentation: `L_0` holds trivially, so `∃ σ, L_σ` carries no content;
the RH endpoint separately requires `σ = 1 ∨ σ = -1`. -/
theorem largeSenderBound_zero : LargeSenderBound 0 := by
  intro ε _hε
  refine ⟨0, 256, le_rfl, le_rfl, ?_⟩
  intro x _hx w _hw
  simp

end DesertTargetAudit.V316
