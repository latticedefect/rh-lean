import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Order.MinMax

/-!
# The thesis's teeth as inputs to OpenAI's probe (2026-10-20)

The prime-power teeth `(Λ(n)/√n)(d I − T_n)` of the thesis, carried to OpenAI's family, would supply two inputs
to the high side of the probe:
* **counts** — rows with a zero at `δ = 2a − 1` above the floor number `U^{R(δ)}` with `R(δ) = max(0, 1 − cδ)`
  (`c = 1` is density-hypothesis strength);
* **floor cancellation** — the floor bin (all rows with no zero above `δ_f`) costs `U^{κ_f}` rows' worth, `κ_f < 1`.

`TeethDesign` is OpenAI's constraint system with these two inputs (low side with the unmarked `M − 1` penalty and
the marked-moment loss, small rows at `Re z = 17/50`, Gram length, prime supply, the floor bin, every bin above),
cubic theta gain `z₀ = 1/6`, exponent of `eq:common-high-exponent` at `d = h`.

* `teeth_fit_three_quarters` — with both inputs (`κ_f = ½`, `c = 2`, floor `δ_f = 1/5`) the system holds at
  `σ₀ = 3/4`;
* `floor_only_bound` — floor cancellation with density-hypothesis counts (`c = 1`) forces `σ₀ ≥ 5/6`;
* `counts_only_bound` — counts `c = 2` without floor cancellation (`κ_f = 1`) force `σ₀ ≥ 37/42`.

So the teeth fit OpenAI's architecture only if they deliver both inputs at once. Neither input is derived here.
-/

namespace OAI.Bridge.TeethFit

/-- `eq:common-high-exponent` at `d = h`, `z₀ = 1/6`; `q` mean amplitude, `R` row exponent, `κ` cross-row cost. -/
noncomputable def highE (σ0 ly ell h δ q R κ : ℝ) : ℝ :=
  (1 + δ) / 2 * (1 - ly) - (1 - δ) / 2 * ell - σ0 - (δ / 2 - q) * ell + h * (κ * R + δ / 2 - 1 / 6)

structure TeethDesign (κf c δf σ0 lx ly ell b P Pm h : ℝ) : Prop where
  nonneg : 0 ≤ lx ∧ 0 ≤ ly ∧ 0 ≤ ell ∧ 0 ≤ b ∧ 0 ≤ P ∧ 0 ≤ Pm ∧ 0 ≤ h
  ly_eq : ly = lx + b
  h_eq : h = 1 + ell - lx
  low : 1 - h / 6 + b / 12 + P + Pm ≤ σ0
  penalty : (lx + ly - 1) / 2 ≤ P
  marked : (1 + ell - 2 * (lx + ly)) / 8 ≤ Pm
  small_rows : h * (17 / 50 - 1 / 6) ≤ ly / 2
  gram : 11 * b / 6 ≤ ly
  supply : 7 * h ≤ 37 * ell
  floor : ∀ q : ℝ, 0 ≤ q → q ≤ δf / 2 → highE σ0 ly ell h δf q 1 κf ≤ 0
  bins : ∀ δ q : ℝ, δf ≤ δ → δ ≤ 5 / 6 → 0 ≤ q → q ≤ δ / 2 →
    highE σ0 ly ell h δ q (max 0 (1 - c * δ)) 1 ≤ 0

/-- **Both teeth inputs fit OpenAI's architecture at `σ₀ = 3/4`.** -/
theorem teeth_fit_three_quarters :
    TeethDesign (1 / 2) 2 (1 / 5) (3 / 4) (1 / 3) (2 / 3) (25 / 24) (1 / 3) 0 (1 / 192) (41 / 24) := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, ?_, ?_⟩
  · intro q hq0 hq1
    unfold highE
    nlinarith
  · intro δ q hδ1 hδ2 hq0 hq1
    unfold highE
    rcases le_total (1 - 2 * δ) 0 with h | h
    · rw [max_eq_left h]
      nlinarith
    · rw [max_eq_right h]
      nlinarith

/-- **Floor cancellation alone is not enough**: with density-hypothesis counts the boundary is at least `5/6`. -/
theorem floor_only_bound {σ0 lx ly ell b P Pm h : ℝ}
    (D : TeethDesign (1 / 2) 1 (1 / 5) σ0 lx ly ell b P Pm h) : 5 / 6 ≤ σ0 := by
  obtain ⟨⟨h1, h2, h3, h4, h5, h6, h7⟩, hly, hh, hlow, hpen, hmk, hsm, hgr, hsup, hfl, hbins⟩ := D
  have f0 := hfl 0 le_rfl (by norm_num)
  have f1 := hfl (1 / 10) (by norm_num) (by norm_num)
  have a0 := hbins (1 / 5) 0 le_rfl (by norm_num) le_rfl (by norm_num)
  have a1 := hbins (1 / 5) (1 / 10) le_rfl (by norm_num) (by norm_num) (by norm_num)
  have b0 := hbins (5 / 6) 0 (by norm_num) le_rfl le_rfl (by norm_num)
  have b1 := hbins (5 / 6) (5 / 12) (by norm_num) le_rfl (by norm_num) (by norm_num)
  unfold highE at f0 f1 a0 a1 b0 b1
  norm_num at a0 a1 b0 b1
  nlinarith

/-- **Counts alone are not enough**: without floor cancellation the boundary is at least `37/42`. -/
theorem counts_only_bound {σ0 lx ly ell b P Pm h : ℝ}
    (D : TeethDesign 1 2 (1 / 5) σ0 lx ly ell b P Pm h) : 37 / 42 ≤ σ0 := by
  obtain ⟨⟨h1, h2, h3, h4, h5, h6, h7⟩, hly, hh, hlow, hpen, hmk, hsm, hgr, hsup, hfl, hbins⟩ := D
  have f0 := hfl 0 le_rfl (by norm_num)
  have f1 := hfl (1 / 10) (by norm_num) (by norm_num)
  have a0 := hbins (1 / 2) 0 (by norm_num) (by norm_num) le_rfl (by norm_num)
  have a1 := hbins (1 / 2) (1 / 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b0 := hbins (5 / 6) 0 (by norm_num) le_rfl le_rfl (by norm_num)
  have b1 := hbins (5 / 6) (5 / 12) (by norm_num) le_rfl (by norm_num) (by norm_num)
  unfold highE at f0 f1 a0 a1 b0 b1
  norm_num at a0 a1 b0 b1
  nlinarith

end OAI.Bridge.TeethFit

#print axioms OAI.Bridge.TeethFit.teeth_fit_three_quarters
#print axioms OAI.Bridge.TeethFit.floor_only_bound
#print axioms OAI.Bridge.TeethFit.counts_only_bound
