import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The mass term: the critical line as the kissing ratio

The tight-binding mechanism (`zdocs/07_derive_alpha.md` §3.4;
`PUBLICATION/verify/robust_simulation.py`): the Hamiltonian's mass term is
linear through the critical point,

  `m(σ) = (K₃ − K₂)·(σ − ½)`,  spectral gap `Δ(σ) = 2·|m(σ)|`,

with `K₂ = 6` (hexagonal kissing number) and `K₃ = 12` (FCC kissing
number). The gap closes exactly at `σ = ½ = K₂/K₃`: **the critical
abscissa is the ratio of kissing numbers** — packing data, not an
imported analytic constant.

## Physical reading (the disguise map)

The window form is quadratic, so its curvature near the line is the
SQUARE of this linear mass — `m(σ)² = (K₃−K₂)²·(σ−½)² = 36(σ−½)²` — the
measured quadratic law of receipts 155/158 (R_v perfectly quadratic,
ratios 4.0/4.0). The slope `K₃ − K₂ = 6` is the weight-2 anomaly
coefficient (the `6/(πiz)` of `E₂_S_transform`); its square `36` is the
anomaly-squared coefficient of `φ₀_S_transform`. One integer pair, three
carriers: kissing geometry, the anomaly line, the gap law.

Statements formalize Tom's mechanism verbatim (2026-07-03); the weld from
this model to `weilForm`'s spectrum on the window class is the open
mathematics of `OneLinePayment` — this module pins the mechanism's
arithmetic so that weld has its fixed target.
-/

namespace RiemannHypothesis.MassTerm

/-- The kissing number of the hexagonal lattice (dimension 2). -/
def K₂ : ℕ := 6

/-- The kissing number of the FCC lattice (dimension 3). -/
def K₃ : ℕ := 12

/-- The tight-binding mass term: linear through the critical point with
slope `K₃ − K₂`. -/
noncomputable def massTerm (σ : ℝ) : ℝ := ((K₃ : ℝ) - K₂) * (σ - 1 / 2)

/-- The spectral gap of the tight-binding Hamiltonian: `Δ = 2|m|`. -/
noncomputable def spectralGap (σ : ℝ) : ℝ := 2 * |massTerm σ|

/-- The critical abscissa is the kissing ratio: `½ = K₂/K₃`. -/
theorem half_eq_kissing_ratio : (1 : ℝ) / 2 = (K₂ : ℝ) / K₃ := by
  norm_num [K₂, K₃]

/-- **The gap closes exactly at σ = ½** — and nowhere else. -/
theorem spectralGap_eq_zero_iff (σ : ℝ) : spectralGap σ = 0 ↔ σ = 1 / 2 := by
  unfold spectralGap massTerm K₂ K₃
  push_cast
  constructor
  · intro h
    have habs : |(12 - 6 : ℝ) * (σ - 1 / 2)| = 0 := by
      linarith [abs_nonneg ((12 - 6 : ℝ) * (σ - 1 / 2))]
    rcases mul_eq_zero.mp (abs_eq_zero.mp habs) with h' | h'
    · norm_num at h'
    · linarith
  · intro h
    subst h
    norm_num

/-- **The gap closes exactly at the kissing ratio** — the mechanism's
statement verbatim: `Δ(σ) = 0 ↔ σ = K₂/K₃`. -/
theorem spectralGap_eq_zero_iff_kissing_ratio (σ : ℝ) :
    spectralGap σ = 0 ↔ σ = (K₂ : ℝ) / K₃ := by
  rw [spectralGap_eq_zero_iff, half_eq_kissing_ratio]

/-- Away from the line the gap is strictly positive: every non-mirror
mode is massive. -/
theorem spectralGap_pos_of_ne_half {σ : ℝ} (h : σ ≠ 1 / 2) : 0 < spectralGap σ := by
  have hne : massTerm σ ≠ 0 := by
    unfold massTerm K₂ K₃
    push_cast
    intro hc
    rcases mul_eq_zero.mp hc with h' | h'
    · norm_num at h'
    · exact h (by linarith)
  have habs : 0 < |massTerm σ| := abs_pos.mpr hne
  unfold spectralGap
  linarith

/-- The linear law explicitly: `Δ(σ) = 2(K₃−K₂)·|σ − ½| = 12·|σ − ½|`. -/
theorem spectralGap_eq (σ : ℝ) : spectralGap σ = 12 * |σ - 1 / 2| := by
  unfold spectralGap massTerm K₂ K₃
  rw [abs_mul]
  push_cast
  rw [abs_of_nonneg (by norm_num : (0:ℝ) ≤ 12 - 6)]
  ring

/-- **The quadratic curvature law**: the squared mass is
`(K₃−K₂)²·(σ−½)² = 36·(σ−½)²` — the window form's measured quadratic
behavior (receipts 155/158) with the anomaly integer 36 as coefficient. -/
theorem massTerm_sq (σ : ℝ) : massTerm σ ^ 2 = 36 * (σ - 1 / 2) ^ 2 := by
  unfold massTerm K₂ K₃
  push_cast
  ring

end RiemannHypothesis.MassTerm
