import Mathlib.Analysis.PSeries

/-!
# `EtaNormPSeries` — the η-norm convergence law, from the p-series test (Mathlib)

Formalizes script 85's part C (`sage/85_dressing_identity_eta_norm.sage`, "eta-norm growth
N(T,σ) = Σ_{x=1}^{T} x^{-2σ}"), measured numerically there (divergent for σ<½, log-marginal
at σ=½, convergent for σ>½). The convergence/divergence half of that finding — is the tail
sum finite or not — is exactly the classical p-series test, `Mathlib.Analysis.PSeries`'s
`summable_one_div_nat_rpow`, general real exponent, already proved. No new analysis: this
file is the "old, simple, hidden" math Tom named, applied at the specific exponent `2σ`
this project's η-norm uses.
-/

namespace RiemannHypothesis.EtaNormPSeries

/-- **The η-norm is summable iff `σ > 1/2`** — script 85's part C, the convergence half,
as an exact Lean theorem: `Σ_n 1/n^(2σ)` converges iff `1 < 2σ` iff `σ > 1/2`. Direct
instance of Mathlib's `summable_one_div_nat_rpow` p-series test at `p = 2σ`. -/
theorem eta_norm_summable_iff (σ : ℝ) :
    Summable (fun n : ℕ => 1 / (n : ℝ) ^ (2 * σ)) ↔ 1 / 2 < σ := by
  rw [Real.summable_one_div_nat_rpow]
  constructor <;> intro h <;> linarith

/-- **The η-norm diverges at `σ = 1/2` (the critical line)** — the marginal case script 85
measures as "log-marginal" (bounded deviation from `log T`, not finite): at the exact
boundary the p-series test gives divergence, not convergence. -/
theorem eta_norm_not_summable_at_half :
    ¬ Summable (fun n : ℕ => 1 / (n : ℝ) ^ (2 * (1 / 2 : ℝ))) := by
  rw [eta_norm_summable_iff]
  norm_num

/-- **The η-norm diverges for every `σ ≤ 1/2`** — script 85's "power-divergent" regime,
`σ < 1/2`, together with the marginal case `σ = 1/2` above, as one statement. -/
theorem eta_norm_not_summable_of_le_half {σ : ℝ} (hσ : σ ≤ 1 / 2) :
    ¬ Summable (fun n : ℕ => 1 / (n : ℝ) ^ (2 * σ)) := by
  rw [eta_norm_summable_iff]
  linarith

/-- **The η-norm converges for every `σ > 1/2`** — script 85's convergent regime, as a
clean forward direction (the half actually needed to rule out an off-line deficiency
solution: an eigenfunction at `σ > 1/2` WOULD be η-normalizable). -/
theorem eta_norm_summable_of_gt_half {σ : ℝ} (hσ : 1 / 2 < σ) :
    Summable (fun n : ℕ => 1 / (n : ℝ) ^ (2 * σ)) :=
  (eta_norm_summable_iff σ).mpr hσ

end RiemannHypothesis.EtaNormPSeries
