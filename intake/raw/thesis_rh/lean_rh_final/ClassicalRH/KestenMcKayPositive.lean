/-
# KestenMcKayPositive — the KM log-potential's positivity consumers, on the THEOREM

`km_log_potential_positive` and `eventually_positive_log_det` used to live in
`ClassicalRH/KestenMcKay.lean`, immediately below `axiom km_log_potential_formula`,
and were the axiom's only remaining consumers. `ClassicalRH/KMLogPotentialProved.lean`
proves that axiom's statement outright (`km_log_potential_formula_proved`, pure trio,
the ledger's five-step hand derivation), but it must IMPORT `KestenMcKay` (that is
where `kmDensity` lives), so `KestenMcKay` cannot import it back: the consumers have
to MOVE downstream rather than re-point in place.

They are re-declared here inside `namespace ClassicalRH.KestenMcKay`, with statements
character-identical to the originals, so their fully qualified names
(`ClassicalRH.KestenMcKay.km_log_potential_positive`,
`ClassicalRH.KestenMcKay.eventually_positive_log_det`) are unchanged — a downstream
consumer needs an import, never a rename. What changes is the citation: the closed
form now arrives from the theorem, not the axiom.

`axiom km_log_potential_formula` stays declared in `KestenMcKay.lean`, additively,
with zero consumers (2026-08-30 retirement).
-/
import ClassicalRH.KestenMcKay
import ClassicalRH.KMLogPotentialProved

namespace ClassicalRH.KestenMcKay

open MeasureTheory Real

/-- **KM log-potential positivity (corrected hypothesis).**
    The integral is positive when cos(2θ) > 1/(2q).
    PROVED from `KMLogPotentialProved.km_log_potential_formula_proved` (2026-08-30;
    formerly from the axiom `km_log_potential_formula`, now retired): writing the
    closed form as `π(q-1)·[log q - ½log(q²-2q·cos2θ+1)]`, positivity reduces to
    `q² - 2q·cos2θ + 1 < q²`, i.e. `1 < 2q·cos2θ`, which is exactly `hθ`
    cleared of its denominator (elementary log-monotonicity, no new
    potential theory needed beyond the closed form itself). -/
theorem km_log_potential_positive (q : ℝ) (hq : 1 < q) (θ : ℝ)
    (hθ : 1 / (2 * q) < Real.cos (2 * θ)) :
    0 < ∫ x in Set.Icc (-2 * Real.sqrt q) (2 * Real.sqrt q),
      Real.log |2 * Real.cos θ - x / Real.sqrt q| * kmDensity q x := by
  rw [ClassicalRH.KMLogPotentialProved.km_log_potential_formula_proved q hq θ]
  have hq0 : (0:ℝ) < q := by linarith
  have hq1 : (0:ℝ) < q - 1 := by linarith
  have h2q : (0:ℝ) < 2 * q := by linarith
  have hcos : 1 < Real.cos (2 * θ) * (2 * q) := (div_lt_iff₀ h2q).mp hθ
  have harg_pos : (0:ℝ) < q ^ 2 - 2 * q * Real.cos (2 * θ) + 1 := by
    nlinarith [Real.cos_le_one (2 * θ), sq_nonneg (q - 1)]
  have hlt : q ^ 2 - 2 * q * Real.cos (2 * θ) + 1 < q ^ 2 := by nlinarith
  have hlog_lt : Real.log (q ^ 2 - 2 * q * Real.cos (2 * θ) + 1) < Real.log (q ^ 2) :=
    Real.log_lt_log harg_pos hlt
  have hqsq : Real.log (q ^ 2) = 2 * Real.log q := by
    rw [sq, Real.log_mul (ne_of_gt hq0) (ne_of_gt hq0)]; ring
  have hfin : 0 < Real.log q - 1 / 2 * Real.log (q ^ 2 - 2 * q * Real.cos (2 * θ) + 1) := by
    rw [hqsq] at hlog_lt; linarith
  have hpi : (0:ℝ) < Real.pi := Real.pi_pos
  exact mul_pos (mul_pos hpi hq1) hfin

/-- The per-level Ihara log-determinant is eventually positive — PROVED
    unconditionally (given `hUI`, the trace-formula rate): `km_log_potential_
    positive` (closed form ⟹ positivity, elementary) combined with
    `serre_log_potential` (CLOSED, 2026-07-06: `hconv` on the floor-`δ`
    companion family plus the `O(δ)` deficit bounds on both sides). -/
theorem eventually_positive_log_det (q : ℝ) (hq : 1 < q) (θ : ℝ)
    (hθ : 1 / (2 * q) < Real.cos (2 * θ))
    (n : ℕ → ℕ) (eigenvalues : (p : ℕ) → Fin (n p) → ℝ)
    (hn : ∀ p, 0 < n p)
    (hbound : ∀ p j, |eigenvalues p j| ≤ 2 * Real.sqrt q)
    (hconv : SerreWeakConvergence q n eigenvalues)
    (hUI : TraceFormulaUniformIntegrability q θ n eigenvalues) :
    ∀ᶠ p in Filter.atTop,
      0 < (1 / (n p : ℝ)) *
        ∑ j : Fin (n p), Real.log |2 * Real.cos θ - eigenvalues p j / Real.sqrt q| := by
  have h_pos := km_log_potential_positive q hq θ hθ
  have h_tend := serre_log_potential q hq θ n eigenvalues hn hbound hconv hUI
  exact h_tend.eventually (Ioi_mem_nhds h_pos)

end ClassicalRH.KestenMcKay
