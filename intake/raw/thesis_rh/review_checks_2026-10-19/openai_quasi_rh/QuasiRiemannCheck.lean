import OAI.NumberTheory.DirichletL.Nonvanishing

/-! Restate the two comparator challenges verbatim (from
`ComparatorChallenges/QuasiRiemannHypothesis.lean` and
`ComparatorChallenges/DirichletSevenEighths.lean`) and close them with OpenAI's
theorems, so the statement checked is the Mathlib-only one, not OpenAI's. -/

namespace Check

theorem zeta_seven_eighths
    {s : ℂ} (hs : (7 / 8 : ℝ) < s.re) : riemannZeta s ≠ 0 :=
  OAI.riemannZeta_ne_zero_of_seven_eighths_lt_re hs

open scoped _root_.DirichletCharacter in
theorem dirichlet_seven_eighths
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {s : ℂ}
    (hs : (7 / 8 : ℝ) < s.re) (hpole : ¬ (χ = 1 ∧ s = 1)) :
    _root_.DirichletCharacter.LFunction χ s ≠ 0 :=
  OAI.DirichletCharacter.LFunction_ne_zero_of_seven_eighths_lt_re χ hs hpole

end Check

#print axioms Check.zeta_seven_eighths
#print axioms Check.dirichlet_seven_eighths
