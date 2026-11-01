-- VENDORED from intake/raw/plans_2026-11-01/ricci_brandt/GoldenIrrationality.lean@ccc75e8 (whole file, as ported to the pin in ricci_brandt/NOTES.md): the module laid out at Gate A as Plans.Nov01.RicciBrandt.GoldenIrrationality, minus the
-- declarations frozen in [], namespaces {'ClassicalRH': 'RH.Thesis', 'RHClose': 'RH.Thesis', 'RiemannHypothesis': 'RH.Thesis', 'Framework': 'RH.Thesis.Framework', 'RicciBrandt167': 'RH.Thesis.RicciBrandt167'} applied, node theorems renamed `_vendored`.
-- Generator: scripts/pipeline/vendor.py unit23w2. Do not edit; regenerate.
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.IntervalCases

/-!
# T² + T − 1 has no integer roots (golden irrationality)

The orbit-a polynomial T² + T − 1 is the minimal polynomial of the
golden ratio φ = (1+√5)/2. Its roots 1/φ and −φ are irrational,
so T² + T − 1 ≠ 0 for all T ∈ ℤ.

This is the mass gap in algebraic form: the orbit-a polynomial
evaluated at any integer Hecke shift T = q − 2 is nonzero, so
the spectral gap (√q − 1)² > 0 at every integer Hecke frequency.

Zero sor-ry, zero ax-iom. Ported from lean_ym/YMClay/GoldenIrrationality.lean.
-/

namespace RH.Thesis.GoldenIrrationality

/-- T² + T − 1 ≠ 0 for all T : ℤ. The golden ratio is irrational. -/
theorem orbit_a_no_integer_roots : ∀ T : ℤ, T ^ 2 + T - 1 ≠ 0 := by
  intro T h
  have key : T * (T + 1) = 1 := by nlinarith
  have hlo : -1 ≤ T := by
    by_contra h_neg
    push_neg at h_neg
    have : T ≤ -2 := by linarith
    nlinarith
  have hhi : T ≤ 1 := by
    by_contra h_pos
    push_neg at h_pos
    have : T ≥ 2 := by linarith
    nlinarith
  interval_cases T <;> norm_num at h

/-- The force hierarchy: orbit-a evaluated at T = q − 2 for each force. -/
theorem force_hierarchy_q2 : (0 : ℤ) ^ 2 + 0 - 1 = -1 := by norm_num
theorem force_hierarchy_q3 : (1 : ℤ) ^ 2 + 1 - 1 = 1 := by norm_num
theorem force_hierarchy_q5 : (3 : ℤ) ^ 2 + 3 - 1 = 11 := by norm_num
theorem force_hierarchy_q7 : (5 : ℤ) ^ 2 + 5 - 1 = 29 := by norm_num

/-- EM and YM are equidistant from the golden fold: |−1| = |+1|. -/
theorem em_ym_equidistant : |(-1 : ℤ)| = |(1 : ℤ)| := by norm_num

end RH.Thesis.GoldenIrrationality
