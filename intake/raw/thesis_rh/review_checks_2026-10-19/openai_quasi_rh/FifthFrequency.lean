import OAI.NumberTheory.DirichletL.Moments.Amplification
import OAI.NumberTheory.DirichletL.Detector.CalibrationRemoval

/-!
# The fifth-power analogue of OpenAI's sixth-power amplification step (scratch test, 2026-10-20)

`gauss_sixth_frequency`: g_a(p⁶·h) = g_a(h). Its proof is `sexticGauss_unit_scale`
(g_a(b·h) = χ_a(b)⁻¹·g_a(h)) followed by `supported_sixth_value` (χ_a(v⁶) = 1).
The fifth-power target stops exactly where it needs χ_a(p⁵) = 1. What is true instead:
the fifth-power shift leaves the residual sextic phase χ_a(p).
-/

namespace OAI

noncomputable section
open scoped Classical BigOperators

namespace SevenEighths.CenteredMomentAmplification
open ActualEisensteinCubic CompletedGauss ConcreteTraceCRT CanonicalRowCompletion
open CanonicalQuadraticSieve ConcretePrimeRowBridge ProbePrimePower ProbePhysical
open CenteredMomentUnequal
local notation "O" => ActualEisensteinCubic.O

/-- **Target (fails).** The fifth-power analogue of `gauss_sixth_frequency`. After the same first
rewrite, the remaining goal is `(idealRowHom (p ^ 5) (Ideal.span {a}))⁻¹ * g = g`, i.e. it needs the
sextic character to be blind to fifth powers. -/
example (a : O) (ha : Supported (Ideal.span {a})) (p h : O) (hcop : IsCoprime p a) :
    sexticGauss a (supportedElement_ne_zero a ha) (p ^ 5 * h) =
      sexticGauss a (supportedElement_ne_zero a ha) h := by
  rw [sexticGauss_unit_scale a ha (p ^ 5) h hcop.pow_left]
  done

/-- **What the fifth power gives.** Shifting the frequency by `p⁵` leaves the sextic phase
`χ_a(p)`: `χ_a(p)⁻¹ · g_a(p⁵·h) = g_a(h)`. -/
theorem gauss_fifth_frequency (a : O) (ha : Supported (Ideal.span {a}))
    (p h : O) (hcop : IsCoprime p a) :
    (idealRowHom p (Ideal.span {a}))⁻¹ *
        sexticGauss a (supportedElement_ne_zero a ha) (p ^ 5 * h) =
      sexticGauss a (supportedElement_ne_zero a ha) h := by
  have hmul : p * (p ^ 5 * h) = p ^ 6 * h := by ring
  rw [← sexticGauss_unit_scale a ha p (p ^ 5 * h) hcop, hmul]
  exact gauss_sixth_frequency a ha p h hcop

/-- The fifth-power shift is not an invariance whenever the phase is nontrivial and the Gauss
value is nonzero. -/
theorem gauss_fifth_frequency_ne (a : O) (ha : Supported (Ideal.span {a}))
    (p h : O) (hcop : IsCoprime p a)
    (hχ : idealRowHom p (Ideal.span {a}) ≠ 1)
    (hg : sexticGauss a (supportedElement_ne_zero a ha) h ≠ 0) :
    sexticGauss a (supportedElement_ne_zero a ha) (p ^ 5 * h) ≠
      sexticGauss a (supportedElement_ne_zero a ha) h := by
  intro heq
  have key := gauss_fifth_frequency a ha p h hcop
  rw [heq] at key
  have h2 : ((idealRowHom p (Ideal.span {a}))⁻¹ - 1) *
      sexticGauss a (supportedElement_ne_zero a ha) h = 0 := by
    rw [sub_mul, key, one_mul, sub_self]
  rcases mul_eq_zero.mp h2 with h3 | h3
  · exact hχ (inv_eq_one.mp (sub_eq_zero.mp h3))
  · exact hg h3

end SevenEighths.CenteredMomentAmplification

end

end OAI

#print axioms OAI.SevenEighths.CenteredMomentAmplification.gauss_fifth_frequency
#print axioms OAI.SevenEighths.CenteredMomentAmplification.gauss_fifth_frequency_ne
