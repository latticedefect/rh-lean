import OAI.NumberTheory.ExtendedRiemannHypothesis.Comparison.CriticalLine
import ERHDoors

/-!
# Under OpenAI's Theorem 1.1: their four inputs as nodes

Their `critical_line_of_comparison` (`Comparison/CriticalLine.lean`, compiled here from their text by `build.sh`, standard
axioms) proves their `CriticalLine` from four inputs, each a theorem of their tree. Here each input is an open node with
their statement, and `criticalLine_of_inputs` carries the four to our `RH.OpenAIERH.CriticalLine` (the same proposition:
`criticalLine_iff`, by `Iff.rfl`), hence to `RiemannHypothesis` through door (a).
-/

set_option autoImplicit false

namespace RH.OpenAIERH.Under

open OAI.NumberTheory.ExtendedRiemannHypothesis

/-- Open node: their `Primes.PrimeTarget`. If `CriticalLine` fails, some Galois number field `K` with their `Chebotarev K`
has, for every prime `q`, a Galois element `h` and scale parameters `P` with prime excess `s.Excess h` at arbitrarily large
scales `s`. On the proof path: the zero side of their comparison (a zero off the line forces prime excess). -/
theorem primeTarget : Primes.PrimeTarget := by sorry

/-- Open node: their `HasDigitPrimes`. Every number field has a `DigitPrime` (a principal prime over a rational prime `q`
with balanced generators of its powers and bounded representatives modulo them) with `q` as large as wanted. On the proof
path: the digits of their comparison. -/
theorem hasDigitPrimes : HasDigitPrimes := by sorry

/-- Open node: their `ArithmeticBound`. For a Galois field with `Chebotarev K` and a digit prime there are cold prices `H`,
`J` such that, under prime excess at large scales, the gain per lane of every admissible configuration is bounded. On the
proof path: the arithmetic side of their comparison. -/
theorem arithmeticBound : ArithmeticBound := by sorry

/-- Open node: their `GainLowerBound`. For every digit prime with `q ≥ 10⁶` and all prices, admissible configurations exist
with arbitrarily large gain at all large scales. On the proof path: the construction side of their comparison. -/
theorem gainLowerBound : GainLowerBound := by sorry

/-- Their `CriticalLine` is ours, by definition. -/
theorem criticalLine_iff : RH.OpenAIERH.CriticalLine ↔ CriticalLine := Iff.rfl

/-- **Door.** Their four inputs give `CriticalLine`, by their `critical_line_of_comparison` on our pin. On the proof path: it
puts the four inputs under the node `dedekindZeta_criticalLine`. -/
theorem criticalLine_of_inputs (h₁ : Primes.PrimeTarget) (h₂ : HasDigitPrimes) (h₃ : ArithmeticBound)
    (h₄ : GainLowerBound) : RH.OpenAIERH.CriticalLine :=
  critical_line_of_comparison h₁ h₂ h₃ h₄

/-- **Door.** Their four inputs give `RiemannHypothesis`, through `criticalLine_of_inputs` and door (a). -/
theorem riemannHypothesis_of_inputs (h₁ : Primes.PrimeTarget) (h₂ : HasDigitPrimes) (h₃ : ArithmeticBound)
    (h₄ : GainLowerBound) : RiemannHypothesis :=
  RH.OpenAIERH.CriticalLine.riemannHypothesis (criticalLine_of_inputs h₁ h₂ h₃ h₄)

/-- `CriticalLine` from the four input nodes. -/
theorem criticalLine_of_nodes : RH.OpenAIERH.CriticalLine :=
  criticalLine_of_inputs primeTarget hasDigitPrimes arithmeticBound gainLowerBound

/-- `RiemannHypothesis` from the four input nodes. -/
theorem riemannHypothesis_of_nodes : RiemannHypothesis :=
  riemannHypothesis_of_inputs primeTarget hasDigitPrimes arithmeticBound gainLowerBound

end RH.OpenAIERH.Under
#print axioms RH.OpenAIERH.Under.primeTarget
#print axioms RH.OpenAIERH.Under.hasDigitPrimes
#print axioms RH.OpenAIERH.Under.arithmeticBound
#print axioms RH.OpenAIERH.Under.gainLowerBound
#print axioms RH.OpenAIERH.Under.criticalLine_iff
#print axioms RH.OpenAIERH.Under.criticalLine_of_inputs
#print axioms RH.OpenAIERH.Under.riemannHypothesis_of_inputs
#print axioms RH.OpenAIERH.Under.criticalLine_of_nodes
#print axioms RH.OpenAIERH.Under.riemannHypothesis_of_nodes
