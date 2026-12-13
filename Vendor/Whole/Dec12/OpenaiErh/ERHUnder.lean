import OAI.NumberTheory.ExtendedRiemannHypothesis.Comparison.CriticalLine
import Vendor.Whole.Dec12.OpenaiErh.ERHDoors
import OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Theorem
import OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Digit.Exists
import OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Theorem
import OAI.NumberTheory.ExtendedRiemannHypothesis.Comparison.UnboundedGain

/-!
# Under OpenAI's Theorem 1.1: their four inputs as nodes

Their `critical_line_of_comparison` (`Comparison/CriticalLine.lean`, in the `OAIPort` library) proves their `CriticalLine`
from four inputs, each a theorem of their tree. Here each input is a node with their statement, applied from their proof in
the `OAIPort` library, and `criticalLine_of_inputs` carries the four to our `RH.OpenAIERH.CriticalLine` (the same
proposition: `criticalLine_iff`, by `Iff.rfl`), hence to `RiemannHypothesis` through door (a).
-/

set_option autoImplicit false

namespace RH.OpenAIERH.Under

open OAI.NumberTheory.ExtendedRiemannHypothesis

/-- Their `Primes.PrimeTarget`, applied from their proof in the `OAIPort` library. If `CriticalLine` fails, some Galois number field `K` with their `Chebotarev K`
has, for every prime `q`, a Galois element `h` and scale parameters `P` with prime excess `s.Excess h` at arbitrarily large
scales `s`. On the proof path: the zero side of their comparison (a zero off the line forces prime excess). -/
theorem primeTarget : Primes.PrimeTarget := _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.primeTarget

/-- Their `HasDigitPrimes`, applied from their proof in the `OAIPort` library. Every number field has a `DigitPrime` (a principal prime over a rational prime `q`
with balanced generators of its powers and bounded representatives modulo them) with `q` as large as wanted. On the proof
path: the digits of their comparison. -/
theorem hasDigitPrimes : HasDigitPrimes := _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.hasDigitPrimes

/-- Their `ArithmeticBound`, applied from their proof in the `OAIPort` library. For a Galois field with `Chebotarev K` and a digit prime there are cold prices `H`,
`J` such that, under prime excess at large scales, the gain per lane of every admissible configuration is bounded. On the
proof path: the arithmetic side of their comparison. -/
theorem arithmeticBound : ArithmeticBound := _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.arithmeticBound

/-- Their `GainLowerBound`, applied from their proof in the `OAIPort` library. For every digit prime with `q ≥ 10⁶` and all prices, admissible configurations exist
with arbitrarily large gain at all large scales. On the proof path: the construction side of their comparison. -/
theorem gainLowerBound : GainLowerBound := _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.gainLowerBound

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
