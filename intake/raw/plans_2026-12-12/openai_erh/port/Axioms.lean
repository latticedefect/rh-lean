import OAI.NumberTheory.ExtendedRiemannHypothesis.Main
import OAI.NumberTheory.ExtendedRiemannHypothesis.Comparison.UnboundedGain
import OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Theorem
import OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Theorem
import OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Digit.Exists
import OAI.NumberTheory.ExtendedRiemannHypothesis.LFunction.CriticalStrip
import Vendor.Whole.Dec12.OpenaiErh.ERHUnder

/-! The axioms of the ported proofs, from the tree's build of the OAIPort library (`lake env lean`). -/

#print axioms OAI.NumberTheory.ExtendedRiemannHypothesis.gainLowerBound
#print axioms OAI.NumberTheory.ExtendedRiemannHypothesis.arithmeticBound
#print axioms OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.primeTarget
#print axioms OAI.NumberTheory.ExtendedRiemannHypothesis.hasDigitPrimes
#print axioms OAI.NumberTheory.ExtendedRiemannHypothesis.heckeCriticalStrip_of_criticalLine
#print axioms OAI.NumberTheory.ExtendedRiemannHypothesis.artinCriticalStrip_of_criticalLine
#print axioms OAI.NumberTheory.ExtendedRiemannHypothesis.dedekindZeta_criticalLine
#print axioms OAI.NumberTheory.ExtendedRiemannHypothesis.riemannHypothesis
#print axioms OAI.NumberTheory.ExtendedRiemannHypothesis.exists_heckeLFunction
#print axioms OAI.NumberTheory.ExtendedRiemannHypothesis.exists_artinLFunction
#print axioms RH.OpenAIERH.Under.primeTarget
#print axioms RH.OpenAIERH.Under.hasDigitPrimes
#print axioms RH.OpenAIERH.Under.arithmeticBound
#print axioms RH.OpenAIERH.Under.gainLowerBound
#print axioms RH.OpenAIERH.Under.criticalLine_iff
#print axioms RH.OpenAIERH.Under.criticalLine_of_inputs
#print axioms RH.OpenAIERH.Under.riemannHypothesis_of_inputs
#print axioms RH.OpenAIERH.Under.criticalLine_of_nodes
#print axioms RH.OpenAIERH.Under.riemannHypothesis_of_nodes
