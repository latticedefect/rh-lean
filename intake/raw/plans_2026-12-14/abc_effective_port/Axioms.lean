import OAI.NumberTheory.ABC.Effective.Main
import OAI.NumberTheory.ABC.Main
import OAI.NumberTheory.Beal.Main
import OAI.NumberTheory.ExtendedRiemannHypothesis.Main

/-! The axioms of OpenAI's effective abc (the five comparator targets of `lean/docs/383.md` and the two theorems they
come from), from the tree's build of the OAIPort library (`lake env lean`). Then the three earlier Main theorems, which
share the port library: no earlier port file was replaced. -/

#print axioms OAI.NumberTheory.ABC.Effective.log_radical_bound
#print axioms OAI.NumberTheory.ABC.Effective.explicit_abc_bound
#print axioms OAI.NumberTheory.ABC.Effective.strict_cutoff
#print axioms OAI.NumberTheory.ABC.Effective.optimal_multiplier
#print axioms OAI.NumberTheory.ABC.Effective.primrec_maximizers
#print axioms OAI.NumberTheory.ABC.Effective.primrec_optimum
#print axioms OAI.NumberTheory.ABC.Effective.effective_abc
#print axioms OAI.NumberTheory.ABC.Effective.computable_optimal_search

#print axioms OAI.NumberTheory.ABC.abc
#print axioms OAI.NumberTheory.Beal.conjecture
#print axioms OAI.NumberTheory.ExtendedRiemannHypothesis.riemannHypothesis
