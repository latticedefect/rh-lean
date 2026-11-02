import Definitions.Def_ConnesGreen_canonical_model
open scoped BigOperators InnerProductSpace lp ENNReal Classical

theorem ConnesGreen.canonical_Green_realization_and_synthesis (t : ℝ) (ht : 0 < t) : DenseRange (ConnesGreen.sourceLift t) ∧ ConnesGreen.ColumnRealization t ∧ ConnesGreen.TestPairing t ∧ ConnesGreen.RawSynthesis t := by sorry

