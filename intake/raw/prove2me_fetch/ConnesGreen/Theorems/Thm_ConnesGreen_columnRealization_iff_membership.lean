import Definitions.Def_ConnesGreen_canonical_model
open scoped BigOperators InnerProductSpace lp ENNReal Classical

theorem ConnesGreen.columnRealization_iff_membership (t : ℝ) (ht : 0 < t) : ConnesGreen.ColumnRealization t ↔ ∀ ρ : ConnesRZFrontier.CriticalZeros, ConnesGreen.energyVector t (ConnesGreen.greenColumn t ρ) ∈ ConnesGreen.energySubspace t := by sorry
