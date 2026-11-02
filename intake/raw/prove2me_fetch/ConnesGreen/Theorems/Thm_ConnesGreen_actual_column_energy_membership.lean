import Definitions.Def_ConnesGreen_canonical_model
open scoped BigOperators InnerProductSpace lp ENNReal Classical

theorem ConnesGreen.actual_column_energy_membership (t : ℝ) (ht : 0 < t) : ∀ ρ : ConnesRZFrontier.CriticalZeros, ConnesGreen.energyVector t (ConnesGreen.greenColumn t ρ) ∈ ConnesGreen.energySubspace t := by sorry
