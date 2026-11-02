import Definitions.Def_ConnesGreen_canonical_model
open scoped BigOperators InnerProductSpace lp ENNReal Classical

theorem WeilDefect.ConnesNative.actual_Green_column_energy_summable (t : ℝ) (ht : 0 < t) : Summable (fun ρ : ConnesRZFrontier.CriticalZeros => (ConnesRZ.zeroMult ρ.1 : ℝ) * WeilDefect.problemOneDirichletEnergy t (WeilDefect.ConnesNative.actualGreenOrdinate ρ)) := by sorry

