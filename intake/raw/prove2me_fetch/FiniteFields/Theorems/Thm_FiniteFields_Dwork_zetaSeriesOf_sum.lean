import Mathlib
import Definitions.Def_FiniteFields_Dwork_Meromorphy

open PowerSeries
open FiniteFields.Dwork

theorem FiniteFields.Dwork.zetaSeriesOf_sum {ι : Type*} (s : Finset ι) (N : ι → ℕ → ℕ) :
    zetaSeriesOf (fun n ↦ ∑ i ∈ s, N i n) = ∏ i ∈ s, zetaSeriesOf (N i) := by sorry
