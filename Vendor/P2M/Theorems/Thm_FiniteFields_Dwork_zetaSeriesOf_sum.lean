import Mathlib
import Vendor.P2M.Definitions.Def_FiniteFields_Dwork_Meromorphy
import P2M.Util
import Vendor.P2M.Sol.S_FiniteFields_Dwork_zetaSeriesOf_sum

open PowerSeries
open FiniteFields.Dwork

theorem FiniteFields.Dwork.zetaSeriesOf_sum {ι : Type*} (s : Finset ι) (N : ι → ℕ → ℕ) :
    zetaSeriesOf (fun n ↦ ∑ i ∈ s, N i n) = ∏ i ∈ s, zetaSeriesOf (N i) := by p2m_exact_reverting @_root_.P2MW.S_FiniteFields_Dwork_zetaSeriesOf_sum.solution
