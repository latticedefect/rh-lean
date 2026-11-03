import Mathlib
import Vendor.P2M.Definitions.Def_Zeta23_MV_Quadratic
import Vendor.P2M.Definitions.Def_Zeta23_MV_Spacing
import P2M.Util
import Vendor.P2M.Sol.S_Zeta23_MV_Uform_le

open Real Finset
open scoped BigOperators
open Zeta23
open MV
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {freq δ : ι → ℝ}

theorem Zeta23.MV.Uform_le (h : Adm freq δ) (t : ι → ℝ) (ht : ∀ r, 0 ≤ t r) :
    Uform freq δ t ≤ 73 * ∑ n, t n ^ 2 := by p2m_exact_reverting @_root_.P2MW.S_Zeta23_MV_Uform_le.solution

