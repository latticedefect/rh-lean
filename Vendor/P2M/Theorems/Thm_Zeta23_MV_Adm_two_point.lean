import Mathlib
import Vendor.P2M.Definitions.Def_Zeta23_MV_Spacing
import P2M.Util
import Vendor.P2M.Sol.S_Zeta23_MV_Adm_two_point

open MeasureTheory Real Set Finset
open scoped BigOperators
open Zeta23
open MV
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
open Adm
variable {freq δ : ι → ℝ} (h : Adm freq δ)

theorem Zeta23.MV.Adm.two_point (h : Adm freq δ) {l m : ι} (hlm : l ≠ m) :
    ∑ k ∈ (Finset.univ.erase l).erase m,
        δ k / ((freq k - freq l) ^ 2 * (freq k - freq m) ^ 2)
      ≤ 36 * (δ l + δ m) / (δ l * δ m * (freq l - freq m) ^ 2) := by p2m_exact_reverting @_root_.P2MW.S_Zeta23_MV_Adm_two_point.solution

