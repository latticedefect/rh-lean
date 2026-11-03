import Mathlib
import Vendor.P2M.Definitions.Def_Zeta23_MV_Spacing
import P2M.Util
import Vendor.P2M.Sol.S_Zeta23_MV_Adm_abs_le_of_mem_itv

open MeasureTheory Real Set Finset
open scoped BigOperators
open Zeta23
open MV
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
open Adm
variable {freq δ : ι → ℝ} (h : Adm freq δ)
omit [Fintype ι] [DecidableEq ι]

theorem Zeta23.MV.Adm.abs_le_of_mem_itv (h : Adm freq δ) {s t : ι} (hts : t ≠ s) {u : ℝ}
    (hu : u ∈ Adm.itv (freq := freq) (δ := δ) t) :
    |freq s - u| ≤ 3 / 2 * |freq s - freq t| ∧ δ s / 2 ≤ |u - freq s| := by p2m_exact_reverting @_root_.P2MW.S_Zeta23_MV_Adm_abs_le_of_mem_itv.solution

