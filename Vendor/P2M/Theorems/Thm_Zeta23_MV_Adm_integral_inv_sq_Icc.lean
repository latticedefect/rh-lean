import Mathlib
import Vendor.P2M.Definitions.Def_Zeta23_MV_Spacing
import P2M.Util
import Vendor.P2M.Sol.S_Zeta23_MV_Adm_integral_inv_sq_Icc

open MeasureTheory Real Set Finset
open scoped BigOperators
open Zeta23
open MV
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
open Adm
variable {freq δ : ι → ℝ} (h : Adm freq δ)

theorem Zeta23.MV.Adm.integral_inv_sq_Icc {a b c : ℝ} (hab : a ≤ b) (hc : c < a ∨ b < c) :
    ∫ u in Set.Icc a b, ((u - c) ^ 2)⁻¹ = (a - c)⁻¹ - (b - c)⁻¹ := by p2m_exact_reverting @_root_.P2MW.S_Zeta23_MV_Adm_integral_inv_sq_Icc.solution

