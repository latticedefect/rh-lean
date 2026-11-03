import Mathlib
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Complex.Basic
import Vendor.P2M.Definitions.Def_Zeta23_MV_Spacing
import P2M.Util
import Vendor.P2M.Sol.S_Zeta23_MV_eigen_bound

open Real Finset Complex
open scoped BigOperators ComplexConjugate
open Zeta23
open MV
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {freq δ : ι → ℝ}

theorem Zeta23.MV.eigen_bound (h : Adm freq δ) (u : ι → ℂ) (hu : ∑ n, ‖u n‖ ^ 2 = 1) (μ : ℝ)
    (heig : ∀ m, ∑ n ∈ Finset.univ.erase m,
        ((Real.sqrt (δ m) * Real.sqrt (δ n) / (freq m - freq n) : ℝ) : ℂ) * u n
          = (μ : ℂ) * Complex.I * u m) :
    |μ| ≤ 13 := by p2m_exact_reverting @_root_.P2MW.S_Zeta23_MV_eigen_bound.solution

