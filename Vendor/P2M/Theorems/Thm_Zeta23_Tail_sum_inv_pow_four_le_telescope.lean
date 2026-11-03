import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import P2M.Util
import Vendor.P2M.Sol.S_Zeta23_Tail_sum_inv_pow_four_le_telescope

open Finset Real

theorem Zeta23.Tail.sum_inv_pow_four_le_telescope {D h : ℝ} (hD : 0 < D) (hh : 0 < h) (d : ℕ) :
    ∑ k ∈ range (d + 1), ((D + k * h) ^ 4)⁻¹
      ≤ (D ^ 4)⁻¹ + ((D ^ 3)⁻¹ - ((D + d * h) ^ 3)⁻¹) / (3 * h) := by p2m_exact_reverting @_root_.P2MW.S_Zeta23_Tail_sum_inv_pow_four_le_telescope.solution

