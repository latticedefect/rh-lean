import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import P2M.Util
import Vendor.P2M.Sol.S_Zeta23_Tail_grid_const_bound

open Finset Real

theorem Zeta23.Tail.grid_const_bound {D L : ℝ} (hD : 1 ≤ D) (hL : 2 ≤ L) :
    (D ^ 4)⁻¹ + (D ^ 3)⁻¹ / (3 * (2 * π / L)) ≤ L * (D ^ 3)⁻¹ := by p2m_exact_reverting @_root_.P2MW.S_Zeta23_Tail_grid_const_bound.solution

