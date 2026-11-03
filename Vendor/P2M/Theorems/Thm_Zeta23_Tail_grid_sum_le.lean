import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Vendor.P2M.Definitions.Def_Zeta23_Tail_Basic
import P2M.Util
import Vendor.P2M.Sol.S_Zeta23_Tail_grid_sum_le

open Finset Real
open Zeta23
open Tail

theorem Zeta23.Tail.grid_sum_le {T L γ : ℝ} {d : ℕ} (hL : 2 ≤ L) (hT : 0 < T)
    (hd : (d : ℝ) * (2 * π / L) ≤ T) (hD : 1 ≤ distI T γ) :
    ∑ k ∈ range d, (|γ - (T + k * (2 * π / L))| ^ 4)⁻¹ ≤ L * ((distI T γ) ^ 3)⁻¹ := by p2m_exact_reverting @_root_.P2MW.S_Zeta23_Tail_grid_sum_le.solution

