import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Vendor.P2M.Definitions.Def_Zeta23_Tail_Basic
import P2M.Util
import Vendor.P2M.Sol.S_Zeta23_Tail_two_sides_numeric

open Finset Real
open Zeta23
open Tail

theorem Zeta23.Tail.two_sides_numeric {T : ℝ} (hT : T₀ ≤ T) :
    2 * ((2 * (Real.sqrt T ^ 3)⁻¹ + (Real.sqrt T ^ 2)⁻¹ / 2) * Real.log (2 * T + 4)
          + (2 * (Real.sqrt T ^ 2)⁻¹ + (Real.sqrt T)⁻¹) / (2 * T + 4))
      ≤ 4 * Real.log (4 * T) / T := by p2m_exact_reverting @_root_.P2MW.S_Zeta23_Tail_two_sides_numeric.solution

