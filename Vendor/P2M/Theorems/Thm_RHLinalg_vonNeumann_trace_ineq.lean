import Mathlib.Algebra.Order.Rearrangement
import Mathlib.Analysis.Convex.Birkhoff
import Mathlib.Analysis.Matrix.PosDef
import Vendor.P2M.Definitions.Def_Zeta23_LinAlg_PosIndex
import Vendor.P2M.Definitions.Def_Zeta23_LinAlg_VonNeumann
import P2M.Util
import Vendor.P2M.Sol.S_RHLinalg_vonNeumann_trace_ineq

open Matrix Finset
open scoped ComplexOrder
open RHLinalg
variable {𝕜 : Type*} [RCLike 𝕜]
variable {n : Type*} [Fintype n] [DecidableEq n]

theorem RHLinalg.vonNeumann_trace_ineq {A B : Matrix n n 𝕜}
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    RCLike.re (A * B).trace
      ≤ ∑ i, hA.eigenvalues₀ i * hB.eigenvalues₀ i := by p2m_exact_reverting @_root_.P2MW.S_RHLinalg_vonNeumann_trace_ineq.solution

