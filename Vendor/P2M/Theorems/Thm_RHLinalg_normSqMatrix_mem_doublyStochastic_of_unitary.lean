import Mathlib.Algebra.Order.Rearrangement
import Mathlib.Analysis.Convex.Birkhoff
import Mathlib.Analysis.Matrix.PosDef
import Vendor.P2M.Definitions.Def_Zeta23_LinAlg_PosIndex
import Vendor.P2M.Definitions.Def_Zeta23_LinAlg_VonNeumann
import P2M.Util
import Vendor.P2M.Sol.S_RHLinalg_normSqMatrix_mem_doublyStochastic_of_unitary

open Matrix Finset
open scoped ComplexOrder
open RHLinalg
variable {𝕜 : Type*} [RCLike 𝕜]
variable {n : Type*} [Fintype n] [DecidableEq n]

theorem RHLinalg.normSqMatrix_mem_doublyStochastic_of_unitary
    {W : Matrix n n 𝕜} (hW : W ∈ Matrix.unitaryGroup n 𝕜) :
    normSqMatrix W ∈ doublyStochastic ℝ n := by p2m_exact_reverting @_root_.P2MW.S_RHLinalg_normSqMatrix_mem_doublyStochastic_of_unitary.solution

