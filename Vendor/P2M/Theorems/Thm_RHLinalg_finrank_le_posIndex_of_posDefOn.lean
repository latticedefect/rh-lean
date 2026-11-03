import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Vendor.P2M.Definitions.Def_Zeta23_LinAlg_HermitianPosPart
import Vendor.P2M.Definitions.Def_Zeta23_LinAlg_PosIndex
import Vendor.P2M.Definitions.Def_Zeta23_LinAlg_Sylvester
import P2M.Util
import Vendor.P2M.Sol.S_RHLinalg_finrank_le_posIndex_of_posDefOn

open Matrix Finset Submodule
open scoped ComplexOrder
open RHLinalg
variable {𝕜 : Type*} [RCLike 𝕜]
variable {n : Type*} [Fintype n] [DecidableEq n]

theorem RHLinalg.finrank_le_posIndex_of_posDefOn {A : Matrix n n 𝕜} (hA : A.IsHermitian)
    {W : Submodule 𝕜 (n → 𝕜)} (hW : PosDefOn A W) :
    Module.finrank 𝕜 W ≤ posIndex hA := by p2m_exact_reverting @_root_.P2MW.S_RHLinalg_finrank_le_posIndex_of_posDefOn.solution

