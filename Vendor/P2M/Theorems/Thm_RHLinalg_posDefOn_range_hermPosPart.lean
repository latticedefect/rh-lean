import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Vendor.P2M.Definitions.Def_Zeta23_LinAlg_HermitianPosPart
import Vendor.P2M.Definitions.Def_Zeta23_LinAlg_PosIndex
import Vendor.P2M.Definitions.Def_Zeta23_LinAlg_Sylvester
import P2M.Util
import Vendor.P2M.Sol.S_RHLinalg_posDefOn_range_hermPosPart

open Matrix Finset Submodule
open scoped ComplexOrder
open RHLinalg
variable {𝕜 : Type*} [RCLike 𝕜]
variable {n : Type*} [Fintype n] [DecidableEq n]
open Unitary

theorem RHLinalg.posDefOn_range_hermPosPart {A : Matrix n n 𝕜} (hA : A.IsHermitian) :
    PosDefOn A (LinearMap.range (hermPosPart hA).mulVecLin) := by p2m_exact_reverting @_root_.P2MW.S_RHLinalg_posDefOn_range_hermPosPart.solution

