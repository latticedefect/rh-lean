import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Vendor.P2M.Definitions.Def_Zeta23_LinAlg_PosIndex
import P2M.Util
import Vendor.P2M.Sol.S_RHLinalg_posIndex_add_le

open Matrix Finset Submodule
open scoped ComplexOrder
open RHLinalg
variable {𝕜 : Type*} [RCLike 𝕜]
variable {m d : Type*} [Fintype m] [DecidableEq m] [Fintype d] [DecidableEq d]

theorem RHLinalg.posIndex_add_le {Q₁ Q₂ : Matrix m m 𝕜}
    (hQ₁ : Q₁.IsHermitian) (hQ₂ : Q₂.IsHermitian) :
    posIndex (hQ₁.add hQ₂) ≤ posIndex hQ₁ + posIndex hQ₂ := by p2m_exact_reverting @_root_.P2MW.S_RHLinalg_posIndex_add_le.solution

