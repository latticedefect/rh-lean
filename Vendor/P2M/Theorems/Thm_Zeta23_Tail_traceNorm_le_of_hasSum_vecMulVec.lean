import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Vendor.P2M.Definitions.Def_Zeta23_LinAlg_HermitianPosPart
import Vendor.P2M.Definitions.Def_Zeta23_LinAlg_PosIndex
import Vendor.P2M.Definitions.Def_Zeta23_LinAlg_Sylvester
import Vendor.P2M.Definitions.Def_Zeta23_Tail_RankOne
import P2M.Util
import Vendor.P2M.Sol.S_Zeta23_Tail_traceNorm_le_of_hasSum_vecMulVec

open Matrix Finset
open scoped ComplexOrder
open Zeta23
open Tail
open RHLinalg
variable {n : Type*} [Fintype n] [DecidableEq n]

theorem Zeta23.Tail.traceNorm_le_of_hasSum_vecMulVec {ι : Type*} {E : Matrix n n ℂ}
    (hE : E.IsHermitian) (c : ι → ℝ) (hc : ∀ ρ, 0 ≤ c ρ) (u : ι → n → ℂ) {S : ℝ}
    (hS : HasSum (fun ρ => c ρ * ∑ k, ‖u ρ k‖ ^ 2) S)
    (hEsum : HasSum (fun ρ => ((c ρ : ℝ) : ℂ) • vecMulVec (u ρ) (u ρ)) E) :
    traceNorm hE ≤ S := by p2m_exact_reverting @_root_.P2MW.S_Zeta23_Tail_traceNorm_le_of_hasSum_vecMulVec.solution

