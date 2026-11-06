-- GENERATED statement from intake/raw/plans_2026-11-01/ruelle/Ising167.lean@3fa75e06 (whole file; commit 3fa75e06, Lee-Yang and Ihara on the 167 graph) :: RH.ConnectRuelle.ising167_ne_zero_sealed
-- (intake copy intake/raw/plans_2026-11-01/ruelle/Ising167.lean; laid out at the pin as module Plans.Nov01.Ruelle.Ising167 = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit35 (Stage 2 spans; namespaces `ClassicalRH.LeeYang` -> `RH.Ruelle`, `ClassicalRH.BrandtData` -> `RH.Ruelle.BrandtData`, `RHClose.PrimonFerromagnet` -> `RH.Ruelle.PrimonFerromagnet`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_ConnectRuelle_ising167_ne_zero_sealed
import Definitions.Def_RH_LeeYangDoors_Ising167
import Definitions.Def_RH_Ruelle_NSpinFull
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Defs

namespace RH.ConnectRuelle

noncomputable section
open Complex RH.Ruelle.NSpinFull RH.Thesis.Ramanujan167 Matrix

/-- For every `β > 0` and every `z` with each `‖z k‖ < 1`, the Ising partition function with coupling `Jsealed = (B + Bᵀ)/6` (on `brandt167`) is nonzero. -/
@[blueprint "thm:rh-connectruelle-ising167-ne-zero-sealed"]
theorem ising167_ne_zero_sealed (β : ℝ) (hβ : 0 < β) (z : Fin 15 → ℂ) (hz : ∀ k, ‖z k‖ < 1) :
    isingZ 15 Jsealed β z ≠ 0 := by p2m_exact_reverting @P2MW.S_RH_ConnectRuelle_ising167_ne_zero_sealed.solution

end

end RH.ConnectRuelle
