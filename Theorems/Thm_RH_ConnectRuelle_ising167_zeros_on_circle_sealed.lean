-- GENERATED statement from intake/raw/plans_2026-11-01/ruelle/Ising167.lean@3fa75e06 (whole file; commit 3fa75e06, Lee-Yang and Ihara on the 167 graph) :: RH.ConnectRuelle.ising167_zeros_on_circle_sealed
-- (intake copy intake/raw/plans_2026-11-01/ruelle/Ising167.lean; laid out at the pin as module Plans.Nov01.Ruelle.Ising167 = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit35 (Stage 2 spans; namespaces `ClassicalRH.LeeYang` -> `RH.Ruelle`, `ClassicalRH.BrandtData` -> `RH.Ruelle.BrandtData`, `RHClose.PrimonFerromagnet` -> `RH.Ruelle.PrimonFerromagnet`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_ConnectRuelle_ising167_zeros_on_circle_sealed
import Definitions.Def_RH_LeeYangDoors_Ising167
import Definitions.Def_RH_Ruelle_Brandt167
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Defs

namespace RH.ConnectRuelle

noncomputable section
open Complex RH.Ruelle.Brandt167 RH.Thesis.Ramanujan167 Matrix

/-- For every `β > 0`, every zero `z` of the one-variable Ising partition function with coupling `Jsealed = (B + Bᵀ)/6` has `‖z‖ = 1`. -/
@[blueprint "thm:rh-connectruelle-ising167-zeros-on-circle-sealed"]
theorem ising167_zeros_on_circle_sealed (β : ℝ) (hβ : 0 < β) :
    ∀ z : ℂ, isingZ_diag 15 Jsealed β z = 0 → ‖z‖ = 1 := by p2m_exact_reverting @P2MW.S_RH_ConnectRuelle_ising167_zeros_on_circle_sealed.solution

end

end RH.ConnectRuelle
