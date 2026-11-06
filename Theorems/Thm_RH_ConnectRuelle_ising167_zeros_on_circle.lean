-- GENERATED statement from intake/raw/plans_2026-11-01/ruelle/Ising167.lean@3fa75e06 (whole file; commit 3fa75e06, Lee-Yang and Ihara on the 167 graph) :: RH.ConnectRuelle.ising167_zeros_on_circle
-- (intake copy intake/raw/plans_2026-11-01/ruelle/Ising167.lean; laid out at the pin as module Plans.Nov01.Ruelle.Ising167 = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit35 (Stage 2 spans; namespaces `ClassicalRH.LeeYang` -> `RH.Ruelle`, `ClassicalRH.BrandtData` -> `RH.Ruelle.BrandtData`, `RHClose.PrimonFerromagnet` -> `RH.Ruelle.PrimonFerromagnet`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_ConnectRuelle_ising167_zeros_on_circle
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

/-- **The Lee-Yang circle theorem at level 167** (mass-symmetrised coupling): with one fugacity `z` on all 15 sites,
every zero of the partition function lies on `|z| = 1`, at every `beta > 0`. -/
@[blueprint "thm:rh-connectruelle-ising167-zeros-on-circle"]
theorem ising167_zeros_on_circle (β : ℝ) (hβ : 0 < β) :
    ∀ z : ℂ, isingZ_diag 15 Jmass β z = 0 → ‖z‖ = 1 := by p2m_exact_reverting @P2MW.S_RH_ConnectRuelle_ising167_zeros_on_circle.solution

end

end RH.ConnectRuelle
