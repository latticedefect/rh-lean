-- GENERATED statement from intake/raw/plans_2026-11-01/ruelle/Ising167.lean@3fa75e06 (whole file; commit 3fa75e06, Lee-Yang and Ihara on the 167 graph) :: RH.ConnectRuelle.J167_eq_Jsealed
-- (intake copy intake/raw/plans_2026-11-01/ruelle/Ising167.lean; laid out at the pin as module Plans.Nov01.Ruelle.Ising167 = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit35 (Stage 2 spans; namespaces `ClassicalRH.LeeYang` -> `RH.Ruelle`, `ClassicalRH.BrandtData` -> `RH.Ruelle.BrandtData`, `RHClose.PrimonFerromagnet` -> `RH.Ruelle.PrimonFerromagnet`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_ConnectRuelle_J167_eq_Jsealed
import Definitions.Def_RH_LeeYangDoors_Ising167
import Definitions.Def_RH_Ruelle_Brandt167
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Defs

namespace RH.ConnectRuelle

noncomputable section
open Complex RH.Ruelle.Brandt167 RH.Thesis.Ramanujan167 Matrix

/-- The coupling `J167` (on `B167`) equals `Jsealed` (on `brandt167`). -/
@[blueprint "thm:rh-connectruelle-j167-eq-jsealed"]
theorem J167_eq_Jsealed : J167 = Jsealed := by p2m_exact_reverting @P2MW.S_RH_ConnectRuelle_J167_eq_Jsealed.solution

end

end RH.ConnectRuelle
