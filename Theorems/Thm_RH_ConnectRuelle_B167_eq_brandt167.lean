-- GENERATED statement from intake/raw/plans_2026-11-01/ruelle/Ising167.lean@3fa75e06 (whole file; commit 3fa75e06, Lee-Yang and Ihara on the 167 graph) :: RH.ConnectRuelle.B167_eq_brandt167
-- (intake copy intake/raw/plans_2026-11-01/ruelle/Ising167.lean; laid out at the pin as module Plans.Nov01.Ruelle.Ising167 = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit35 (Stage 2 spans; namespaces `ClassicalRH.LeeYang` -> `RH.Ruelle`, `ClassicalRH.BrandtData` -> `RH.Ruelle.BrandtData`, `RHClose.PrimonFerromagnet` -> `RH.Ruelle.PrimonFerromagnet`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_ConnectRuelle_B167_eq_brandt167
import Definitions.Def_RH_Ruelle_BrandtData
import Definitions.Def_RH_Thesis_Ramanujan167
import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Defs

namespace RH.ConnectRuelle

noncomputable section
open Complex RH.Ruelle.BrandtData RH.Thesis.Ramanujan167 Matrix

/-- The two definitions of the Brandt matrix, `B167` and `brandt167`, are equal. -/
@[blueprint "thm:rh-connectruelle-b167-eq-brandt167"]
theorem B167_eq_brandt167 : B167 = brandt167 := by p2m_exact_reverting @P2MW.S_RH_ConnectRuelle_B167_eq_brandt167.solution

end

end RH.ConnectRuelle
