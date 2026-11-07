-- GENERATED statement from intake/raw/plans_2026-11-01/ruelle/Ising167.lean@3fa75e06 (whole file; commit 3fa75e06, Lee-Yang and Ihara on the 167 graph) :: RH.ConnectRuelle.eichler_mass
-- (intake copy intake/raw/plans_2026-11-01/ruelle/Ising167.lean; laid out at the pin as module Plans.Nov01.Ruelle.Ising167 = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit35 (Stage 2 spans; namespaces `ClassicalRH.LeeYang` -> `RH.Ruelle`, `ClassicalRH.BrandtData` -> `RH.Ruelle.BrandtData`, `RHClose.PrimonFerromagnet` -> `RH.Ruelle.PrimonFerromagnet`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_ConnectRuelle_eichler_mass
import Definitions.Def_RH_Ruelle_BrandtData
import Definitions.Def_RH_Thesis_Ramanujan167
import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Defs

namespace RH.ConnectRuelle

noncomputable section
open Complex RH.Ruelle.BrandtData RH.Thesis.Ramanujan167 Matrix

/-- For every `i : Fin 15`, the Eichler weight times the mass satisfies `eichlerWeights i * mass167 i = 6`. -/
@[blueprint "thm:rh-connectruelle-eichler-mass"]
theorem eichler_mass : ∀ i : Fin 15, eichlerWeights i * mass167 i = 6 := by p2m_exact_reverting @P2MW.S_RH_ConnectRuelle_eichler_mass.solution

end

end RH.ConnectRuelle
