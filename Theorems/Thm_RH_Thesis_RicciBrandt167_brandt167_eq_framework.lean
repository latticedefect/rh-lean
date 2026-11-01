-- GENERATED statement from intake/raw/plans_2026-11-01/ricci_brandt/Ricci167.lean@ccc75e8 (whole file; imports the sealed unit-23 vendored module Vendor.Nov01.Ramanujan167 as it is) :: RicciBrandt167.brandt167_eq_framework
-- (intake copy intake/raw/plans_2026-11-01/ricci_brandt/Ricci167.lean; laid out at the pin as module Plans.Nov01.RicciBrandt.Ricci167 = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit23w2 (Stage 2 spans; namespaces `ClassicalRH` -> `RH.Thesis`, `RHClose` -> `RH.Thesis`, `RiemannHypothesis` -> `RH.Thesis`, `Framework` -> `RH.Thesis.Framework`, `RicciBrandt167` -> `RH.Thesis.RicciBrandt167`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Thesis_RicciBrandt167_brandt167_eq_framework
import Definitions.Def_RH_Thesis_Framework_Brandt
import Definitions.Def_RH_Thesis_Ramanujan167
import Mathlib.LinearAlgebra.Matrix.Defs

namespace RH.Thesis.RicciBrandt167

section
open Matrix RH.Thesis.Ramanujan167

/-- The thesis Framework's `B167` (`BrandtMatrix167`, the object of `RicciFlowMassGap`) is the sealed `brandt167`. -/
@[blueprint "thm:thesis-riccibrandt167-brandt167-eq-framework"]
theorem brandt167_eq_framework : brandt167 = RH.Thesis.Framework.Brandt.B167 := by p2m_exact_reverting @P2MW.S_RH_Thesis_RicciBrandt167_brandt167_eq_framework.solution

end

end RH.Thesis.RicciBrandt167
