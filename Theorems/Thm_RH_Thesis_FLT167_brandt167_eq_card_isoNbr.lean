-- GENERATED statement from intake/raw/plans_2026-11-01/flt167/Brandt167Isogeny.lean@864e3fa (whole file; namespace RH.Thesis.FLT167; brandt167 = the frozen RH.Thesis.Ramanujan167.brandt167 by the recorded source patches) :: RH.Thesis.FLT167.brandt167_eq_card_isoNbr
-- (intake copy intake/raw/plans_2026-11-01/flt167/Brandt167Isogeny.lean; laid out at the pin as module Plans.Nov01.Brandt167Isogeny = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit23w2 (Stage 2 spans; namespaces `ClassicalRH` -> `RH.Thesis`, `RHClose` -> `RH.Thesis`, `RiemannHypothesis` -> `RH.Thesis`, `Framework` -> `RH.Thesis.Framework`, `RicciBrandt167` -> `RH.Thesis.RicciBrandt167`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Thesis_FLT167_brandt167_eq_card_isoNbr
import Definitions.Def_RH_Thesis_FLT167
import Definitions.Def_RH_Thesis_Ramanujan167
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Finset.Filter
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Defs
import Vendor.FLT.Definitions.Def_ModularCurve_ClassicalModularPolynomials

namespace RH.Thesis.FLT167

section
open Polynomial ModularCurve Finset
open RH.Thesis.Ramanujan167

/-- Row `i` of `brandt167` counts the neighbour list `isoNbr i`. -/
@[blueprint "thm:thesis-flt167-brandt167-eq-card-isonbr"]
theorem brandt167_eq_card_isoNbr (i j : Fin 15) :
    brandt167 i j = ((univ.filter fun l => isoNbr i l = j).card : ℤ) := by p2m_exact_reverting @P2MW.S_RH_Thesis_FLT167_brandt167_eq_card_isoNbr.solution

end

end RH.Thesis.FLT167
