-- GENERATED statement from intake/raw/plans_2026-10-31/ricci/BornHeight.lean@641222f (namespace RH.Thesis.BornHeight) :: RH.Thesis.BornHeight.riemannHypothesis_of_construction
-- (intake copy intake/raw/plans_2026-10-31/ricci/BornHeight.lean; laid out at the pin as module Plans.Oct31.BornHeight = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit17 (Stage 2 spans; namespaces `CFSG` -> `RH.CFSG`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Thesis_BornHeight_riemannHypothesis_of_construction
import Definitions.Def_RH_Thesis_BornHeight
import Mathlib.NumberTheory.LSeries.RiemannZeta

namespace RH.Thesis.BornHeight

section
open RH.Thesis

/-- **Mathlib's `RiemannHypothesis` from a Born–height construction**, through the sealed hub. -/
@[blueprint "thm:thesis-bornheight-riemannhypothesis-of-construction"]
theorem riemannHypothesis_of_construction (C : Construction) : _root_.RiemannHypothesis := by p2m_exact_reverting @P2MW.S_RH_Thesis_BornHeight_riemannHypothesis_of_construction.solution

end

end RH.Thesis.BornHeight
