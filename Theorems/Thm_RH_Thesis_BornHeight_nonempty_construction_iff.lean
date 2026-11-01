-- GENERATED statement from intake/raw/plans_2026-10-31/ricci/BornHeight.lean@641222f (namespace RH.Thesis.BornHeight) :: RH.Thesis.BornHeight.nonempty_construction_iff
-- (intake copy intake/raw/plans_2026-10-31/ricci/BornHeight.lean; laid out at the pin as module Plans.Oct31.BornHeight = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit17 (Stage 2 spans; namespaces `CFSG` -> `RH.CFSG`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Thesis_BornHeight_nonempty_construction_iff
import Definitions.Def_RH_Thesis_BornHeight
import Mathlib.NumberTheory.LSeries.RiemannZeta

namespace RH.Thesis.BornHeight

section
open RH.Thesis

/-- **The construction is the hub's photon-free positivity, exactly.** -/
@[blueprint "thm:thesis-bornheight-nonempty-construction-iff"]
theorem nonempty_construction_iff : Nonempty Construction ↔ _root_.RiemannHypothesis := by p2m_exact_reverting @P2MW.S_RH_Thesis_BornHeight_nonempty_construction_iff.solution

end

end RH.Thesis.BornHeight
