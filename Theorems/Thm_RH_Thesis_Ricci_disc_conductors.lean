-- GENERATED statement from intake/raw/plans_2026-10-31/ricci/PendantDisc.lean@591b577 (namespace RH.Thesis.Ricci) :: RH.Thesis.Ricci.disc_conductors
-- (intake copy intake/raw/plans_2026-10-31/ricci/PendantDisc.lean; laid out at the pin as module Plans.Oct31.PendantDisc = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit17 (Stage 2 spans; namespaces `CFSG` -> `RH.CFSG`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Thesis_Ricci_disc_conductors
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Int.Defs

namespace RH.Thesis.Ricci

section

/-- `-12 = 2²·(-3)`, `-16 = 2²·(-4)`, and `-15` is squarefree (fundamental): the one discriminant on the list whose
field `ℚ(√-15)` has class number 2 (its ring class field contains `√5`). -/
@[blueprint "thm:thesis-ricci-disc-conductors"]
theorem disc_conductors : (-12 : ℤ) = 2 ^ 2 * (-3) ∧ (-16 : ℤ) = 2 ^ 2 * (-4) ∧
    ¬ ∃ f : ℤ, 1 < f ^ 2 ∧ f ^ 2 ∣ 15 := by p2m_exact_reverting @P2MW.S_RH_Thesis_Ricci_disc_conductors.solution

end

end RH.Thesis.Ricci
