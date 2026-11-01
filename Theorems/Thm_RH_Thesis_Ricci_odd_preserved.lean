-- GENERATED statement from intake/raw/plans_2026-10-31/ricci/FixedOdd.lean@23140b4 (namespace RH.Thesis.Ricci) :: RH.Thesis.Ricci.odd_preserved
-- (intake copy intake/raw/plans_2026-10-31/ricci/FixedOdd.lean; laid out at the pin as module Plans.Oct31.FixedOdd = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit17 (Stage 2 spans; namespaces `CFSG` -> `RH.CFSG`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Thesis_Ricci_odd_preserved
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Ring.CompTypeclasses
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Data.FunLike.Basic

namespace RH.Thesis.Ricci

section

@[blueprint "thm:thesis-ricci-odd-preserved"]
theorem odd_preserved {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    (W U : E →ₗ[𝕜] E) (hc : W ∘ₗ U = U ∘ₗ W) {u : E} (hu : W u = -u) : W (U u) = -(U u) := by p2m_exact_reverting @P2MW.S_RH_Thesis_Ricci_odd_preserved.solution

end

end RH.Thesis.Ricci
