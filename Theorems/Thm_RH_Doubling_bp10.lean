-- GENERATED statement from intake/raw/plans_2026-10-31/doubling/Doubling.lean@1fa2b209 (whole file; commit 1fa2b209, E8 theta and level-one modular forms (the three statements sealed in CascadeBridge stay as helpers)) :: Doubling.bp10
-- (intake copy intake/raw/plans_2026-10-31/doubling/Doubling.lean; laid out at the pin as module Plans.Oct31.Doubling = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit42 (Stage 2 spans; namespaces `ConnesVS` -> `RH.ConnesVS`, `Doubling` -> `RH.Doubling`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Doubling_bp10
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.NumberTheory.Bernoulli

namespace RH.Doubling

section
open UpperHalfPlane ModularForm ModularFormClass MatrixGroups EisensteinSeries

/-- `bernoulli' 10 = 5/66`. -/
@[blueprint "thm:rh-doubling-bp10"]
lemma bp10 : bernoulli' 10 = 5/66 := by p2m_exact_reverting @P2MW.S_RH_Doubling_bp10.solution

end

end RH.Doubling
