-- GENERATED statement from intake/raw/plans_2026-12-12/glued_genus/FrobBridge.lean@5319d6615 (whole file; commit 5319d6615, plans 2026-12-12/glued genus: FrobBridge) :: RH.GluedGenus.zΩ_intCast
-- (intake copy intake/raw/plans_2026-12-12/glued_genus/FrobBridge.lean; laid out at the pin as module Plans.Dec12.FrobBridge = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit67 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_GluedGenus_zΩ_intCast
import Definitions.Def_U64_GluedGenus
import Definitions.Def_U67_FrobBridge
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Algebra.Subalgebra.Basic
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Data.Int.Cast.Defs
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic

namespace RH.GluedGenus

section
open NumberField
variable [Algebra ℚ Ω]

omit [Algebra ℚ Ω] in
@[blueprint "thm:rh-gluedgenus-z-intcast"]
theorem zΩ_intCast (n : ℤ) : zΩ (n : Zbar) = (n : Ω) := by p2m_exact_reverting @P2MW.S_RH_GluedGenus_zΩ_intCast.solution

end

end RH.GluedGenus
