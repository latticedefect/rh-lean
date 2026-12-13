-- GENERATED statement from intake/raw/plans_2026-11-19/flt_ramanujan/FLTDefs/Def_ModularCurve_PlaceWidthChar.lean@87d2d1783 (whole file; commit 87d2d1783, plans 2026-11-19/flt ramanujan: Def_ModularCurve_PlaceWidthChar) :: ModularCurve.jWidthChar_eq_or
-- (intake copy intake/raw/plans_2026-11-19/flt_ramanujan/FLTDefs/Def_ModularCurve_PlaceWidthChar.lean; laid out at the pin as module Plans.Nov19.FLTDefs.Def_ModularCurve_PlaceWidthChar = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit64 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_ModularCurve_jWidthChar_eq_or
import Definitions.Def_U64_Def_ModularCurve_PlaceWidthChar
import Mathlib.Algebra.Field.Defs
import Vendor.FLT.Definitions.Def_ModularCurve_JWidth
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false

namespace ModularCurve

noncomputable section
open AlgebraicCurve

@[blueprint "thm:modularcurve-jwidthchar-eq-or"]
theorem jWidthChar_eq_or {K : Type*} [Field K] [DecidableEq K] (q : ℕ) (j : K) :
    jWidthChar q j = jWidth j ∨ jWidthChar q j = 1 ∨ jWidthChar q j = 6 ∨ jWidthChar q j = 12 := by p2m_exact_reverting @P2MW.S_ModularCurve_jWidthChar_eq_or.solution

end

end ModularCurve
