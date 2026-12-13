-- GENERATED statement from intake/raw/plans_2026-11-19/flt_ramanujan/FLTDefs/Def_ModularCurve_PlaceWidthChar.lean@87d2d1783 (whole file; commit 87d2d1783, plans 2026-11-19/flt ramanujan: Def_ModularCurve_PlaceWidthChar) :: ModularCurve.jWidthChar_zero_char
-- (intake copy intake/raw/plans_2026-11-19/flt_ramanujan/FLTDefs/Def_ModularCurve_PlaceWidthChar.lean; laid out at the pin as module Plans.Nov19.FLTDefs.Def_ModularCurve_PlaceWidthChar = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit64 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_ModularCurve_jWidthChar_zero_char
import Definitions.Def_U64_Def_ModularCurve_PlaceWidthChar
import Mathlib.Algebra.Field.Defs
import Vendor.FLT.Definitions.Def_ModularCurve_JWidth
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false

namespace ModularCurve

noncomputable section
open AlgebraicCurve

@[blueprint "thm:modularcurve-jwidthchar-zero-char"]
theorem jWidthChar_zero_char {K : Type*} [Field K] [DecidableEq K] (j : K) :
    jWidthChar 0 j = jWidth j := by p2m_exact_reverting @P2MW.S_ModularCurve_jWidthChar_zero_char.solution

end

end ModularCurve
