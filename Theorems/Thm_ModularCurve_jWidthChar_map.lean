-- GENERATED statement from intake/raw/plans_2026-11-19/flt_ramanujan/FLTDefs/Def_ModularCurve_PlaceWidthChar.lean@87d2d1783 (whole file; commit 87d2d1783, plans 2026-11-19/flt ramanujan: Def_ModularCurve_PlaceWidthChar) :: ModularCurve.jWidthChar_map
-- (intake copy intake/raw/plans_2026-11-19/flt_ramanujan/FLTDefs/Def_ModularCurve_PlaceWidthChar.lean; laid out at the pin as module Plans.Nov19.FLTDefs.Def_ModularCurve_PlaceWidthChar = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit64 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_ModularCurve_jWidthChar_map
import Definitions.Def_U64_Def_ModularCurve_PlaceWidthChar
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Data.FunLike.Basic
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false

namespace ModularCurve

noncomputable section
open AlgebraicCurve

@[blueprint "thm:modularcurve-jwidthchar-map"]
theorem jWidthChar_map {K L : Type*} [Field K] [DecidableEq K] [Field L] [DecidableEq L]
    (f : K →+* L) (q : ℕ) (j : K) : jWidthChar q (f j) = jWidthChar q j := by p2m_exact_reverting @P2MW.S_ModularCurve_jWidthChar_map.solution

end

end ModularCurve
