-- GENERATED statement from intake/raw/plans_2026-11-15/one_sided_riesz/MertensOneSided.lean@9b8df538 (lines 6-159; commit 9b8df538, the one-sided Mertens door) :: RH.OneSided.mertensReader_rel
-- (intake copy intake/raw/plans_2026-11-15/one_sided_riesz/MertensOneSided.lean; laid out at the pin as module Plans.Nov15.MertensOneSided = config preamble + lines 6-159 of the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit62 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_OneSided_mertensReader_rel
import Definitions.Def_MertensOneSided
import Definitions.Def_NonnegativeMellinBoundary
import Definitions.Def_RH_DoorsMisc_OriginalMellinRH
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.Order.Filter.Basic
import Mathlib.Topology.Defs.Filter

namespace RH.OneSided

noncomputable section
open MeasureTheory Set Filter Topology
open RH.Collab.Mellin DesertTargetAudit.V305 RH.Thesis.MoebiusDoor

/-- `s · zetaReg(s) · ∫₁^∞ x^(−s−1) M(x) dx = s − 1` for `Re s > 1`: the transform of `M` is `1/(s ζ(s))`. -/
@[blueprint "thm:rh-onesided-mertensreader-rel"]
theorem mertensReader_rel {s : ℂ} (hs : 1 < s.re) :
    s * zetaReg s * tailMellin mertensReader s = s - 1 := by p2m_exact_reverting @P2MW.S_RH_OneSided_mertensReader_rel.solution

end

end RH.OneSided
