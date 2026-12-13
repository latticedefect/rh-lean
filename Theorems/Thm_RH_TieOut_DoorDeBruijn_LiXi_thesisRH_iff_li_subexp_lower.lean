-- GENERATED statement from intake/raw/plans_2026-12-13/rh_tie_out/TieOut.lean@ (whole file; commit , the tie-outs: every statement equivalent to RH or GRH, every door input and open statement that follows, each from RH or GRH) :: RH.TieOut.DoorDeBruijn.LiXi.thesisRH_iff_li_subexp_lower
-- (intake copy intake/raw/plans_2026-12-13/rh_tie_out/TieOut.lean; laid out at the pin as module Plans.Dec13.TieOut = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit65 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_TieOut_DoorDeBruijn_LiXi_thesisRH_iff_li_subexp_lower
import Definitions.Def_RH_Jensen_DoorDeBruijn
import Mathlib.Algebra.Group.Defs
import Mathlib.Data.Real.Basic
import Mathlib.NumberTheory.LSeries.RiemannZeta

section

/-- `RiemannHypothesis` gives this side of the equivalence `RH.DoorDeBruijn.LiXi.thesisRH_iff_li_subexp_lower`; its other side comes from `RiemannHypothesis` through `RH.TieOut.Connections.Wire.widen_core_iff_thesisRH`. On the proof path it ties `RH.DoorDeBruijn.LiXi.thesisRH_iff_li_subexp_lower` to the root's statement. -/
@[blueprint "thm:rh-tieout-doordebruijn-lixi-thesisrh-iff-li-subexp-lower"]
theorem RH.TieOut.DoorDeBruijn.LiXi.thesisRH_iff_li_subexp_lower (h : RiemannHypothesis) :
    ∀ (b : ℝ), 1 < b → ∃ (C : ℝ), ∀ (n : ℕ), -C * b ^ n ≤ RH.DoorDeBruijn.LiXi.liCoeff n := by p2m_exact_reverting @P2MW.S_RH_TieOut_DoorDeBruijn_LiXi_thesisRH_iff_li_subexp_lower.solution

end
