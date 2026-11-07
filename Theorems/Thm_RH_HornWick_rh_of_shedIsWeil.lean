-- GENERATED statement from intake/raw/plans_2026-11-03/horn_v2/HornWick.lean@348a7cff (whole file; commit 348a7cff, the jitterbug / photon-shedding / Brandt-level route: rh_of_shedIsWeil, rh_of_door (kept whole; Part A, a copy of ArchSplit, stays as unnoded helpers)) :: RH.Plans.HornWick.rh_of_shedIsWeil
-- (intake copy intake/raw/plans_2026-11-03/horn_v2/HornWick.lean; laid out at the pin as module Plans.Nov03.HornWick = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit41 (Stage 2 spans; namespaces `RH.Plans.RHCurves` -> `RH.RHCurves`, `RH.Plans.Horn` -> `RH.Horn`, `RH.Plans.HornWick` -> `RH.HornWick`, `RH.Plans.SheetSwap` -> `RH.SheetSwap`, `RH.Plans.StepanovChase` -> `RH.StepanovChase`, `RH.Plans.Screw` -> `RH.Screw`, `RH.Plans.Companion` -> `RH.Companion`, `RH.Plans.TriangleFamily` -> `RH.TriangleFamily`, `RH.Plans.TriangleGeometric` -> `RH.TriangleGeometric`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_HornWick_rh_of_shedIsWeil
import Definitions.Def_RH_Triangle_HornWick
import Mathlib.Data.Real.Basic
import Mathlib.NumberTheory.LSeries.RiemannZeta

namespace RH.HornWick

section
open scoped Real

/-- From `ShedIsWeil L` one obtains Mathlib `RiemannHypothesis`. Proof path: rh_of_shedIsWeil (ShedIsWeil implies RH) — the statement itself: every photon-free window satisfies W_x(g) = −Q_k(D) for a shed vector D at some level, which gives RH. -/
@[blueprint "thm:rh-hornwick-rh-of-shedisweil"]
theorem rh_of_shedIsWeil {κ : Type} {L : κ → Shed.Level} (h : ShedIsWeil L) : _root_.RiemannHypothesis := by p2m_exact_reverting @P2MW.S_RH_HornWick_rh_of_shedIsWeil.solution

end

end RH.HornWick
