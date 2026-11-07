-- GENERATED statement from intake/raw/plans_2026-11-01/collab/OriginalMellinRH.lean@30c89ebd (whole file; commit 30c89ebd, the twisted-bound door (Seth Schultz) and its no-go) :: RH.Collab.Mellin.false_of_twisted_bound_vonMangoldt
-- (intake copy intake/raw/plans_2026-11-01/collab/OriginalMellinRH.lean; laid out at the pin as module Plans.Nov01.OriginalMellinRH = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit42 (Stage 2 spans; namespaces `ConnesVS` -> `RH.ConnesVS`, `Doubling` -> `RH.Doubling`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Collab_Mellin_false_of_twisted_bound_vonMangoldt
import Definitions.Def_RH_DoorsMisc_OriginalMellinRH
import Mathlib.Algebra.Group.Defs
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.Order.Filter.AtTopBot.Defs
import Mathlib.Order.Filter.Basic
import Mathlib.Topology.Defs.Filter

namespace RH.Collab.Mellin

section
open Complex Filter Topology Asymptotics MeasureTheory Set ComplexConjugate

/-- For t ≠ 0 and 0 < ε < 1/2, the partial sums of Λ(n)(n^{-(1/2+it)} + n^{-(1/2-it)}) are not O(x^ε). -/
@[blueprint "thm:rh-collab-mellin-false-of-twisted-bound-vonmangoldt"]
theorem false_of_twisted_bound_vonMangoldt {t : ℝ} (ht : t ≠ 0) {ε : ℝ} (hε : 0 < ε)
    (hε2 : ε < 1 / 2) (h : psum (symTwist vonM t) =O[atTop] fun x => x ^ ε) : False := by p2m_exact_reverting @P2MW.S_RH_Collab_Mellin_false_of_twisted_bound_vonMangoldt.solution

end

end RH.Collab.Mellin
