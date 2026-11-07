-- GENERATED statement from intake/raw/plans_2026-11-01/collab/OriginalMellinRH.lean@30c89ebd (whole file; commit 30c89ebd, the twisted-bound door (Seth Schultz) and its no-go) :: RH.Collab.Mellin.riemannHypothesis_of_twisted_bound
-- (intake copy intake/raw/plans_2026-11-01/collab/OriginalMellinRH.lean; laid out at the pin as module Plans.Nov01.OriginalMellinRH = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit42 (Stage 2 spans; namespaces `ConnesVS` -> `RH.ConnesVS`, `Doubling` -> `RH.Doubling`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Collab_Mellin_riemannHypothesis_of_twisted_bound
import Definitions.Def_RH_DoorsMisc_OriginalMellinRH
import Mathlib.Algebra.Notation.Pi.Defs
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Order.Filter.AtTopBot.Defs
import Mathlib.Order.Filter.Basic
import Mathlib.Topology.Defs.Filter

namespace RH.Collab.Mellin

section
open Complex Filter Topology Asymptotics MeasureTheory Set ComplexConjugate

/-- Fixing a real t, if the partial sums of (Λ-1)(n^{-(1/2+it)} + n^{-(1/2-it)}) are O(x^ε) for every ε > 0, then the Riemann hypothesis holds. Proof path: riemannHypothesis_of_twisted_bound (RH follows if, at one height t, the sums over n ≤ x of (Λ(n) − 1)(n^(−s0) + n^(−conj s0)) are O(x^ε) for every ε > 0) — the statement itself, concluding RH from that bound. -/
@[blueprint "thm:rh-collab-mellin-riemannhypothesis-of-twisted-bound"]
theorem riemannHypothesis_of_twisted_bound (t : ℝ)
    (h : ∀ ε : ℝ, 0 < ε → psum (symTwist (vonM - 1) t) =O[atTop] fun x => x ^ ε) :
    RiemannHypothesis := by p2m_exact_reverting @P2MW.S_RH_Collab_Mellin_riemannHypothesis_of_twisted_bound.solution

end

end RH.Collab.Mellin
