-- GENERATED statement from intake/raw/plans_2026-11-07/fold_rungs/RungMap.lean@d80cbd6b (lines 1-484, 490-747; commit d80cbd6b, the map over the rungs: the rung kernel, the map at rung D and its door to RH, its equivalence with the zero-free region Re s > D/4, the top rung, the isometry and contraction doors (riemannHypothesis_of_rungMap_all and the print lines are cut)) :: RH.RungRoute.re_logDeriv_xi_nonneg_of_rungMap
-- (intake copy intake/raw/plans_2026-11-07/fold_rungs/RungMap.lean; laid out at the pin as module Plans.Nov07.RungMap = config preamble + lines 1-484, 490-747 of the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit48 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_RungRoute_re_logDeriv_xi_nonneg_of_rungMap
import Definitions.Def_RH_Rung_RungMap
import Definitions.Def_RH_Thesis_Xi
import Mathlib.Algebra.Group.Defs
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic

namespace RH.RungRoute

noncomputable section
open RH.Thesis RH.Thesis.Xi Complex

/-- A map at rung `D` makes `Re ξ'/ξ(s) ≥ 0` at every `s` with `Re s > D/4` and `ξ s ≠ 0`. Proof path: the rung route through Lagarias's criterion; the positivity the realisation gives on `Re s > D/4`. -/
@[blueprint "thm:rh-rungroute-re-logderiv-xi-nonneg-of-rungmap"]
theorem re_logDeriv_xi_nonneg_of_rungMap {D : ℝ} (h : RungMap D) {s : ℂ} (hs : D / 4 < s.re) (hx : xi s ≠ 0) :
    0 ≤ (logDeriv xi s).re := by p2m_exact_reverting @P2MW.S_RH_RungRoute_re_logDeriv_xi_nonneg_of_rungMap.solution

end

end RH.RungRoute
