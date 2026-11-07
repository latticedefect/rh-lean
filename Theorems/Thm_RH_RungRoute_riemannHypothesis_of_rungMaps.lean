-- GENERATED statement from intake/raw/plans_2026-11-07/fold_rungs/RungMap.lean@d80cbd6b (lines 1-484, 490-747; commit d80cbd6b, the map over the rungs: the rung kernel, the map at rung D and its door to RH, its equivalence with the zero-free region Re s > D/4, the top rung, the isometry and contraction doors (riemannHypothesis_of_rungMap_all and the print lines are cut)) :: RH.RungRoute.riemannHypothesis_of_rungMaps
-- (intake copy intake/raw/plans_2026-11-07/fold_rungs/RungMap.lean; laid out at the pin as module Plans.Nov07.RungMap = config preamble + lines 1-484, 490-747 of the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit48 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_RungRoute_riemannHypothesis_of_rungMaps
import Definitions.Def_RH_Rung_RungMap
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.NumberTheory.LSeries.RiemannZeta

namespace RH.RungRoute

noncomputable section
open RH.Thesis RH.Thesis.Xi Complex

/-- A map at every rung `D ∈ (2, 4]` gives the Riemann hypothesis. Proof path: the rung route through Lagarias's criterion; the door of the rung route. -/
@[blueprint "thm:rh-rungroute-riemannhypothesis-of-rungmaps"]
theorem riemannHypothesis_of_rungMaps (h : ∀ D : ℝ, 2 < D → D ≤ 4 → RungMap D) : _root_.RiemannHypothesis := by p2m_exact_reverting @P2MW.S_RH_RungRoute_riemannHypothesis_of_rungMaps.solution

end

end RH.RungRoute
