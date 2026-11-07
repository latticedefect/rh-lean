-- GENERATED statement from intake/raw/plans_2026-11-07/fold_rungs/RungMap.lean@d80cbd6b (lines 1-484, 490-747; commit d80cbd6b, the map over the rungs: the rung kernel, the map at rung D and its door to RH, its equivalence with the zero-free region Re s > D/4, the top rung, the isometry and contraction doors (riemannHypothesis_of_rungMap_all and the print lines are cut)) :: RH.RungRoute.rungKernel_self
-- (intake copy intake/raw/plans_2026-11-07/fold_rungs/RungMap.lean; laid out at the pin as module Plans.Nov07.RungMap = config preamble + lines 1-484, 490-747 of the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit48 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_RungRoute_rungKernel_self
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

/-- On the diagonal the rung kernel is the real number `2 Re ξ'/ξ(s) / (2 Re s − D/2)`. Proof path: the rung route through Lagarias's criterion; the diagonal of the rung kernel, which carries `Re ξ'/ξ`. -/
@[blueprint "thm:rh-rungroute-rungkernel-self"]
theorem rungKernel_self (D : ℝ) (s : ℂ) :
    rungKernel D s s = ((2 * (logDeriv xi s).re / (2 * s.re - D / 2) : ℝ) : ℂ) := by p2m_exact_reverting @P2MW.S_RH_RungRoute_rungKernel_self.solution

end

end RH.RungRoute
