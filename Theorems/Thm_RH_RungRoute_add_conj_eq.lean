-- GENERATED statement from intake/raw/plans_2026-11-07/fold_rungs/RungMap.lean@d80cbd6b (lines 1-484, 490-747; commit d80cbd6b, the map over the rungs: the rung kernel, the map at rung D and its door to RH, its equivalence with the zero-free region Re s > D/4, the top rung, the isometry and contraction doors (riemannHypothesis_of_rungMap_all and the print lines are cut)) :: RH.RungRoute.add_conj_eq
-- (intake copy intake/raw/plans_2026-11-07/fold_rungs/RungMap.lean; laid out at the pin as module Plans.Nov07.RungMap = config preamble + lines 1-484, 490-747 of the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit48 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_RungRoute_add_conj_eq
import Definitions.Def_RH_Rung_RungMap
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Algebra.Star.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic

namespace RH.RungRoute

noncomputable section
open RH.Thesis RH.Thesis.Xi Complex

/-- For `Re s, Re t > θ`, with `z = cayD θ s`, `w = cayD θ t`: `s + conj t − 2θ = 2(1 − z w̄)/((1 − z)(1 − w̄))`. Proof path: the rung route through Lagarias's criterion; turns the denominator of the rung kernel into the Szegő form on the disc. -/
@[blueprint "thm:rh-rungroute-add-conj-eq"]
theorem add_conj_eq (θ : ℝ) {s t : ℂ} (hs : θ < s.re) (ht : θ < t.re) :
    s + starRingEnd ℂ t - 2 * θ =
      2 * (1 - cayD θ s * starRingEnd ℂ (cayD θ t)) / ((1 - cayD θ s) * (1 - starRingEnd ℂ (cayD θ t))) := by p2m_exact_reverting @P2MW.S_RH_RungRoute_add_conj_eq.solution

end

end RH.RungRoute
