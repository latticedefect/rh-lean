-- GENERATED statement from intake/raw/plans_2026-11-07/fold_rungs/RungMap.lean@d80cbd6b (lines 1-484, 490-747; commit d80cbd6b, the map over the rungs: the rung kernel, the map at rung D and its door to RH, its equivalence with the zero-free region Re s > D/4, the top rung, the isometry and contraction doors (riemannHypothesis_of_rungMap_all and the print lines are cut)) :: RH.RungRoute.rungVec_term
-- (intake copy intake/raw/plans_2026-11-07/fold_rungs/RungMap.lean; laid out at the pin as module Plans.Nov07.RungMap = config preamble + lines 1-484, 490-747 of the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit48 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_RungRoute_rungVec_term
import Definitions.Def_RH_Thesis_Hadamard
import Definitions.Def_RH_Thesis_Xi
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Algebra.Star.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Complex.Basic
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic

namespace RH.RungRoute

noncomputable section
open RH.Thesis RH.Thesis.Xi Complex

/-- For `ξ s, ξ t ≠ 0`, `s + conj t − 2θ ≠ 0` and a zero `ρ` with `Re ρ ≤ θ`: the `ρ`-term of the Gram kernel of `rungVec θ`, its Cayley sum taken as `1/((s − θ) + conj (t − θ))`, is `m_ρ (1/(s−ρ) + conj (1/(t−ρ))) / (s + conj t − 2θ)`. Proof path: the rung route through Lagarias's criterion; the termwise identity behind the map at rung `D`. -/
@[blueprint "thm:rh-rungroute-rungvec-term"]
theorem rungVec_term {θ : ℝ} {s t : ℂ} (hxs : xi s ≠ 0) (hxt : xi t ≠ 0)
    (hP' : s + starRingEnd ℂ t - 2 * (θ : ℂ) ≠ 0) (u : XiZeros) (hu : u.val.re ≤ θ) :
    (Real.sqrt (xiDivisor u.val) : ℂ) / (s - u.val) *
        starRingEnd ℂ ((Real.sqrt (xiDivisor u.val) : ℂ) / (t - u.val)) +
      (Real.sqrt (2 * xiDivisor u.val * (θ - u.val.re)) : ℂ) / (s - u.val) *
        starRingEnd ℂ ((Real.sqrt (2 * xiDivisor u.val * (θ - u.val.re)) : ℂ) / (t - u.val)) *
        (1 / (s - (θ : ℂ) + starRingEnd ℂ (t - (θ : ℂ)))) =
      (xiDivisor u.val : ℂ) * (1 / (s - u.val) + starRingEnd ℂ (1 / (t - u.val))) /
        (s + starRingEnd ℂ t - 2 * (θ : ℂ)) := by p2m_exact_reverting @P2MW.S_RH_RungRoute_rungVec_term.solution

end

end RH.RungRoute
