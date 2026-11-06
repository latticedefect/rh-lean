-- GENERATED statement from intake/raw/plans_2026-11-05/hammer/WeilCohnElkies.lean@a3f53b2a (whole file; commit a3f53b2a, Weil magic certificates, the new RH doors, the PFLevel recursion (canonical; contains EulerPoisson, Regroup and the HodgeOfDensity slice)) :: RH.Plans.Hammer.WeilCohnElkies.fullLevel_succ_of_domination
-- (intake copy intake/raw/plans_2026-11-05/hammer/WeilCohnElkies.lean; laid out at the pin as module Plans.Nov05.WeilCohnElkies = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit40 (Stage 2 spans; namespaces `RH.Plans.GoldenDigamma` -> `RH.GoldenDigamma`, `RH.Plans.Hammer.WeilCohnElkies` -> `RH.Hammer.WeilCohnElkies`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Hammer_WeilCohnElkies_fullLevel_succ_of_domination
import Definitions.Def_RH_Lattice_WeilCohnElkies
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.NumberTheory.ArithmeticFunction.Defs

namespace RH.Hammer.WeilCohnElkies

section
open RH.Thesis MeasureTheory
open scoped ArithmeticFunction

/-- Full positivity at level n plus one domination of the stretched level-n kernel by the level-(n+1) kernel, up to far cosine terms, gives full positivity at level n+1. -/
@[blueprint "thm:rh-hammer-weilcohnelkies-fulllevel-succ-of-domination"]
theorem fullLevel_succ_of_domination {n : ℕ} (hn : 2 ≤ n) (hH : FullLevel (n : ℝ)) {ε : ℝ} (hε : ε ≤ 1)
    {J : ℕ} (d s : Fin J → ℝ) (hs : ∀ j, Real.log ((n : ℝ) + 1) < s j)
    (hdom : ∀ τ, 0 < τ →
      (1 - ε) * (Kx n (Real.log ((n : ℝ) + 1) / Real.log n * τ)
        + 2 * photonK (Real.log n) (Real.log ((n : ℝ) + 1) / Real.log n * τ))
      ≤ Kx ((n : ℝ) + 1) τ + 2 * photonK (Real.log ((n : ℝ) + 1)) τ + ∑ j, d j * Real.cos (τ * s j)) :
    FullLevel ((n : ℝ) + 1) := by p2m_exact_reverting @P2MW.S_RH_Hammer_WeilCohnElkies_fullLevel_succ_of_domination.solution

end

end RH.Hammer.WeilCohnElkies
