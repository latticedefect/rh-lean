-- GENERATED statement from intake/raw/plans_2026-11-05/hammer/WeilCohnElkies.lean@a3f53b2a (whole file; commit a3f53b2a, Weil magic certificates, the new RH doors, the PFLevel recursion (canonical; contains EulerPoisson, Regroup and the HodgeOfDensity slice)) :: RH.Plans.Hammer.WeilCohnElkies.step_domination_eventually
-- (intake copy intake/raw/plans_2026-11-05/hammer/WeilCohnElkies.lean; laid out at the pin as module Plans.Nov05.WeilCohnElkies = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit40 (Stage 2 spans; namespaces `RH.Plans.GoldenDigamma` -> `RH.GoldenDigamma`, `RH.Plans.Hammer.WeilCohnElkies` -> `RH.Hammer.WeilCohnElkies`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Hammer_WeilCohnElkies_step_domination_eventually
import Definitions.Def_RH_Lattice_WeilCohnElkies
import Mathlib.Algebra.Group.Defs
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.NumberTheory.ArithmeticFunction.Defs

namespace RH.Hammer.WeilCohnElkies

section
open RH.Thesis MeasureTheory
open scoped ArithmeticFunction

/-- For $n\ge2$ and $0<\varepsilon\le1$, the stretched level-n kernel is dominated by the level-(n+1) kernel for all sufficiently large τ. -/
@[blueprint "thm:rh-hammer-weilcohnelkies-step-domination-eventually"]
theorem step_domination_eventually {n : ℕ} (hn : 2 ≤ n) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ τ₁ : ℝ, ∀ τ, τ₁ ≤ τ →
      (1 - ε) * (Kx n (Real.log ((n : ℝ) + 1) / Real.log n * τ)
        + 2 * photonK (Real.log n) (Real.log ((n : ℝ) + 1) / Real.log n * τ))
      ≤ Kx ((n : ℝ) + 1) τ + 2 * photonK (Real.log ((n : ℝ) + 1)) τ := by p2m_exact_reverting @P2MW.S_RH_Hammer_WeilCohnElkies_step_domination_eventually.solution

end

end RH.Hammer.WeilCohnElkies
