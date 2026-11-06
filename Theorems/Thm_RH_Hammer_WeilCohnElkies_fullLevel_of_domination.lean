-- GENERATED statement from intake/raw/plans_2026-11-05/hammer/WeilCohnElkies.lean@a3f53b2a (whole file; commit a3f53b2a, Weil magic certificates, the new RH doors, the PFLevel recursion (canonical; contains EulerPoisson, Regroup and the HodgeOfDensity slice)) :: RH.Plans.Hammer.WeilCohnElkies.fullLevel_of_domination
-- (intake copy intake/raw/plans_2026-11-05/hammer/WeilCohnElkies.lean; laid out at the pin as module Plans.Nov05.WeilCohnElkies = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit40 (Stage 2 spans; namespaces `RH.Plans.GoldenDigamma` -> `RH.GoldenDigamma`, `RH.Plans.Hammer.WeilCohnElkies` -> `RH.Hammer.WeilCohnElkies`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Hammer_WeilCohnElkies_fullLevel_of_domination
import Definitions.Def_RH_Lattice_WeilCohnElkies
import Definitions.Def_RH_Thesis_WeilForm
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.Normed.Group.Continuity
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.NumberTheory.ArithmeticFunction.Defs
import Mathlib.Order.Interval.Set.Defs
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UniformSpace.Defs

namespace RH.Hammer.WeilCohnElkies

section
open RH.Thesis MeasureTheory
open scoped ArithmeticFunction

/-- If the full kernel dominates (1-ε) times a kernel whose form is nonnegative on level-x windows, up to far cosine terms, then the full Weil form is nonnegative at level x. -/
@[blueprint "thm:rh-hammer-weilcohnelkies-fulllevel-of-domination"]
theorem fullLevel_of_domination {x ε : ℝ} (hε : ε ≤ 1) {M : ℝ → ℝ}
    (hM : ∀ g, IsWindow x g → IntegrableOn (fun τ => cosTransform g τ ^ 2 * M τ) (Set.Ioi 0) ∧
      0 ≤ ∫ τ in Set.Ioi (0:ℝ), cosTransform g τ ^ 2 * M τ)
    {J : ℕ} (d s : Fin J → ℝ) (hs : ∀ j, Real.log x < s j)
    (hdom : ∀ τ, 0 < τ → (1 - ε) * M τ ≤ Kx x τ + 2 * photonK (Real.log x) τ + ∑ j, d j * Real.cos (τ * s j)) :
    FullLevel x := by p2m_exact_reverting @P2MW.S_RH_Hammer_WeilCohnElkies_fullLevel_of_domination.solution

end

end RH.Hammer.WeilCohnElkies
