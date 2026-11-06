-- GENERATED statement from intake/raw/plans_2026-11-05/hammer/WeilCohnElkies.lean@a3f53b2a (whole file; commit a3f53b2a, Weil magic certificates, the new RH doors, the PFLevel recursion (canonical; contains EulerPoisson, Regroup and the HodgeOfDensity slice)) :: RH.Plans.Hammer.WeilCohnElkies.integrableOn_sq_full
-- (intake copy intake/raw/plans_2026-11-05/hammer/WeilCohnElkies.lean; laid out at the pin as module Plans.Nov05.WeilCohnElkies = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit40 (Stage 2 spans; namespaces `RH.Plans.GoldenDigamma` -> `RH.GoldenDigamma`, `RH.Plans.Hammer.WeilCohnElkies` -> `RH.Hammer.WeilCohnElkies`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Hammer_WeilCohnElkies_integrableOn_sq_full
import Definitions.Def_RH_Lattice_WeilCohnElkies
import Definitions.Def_RH_Thesis_WeilForm
import Mathlib.Algebra.Group.Defs
import Mathlib.Analysis.Normed.Group.Continuity
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.NumberTheory.ArithmeticFunction.Defs
import Mathlib.Order.Interval.Set.Defs
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UniformSpace.Defs

namespace RH.Hammer.WeilCohnElkies

section
open RH.Thesis MeasureTheory
open scoped ArithmeticFunction

/-- For a level-`x` window `g`, `cosTransform g τ ^ 2 * (Kx x τ + 2 * photonK (log x) τ)` is integrable on `(0, ∞)`. -/
@[blueprint "thm:rh-hammer-weilcohnelkies-integrableon-sq-full"]
lemma integrableOn_sq_full {x : ℝ} {g : ℝ → ℝ} (hg : IsWindow x g) :
    IntegrableOn (fun τ => cosTransform g τ ^ 2 * (Kx x τ + 2 * photonK (Real.log x) τ)) (Set.Ioi 0) := by p2m_exact_reverting @P2MW.S_RH_Hammer_WeilCohnElkies_integrableOn_sq_full.solution

end

end RH.Hammer.WeilCohnElkies
