-- GENERATED statement from intake/raw/plans_2026-11-05/hammer/WeilCohnElkies.lean@a3f53b2a (whole file; commit a3f53b2a, Weil magic certificates, the new RH doors, the PFLevel recursion (canonical; contains EulerPoisson, Regroup and the HodgeOfDensity slice)) :: RH.Plans.Hammer.WeilCohnElkies.integrableOn_sq_tower
-- (intake copy intake/raw/plans_2026-11-05/hammer/WeilCohnElkies.lean; laid out at the pin as module Plans.Nov05.WeilCohnElkies = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit40 (Stage 2 spans; namespaces `RH.Plans.GoldenDigamma` -> `RH.GoldenDigamma`, `RH.Plans.Hammer.WeilCohnElkies` -> `RH.Hammer.WeilCohnElkies`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Hammer_WeilCohnElkies_integrableOn_sq_tower
import Definitions.Def_RH_Lattice_WeilCohnElkies
import Definitions.Def_RH_Thesis_WeilForm
import Mathlib.Algebra.Group.Defs
import Mathlib.Analysis.Normed.Group.Continuity
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Nat.Prime.Defs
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
open Finset

/-- For a level-`x` window `g` and prime `p`, `cosTransform g τ ^ 2 * (log p * (1 - poissonK (1/√p) (τ log p)))` is integrable on `(0, ∞)`. -/
@[blueprint "thm:rh-hammer-weilcohnelkies-integrableon-sq-tower"]
lemma integrableOn_sq_tower {x : ℝ} {g : ℝ → ℝ} (hg : IsWindow x g) {p : ℕ} (hp : p.Prime) :
    IntegrableOn (fun τ => cosTransform g τ ^ 2 * (Real.log p * (1 - poissonK (1 / Real.sqrt p) (τ * Real.log p))))
      (Set.Ioi 0) := by p2m_exact_reverting @P2MW.S_RH_Hammer_WeilCohnElkies_integrableOn_sq_tower.solution

end

end RH.Hammer.WeilCohnElkies
