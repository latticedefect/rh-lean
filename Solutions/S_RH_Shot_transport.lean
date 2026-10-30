-- GENERATED from dag/plans/2026-10-29_closing_shot.md@99066a1 §7 :: RH.Shot.transport
-- (intake copy intake/raw/plans_2026-10-29/closing_shot/S07_Transport.lean: the plan's code block verbatim; compiled at the pin as module Plans.ClosingShot.S07_Transport = the
-- config preamble + the copy).
-- by skeleton subtraction (Stage 1/2 spans): the node's declaration verbatim with its proof, renamed `_root_.P2MW.S_RH_Shot_transport.solution`;
-- 0 inline helper(s) kept `private` in their source namespaces: [];
-- node dependencies imported as their Theorems/ stubs: []; bundles: [].
-- Generator: scripts/pipeline/gen.py (source_kind plan); config scripts/pipeline/units/unit9.json (gen.py --units unit9).
-- Renaming: namespace `RH.ShotScratch` -> `RH.Shot`; references to node declarations -> their statement names;
-- imports = the rh-lean modules and the Mathlib modules (filtered to 0df444a) of the kept constants + tactic front doors.
-- Each source module in its own section; `#print axioms` lines dropped. Do not edit; regenerate.
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.GroupWithZero.Action.Defs
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Notation.Defs
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Basic
import Mathlib.Algebra.Star.Basic
import Mathlib.Algebra.Star.SelfAdjoint
import Mathlib.Analysis.CStarAlgebra.Basic
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.CStarAlgebra.Module.Constructions
import Mathlib.Analysis.CStarAlgebra.Module.Defs
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Complex.Order
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.Normed.Group.Uniform
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Analysis.Normed.Order.Lattice
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Defs
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Filter.AtTopBot.Defs
import Mathlib.Order.Filter.Basic
import Mathlib.Order.Filter.Defs
import Mathlib.Order.Filter.Tendsto
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Convert
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Set
import Mathlib.Tactic.SimpRw
import Mathlib.Topology.Algebra.Group.Defs
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Basic
import Mathlib.Topology.Algebra.Module.Spaces.ContinuousLinearMap
import Mathlib.Topology.Algebra.Star
import Mathlib.Topology.Algebra.UniformMulAction
import Mathlib.Topology.Continuous
import Mathlib.Topology.Defs.Basic
import Mathlib.Topology.Defs.Filter
import Mathlib.Topology.MetricSpace.Algebra
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.Metrizable.Basic
import Mathlib.Topology.Metrizable.Uniformity
import Mathlib.Topology.Neighborhoods
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Topology.UniformSpace.Cauchy
import Mathlib.Topology.UniformSpace.Defs

section

open scoped InnerProductSpace

namespace RH.Shot

/-- **Positivity transport (Route 1).** A norm limit of self-adjoint operators that are each `≥ 1/4` is self-adjoint
and `≥ 1/4`. -/
theorem _root_.P2MW.S_RH_Shot_transport.solution {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (A : ℕ → E →L[ℂ] E) (Alim : E →L[ℂ] E) (hlim : Filter.Tendsto A Filter.atTop (nhds Alim))
    (hsa : ∀ n, IsSelfAdjoint (A n)) (hpos : ∀ n v, (1 / 4 : ℝ) * ‖v‖ ^ 2 ≤ (⟪v, A n v⟫_ℂ).re) :
    IsSelfAdjoint Alim ∧ ∀ v, (1 / 4 : ℝ) * ‖v‖ ^ 2 ≤ (⟪v, Alim v⟫_ℂ).re := by
  constructor
  · have hclosed : IsClosed {B : E →L[ℂ] E | IsSelfAdjoint B} := isClosed_eq continuous_star continuous_id
    exact hclosed.mem_of_tendsto hlim (Filter.Eventually.of_forall hsa)
  · intro v
    have hc : Continuous fun B : E →L[ℂ] E => (⟪v, B v⟫_ℂ).re :=
      Complex.continuous_re.comp (continuous_const.inner ((ContinuousLinearMap.apply ℂ E v).continuous))
    exact ge_of_tendsto (hc.continuousAt.tendsto.comp hlim) (Filter.Eventually.of_forall fun n => hpos n v)

end RH.Shot

end
