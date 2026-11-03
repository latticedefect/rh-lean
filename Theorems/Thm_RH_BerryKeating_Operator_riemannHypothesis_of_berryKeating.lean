-- GENERATED statement from intake/raw/plans_2026-11-02/berrykeating/BKOperator.lean@24718412 (whole file; commit 24718412, a self-adjoint operator with the Berry-Keating property gives RH) :: RH.Plans.BerryKeating.Operator.riemannHypothesis_of_berryKeating
-- (intake copy intake/raw/plans_2026-11-02/berrykeating/BKOperator.lean; laid out at the pin as module Plans.Nov02.BKOperator = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit30 (Stage 2 spans; namespaces `RH.Plans.BerryKeating` -> `RH.BerryKeating`, `RH.Plans.LaxMilgram` -> `RH.LaxMilgram`, `RH.Plans.LPMargin` -> `RH.LPMargin`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_BerryKeating_Operator_riemannHypothesis_of_berryKeating
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.GroupWithZero.Action.Defs
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Module.Submodule.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Algebra.Star.SelfAdjoint
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.InnerProductSpace.LinearPMap
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.SetLike.Basic
import Mathlib.LinearAlgebra.LinearPMap
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UniformSpace.Cauchy

namespace RH.BerryKeating.Operator

section
open scoped InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- **Hilbert–Pólya, unbounded, Berry–Keating normalisation.** Every nontrivial zero `ρ` an eigenvalue `−i(ρ − ½)` of a
self-adjoint `A` ⟹ `RiemannHypothesis`. -/
@[blueprint "thm:rh-berrykeating-operator-riemannhypothesis-of-berrykeating"]
theorem riemannHypothesis_of_berryKeating (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A)
    (hspec : ∀ s : ℂ, riemannZeta s = 0 → (¬∃ n : ℕ, s = -2 * (n + 1)) → s ≠ 1 →
      ∃ v : A.domain, (v : E) ≠ 0 ∧ A v = (-Complex.I * (s - 1 / 2)) • (v : E)) :
    RiemannHypothesis := by p2m_exact_reverting @P2MW.S_RH_BerryKeating_Operator_riemannHypothesis_of_berryKeating.solution

end

end RH.BerryKeating.Operator
