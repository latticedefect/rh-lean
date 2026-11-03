-- GENERATED statement from intake/raw/plans_2026-11-02/berrykeating/BKBoundary.lean@989381c4 (whole file except the chunks of the pasted duplicates (config spans); commit 989381c4, the Berry-Keating boundary conditions: Fricke, Dirichlet and Neumann, deficiency) :: RH.Plans.BerryKeating.Boundary.neumann_of_isEven
-- (intake copy intake/raw/plans_2026-11-02/berrykeating/BKBoundary.lean; laid out at the pin as module Plans.Nov02.BKBoundary = config preamble + lines 1-78, 81-943, 955-979 of the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit30 (Stage 2 spans; namespaces `RH.Plans.BerryKeating` -> `RH.BerryKeating`, `RH.Plans.LaxMilgram` -> `RH.LaxMilgram`, `RH.Plans.LPMargin` -> `RH.LPMargin`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_BerryKeating_Boundary_neumann_of_isEven
import Definitions.Def_RH_BerryKeating
import Definitions.Def_RH_BerryKeating_Boundary
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.GroupWithZero.Action.Defs
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Defs
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.Order.Filter.Basic
import Mathlib.Topology.Algebra.Module.ModuleTopology
import Mathlib.Topology.Algebra.Ring.Basic
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Defs.Filter
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UniformSpace.Defs

namespace RH.BerryKeating.Boundary

section
open RH.BerryKeating
open Real MeasureTheory Set Filter
open scoped Topology

/-- **Neumann datum.** An even-sector function has `(A f)(1) = f′(1) + f(1)/2 = 0`, i.e. `φ_f′(0) = 0`
(differentiability of `f` on `(0, ∞)` assumed). -/
@[blueprint "thm:rh-berrykeating-boundary-neumann-of-iseven"]
theorem neumann_of_isEven {f : ℝ → ℝ} (hf : IsEven f) (hd : ∀ u : ℝ, 0 < u → DifferentiableAt ℝ f u) :
    bk f 1 = 0 ∧ deriv f 1 + f 1 / 2 = 0 ∧ HasDerivAt (logChart f) 0 0 := by p2m_exact_reverting @P2MW.S_RH_BerryKeating_Boundary_neumann_of_isEven.solution

end

end RH.BerryKeating.Boundary
