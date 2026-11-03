-- GENERATED statement from intake/raw/plans_2026-11-02/berrykeating/BKBoundary.lean@989381c4 (whole file except the chunks of the pasted duplicates (config spans); commit 989381c4, the Berry-Keating boundary conditions: Fricke, Dirichlet and Neumann, deficiency) :: RH.Plans.BerryKeating.Boundary.halfLine_ker_minus
-- (intake copy intake/raw/plans_2026-11-02/berrykeating/BKBoundary.lean; laid out at the pin as module Plans.Nov02.BKBoundary = config preamble + lines 1-78, 81-943, 955-979 of the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit30 (Stage 2 spans; namespaces `RH.Plans.BerryKeating` -> `RH.BerryKeating`, `RH.Plans.LaxMilgram` -> `RH.LaxMilgram`, `RH.Plans.LPMargin` -> `RH.LPMargin`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_BerryKeating_Boundary_halfLine_ker_minus
import Definitions.Def_RH_BerryKeating_Boundary
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Algebra.GroupWithZero.Action.Defs
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Module.Submodule.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.InnerProductSpace.LinearPMap
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Group.Uniform
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.ENNReal.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.Data.SetLike.Basic
import Mathlib.LinearAlgebra.LinearPMap
import Mathlib.MeasureTheory.Function.AEEqFun
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.Order.Filter.Basic
import Mathlib.Order.Interval.Set.Defs
import Mathlib.Topology.Defs.Filter
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UniformSpace.Defs

namespace RH.BerryKeating.Boundary

section
open RH.BerryKeating
open Real MeasureTheory Set Filter
open scoped Topology
open scoped InnerProductSpace ComplexConjugate ContDiff LinearPMap

/-- **Deficiency space `N₋ = ker (T† + i)` is zero** on the half-line: the only candidate `e^{+v}` is not in
`L²(0, ∞)`. Together with `halfLine_ker_plus`: deficiency indices `(1, 0)`. -/
@[blueprint "thm:rh-berrykeating-boundary-halfline-ker-minus"]
theorem halfLine_ker_minus (ψ : (Thalf†).domain)
    (h : Thalf† ψ = (-Complex.I) • (ψ : Lp ℂ 2 (volume.restrict (Ioi (0 : ℝ))))) :
    (ψ : Lp ℂ 2 (volume.restrict (Ioi (0 : ℝ)))) = 0 := by p2m_exact_reverting @P2MW.S_RH_BerryKeating_Boundary_halfLine_ker_minus.solution

end

end RH.BerryKeating.Boundary
