-- GENERATED statement from intake/raw/plans_2026-10-31/kerr_throat/KerrThroat.lean@fbd7fb5 (namespace RH.Thesis.Kerr) :: RH.Thesis.Kerr.rsTheta_hasDerivAt
-- (intake copy intake/raw/plans_2026-10-31/kerr_throat/KerrThroat.lean; laid out at the pin as module Plans.Oct31.KerrThroat = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit12 (Stage 2 spans; namespaces `EulerProbe` -> `RH.Euler`, `ZetaPoleDoor` -> `RH.DeepRH`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Thesis_Kerr_rsTheta_hasDerivAt
import Definitions.Def_RH_Thesis_Kerr
import Definitions.Def_RH_Thesis_WeilForm
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.GroupWithZero.Action.Defs
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Defs
import Mathlib.Topology.Algebra.Module.ModuleTopology
import Mathlib.Topology.Algebra.Ring.Basic
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UniformSpace.Defs

namespace RH.Thesis.Kerr

open Complex

/-- **The Weil archimedean kernel is twice the Riemann–Siegel phase velocity**: `θ' = archKernel / 2`. -/
@[blueprint "thm:thesis-kerr-rstheta-hasderivat"]
theorem rsTheta_hasDerivAt {t : ℝ} (hs : gammaFactor t ∈ slitPlane) :
    HasDerivAt rsTheta (archKernel t / 2) t := by p2m_exact_reverting @P2MW.S_RH_Thesis_Kerr_rsTheta_hasDerivAt.solution

end RH.Thesis.Kerr
