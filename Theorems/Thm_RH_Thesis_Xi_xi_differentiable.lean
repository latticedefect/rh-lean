-- GENERATED statement from intake/raw/plans_2026-11-01/thesis_xi/Xi.lean@01dd1d1 (whole file; from new-physics thesis_final/16_riemann_hypothesis/lean_rh_final/RiemannHypothesis/Xi.lean @ new-physics d2df593fa; namespaces renamed) :: RiemannHypothesis.Xi.xi_differentiable
-- (intake copy intake/raw/plans_2026-11-01/thesis_xi/Xi.lean; laid out at the pin as module Plans.Nov01.Xi = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit24 (Stage 2 spans; namespaces `RiemannHypothesis` -> `RH.Thesis`, `RHClose` -> `RH.Thesis`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Thesis_Xi_xi_differentiable
import Definitions.Def_RH_Thesis_Xi
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Module.Defs
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Calculus.FDeriv.Defs
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UniformSpace.Defs

namespace RH.Thesis.Xi

section
open Complex

/-- ξ is entire. -/
@[blueprint "thm:thesis-xi-xi-differentiable"]
theorem xi_differentiable : Differentiable ℂ xi := by p2m_exact_reverting @P2MW.S_RH_Thesis_Xi_xi_differentiable.solution

end

end RH.Thesis.Xi
