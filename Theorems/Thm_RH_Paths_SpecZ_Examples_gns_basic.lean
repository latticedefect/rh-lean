-- GENERATED statement from intake/raw/plans_2026-11-01/specz_examples/SpecGraphExamples.lean@08df6aaa (whole file; commit 08df6aaa, SpecGraph sanity examples) :: RH.Paths.SpecZ.Examples.gns_basic
-- (intake copy intake/raw/plans_2026-11-01/specz_examples/SpecGraphExamples.lean; laid out at the pin as module Plans.Nov01.SpecGraphExamples = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit42 (Stage 2 spans; namespaces `ConnesVS` -> `RH.ConnesVS`, `Doubling` -> `RH.Doubling`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Paths_SpecZ_Examples_gns_basic
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Algebra.Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Defs

namespace RH.Paths.SpecZ.Examples

section
open Matrix

/-- For a symmetric positive semidefinite bilinear form `B` on a real vector space `W`, there are an inner product space `H` and a linear map `U : W → H` with `‖U w‖^2 = B w w`. Proof path: rh_of_hodgeRealisation (a Hodge realisation implies RH) — the finite-graph examples of the graph specification (the Ramanujan graph at 167 and one K4 satisfy it; two copies of K4 and a bound-1 variant do not), where the specification is equivalent to photon-free positivity of a finite form. -/
@[blueprint "thm:rh-paths-specz-examples-gns-basic"]
theorem gns_basic {W : Type} [AddCommGroup W] [Module ℝ W] (B : W →ₗ[ℝ] W →ₗ[ℝ] ℝ)
    (hs : ∀ u v, B u v = B v u) (hp : ∀ v, 0 ≤ B v v) :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H) (U : W →ₗ[ℝ] H),
      ∀ w, ‖U w‖ ^ 2 = B w w := by p2m_exact_reverting @P2MW.S_RH_Paths_SpecZ_Examples_gns_basic.solution

end

end RH.Paths.SpecZ.Examples
