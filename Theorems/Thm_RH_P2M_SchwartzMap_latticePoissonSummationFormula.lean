-- GENERATED statement from Prove2me d7ba5740-9c24-4146-b51b-ec91b689e6f9 (accepted submission 2465fc09-d3a6-4dec-9d83-e3f26170aac6, marwahaha; statement by marwahaha) :: SchwartzMap.latticePoissonSummationFormula
-- (platform statement verbatim from intake/raw/prove2me_fetch@0fcc3b59/SchwartzMap/Theorems/Thm_SchwartzMap_latticePoissonSummationFormula.lean; its proof is the vendored theorem SchwartzMap.latticePoissonSummationFormula of Vendor/P2M, mathlib_rev 0df444a).
-- Generator: scripts/pipeline/nodes_p2m.py (unit 31). The platform name is taken by the vendored theorem, so the node is RH.P2M.SchwartzMap.latticePoissonSummationFormula.
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_P2M_SchwartzMap_latticePoissonSummationFormula
import Mathlib
import Vendor.P2M.Definitions.Def_SpherePacking

set_option autoImplicit true
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 800000
variable {d : ℕ} [Fact (0 < d)]
variable (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin d))) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
noncomputable section
open scoped BigOperators FourierTransform
open SchwartzMap
omit [Fact (0 < d)]

open SchwartzMap

namespace RH.P2M

@[blueprint "thm:rh-p2m-schwartzmap-latticepoissonsummationformula"]
theorem SchwartzMap.latticePoissonSummationFormula (f : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ)
  (v : EuclideanSpace ℝ (Fin d)) : ∑' ℓ : Λ, f (v + ℓ) = (1 / ZLattice.covolume Λ) *
  ∑' m : polarIntegerLattice (d := d) Λ, (𝓕 ⇑f m) *
    Complex.exp (2 * Real.pi * Complex.I * ⟪v, m⟫_[ℝ]) := by p2m_exact_reverting @P2MW.S_RH_P2M_SchwartzMap_latticePoissonSummationFormula.solution

end RH.P2M
