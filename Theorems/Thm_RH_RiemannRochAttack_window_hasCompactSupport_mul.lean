-- GENERATED statement from intake/raw/plans_2026-11-01/riemannroch/RiemannRoch.lean@29be410d (whole file; commit 29be410d, the Weil Riemann-Roch family and its equivalences with RH) :: RH.RiemannRochAttack.window_hasCompactSupport_mul
-- (intake copy intake/raw/plans_2026-11-01/riemannroch/RiemannRoch.lean; laid out at the pin as module Plans.Nov01.RiemannRoch = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit42 (Stage 2 spans; namespaces `ConnesVS` -> `RH.ConnesVS`, `Doubling` -> `RH.Doubling`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_RiemannRochAttack_window_hasCompactSupport_mul
import Definitions.Def_RH_Thesis_WeilForm
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.Topology.Algebra.Support
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UniformSpace.Defs

namespace RH.RiemannRochAttack

section
open RH.Thesis MeasureTheory

/-- If `g` is a level-`x` window and `f` is any function, `fun w => g w * f w` has compact support. Proof path: zeta_ne_zero_of_photonFree (photon-free positivity implies ζ s ≠ 0 for Re s > 1/2) and photonFree_iff_rh (photon-free positivity is equivalent to RH) — natural effective classes satisfy the pole condition but fail the Riemann-Roch condition when a sign-changing window lies in the positive cone. -/
@[blueprint "thm:rh-riemannrochattack-window-hascompactsupport-mul"]
theorem window_hasCompactSupport_mul {x : ℝ} {g : ℝ → ℝ} (hg : IsWindow x g) (f : ℝ → ℝ) :
    HasCompactSupport (fun w => g w * f w) := by p2m_exact_reverting @P2MW.S_RH_RiemannRochAttack_window_hasCompactSupport_mul.solution

end

end RH.RiemannRochAttack
