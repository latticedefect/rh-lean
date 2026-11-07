-- GENERATED statement from intake/raw/plans_2026-11-01/riemannroch/RiemannRoch.lean@29be410d (whole file; commit 29be410d, the Weil Riemann-Roch family and its equivalences with RH) :: RH.RiemannRochAttack.photon_mem_posCone
-- (intake copy intake/raw/plans_2026-11-01/riemannroch/RiemannRoch.lean; laid out at the pin as module Plans.Nov01.RiemannRoch = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit42 (Stage 2 spans; namespaces `ConnesVS` -> `RH.ConnesVS`, `Doubling` -> `RH.Doubling`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_RiemannRochAttack_photon_mem_posCone
import Definitions.Def_RH_DoorsMisc_RiemannRoch
import Definitions.Def_RH_ConnectWeil
import Definitions.Def_RH_Thesis_WeilForm
import Mathlib.Algebra.Ring.Defs
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef

namespace RH.RiemannRochAttack

section
open RH.Thesis MeasureTheory

/-- For a Gram solution `x₀` with `gram x φ *ᵥ x₀ = poleVec φ` and `poleVec φ ⬝ᵥ x₀ < 0`, the window `-combo φ x₀` is a level-`x` window with negative photon-free part and positive pole moment. Proof path: zeta_ne_zero_of_photonFree (photon-free positivity implies ζ s ≠ 0 for Re s > 1/2) and photonFree_iff_rh (photon-free positivity is equivalent to RH) — natural effective classes satisfy the pole condition but fail the Riemann-Roch condition when a sign-changing window lies in the positive cone. -/
@[blueprint "thm:rh-riemannrochattack-photon-mem-poscone"]
theorem photon_mem_posCone {ι : Type*} [Fintype ι] {x : ℝ} {φ : ι → ℝ → ℝ} (hφ : ∀ i, IsWindow x (φ i))
    (x₀ : ι → ℝ) (hx : Matrix.mulVec (RH.ConnectWeil.gram x φ) x₀ = RH.ConnectWeil.poleVec φ)
    (hR : RH.ConnectWeil.poleVec φ ⬝ᵥ x₀ < 0) :
    IsWindow x (fun w => -RH.ConnectWeil.combo φ x₀ w) ∧
      photonFreePart x (fun w => -RH.ConnectWeil.combo φ x₀ w) < 0 ∧
      0 < poleMoment (fun w => -RH.ConnectWeil.combo φ x₀ w) := by p2m_exact_reverting @P2MW.S_RH_RiemannRochAttack_photon_mem_posCone.solution

end

end RH.RiemannRochAttack
