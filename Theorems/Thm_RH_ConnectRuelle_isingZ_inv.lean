-- GENERATED statement from intake/raw/plans_2026-11-01/ruelle/LeeYangFamily.lean@3fa75e06 (whole file; commit 3fa75e06, xi as a Lee-Yang limit of Ising partition functions) :: RH.ConnectRuelle.isingZ_inv
-- (intake copy intake/raw/plans_2026-11-01/ruelle/LeeYangFamily.lean; laid out at the pin as module Plans.Nov01.Ruelle.LeeYangFamily = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit35 (Stage 2 spans; namespaces `ClassicalRH.LeeYang` -> `RH.Ruelle`, `ClassicalRH.BrandtData` -> `RH.Ruelle.BrandtData`, `RHClose.PrimonFerromagnet` -> `RH.Ruelle.PrimonFerromagnet`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_ConnectRuelle_isingZ_inv
import Definitions.Def_RH_Ruelle_NSpinFull
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Real.Basic
import Mathlib.Order.Filter.Basic
import Mathlib.Topology.Defs.Filter

namespace RH.ConnectRuelle

noncomputable section
open Complex Filter Topology RH.Ruelle.NSpinFull

/-- For symmetric `J` and all `z i ≠ 0`, `isingZ n J β z = (Π z i) * isingZ n J β (fun i => (z i)⁻¹)`. Proof path: rh_of_primon_stages (locally uniform convergence of prime-fugacity ferromagnet stages to an analytic limit that is nonzero at 2 and vanishes at the zeta zeros on Re s > 1/2 implies RH) and rh_of_leeYang_ising_approximants (locally uniform convergence of centered ferromagnetic Ising partition functions to xiLine implies RH) — inversion identity Z(z) = (product of the z_i) · Z(1/z) for the Ising partition function. -/
@[blueprint "thm:rh-connectruelle-isingz-inv"]
theorem isingZ_inv (n : ℕ) (J : Fin n → Fin n → ℝ) (hJsymm : ∀ i j, J i j = J j i) (β : ℝ)
    (z : Fin n → ℂ) (hz : ∀ i, z i ≠ 0) :
    isingZ n J β z = (∏ i, z i) * isingZ n J β (fun i => (z i)⁻¹) := by p2m_exact_reverting @P2MW.S_RH_ConnectRuelle_isingZ_inv.solution

end

end RH.ConnectRuelle
