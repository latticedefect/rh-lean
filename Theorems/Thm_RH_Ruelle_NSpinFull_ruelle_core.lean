-- GENERATED statement from intake/raw/plans_2026-11-01/ruelle/NSpinFull.lean@3fa75e06 (whole file; commit 3fa75e06, ruelle_core: the Lee-Yang circle theorem for every finite ferromagnet) :: ClassicalRH.LeeYang.NSpinFull.ruelle_core
-- (intake copy intake/raw/plans_2026-11-01/ruelle/NSpinFull.lean; laid out at the pin as module Plans.Nov01.Ruelle.NSpinFull = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit34 (Stage 2 spans; namespaces `ClassicalRH.LeeYang` -> `RH.Ruelle`, `ClassicalRH.BrandtData` -> `RH.Ruelle.BrandtData`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Ruelle_NSpinFull_ruelle_core
import Definitions.Def_RH_Ruelle_NSpinFull
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic

namespace RH.Ruelle.NSpinFull

noncomputable section
open Complex

/-- For `β > 0` and a nonnegative symmetric `J`, the Ising partition function `isingZ n J β z` is nonzero whenever every `‖z k‖ < 1` (the Ruelle–Asano core). Proof path: rh_of_primon_stages (locally uniform convergence of prime-fugacity ferromagnet stages to an analytic limit that is nonzero at 2 and vanishes at the zeta zeros on Re s > 1/2 implies RH) and rh_of_leeYang_ising_approximants (locally uniform convergence of centered ferromagnetic Ising partition functions to xiLine implies RH) — multivariate Lee-Yang: the ferromagnetic Ising partition function is nonzero on the polydisc |z_i| < 1 (J ≥ 0 symmetric, beta > 0). -/
@[blueprint "thm:rh-ruelle-nspinfull-ruelle-core"]
lemma ruelle_core (n : ℕ) (J : Fin n → Fin n → ℝ) (β : ℝ)
    (hβ : 0 < β) (hJ_nonneg : ∀ i j, 0 ≤ J i j)
    (hJ_symm : ∀ i j, J i j = J j i)
    (z : Fin n → ℂ) (hz : ∀ k, ‖z k‖ < 1) :
    isingZ n J β z ≠ 0 := by p2m_exact_reverting @P2MW.S_RH_Ruelle_NSpinFull_ruelle_core.solution

end

end RH.Ruelle.NSpinFull
