-- GENERATED statement from intake/raw/plans_2026-11-01/ruelle/Proof.lean@3fa75e06 (whole file; commit 3fa75e06, Lee-Yang for 2-4 spins, the self-inversive exclusion, the inductive engine) :: ClassicalRH.LeeYang.Proof.uncoupled_nonvanishing
-- (intake copy intake/raw/plans_2026-11-01/ruelle/Proof.lean; laid out at the pin as module Plans.Nov01.Ruelle.Proof = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit34 (Stage 2 spans; namespaces `ClassicalRH.LeeYang` -> `RH.Ruelle`, `ClassicalRH.BrandtData` -> `RH.Ruelle.BrandtData`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Ruelle_Proof_uncoupled_nonvanishing
import Definitions.Def_RH_Ruelle_Proof
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic

namespace RH.Ruelle.Proof

noncomputable section
open Complex

/-- If every `‖z i‖ < 1` then `uncoupled_partition n z`, the product of `1 + z i`, is nonzero. Proof path: rh_of_primon_stages (locally uniform convergence of prime-fugacity ferromagnet stages to an analytic limit that is nonzero at 2 and vanishes at the zeta zeros on Re s > 1/2 implies RH) — the zero-coupling case: the product of (1+z_i) is nonzero, the base of the induction in the multivariate Lee-Yang theorem. -/
@[blueprint "thm:rh-ruelle-proof-uncoupled-nonvanishing"]
theorem uncoupled_nonvanishing (n : ℕ) (z : Fin n → ℂ)
    (hz : ∀ i, ‖z i‖ < 1) : uncoupled_partition n z ≠ 0 := by p2m_exact_reverting @P2MW.S_RH_Ruelle_Proof_uncoupled_nonvanishing.solution

end

end RH.Ruelle.Proof
