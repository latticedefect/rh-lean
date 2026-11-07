-- GENERATED statement from intake/raw/plans_2026-11-01/ruelle/Proof.lean@3fa75e06 (whole file; commit 3fa75e06, Lee-Yang for 2-4 spins, the self-inversive exclusion, the inductive engine) :: ClassicalRH.LeeYang.Proof.lee_yang_two_spins
-- (intake copy intake/raw/plans_2026-11-01/ruelle/Proof.lean; laid out at the pin as module Plans.Nov01.Ruelle.Proof = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit34 (Stage 2 spans; namespaces `ClassicalRH.LeeYang` -> `RH.Ruelle`, `ClassicalRH.BrandtData` -> `RH.Ruelle.BrandtData`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Ruelle_Proof_lee_yang_two_spins
import Definitions.Def_RH_Ruelle_Proof
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic

namespace RH.Ruelle.Proof

noncomputable section
open Complex

/-- For `‖a‖ ≤ 1` and `‖z₁‖, ‖z₂‖ < 1`, the two-spin polynomial `1 + a * z₁ + conj a * z₂ + z₁ * z₂` is nonzero. Proof path: rh_of_primon_stages (locally uniform convergence of prime-fugacity ferromagnet stages to an analytic limit that is nonzero at 2 and vanishes at the zeta zeros on Re s > 1/2 implies RH) — two-spin Lee-Yang with complex parameter a, |a| ≤ 1, generalising the single-site factor. -/
@[blueprint "thm:rh-ruelle-proof-lee-yang-two-spins"]
theorem lee_yang_two_spins {a z₁ z₂ : ℂ}
    (ha : ‖a‖ ≤ 1) (hz₁ : ‖z₁‖ < 1) (hz₂ : ‖z₂‖ < 1) :
    1 + a * z₁ + conj a * z₂ + z₁ * z₂ ≠ 0 := by p2m_exact_reverting @P2MW.S_RH_Ruelle_Proof_lee_yang_two_spins.solution

end

end RH.Ruelle.Proof
