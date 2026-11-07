-- GENERATED statement from intake/raw/plans_2026-11-01/ruelle/Proof.lean@3fa75e06 (whole file; commit 3fa75e06, Lee-Yang for 2-4 spins, the self-inversive exclusion, the inductive engine) :: ClassicalRH.LeeYang.Proof.lee_yang_three_spins_real
-- (intake copy intake/raw/plans_2026-11-01/ruelle/Proof.lean; laid out at the pin as module Plans.Nov01.Ruelle.Proof = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit34 (Stage 2 spans; namespaces `ClassicalRH.LeeYang` -> `RH.Ruelle`, `ClassicalRH.BrandtData` -> `RH.Ruelle.BrandtData`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Ruelle_Proof_lee_yang_three_spins_real
import Definitions.Def_RH_Ruelle_Proof
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic

namespace RH.Ruelle.Proof

noncomputable section
open Complex

/-- Lee–Yang theorem for three spins with real coupling: for real `a` with `‖a‖ ≤ 1` and `‖z₁‖, ‖z₂‖, ‖z₃‖ < 1`, the product `(1 + a * z₂) * ((1 + a * z₁) + z₃ * (a + z₁))` is nonzero. -/
@[blueprint "thm:rh-ruelle-proof-lee-yang-three-spins-real"]
theorem lee_yang_three_spins_real {a z₁ z₂ z₃ : ℂ}
    (ha : ‖a‖ ≤ 1) (hreal : conj a = a)
    (hz₁ : ‖z₁‖ < 1) (hz₂ : ‖z₂‖ < 1) (hz₃ : ‖z₃‖ < 1) :
    (1 + a * z₂) * ((1 + a * z₁) + z₃ * (a + z₁)) ≠ 0 := by p2m_exact_reverting @P2MW.S_RH_Ruelle_Proof_lee_yang_three_spins_real.solution

end

end RH.Ruelle.Proof
