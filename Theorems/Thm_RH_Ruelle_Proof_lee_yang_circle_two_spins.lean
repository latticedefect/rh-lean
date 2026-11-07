-- GENERATED statement from intake/raw/plans_2026-11-01/ruelle/Proof.lean@3fa75e06 (whole file; commit 3fa75e06, Lee-Yang for 2-4 spins, the self-inversive exclusion, the inductive engine) :: ClassicalRH.LeeYang.Proof.lee_yang_circle_two_spins
-- (intake copy intake/raw/plans_2026-11-01/ruelle/Proof.lean; laid out at the pin as module Plans.Nov01.Ruelle.Proof = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit34 (Stage 2 spans; namespaces `ClassicalRH.LeeYang` -> `RH.Ruelle`, `ClassicalRH.BrandtData` -> `RH.Ruelle.BrandtData`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Ruelle_Proof_lee_yang_circle_two_spins
import Definitions.Def_RH_Ruelle_Proof
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic

namespace RH.Ruelle.Proof

noncomputable section
open Complex

/-- Lee–Yang circle theorem for two spins: for `‖a‖ ≤ 1`, every root `z` of `1 + a * z + conj a * z + z * z` has `‖z‖ = 1`. -/
@[blueprint "thm:rh-ruelle-proof-lee-yang-circle-two-spins"]
theorem lee_yang_circle_two_spins {a : ℂ} (ha : ‖a‖ ≤ 1) :
    ∀ z : ℂ, 1 + a * z + conj a * z + z * z = 0 → ‖z‖ = 1 := by p2m_exact_reverting @P2MW.S_RH_Ruelle_Proof_lee_yang_circle_two_spins.solution

end

end RH.Ruelle.Proof
