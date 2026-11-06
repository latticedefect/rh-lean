-- GENERATED statement from intake/raw/plans_2026-11-01/ruelle/Proof.lean@3fa75e06 (whole file; commit 3fa75e06, Lee-Yang for 2-4 spins, the self-inversive exclusion, the inductive engine) :: ClassicalRH.LeeYang.Proof.norm_mul_lt_one
-- (intake copy intake/raw/plans_2026-11-01/ruelle/Proof.lean; laid out at the pin as module Plans.Nov01.Ruelle.Proof = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit34 (Stage 2 spans; namespaces `ClassicalRH.LeeYang` -> `RH.Ruelle`, `ClassicalRH.BrandtData` -> `RH.Ruelle.BrandtData`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Ruelle_Proof_norm_mul_lt_one
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic

namespace RH.Ruelle.Proof

noncomputable section
open Complex

/-- If `‖a‖ ≤ 1` and `‖z‖ < 1` then `‖a * z‖ < 1`. -/
@[blueprint "thm:rh-ruelle-proof-norm-mul-lt-one"]
theorem norm_mul_lt_one {a z : ℂ} (ha : ‖a‖ ≤ 1) (hz : ‖z‖ < 1) : ‖a * z‖ < 1 := by p2m_exact_reverting @P2MW.S_RH_Ruelle_Proof_norm_mul_lt_one.solution

end

end RH.Ruelle.Proof
