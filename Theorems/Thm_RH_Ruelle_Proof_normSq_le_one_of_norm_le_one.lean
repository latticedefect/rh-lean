-- GENERATED statement from intake/raw/plans_2026-11-01/ruelle/Proof.lean@3fa75e06 (whole file; commit 3fa75e06, Lee-Yang for 2-4 spins, the self-inversive exclusion, the inductive engine) :: ClassicalRH.LeeYang.Proof.normSq_le_one_of_norm_le_one
-- (intake copy intake/raw/plans_2026-11-01/ruelle/Proof.lean; laid out at the pin as module Plans.Nov01.Ruelle.Proof = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit34 (Stage 2 spans; namespaces `ClassicalRH.LeeYang` -> `RH.Ruelle`, `ClassicalRH.BrandtData` -> `RH.Ruelle.BrandtData`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Ruelle_Proof_normSq_le_one_of_norm_le_one
import Mathlib.Algebra.GroupWithZero.Hom
import Mathlib.Algebra.Ring.Defs
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Data.Complex.Basic
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.Real.Basic

namespace RH.Ruelle.Proof

noncomputable section
open Complex

/-- If `‖a‖ ≤ 1` then `Complex.normSq a ≤ 1`. -/
@[blueprint "thm:rh-ruelle-proof-normsq-le-one-of-norm-le-one"]
theorem normSq_le_one_of_norm_le_one {a : ℂ} (ha : ‖a‖ ≤ 1) : Complex.normSq a ≤ 1 := by p2m_exact_reverting @P2MW.S_RH_Ruelle_Proof_normSq_le_one_of_norm_le_one.solution

end

end RH.Ruelle.Proof
