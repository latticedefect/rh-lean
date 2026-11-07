-- GENERATED statement from intake/raw/plans_2026-11-01/ruelle/Proof.lean@3fa75e06 (whole file; commit 3fa75e06, Lee-Yang for 2-4 spins, the self-inversive exclusion, the inductive engine) :: ClassicalRH.LeeYang.Proof.base_case_nonvanishing
-- (intake copy intake/raw/plans_2026-11-01/ruelle/Proof.lean; laid out at the pin as module Plans.Nov01.Ruelle.Proof = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit34 (Stage 2 spans; namespaces `ClassicalRH.LeeYang` -> `RH.Ruelle`, `ClassicalRH.BrandtData` -> `RH.Ruelle.BrandtData`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Ruelle_Proof_base_case_nonvanishing
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic

namespace RH.Ruelle.Proof

noncomputable section
open Complex

/-- If $\|z\|<1$ then $1+z\neq 0$. Proof path: rh_of_primon_stages (locally uniform convergence of prime-fugacity ferromagnet stages to an analytic limit that is nonzero at 2 and vanishes at the zeta zeros on Re s > 1/2 implies RH) — one-spin Lee-Yang: 1+z is nonzero for |z| < 1. -/
@[blueprint "thm:rh-ruelle-proof-base-case-nonvanishing"]
theorem base_case_nonvanishing (z : ℂ) (hz : ‖z‖ < 1) : 1 + z ≠ 0 := by p2m_exact_reverting @P2MW.S_RH_Ruelle_Proof_base_case_nonvanishing.solution

end

end RH.Ruelle.Proof
