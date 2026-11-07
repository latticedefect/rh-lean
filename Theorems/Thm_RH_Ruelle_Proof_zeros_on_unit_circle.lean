-- GENERATED statement from intake/raw/plans_2026-11-01/ruelle/Proof.lean@3fa75e06 (whole file; commit 3fa75e06, Lee-Yang for 2-4 spins, the self-inversive exclusion, the inductive engine) :: ClassicalRH.LeeYang.Proof.zeros_on_unit_circle
-- (intake copy intake/raw/plans_2026-11-01/ruelle/Proof.lean; laid out at the pin as module Plans.Nov01.Ruelle.Proof = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit34 (Stage 2 spans; namespaces `ClassicalRH.LeeYang` -> `RH.Ruelle`, `ClassicalRH.BrandtData` -> `RH.Ruelle.BrandtData`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Ruelle_Proof_zeros_on_unit_circle
import Definitions.Def_RH_Ruelle_Proof
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic

namespace RH.Ruelle.Proof

noncomputable section
open Complex

/-- If $f$ satisfies $f(z)=z^n\,\overline{f(1/\bar z)}$ for $z\ne0$ and has no zero in the open unit disc, then every zero of $f$ has $\|z\|=1$. Proof path: rh_of_primon_stages (locally uniform convergence of prime-fugacity ferromagnet stages to an analytic limit that is nonzero at 2 and vanishes at the zeta zeros on Re s > 1/2 implies RH) — a self-inversive polynomial with no zeros inside the unit disc has all its zeros on |z| = 1. -/
@[blueprint "thm:rh-ruelle-proof-zeros-on-unit-circle"]
theorem zeros_on_unit_circle
    {f : ℂ → ℂ} {n : ℕ}
    (hsi : ∀ z : ℂ, z ≠ 0 → f z = z ^ n * conj (f (1 / conj z)))
    (hnv : ∀ z : ℂ, ‖z‖ < 1 → f z ≠ 0) :
    ∀ z : ℂ, f z = 0 → ‖z‖ = 1 := by p2m_exact_reverting @P2MW.S_RH_Ruelle_Proof_zeros_on_unit_circle.solution

end

end RH.Ruelle.Proof
