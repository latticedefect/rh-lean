-- GENERATED statement from intake/raw/plans_2026-11-01/ruelle/NSpinFull.lean@3fa75e06 (whole file; commit 3fa75e06, ruelle_core: the Lee-Yang circle theorem for every finite ferromagnet) :: ClassicalRH.LeeYang.NSpinFull.isingZ_eq_sum
-- (intake copy intake/raw/plans_2026-11-01/ruelle/NSpinFull.lean; laid out at the pin as module Plans.Nov01.Ruelle.NSpinFull = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit34 (Stage 2 spans; namespaces `ClassicalRH.LeeYang` -> `RH.Ruelle`, `ClassicalRH.BrandtData` -> `RH.Ruelle.BrandtData`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Ruelle_NSpinFull_isingZ_eq_sum
import Definitions.Def_RH_Ruelle_NSpinFull
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Real.Basic

namespace RH.Ruelle.NSpinFull

noncomputable section
open Complex

/-- $Z(z)=\sum_{S}\mathrm{isingWeight}(S)\prod_{k\in S}z_k$. Proof path: rh_of_primon_stages (locally uniform convergence of prime-fugacity ferromagnet stages to an analytic limit that is nonzero at 2 and vanishes at the zeta zeros on Re s > 1/2 implies RH) — unfolds the definition of the Ising partition function as a sum, a supporting step of the Lee-Yang induction. -/
@[blueprint "thm:rh-ruelle-nspinfull-isingz-eq-sum"]
lemma isingZ_eq_sum (n : ℕ) (J : Fin n → Fin n → ℝ) (β : ℝ) (z : Fin n → ℂ) :
    isingZ n J β z
      = Finset.univ.sum (fun S => isingWeight n J β S * S.prod (fun k => z k)) := by p2m_exact_reverting @P2MW.S_RH_Ruelle_NSpinFull_isingZ_eq_sum.solution

end

end RH.Ruelle.NSpinFull
