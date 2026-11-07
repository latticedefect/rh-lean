-- GENERATED statement from intake/raw/plans_2026-11-01/ruelle/NSpinFull.lean@3fa75e06 (whole file; commit 3fa75e06, ruelle_core: the Lee-Yang circle theorem for every finite ferromagnet) :: ClassicalRH.LeeYang.NSpinFull.ruelle_core_aux
-- (intake copy intake/raw/plans_2026-11-01/ruelle/NSpinFull.lean; laid out at the pin as module Plans.Nov01.Ruelle.NSpinFull = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit34 (Stage 2 spans; namespaces `ClassicalRH.LeeYang` -> `RH.Ruelle`, `ClassicalRH.BrandtData` -> `RH.Ruelle.BrandtData`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Ruelle_NSpinFull_ruelle_core_aux
import Definitions.Def_RH_Ruelle_NSpinFull
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Filter
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Real.Basic

namespace RH.Ruelle.NSpinFull

noncomputable section
open Complex

/-- For $\beta>0$, any nonnegative symmetric $J$ with exactly $k$ nonzero off-diagonal ordered pairs gives an Ising partition function that is nonzero on the open unit polydisc (strong induction on $k$). Proof path: rh_of_primon_stages (locally uniform convergence of prime-fugacity ferromagnet stages to an analytic limit that is nonzero at 2 and vanishes at the zeta zeros on Re s > 1/2 implies RH) — strong induction on the number of nonzero edges. -/
@[blueprint "thm:rh-ruelle-nspinfull-ruelle-core-aux"]
theorem ruelle_core_aux (n : ℕ) (β : ℝ) (hβ : 0 < β) :
    ∀ k : ℕ, ∀ (J : Fin n → Fin n → ℝ),
      (Finset.univ.filter (fun r : Fin n × Fin n => r.1 ≠ r.2 ∧ J r.1 r.2 ≠ 0)).card = k →
      (∀ p q, 0 ≤ J p q) → (∀ p q, J p q = J q p) →
      ∀ z : Fin n → ℂ, (∀ m, ‖z m‖ < 1) → isingZ n J β z ≠ 0 := by p2m_exact_reverting @P2MW.S_RH_Ruelle_NSpinFull_ruelle_core_aux.solution

end

end RH.Ruelle.NSpinFull
