-- GENERATED statement from intake/raw/plans_2026-11-01/ruelle/NSpinFull.lean@3fa75e06 (whole file; commit 3fa75e06, ruelle_core: the Lee-Yang circle theorem for every finite ferromagnet) :: ClassicalRH.LeeYang.NSpinFull.edge_step
-- (intake copy intake/raw/plans_2026-11-01/ruelle/NSpinFull.lean; laid out at the pin as module Plans.Nov01.Ruelle.NSpinFull = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit34 (Stage 2 spans; namespaces `ClassicalRH.LeeYang` -> `RH.Ruelle`, `ClassicalRH.BrandtData` -> `RH.Ruelle.BrandtData`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Ruelle_NSpinFull_edge_step
import Definitions.Def_RH_Ruelle_NSpinFull
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic

namespace RH.Ruelle.NSpinFull

noncomputable section
open Complex

/-- For $\beta>0$, $i\ne j$ and $t\ge0$: if $Z_{J,\beta}$ is nonzero on the open unit polydisc, so is $Z$ for $J$ with $t$ added on edge $(i,j)$. Proof path: rh_of_primon_stages (locally uniform convergence of prime-fugacity ferromagnet stages to an analytic limit that is nonzero at 2 and vanishes at the zeta zeros on Re s > 1/2 implies RH) — adding an edge of strength t ≥ 0 preserves the Lee-Yang nonvanishing property. -/
@[blueprint "thm:rh-ruelle-nspinfull-edge-step"]
theorem edge_step (n : ℕ) (J : Fin n → Fin n → ℝ) (β : ℝ) (hβ : 0 < β)
    (hZ : ∀ z : Fin n → ℂ, (∀ k, ‖z k‖ < 1) → isingZ n J β z ≠ 0)
    (i j : Fin n) (hij : i ≠ j) (t : ℝ) (ht : 0 ≤ t) :
    ∀ z : Fin n → ℂ, (∀ k, ‖z k‖ < 1) → isingZ n (updateEdge n J i j t) β z ≠ 0 := by p2m_exact_reverting @P2MW.S_RH_Ruelle_NSpinFull_edge_step.solution

end

end RH.Ruelle.NSpinFull
