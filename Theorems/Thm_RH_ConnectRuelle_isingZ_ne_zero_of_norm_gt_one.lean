-- GENERATED statement from intake/raw/plans_2026-11-01/ruelle/LeeYangFamily.lean@3fa75e06 (whole file; commit 3fa75e06, xi as a Lee-Yang limit of Ising partition functions) :: RH.ConnectRuelle.isingZ_ne_zero_of_norm_gt_one
-- (intake copy intake/raw/plans_2026-11-01/ruelle/LeeYangFamily.lean; laid out at the pin as module Plans.Nov01.Ruelle.LeeYangFamily = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit35 (Stage 2 spans; namespaces `ClassicalRH.LeeYang` -> `RH.Ruelle`, `ClassicalRH.BrandtData` -> `RH.Ruelle.BrandtData`, `RHClose.PrimonFerromagnet` -> `RH.Ruelle.PrimonFerromagnet`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_ConnectRuelle_isingZ_ne_zero_of_norm_gt_one
import Definitions.Def_RH_Ruelle_NSpinFull
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Order.Filter.Basic
import Mathlib.Topology.Defs.Filter

namespace RH.ConnectRuelle

noncomputable section
open Complex Filter Topology RH.Ruelle.NSpinFull

/-- For $\beta>0$, $J\ge0$ symmetric and all $\|z_i\|>1$, the Ising partition function $Z_{J,\beta}(z)\neq0$. Proof path: new door rh_of_primon_stages (feeds sealed RH.Hurwitz.riemannHypothesis_of_zeroFree_limit); new door rh_of_leeYang_ising_approximants (feeds vendored RH.Thesis.Polya.rh_of_realRooted_approximants) — Lee-Yang outside the polydisc -/
@[blueprint "thm:rh-connectruelle-isingz-ne-zero-of-norm-gt-one"]
theorem isingZ_ne_zero_of_norm_gt_one (n : ℕ) (J : Fin n → Fin n → ℝ) (β : ℝ) (hβ : 0 < β)
    (hJnn : ∀ i j, 0 ≤ J i j) (hJsymm : ∀ i j, J i j = J j i)
    (z : Fin n → ℂ) (hz : ∀ i, 1 < ‖z i‖) :
    isingZ n J β z ≠ 0 := by p2m_exact_reverting @P2MW.S_RH_ConnectRuelle_isingZ_ne_zero_of_norm_gt_one.solution

end

end RH.ConnectRuelle
