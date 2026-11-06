-- GENERATED statement from intake/raw/plans_2026-11-01/ruelle/Full.lean@3fa75e06 (whole file; commit 3fa75e06, the edge step of the n-spin induction) :: ClassicalRH.LeeYang.Full.single_edge_nonvanishing
-- (intake copy intake/raw/plans_2026-11-01/ruelle/Full.lean; laid out at the pin as module Plans.Nov01.Ruelle.Full = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit34 (Stage 2 spans; namespaces `ClassicalRH.LeeYang` -> `RH.Ruelle`, `ClassicalRH.BrandtData` -> `RH.Ruelle.BrandtData`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Ruelle_Full_single_edge_nonvanishing
import Mathlib.Algebra.Order.Group.Unbundled.Abs
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic

namespace RH.Ruelle.Full

noncomputable section
open Complex

/-- The partition function for a SINGLE coupling between sites i and j:
    1 + a·zᵢ + a·zⱼ + zᵢ·zⱼ (for real a = conj a).

    For the Lee-Yang proof: this is nonvanishing by `lee_yang_two_spins`
    when |a| ≤ 1, |zᵢ| < 1, |zⱼ| < 1. PROVEN. -/
@[blueprint "thm:rh-ruelle-full-single-edge-nonvanishing"]
theorem single_edge_nonvanishing {a : ℝ} {zᵢ zⱼ : ℂ}
    (ha : |a| ≤ 1) (hzi : ‖zᵢ‖ < 1) (hzj : ‖zⱼ‖ < 1) :
    1 + (a : ℂ) * zᵢ + (a : ℂ) * zⱼ + zᵢ * zⱼ ≠ 0 := by p2m_exact_reverting @P2MW.S_RH_Ruelle_Full_single_edge_nonvanishing.solution

end

end RH.Ruelle.Full
