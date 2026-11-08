-- GENERATED statement from intake/raw/plans_2026-11-01/ruelle/LeeYangFamily.lean@3fa75e06 (whole file; commit 3fa75e06, xi as a Lee-Yang limit of Ising partition functions) :: RH.ConnectRuelle.wZ_zeros_real
-- (intake copy intake/raw/plans_2026-11-01/ruelle/LeeYangFamily.lean; laid out at the pin as module Plans.Nov01.Ruelle.LeeYangFamily = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit35 (Stage 2 spans; namespaces `ClassicalRH.LeeYang` -> `RH.Ruelle`, `ClassicalRH.BrandtData` -> `RH.Ruelle.BrandtData`, `RHClose.PrimonFerromagnet` -> `RH.Ruelle.PrimonFerromagnet`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_ConnectRuelle_wZ_zeros_real
import Definitions.Def_RH_LeeYangDoors_LeeYangFamily
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Order.Filter.Basic
import Mathlib.Topology.Defs.Filter

namespace RH.ConnectRuelle

noncomputable section
open Complex Filter Topology

/-- **Every zero of the centered Lee-Yang approximant is real.**  `Im t > 0`: every fugacity has norm `< 1`
(`ruelle_core`).  `Im t < 0`: every fugacity has norm `> 1` (inversion identity + `ruelle_core`). -/
@[blueprint "thm:rh-connectruelle-wz-zeros-real"]
theorem wZ_zeros_real (n : ℕ) (J : Fin n → Fin n → ℝ) (β σ : ℝ) (ω : Fin n → ℝ) (c : ℂ)
    (hβ : 0 < β) (hJnn : ∀ i j, 0 ≤ J i j) (hJsymm : ∀ i j, J i j = J j i)
    (hσ : 0 < σ) (hω : ∀ i, 0 < ω i) (hc : c ≠ 0) (t : ℂ)
    (h : wZ n J β σ ω c t = 0) : t.im = 0 := by p2m_exact_reverting @P2MW.S_RH_ConnectRuelle_wZ_zeros_real.solution

end

end RH.ConnectRuelle
