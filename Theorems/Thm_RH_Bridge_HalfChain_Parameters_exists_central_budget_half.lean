-- GENERATED statement from intake/raw/plans_2026-11-01/bridge_port/HalfChain.lean@fadf030c (whole file; commit fadf030c, continuation margin arithmetic and the zero-free-region tool) :: RH.Bridge.HalfChain.Parameters.exists_central_budget_half
-- (intake copy intake/raw/plans_2026-11-01/bridge_port/HalfChain.lean; laid out at the pin as module Plans.Nov01.BridgeHalfChain = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit42 (Stage 2 spans; namespaces `ConnesVS` -> `RH.ConnesVS`, `Doubling` -> `RH.Doubling`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Bridge_HalfChain_Parameters_exists_central_budget_half
import Mathlib.Algebra.Group.Defs
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic

namespace RH.Bridge.HalfChain.Parameters

noncomputable section

/-- For every Δ > 0 there is t with 0 < t < Δ/4 and t ≤ 1/10^12 satisfying a list of explicit numerical inequalities, such that for every N there is a positive allowance with: whenever ε, e, eps lie in [0, allowance], 159·ε + t + t + 7·t ≤ 1/32 and a second explicit linear bound in ε, e, eps, t, N is at most 1/10^10. -/
@[blueprint "thm:rh-bridge-halfchain-parameters-exists-central-budget-half"]
theorem exists_central_budget_half (Δ : ℝ) (hΔ : 0<Δ) :
    ∃ t : ℝ,0< t ∧ t<Δ/4 ∧ t≤1/1000000000000 ∧
      (0:ℝ)<1/200 ∧ (1/200:ℝ)<1/100 ∧
      (2923/3600:ℝ)+t+2*t≤1749914039/2000000000 ∧ (1749914039/2000000000:ℝ)≤37/42 ∧ t≤677/3600 ∧
      0<Δ-t/4 ∧ Δ-t/4<Δ ∧
      (-5055179053/27000000000+Δ-t+t/8+t/8 : ℝ)≤10137320947/54000000000+(Δ-t/4) ∧
      ∀N : ℕ,∃allowance : ℝ,0< allowance ∧
      ∀ε e eps : ℝ,0≤ε → ε≤ allowance → 0≤ e → e≤ allowance →
        0≤ eps → eps≤ allowance →
        159*ε+t+t+7*t≤1/32 ∧
        (2923/3600)*(159*ε+t+t+7*t)+2*t+(3/2)*(2*t)+
          (26*e+(N+8)*eps+t+(250257883/1500000000)*t)+(t+t+t)+t≤1/10000000000 := by p2m_exact_reverting @P2MW.S_RH_Bridge_HalfChain_Parameters_exists_central_budget_half.solution

end

end RH.Bridge.HalfChain.Parameters
