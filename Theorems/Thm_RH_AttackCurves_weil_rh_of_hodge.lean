-- GENERATED statement from intake/raw/plans_2026-11-03/attack_curves/Rankin.lean@28098772 (whole file; commit 28098772, Rankin closure and weil_rh_of_hodge (RH for curves from a Hodge hypothesis)) :: RH.AttackCurves.weil_rh_of_hodge
-- (intake copy intake/raw/plans_2026-11-03/attack_curves/Rankin.lean; laid out at the pin as module Plans.Nov03.Rankin = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit41 (Stage 2 spans; namespaces `RH.Plans.RHCurves` -> `RH.RHCurves`, `RH.Plans.Horn` -> `RH.Horn`, `RH.Plans.HornWick` -> `RH.HornWick`, `RH.Plans.SheetSwap` -> `RH.SheetSwap`, `RH.Plans.StepanovChase` -> `RH.StepanovChase`, `RH.Plans.Screw` -> `RH.Screw`, `RH.Plans.Companion` -> `RH.Companion`, `RH.Plans.TriangleFamily` -> `RH.TriangleFamily`, `RH.Plans.TriangleGeometric` -> `RH.TriangleGeometric`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_AttackCurves_weil_rh_of_hodge
import Definitions.Def_RH_WeilCS
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.BilinearMap

namespace RH.AttackCurves

section

/-- Given a symmetric bilinear form `B` with the stated intersection numbers for `f₁, f₂, Δ, Γ n`, the trace identity `B (Γ n) Δ = q^n + 1 - Σ α_i^n` for `n ≥ 1`, and `HodgeHyp B (f₁ + f₂)`, every `α i` has norm `√q`. -/
@[blueprint "thm:rh-attackcurves-weil-rh-of-hodge"]
theorem weil_rh_of_hodge {V : Type*} [AddCommGroup V] [Module ℝ V]
    {B : LinearMap.BilinForm ℝ V} (hsym : ∀ x y, B x y = B y x)
    {f₁ f₂ Δ : V} (Γ : ℕ → V) {g : ℝ} (hg : 0 < g) {q : ℝ} (hq : 0 < q)
    {ι : Type*} [Fintype ι] (α : ι → ℂ) (σ : ι → ι) (hσ : ∀ i, α (σ i) * α i = q)
    (h11 : B f₁ f₁ = 0) (h22 : B f₂ f₂ = 0) (h12 : B f₁ f₂ = 1)
    (hΔ1 : B Δ f₁ = 1) (hΔ2 : B Δ f₂ = 1) (hΔΔ : B Δ Δ = 2 - 2 * g)
    (hΓ1 : ∀ n, B (Γ n) f₁ = 1) (hΓ2 : ∀ n, B (Γ n) f₂ = q ^ n)
    (hΓΓ : ∀ n, B (Γ n) (Γ n) = q ^ n * (2 - 2 * g))
    (hLef : ∀ n : ℕ, 1 ≤ n → ((B (Γ n) Δ : ℝ) : ℂ) = (q : ℂ) ^ n + 1 - ∑ i, α i ^ n)
    (hH : RH.WeilCS.HodgeHyp B (f₁ + f₂)) :
    ∀ i, ‖α i‖ = Real.sqrt q := by p2m_exact_reverting @P2MW.S_RH_AttackCurves_weil_rh_of_hodge.solution

end

end RH.AttackCurves
