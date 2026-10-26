-- GENERATED from new-physics/brandt_bridge/BrandtBridge/LevelExplicitEdges.lean @ 406163015 :: BrandtBridge.Bridge.CMStrip.StripLevel.logDeriv_Lam_left
-- by skeleton subtraction (Stage 1/2 spans): the node's declaration verbatim with its proof, renamed `solution`, plus its
-- inline helpers [] (each module's skeleton kept: namespaces, variables, opens),
-- declared `private` in their real namespaces (so dot notation finds them and files cannot clash); the node is `_root_.P2MW.S_RH_CMStrip_StripLevel_logDeriv_Lam_left.solution`;
-- node dependencies imported as their Theorems/ stubs: ['RH_CMStrip_D_zero', 'RH_CMStrip_F_eq_conductor_form', 'RH_CMStrip_StripLevel_Lam_differentiable', 'RH_CMStrip_StripLevel_Lam_eq_of_Gamma_ne', 'RH_CMStrip_StripLevel_sqrtScale_ne', 'RH_FreeItems_logDeriv_F_conductor'].
-- Generator: scripts/pipeline/gen.py; config scripts/pipeline/units/unit3.json, wave <= 1 (gen.py --units unit2,unit3 --wave 1).
-- `import Mathlib` -> the Mathlib modules of the kept constants (translated to 0df444a) + tactic front doors. Do not edit; regenerate.
import Definitions.Def_RH_Target
import Definitions.Def_RH_Theta
import Definitions.Def_RH_CMWindow_Level
import Definitions.Def_RH_BrandtTower_Tower
import Definitions.Def_RH_BrandtTower_Metric
import Definitions.Def_RH_BrandtTower_Euclid
import Definitions.Def_RH_BrandtProbe_RowFamily
import Definitions.Def_RH_BrandtProbe_DualRow
import Definitions.Def_RH_CMStrip_StripTarget
import Definitions.Def_RH_CMStrip_StripLevel
import Definitions.Def_RH_CMStrip_StripTendsto
import Definitions.Def_RH_CMStrip_Lam
import Definitions.Def_RH_CMStrip_DualR
import Definitions.Def_RH_WeilWindow_VonMangoldt
import Definitions.Def_RH_WeilWindow_EtaCoeff
import Theorems.Thm_RH_CMStrip_D_zero
import Theorems.Thm_RH_CMStrip_F_eq_conductor_form
import Theorems.Thm_RH_CMStrip_StripLevel_Lam_differentiable
import Theorems.Thm_RH_CMStrip_StripLevel_Lam_eq_of_Gamma_ne
import Theorems.Thm_RH_CMStrip_StripLevel_sqrtScale_ne
import Theorems.Thm_RH_FreeItems_logDeriv_F_conductor
import Mathlib.Algebra.CharZero.Defs
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.GroupWithZero.Basic
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.GroupWithZero.Nat
import Mathlib.Algebra.GroupWithZero.NeZero
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.NeZero
import Mathlib.Algebra.Notation.Pi.Defs
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Algebra.Order.Group.Nat
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Algebra.Order.GroupWithZero.Defs
import Mathlib.Algebra.Order.IsBotOne
import Mathlib.Algebra.Order.Monoid.Canonical.Defs
import Mathlib.Algebra.Order.Monoid.Defs
import Mathlib.Algebra.Order.Ring.Defs
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Congr
import Mathlib.Analysis.Calculus.FDeriv.Defs
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Field.Lemmas
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Defs
import Mathlib.Order.Filter.Basic
import Mathlib.Order.Filter.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Field
import Mathlib.Topology.Algebra.Ring.Basic
import Mathlib.Topology.Defs.Filter
import Mathlib.Topology.GDelta.MetrizableSpace
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.Metrizable.Uniformity
import Mathlib.Topology.Neighborhoods
import Mathlib.Topology.Separation.Basic
import Mathlib.Topology.Separation.GDelta
import Mathlib.Topology.Separation.Regular
import Mathlib.Topology.UniformSpace.Defs

-- ---- from LevelExplicitEdges.lean
namespace RH

noncomputable section
open Filter Topology Complex
open scoped Real

namespace CMStrip
open WeilWindow CMWindow Theta

variable {Tg : StripTarget}

namespace StripLevel

variable (L : StripLevel Tg)

/-! ### The right edge -/

/-! ### The left edge -/

/-- **Left edge, explicit form.** On `Re s < −1/2`, with `N₀` the first nonzero dual index and `Γ(s), Γ(2−s),
1 + R(2−s) ≠ 0` and `1 + R` differentiable at `2 − s` (the hypotheses of `FreeItems.logDeriv_F_conductor`):
`Λ'/Λ(s) = log(√q/2π) − log((q/N₀)/4π²) − ψ(2−s) − (1+R)'/(1+R)(2−s)`.
(The `ψ(s)` terms of `log A + ψ(s) + F'/F` cancel.) -/
theorem _root_.P2MW.S_RH_CMStrip_StripLevel_logDeriv_Lam_left.solution (N₀ : ℕ) (hN₀ : L.D N₀ ≠ 0) (hD : ∀ n < N₀, L.D n = 0) {s : ℂ}
    (hs : s.re < -1 / 2) (hΓ : Complex.Gamma s ≠ 0) (hΓ2 : Complex.Gamma (2 - s) ≠ 0)
    (hR : 1 + R L N₀ (2 - s) ≠ 0)
    (hRd : DifferentiableAt ℂ (fun w => 1 + R L N₀ w) (2 - s)) :
    logDeriv L.Lam s =
      Complex.log (((Real.sqrt L.q / (2 * π) : ℝ) : ℂ))
        - Complex.log (((L.q / N₀) / (4 * π ^ 2) : ℝ) : ℂ)
        - logDeriv Complex.Gamma (2 - s) - logDeriv (fun w => 1 + R L N₀ w) (2 - s) := by
  set a : ℝ := Real.sqrt L.q / (2 * π) with ha_def
  have hac : (a : ℂ) ≠ 0 := sqrtScale_ne L
  have hc := L.c_ne
  have hN0 : N₀ ≠ 0 := fun h => hN₀ (h ▸ D_zero L)
  have hNc : (N₀ : ℂ) ≠ 0 := by exact_mod_cast hN0
  have hΓd : ∀ t : ℂ, Complex.Gamma t ≠ 0 → DifferentiableAt ℂ Complex.Gamma t := by
    intro t ht
    apply Complex.differentiableAt_Gamma
    intro m hm
    exact ht (hm ▸ Complex.Gamma_neg_nat_eq_zero m)
  have hΓs := hΓd s hΓ
  have hΓ2s := hΓd (2 - s) hΓ2
  have h2s : DifferentiableAt ℂ (fun t : ℂ => 2 - t) s := by fun_prop
  have hA0 : (a : ℂ) ^ s ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff, not_and_or]; exact Or.inl hac
  have hAd : HasDerivAt (fun t : ℂ => (a : ℂ) ^ t) ((a : ℂ) ^ s * Complex.log a) s :=
    by simpa using (hasDerivAt_id s).const_cpow (Or.inl hac)
  have hlA : logDeriv (fun t : ℂ => (a : ℂ) ^ t) s = Complex.log a := by
    rw [logDeriv_apply, hAd.deriv]; field_simp
  -- F at s: differentiable (Γ ≠ 0 nearby, `Λ` entire) and nonzero
  have hFeq : L.F s = -(L.D N₀ / (L.c * N₀)) * (((L.q / N₀) / (4 * π ^ 2) : ℂ)) ^ (1 - s) *
      (Complex.Gamma (2 - s) / Complex.Gamma s) * (1 + R L N₀ (2 - s)) :=
    F_eq_conductor_form L N₀ hN₀ hD hs hΓ
  have hFne : L.F s ≠ 0 := by
    rw [hFeq]
    have hq : (((L.q / N₀) / (4 * π ^ 2) : ℝ) : ℂ) ≠ 0 := by
      have := L.q_pos
      have : 0 < (L.q / N₀) / (4 * π ^ 2) := by
        have : (0 : ℝ) < N₀ := by exact_mod_cast Nat.pos_of_ne_zero hN0
        positivity
      exact_mod_cast this.ne'
    have hq' : (((L.q / N₀) / (4 * π ^ 2) : ℂ)) ^ (1 - s) ≠ 0 := by
      rw [Ne, Complex.cpow_eq_zero_iff, not_and_or]
      left
      have : (((L.q / N₀) / (4 * π ^ 2) : ℂ)) = (((L.q / N₀) / (4 * π ^ 2) : ℝ) : ℂ) := by
        push_cast; rfl
      rw [this]; exact hq
    refine mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (div_ne_zero hN₀ (mul_ne_zero hc hNc))) hq')
      (div_ne_zero hΓ2 hΓ) |> fun h => mul_ne_zero h hR
  have hFd : DifferentiableAt ℂ L.F s := by
    have hG : ∀ᶠ t in 𝓝 s, Complex.Gamma t ≠ 0 := hΓs.continuousAt.eventually_ne hΓ
    have hev : L.F =ᶠ[𝓝 s] fun t => L.c⁻¹ * (L.Lam t / ((a : ℂ) ^ t * Complex.Gamma t)) := by
      filter_upwards with t
      unfold StripLevel.F
      rw [div_div, mul_comm, ← div_div]
      rw [ha_def]
      ring
    have hd : DifferentiableAt ℂ (fun t => L.c⁻¹ * (L.Lam t / ((a : ℂ) ^ t * Complex.Gamma t))) s :=
      (((Lam_differentiable L) s).div (hAd.differentiableAt.mul hΓs) (mul_ne_zero hA0 hΓ)).const_mul _
    exact hd.congr_of_eventuallyEq hev
  have hev : L.Lam =ᶠ[𝓝 s]
      fun t => L.c * (((a : ℂ) ^ t * Complex.Gamma t) * L.F t) := by
    have hG : ∀ᶠ t in 𝓝 s, Complex.Gamma t ≠ 0 := hΓs.continuousAt.eventually_ne hΓ
    filter_upwards [hG] with t ht
    exact Lam_eq_of_Gamma_ne L ht
  have hLogF := FreeItems.logDeriv_F_conductor L N₀ hN₀ hD hs hΓ hΓ2 hR hRd
  rw [(logDeriv_congr_nhds hev).eq_of_nhds, logDeriv_const_mul s L.c hc]
  rw [logDeriv_mul (f := fun t : ℂ => (a : ℂ) ^ t * Complex.Gamma t) (g := L.F) s
    (mul_ne_zero hA0 hΓ) hFne (hAd.differentiableAt.mul hΓs) hFd,
    logDeriv_mul (f := fun t : ℂ => (a : ℂ) ^ t) (g := Complex.Gamma) s hA0 hΓ
      hAd.differentiableAt hΓs, hlA, hLogF]
  ring

/-! ### The zeros in a box, and the horizontal edges -/

end StripLevel

end CMStrip
end
end RH
