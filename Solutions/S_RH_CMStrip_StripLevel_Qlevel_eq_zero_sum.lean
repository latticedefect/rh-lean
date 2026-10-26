-- GENERATED from new-physics/brandt_bridge/BrandtBridge/LevelExplicit.lean @ 406163015 :: BrandtBridge.Bridge.CMStrip.StripLevel.Qlevel_eq_zero_sum
-- by skeleton subtraction (Stage 1/2 spans): the node's declaration verbatim with its proof, renamed `solution`, plus its
-- inline helpers ['two_pi_I_ne'] (each module's skeleton kept: namespaces, variables, opens),
-- declared `private` in their real namespaces (so dot notation finds them and files cannot clash); the node is `_root_.P2MW.S_RH_CMStrip_StripLevel_Qlevel_eq_zero_sum.solution`;
-- node dependencies imported as their Theorems/ stubs: ['RH_CMStrip_StripLevel_hPair_differentiable', 'RH_CMStrip_StripLevel_level_explicit_formula'].
-- Generator: scripts/pipeline/gen.py; config scripts/pipeline/units/unit3.json, wave <= 2 (gen.py --units unit2,unit3 --wave 2).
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
import Definitions.Def_RH_ArgumentPrinciple_Rect
import Definitions.Def_RH_CMStrip_Window
import Definitions.Def_RH_CMStrip_Lam
import Definitions.Def_RH_CMStrip_Qlevel
import Definitions.Def_RH_CMStrip_DualR
import Definitions.Def_RH_WeilWindow_VonMangoldt
import Definitions.Def_RH_WeilWindow_EtaCoeff
import Definitions.Def_RH_CMStrip_LevelArith
import Definitions.Def_RH_CMStrip_ZerosIn
import Theorems.Thm_RH_CMStrip_StripLevel_hPair_differentiable
import Theorems.Thm_RH_CMStrip_StripLevel_level_explicit_formula
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.CharZero.Defs
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.GroupWithZero.NeZero
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Star.Basic
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Calculus.FDeriv.Defs
import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Defs
import Mathlib.Order.Filter.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Defs.Filter
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UniformSpace.Defs

-- ---- from LevelExplicit.lean
namespace RH

noncomputable section
open Filter Topology Complex MeasureTheory intervalIntegral
open scoped Real

namespace CMStrip
open WeilWindow CMWindow Theta
open RH.ArgumentPrinciple

variable {Tg : StripTarget}

namespace StripLevel

variable (L : StripLevel Tg)

/-! ### 1. The rectangle and its zeros -/

/-! ### 3. The window form of the level at finite height -/

private lemma two_pi_I_ne : (2 * π * I : ℂ) ≠ 0 := by
  simp [Real.pi_ne_zero, I_ne_zero]

/-- **The level's window form at finite height IS the zero sum.**
`Qlevel = Σ_{ρ ∈ zerosIn} m_ρ · conj(Φ(conj γ_ρ)) · Ψ(γ_ρ)`, `γ_ρ = (ρ − 1)/i`: the finite-level analogue of
`Σ_ρ conj(φ̂(γ)) ψ̂(γ)` (and of `Σ_ρ |φ̂(γ)|²` for `Φ = Ψ`). -/
theorem _root_.P2MW.S_RH_CMStrip_StripLevel_Qlevel_eq_zero_sum.solution {a b T : ℝ} (hab : a ≤ b) (hT : 0 ≤ T)
    (hbd : ∀ s ∈ bdry (llc a T) (urc b T), L.Lam s ≠ 0) {Φ Ψ : ℂ → ℂ}
    (hΦ : Differentiable ℂ Φ) (hΨ : Differentiable ℂ Ψ) :
    Qlevel L a b T Φ Ψ =
      ∑ ρ ∈ zerosIn L a b T, (analyticOrderNatAt L.Lam ρ : ℂ) *
        (starRingEnd ℂ (Φ (starRingEnd ℂ ((ρ - 1) / I))) * Ψ ((ρ - 1) / I)) := by
  unfold Qlevel
  rw [← level_explicit_formula L hab hT hbd
    (fun x _ => (hPair_differentiable hΦ hΨ) x), ← mul_assoc, inv_mul_cancel₀ two_pi_I_ne, one_mul]
  rfl

end StripLevel

end CMStrip
end
end RH
