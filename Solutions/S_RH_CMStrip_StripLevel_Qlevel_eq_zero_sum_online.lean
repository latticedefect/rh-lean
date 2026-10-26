-- GENERATED from new-physics/brandt_bridge/BrandtBridge/LevelExplicit.lean @ 406163015 :: BrandtBridge.Bridge.CMStrip.StripLevel.Qlevel_eq_zero_sum_online
-- by skeleton subtraction (Stage 1/2 spans): the node's declaration verbatim with its proof, renamed `solution`, plus its
-- inline helpers ['hPair_line', 'hPair_of_re_eq_one'] (each module's skeleton kept: namespaces, variables, opens),
-- declared `private` in their real namespaces (so dot notation finds them and files cannot clash); the node is `_root_.P2MW.S_RH_CMStrip_StripLevel_Qlevel_eq_zero_sum_online.solution`;
-- node dependencies imported as their Theorems/ stubs: ['RH_CMStrip_StripLevel_Qlevel_eq_zero_sum'].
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
import Theorems.Thm_RH_CMStrip_StripLevel_Qlevel_eq_zero_sum
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.GroupWithZero.Basic
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.GroupWithZero.NeZero
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.NeZero
import Mathlib.Algebra.Star.Basic
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Calculus.FDeriv.Defs
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Finset.Defs
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Defs
import Mathlib.Data.SetLike.Basic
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

private lemma hPair_line (Φ Ψ : ℂ → ℂ) (γ : ℝ) :
    hPair Φ Ψ (1 + (γ : ℂ) * I) = starRingEnd ℂ (Φ γ) * Ψ γ := by
  have h1 : ((1 + (γ : ℂ) * I) - 1) / I = (γ : ℂ) := by
    field_simp; ring
  simp [hPair, reflectFn, Complex.conj_ofReal]

/-- At a point of the line `Re ρ = 1` the pairing is `conj(Φ(Im ρ)) Ψ(Im ρ)`. -/
private lemma hPair_of_re_eq_one (Φ Ψ : ℂ → ℂ) {ρ : ℂ} (hρ : ρ.re = 1) :
    hPair Φ Ψ ρ = starRingEnd ℂ (Φ ρ.im) * Ψ ρ.im := by
  have : ρ = 1 + (ρ.im : ℂ) * I := by
    apply Complex.ext <;> simp [hρ]
  conv_lhs => rw [this]
  exact hPair_line Φ Ψ ρ.im

/-- If every zero in the window lies on the level's line `Re ρ = 1`, the terms are `conj(Φ γ) Ψ γ`, `γ = Im ρ`. -/
theorem _root_.P2MW.S_RH_CMStrip_StripLevel_Qlevel_eq_zero_sum_online.solution {a b T : ℝ} (hab : a ≤ b) (hT : 0 ≤ T)
    (hbd : ∀ s ∈ bdry (llc a T) (urc b T), L.Lam s ≠ 0) {Φ Ψ : ℂ → ℂ}
    (hΦ : Differentiable ℂ Φ) (hΨ : Differentiable ℂ Ψ)
    (hline : ∀ ρ ∈ zerosIn L a b T, ρ.re = 1) :
    Qlevel L a b T Φ Ψ =
      ∑ ρ ∈ zerosIn L a b T, (analyticOrderNatAt L.Lam ρ : ℂ) *
        (starRingEnd ℂ (Φ (ρ.im : ℂ)) * Ψ (ρ.im : ℂ)) := by
  rw [Qlevel_eq_zero_sum L hab hT hbd hΦ hΨ]
  refine Finset.sum_congr rfl fun ρ hρ => ?_
  have h1 := hPair_of_re_eq_one Φ Ψ (hline ρ hρ)
  unfold hPair reflectFn at h1
  show _ * (_ * _) = _ * (_ * _)
  rw [h1]

end StripLevel

end CMStrip
end
end RH
