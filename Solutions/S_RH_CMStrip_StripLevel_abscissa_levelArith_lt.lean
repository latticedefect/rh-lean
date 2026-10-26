-- GENERATED from new-physics/brandt_bridge/BrandtBridge/LevelLogDeriv.lean @ 406163015 :: BrandtBridge.Bridge.CMStrip.StripLevel.abscissa_levelArith_lt
-- by skeleton subtraction (Stage 1/2 spans): the node's declaration verbatim with its proof, renamed `solution`, plus its
-- inline helpers [] (each module's skeleton kept: namespaces, variables, opens),
-- declared `private` in their real namespaces (so dot notation finds them and files cannot clash); the node is `_root_.P2MW.S_RH_CMStrip_StripLevel_abscissa_levelArith_lt.solution`;
-- node dependencies imported as their Theorems/ stubs: ['RH_CMWindow_Level_norm_coeff_le'].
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
import Definitions.Def_RH_CMStrip_DualR
import Definitions.Def_RH_WeilWindow_VonMangoldt
import Definitions.Def_RH_WeilWindow_EtaCoeff
import Definitions.Def_RH_CMStrip_LevelArith
import Theorems.Thm_RH_CMWindow_Level_norm_coeff_le
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.GroupWithZero.Basic
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Complex.Basic
import Mathlib.Data.EReal.Basic
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.Real.Basic
import Mathlib.NumberTheory.ArithmeticFunction.Defs
import Mathlib.NumberTheory.LSeries.Basic
import Mathlib.NumberTheory.LSeries.Convergence
import Mathlib.Order.Filter.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Defs.Filter

-- ---- from LevelLogDeriv.lean
namespace RH

noncomputable section
open Filter Topology Complex

namespace CMStrip
open WeilWindow CMWindow Theta

variable {T : StripTarget}

namespace StripLevel

variable (L : StripLevel T)

/-- The level's Dirichlet series converges absolutely on `Re s > 5/2`. -/
lemma _root_.P2MW.S_RH_CMStrip_StripLevel_abscissa_levelArith_lt.solution {s : ℂ} (hs : 5 / 2 < s.re) :
    LSeries.abscissaOfAbsConv ⇑L.levelArith < s.re := by
  have hy : (5 / 2 : ℝ) < ((((5 / 2 : ℝ) + s.re) / 2 : ℝ) : ℂ).re := by
    rw [Complex.ofReal_re]; linarith
  have hsum : LSeriesSummable ⇑L.levelArith ((((5 / 2 : ℝ) + s.re) / 2 : ℝ) : ℂ) := by
    refine LSeriesSummable_of_le_const_mul_rpow (x := 5 / 2) hy ⟨6, fun n _ => ?_⟩
    have : (5 / 2 : ℝ) - 1 = 3 / 2 := by norm_num
    rw [this]; exact L.norm_coeff_le n
  refine lt_of_le_of_lt hsum.abscissaOfAbsConv_le ?_
  rw [Complex.ofReal_re]
  exact_mod_cast (by linarith : ((5 / 2 : ℝ) + s.re) / 2 < s.re)

end StripLevel

/-! ### The dual side

The dual coefficients `D` vanish below the window, but they are **not** supported on multiples of `N₀` (the first
nonzero index), so `D̃(m) := D(N₀ m)/D(N₀)` does not recover `LSeries D`: `LSeries D w = D N₀ · N₀^{−w} · (1 + R w)`
with `R w = Σ_{n>N₀} (D n/D N₀) (n/N₀)^{−w}` (`LSeries_dual_factor`) is a series in the *frequencies* `log (n/N₀)`,
`n/N₀ ∈ ℚ`, not a Dirichlet series in an integer variable. The Dirichlet inverse (`Λ = (a·log) ⋆ a'`) therefore has no
meaning for `1 + R`: the quotient `(n/N₀)` lives in a multiplicative semigroup of positive rationals, and the prime
comb of the dual side would need a Dirichlet convolution on that semigroup, which `ArithmeticFunction ℂ` does not
model. So no `vonMangoldtOf D D'` identity is stated. What is true and proved below is the structural part: the
logarithmic derivative of the dual series is `−log N₀ + (1+R)'/(1+R)`, with `1 + R` differentiable. -/

end CMStrip
end
end RH
