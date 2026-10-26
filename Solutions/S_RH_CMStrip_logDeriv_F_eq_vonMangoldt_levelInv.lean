-- GENERATED from new-physics/brandt_bridge/BrandtBridge/LevelLogDeriv.lean @ 406163015 :: BrandtBridge.Bridge.CMStrip.logDeriv_F_eq_vonMangoldt_levelInv
-- by skeleton subtraction (Stage 1/2 spans): the node's declaration verbatim with its proof, renamed `solution`, plus its
-- inline helpers ['levelArith_mul_levelInv', 'logDeriv_F_eq_vonMangoldt_of_gt'] (each module's skeleton kept: namespaces, variables, opens),
-- declared `private` in their real namespaces (so dot notation finds them and files cannot clash); the node is `_root_.P2MW.S_RH_CMStrip_logDeriv_F_eq_vonMangoldt_levelInv.solution`;
-- node dependencies imported as their Theorems/ stubs: ['RH_CMStrip_LSeriesSummable_levelInverse', 'RH_CMStrip_StripLevel_levelArith_one_ne', 'RH_CMStrip_logDeriv_F_eq_vonMangoldt'].
-- Generator: scripts/pipeline/gen.py; config scripts/pipeline/units/unit3.json, wave <= 3 (gen.py --units unit2,unit3 --wave 3).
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
import Definitions.Def_RH_CMStrip_LevelInv
import Theorems.Thm_RH_CMStrip_LSeriesSummable_levelInverse
import Theorems.Thm_RH_CMStrip_StripLevel_levelArith_one_ne
import Theorems.Thm_RH_CMStrip_logDeriv_F_eq_vonMangoldt
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.GroupWithZero.Basic
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.GroupWithZero.Invertible
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Algebra.Order.Group.Defs
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.Real.Basic
import Mathlib.NumberTheory.ArithmeticFunction.Defs
import Mathlib.NumberTheory.LSeries.Basic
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

private theorem levelArith_mul_levelInv : L.levelArith * L.levelInv = 1 :=
  @ArithmeticFunction.self_mul_dirichletInverse ℂ _ L.levelArith (invertibleOfNonzero L.levelArith_one_ne)

end StripLevel

/-- **Item 1, unconditional form.** For `Re s > 9/2` the inverse's own polynomial bound
(`LSeriesSummable_levelInverse`) supplies the summability. -/
private theorem logDeriv_F_eq_vonMangoldt_of_gt (L : StripLevel T) {a' : ArithmeticFunction ℂ}
    (ha : L.levelArith * a' = 1) {s : ℂ} (hs : 9 / 2 < s.re) :
    logDeriv L.F s = -LSeries ⇑(vonMangoldtOf L.levelArith a') s :=
  logDeriv_F_eq_vonMangoldt L ha (by linarith) (LSeriesSummable_levelInverse L ha hs)

/-- **Item 1 with the canonical inverse `levelInv`** (which exists since `a 1 = 6`): no hypothesis but `Re s > 9/2`. -/
theorem _root_.P2MW.S_RH_CMStrip_logDeriv_F_eq_vonMangoldt_levelInv.solution (L : StripLevel T) {s : ℂ} (hs : 9 / 2 < s.re) :
    logDeriv L.F s = -LSeries ⇑(vonMangoldtOf L.levelArith L.levelInv) s :=
  logDeriv_F_eq_vonMangoldt_of_gt L L.levelArith_mul_levelInv hs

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
