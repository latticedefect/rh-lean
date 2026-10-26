-- GENERATED from new-physics/brandt_bridge/BrandtBridge/LevelLogDeriv.lean @ 406163015 :: BrandtBridge.Bridge.CMStrip.logDeriv_F_eq_vonMangoldt
-- by skeleton subtraction (Stage 1/2 spans): the node's declaration verbatim with its proof, renamed `solution`, plus its
-- inline helpers ['logDeriv_F_eq_logDeriv_LSeries'] (each module's skeleton kept: namespaces, variables, opens),
-- declared `private` in their real namespaces (so dot notation finds them and files cannot clash); the node is `_root_.P2MW.S_RH_CMStrip_logDeriv_F_eq_vonMangoldt.solution`;
-- node dependencies imported as their Theorems/ stubs: ['RH_CMStrip_StripLevel_F_eq_LSeries', 'RH_CMStrip_StripLevel_abscissa_levelArith_lt', 'RH_CMStrip_logDeriv_LSeries_eq_neg_vonMangoldtOf'].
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
import Theorems.Thm_RH_CMStrip_StripLevel_F_eq_LSeries
import Theorems.Thm_RH_CMStrip_StripLevel_abscissa_levelArith_lt
import Theorems.Thm_RH_CMStrip_logDeriv_LSeries_eq_neg_vonMangoldtOf
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.GroupWithZero.NeZero
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Algebra.Module.Defs
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Normed.Order.Lattice
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Defs
import Mathlib.NumberTheory.ArithmeticFunction.Defs
import Mathlib.NumberTheory.LSeries.Basic
import Mathlib.NumberTheory.LSeries.Deriv
import Mathlib.Order.Filter.Basic
import Mathlib.Order.Filter.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Continuous
import Mathlib.Topology.Defs.Basic
import Mathlib.Topology.Defs.Filter
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.Neighborhoods
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Topology.UniformSpace.Defs

-- ---- from LevelLogDeriv.lean
namespace RH

noncomputable section
open Filter Topology Complex

namespace CMStrip
open WeilWindow CMWindow Theta

variable {T : StripTarget}

/-- `F` and `LSeries coeff` have the same logarithmic derivative on `Re s > 5/2` (the constant `c⁻¹` cancels). -/
private theorem logDeriv_F_eq_logDeriv_LSeries (L : StripLevel T) {s : ℂ} (hs : 5 / 2 < s.re) :
    logDeriv L.F s = logDeriv (LSeries ⇑L.levelArith) s := by
  have hev : L.F =ᶠ[𝓝 s] fun z => L.c⁻¹ * LSeries ⇑L.levelArith z := by
    have hopen : IsOpen {z : ℂ | 5 / 2 < z.re} := isOpen_lt continuous_const Complex.continuous_re
    filter_upwards [hopen.mem_nhds hs] with z hz
    exact L.F_eq_LSeries hz
  have hd : HasDerivAt (LSeries ⇑L.levelArith) (-LSeries (LSeries.logMul ⇑L.levelArith) s) s :=
    LSeries_hasDerivAt (L.abscissa_levelArith_lt hs)
  have hF : HasDerivAt L.F (L.c⁻¹ * -LSeries (LSeries.logMul ⇑L.levelArith) s) s :=
    (hd.const_mul L.c⁻¹).congr_of_eventuallyEq hev
  have hc := L.c_ne
  rw [logDeriv_apply, logDeriv_apply, hF.deriv, hd.deriv, hev.eq_of_nhds, mul_div_mul_left _ _ (inv_ne_zero hc)]

/-- **Item 1 (right half-plane, summable inverse).** For `Re s > 5/2`, with `a' ` a Dirichlet inverse of the level's
coefficients and its series summable at `s`: `F'/F = −Σ Λ_a(n) n^{−s}`, `Λ_a = (a · log) ⋆ a'`. -/
theorem _root_.P2MW.S_RH_CMStrip_logDeriv_F_eq_vonMangoldt.solution (L : StripLevel T) {a' : ArithmeticFunction ℂ}
    (ha : L.levelArith * a' = 1) {s : ℂ} (hs : 5 / 2 < s.re) (hsum' : LSeriesSummable ⇑a' s) :
    logDeriv L.F s = -LSeries ⇑(vonMangoldtOf L.levelArith a') s := by
  rw [logDeriv_F_eq_logDeriv_LSeries L hs]
  exact logDeriv_LSeries_eq_neg_vonMangoldtOf ha (L.abscissa_levelArith_lt hs) hsum'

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
