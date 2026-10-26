-- GENERATED from new-physics/brandt_bridge/BrandtBridge/LevelLogDeriv.lean @ 406163015 :: BrandtBridge.Bridge.CMStrip.coe_vonMangoldtOf
-- by skeleton subtraction (Stage 1/2 spans): the node's declaration verbatim with its proof, renamed `solution`, plus its
-- inline helpers [] (each module's skeleton kept: namespaces, variables, opens),
-- declared `private` in their real namespaces (so dot notation finds them and files cannot clash); the node is `_root_.P2MW.S_RH_CMStrip_coe_vonMangoldtOf.solution`;
-- node dependencies imported as their Theorems/ stubs: [].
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
import Definitions.Def_RH_CMStrip_DualR
import Definitions.Def_RH_WeilWindow_VonMangoldt
import Definitions.Def_RH_WeilWindow_EtaCoeff
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.Real.Basic
import Mathlib.NumberTheory.ArithmeticFunction.Defs
import Mathlib.NumberTheory.ArithmeticFunction.Zeta
import Mathlib.NumberTheory.LSeries.Convolution
import Mathlib.NumberTheory.LSeries.Deriv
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

lemma _root_.P2MW.S_RH_CMStrip_coe_vonMangoldtOf.solution (a a' : ArithmeticFunction ℂ) :
    (⇑(vonMangoldtOf a a') : ℕ → ℂ) = LSeries.convolution (LSeries.logMul ⇑a) ⇑a' := by
  have h : (⇑(vonMangoldtOf a a') : ℕ → ℂ) = LSeries.convolution ⇑(ArithmeticFunction.pmul a logC) ⇑a' :=
    (ArithmeticFunction.coe_mul _ _).symm
  rw [h]
  congr 1
  funext n
  have hl : logC n = Complex.log n := by
    show ((Real.log n : ℝ) : ℂ) = _
    rw [Complex.natCast_log]
  rw [ArithmeticFunction.pmul_apply, hl, LSeries.logMul, mul_comm]

variable {T : StripTarget}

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
