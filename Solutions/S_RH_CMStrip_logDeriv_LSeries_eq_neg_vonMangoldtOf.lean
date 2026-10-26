-- GENERATED from new-physics/brandt_bridge/BrandtBridge/LevelLogDeriv.lean @ 406163015 :: BrandtBridge.Bridge.CMStrip.logDeriv_LSeries_eq_neg_vonMangoldtOf
-- by skeleton subtraction (Stage 1/2 spans): the node's declaration verbatim with its proof, renamed `solution`, plus its
-- inline helpers ['LSeries_arith_one', 'LSeries_mul_inverse'] (each module's skeleton kept: namespaces, variables, opens),
-- declared `private` in their real namespaces (so dot notation finds them and files cannot clash); the node is `_root_.P2MW.S_RH_CMStrip_logDeriv_LSeries_eq_neg_vonMangoldtOf.solution`;
-- node dependencies imported as their Theorems/ stubs: ['RH_CMStrip_coe_vonMangoldtOf'].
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
import Theorems.Thm_RH_CMStrip_coe_vonMangoldtOf
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.GroupWithZero.Basic
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.GroupWithZero.NeZero
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.NeZero
import Mathlib.Algebra.Notation.Pi.Defs
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.EReal.Basic
import Mathlib.Data.FunLike.Basic
import Mathlib.NumberTheory.ArithmeticFunction.Defs
import Mathlib.NumberTheory.LSeries.Basic
import Mathlib.NumberTheory.LSeries.Convergence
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
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UniformSpace.Defs

-- ---- from LevelLogDeriv.lean
namespace RH

noncomputable section
open Filter Topology Complex

namespace CMStrip
open WeilWindow CMWindow Theta

/-- The L-series of the unit arithmetic function is `1`. -/
private lemma LSeries_arith_one (s : ℂ) : LSeries ⇑(1 : ArithmeticFunction ℂ) s = 1 := by
  have : (⇑(1 : ArithmeticFunction ℂ) : ℕ → ℂ) = LSeries.delta := by
    funext n
    simp [LSeries.delta, ArithmeticFunction.one_apply]
  rw [this, LSeries_delta]; rfl

/-- **`LSeries a · LSeries a' = 1`** where both converge, for a Dirichlet inverse pair. -/
private theorem LSeries_mul_inverse {a a' : ArithmeticFunction ℂ} (ha : a * a' = 1) {s : ℂ}
    (h : LSeriesSummable ⇑a s) (h' : LSeriesSummable ⇑a' s) :
    LSeries ⇑a s * LSeries ⇑a' s = 1 := by
  rw [← ArithmeticFunction.LSeries_mul' h h', ha]
  exact LSeries_arith_one s

/-- **The log-derivative of a Dirichlet series is minus the series of its von Mangoldt coefficients**
`Λ_a = (a · log) ⋆ a'` (generic form). -/
theorem _root_.P2MW.S_RH_CMStrip_logDeriv_LSeries_eq_neg_vonMangoldtOf.solution {a a' : ArithmeticFunction ℂ} (ha : a * a' = 1)
    {s : ℂ} (hs : LSeries.abscissaOfAbsConv ⇑a < s.re) (hsum' : LSeriesSummable ⇑a' s) :
    logDeriv (LSeries ⇑a) s = -LSeries ⇑(vonMangoldtOf a a') s := by
  have hsa : LSeriesSummable ⇑a s := LSeriesSummable_of_abscissaOfAbsConv_lt_re hs
  have hprod := LSeries_mul_inverse ha hsa hsum'
  have hne : LSeries ⇑a s ≠ 0 := left_ne_zero_of_mul_eq_one hprod
  have hinv : LSeries ⇑a' s = (LSeries ⇑a s)⁻¹ := eq_inv_of_mul_eq_one_right hprod
  rw [logDeriv_apply, LSeries_deriv hs, coe_vonMangoldtOf,
    LSeries_convolution' (LSeriesSummable_logMul_of_lt_re hs) hsum', hinv]
  field_simp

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
