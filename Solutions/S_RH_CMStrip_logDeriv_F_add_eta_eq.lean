-- GENERATED from new-physics/brandt_bridge/BrandtBridge/LevelLogDeriv.lean @ 406163015 :: BrandtBridge.Bridge.CMStrip.logDeriv_F_add_eta_eq
-- by skeleton subtraction (Stage 1/2 spans): the node's declaration verbatim with its proof, renamed `solution`, plus its
-- inline helpers [] (each module's skeleton kept: namespaces, variables, opens),
-- declared `private` in their real namespaces (so dot notation finds them and files cannot clash); the node is `_root_.P2MW.S_RH_CMStrip_logDeriv_F_add_eta_eq.solution`;
-- node dependencies imported as their Theorems/ stubs: ['RH_CMStrip_LSeriesSummable_vonMangoldtOf', 'RH_CMStrip_StripLevel_abscissa_levelArith_lt', 'RH_CMStrip_arith_sub_apply', 'RH_CMStrip_logDeriv_F_eq_vonMangoldt'].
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
import Theorems.Thm_RH_CMStrip_LSeriesSummable_vonMangoldtOf
import Theorems.Thm_RH_CMStrip_StripLevel_abscissa_levelArith_lt
import Theorems.Thm_RH_CMStrip_arith_sub_apply
import Theorems.Thm_RH_CMStrip_logDeriv_F_eq_vonMangoldt
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.Notation.Pi.Defs
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.Real.Basic
import Mathlib.NumberTheory.ArithmeticFunction.Defs
import Mathlib.NumberTheory.LSeries.Basic
import Mathlib.NumberTheory.LSeries.Linearity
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

/-- **Item 2, difference form.** With `Λ_η`'s series summable at `s`:
`F'/F (s) + Σ Λ_η(n) n^{−s} = −Σ (Λ_a − Λ_η)(n) n^{−s}`, the right side supported on `n ≥ N`
(`vonMangoldt_level_sub_eta_window`). (The sign: the difference enters with a minus.) -/
theorem _root_.P2MW.S_RH_CMStrip_logDeriv_F_add_eta_eq.solution (L : StripLevel T) {a' e' : ArithmeticFunction ℂ}
    (ha : L.levelArith * a' = 1) {s : ℂ} (hs : 5 / 2 < s.re)
    (hsum' : LSeriesSummable ⇑a' s)
    (hsumη : LSeriesSummable ⇑(vonMangoldtOf (etaCoeff T) e') s) :
    logDeriv L.F s + LSeries ⇑(vonMangoldtOf (etaCoeff T) e') s =
      -LSeries ⇑(vonMangoldtOf L.levelArith a' - vonMangoldtOf (etaCoeff T) e') s := by
  have hsumV := LSeriesSummable_vonMangoldtOf (L.abscissa_levelArith_lt hs) hsum'
  have hsub : LSeries ⇑(vonMangoldtOf L.levelArith a' - vonMangoldtOf (etaCoeff T) e') s =
      LSeries ⇑(vonMangoldtOf L.levelArith a') s - LSeries ⇑(vonMangoldtOf (etaCoeff T) e') s := by
    have : (⇑(vonMangoldtOf L.levelArith a' - vonMangoldtOf (etaCoeff T) e') : ℕ → ℂ) =
        ⇑(vonMangoldtOf L.levelArith a') - ⇑(vonMangoldtOf (etaCoeff T) e') := by
      funext n; simp [arith_sub_apply]
    rw [this]
    exact LSeries_sub hsumV hsumη
  rw [logDeriv_F_eq_vonMangoldt L ha hs hsum', hsub]
  ring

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
