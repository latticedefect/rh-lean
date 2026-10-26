-- GENERATED from new-physics/brandt_bridge/BrandtBridge/LevelLogDeriv.lean @ 406163015 :: BrandtBridge.Bridge.CMStrip.logDeriv_F_eq_vonMangoldt_window
-- by skeleton subtraction (Stage 1/2 spans): the node's declaration verbatim with its proof, renamed `solution`, plus its
-- inline helpers ['LSeries_split_window', 'levelArith_window', 'vonMangoldt_level_sub_eta_window'] (each module's skeleton kept: namespaces, variables, opens),
-- declared `private` in their real namespaces (so dot notation finds them and files cannot clash); the node is `_root_.P2MW.S_RH_CMStrip_logDeriv_F_eq_vonMangoldt_window.solution`;
-- node dependencies imported as their Theorems/ stubs: ['RH_CMStrip_LSeriesSummable_vonMangoldtOf', 'RH_CMStrip_StripLevel_abscissa_levelArith_lt', 'RH_CMStrip_arith_sub_apply', 'RH_CMStrip_logDeriv_F_eq_vonMangoldt', 'RH_WeilWindow_vonMangoldtOf_window'].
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
import Theorems.Thm_RH_WeilWindow_vonMangoldtOf_window
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.GroupWithZero.Basic
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Field.Lemmas
import Mathlib.Analysis.Normed.Group.Uniform
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Finset.Range
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.SetLike.Basic
import Mathlib.NumberTheory.ArithmeticFunction.Defs
import Mathlib.NumberTheory.LSeries.Basic
import Mathlib.Order.Filter.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Field
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Defs
import Mathlib.Topology.Algebra.InfiniteSum.Group
import Mathlib.Topology.Algebra.InfiniteSum.SummationFilter
import Mathlib.Topology.Algebra.Ring.Basic
import Mathlib.Topology.Defs.Filter
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UniformSpace.Defs

-- ---- from LevelLogDeriv.lean
namespace RH

noncomputable section
open Filter Topology Complex

namespace CMStrip
open WeilWindow CMWindow Theta

variable {T : StripTarget}

/-- Splitting an L-series at a window: the first `N` terms are those of `W` (equal to `V` there), the rest is the
L-series of the tail. -/
private lemma LSeries_split_window {V W : ℕ → ℂ} {s : ℂ} {N : ℕ} (hV : LSeriesSummable V s)
    (hVW : ∀ n, n < N → V n = W n) :
    LSeries V s = ∑ n ∈ Finset.range N, LSeries.term W s n +
      LSeries (fun n => if N ≤ n then V n else 0) s := by
  have hterm : ∀ n, LSeries.term V s n =
      (if n < N then LSeries.term W s n else 0) +
        LSeries.term (fun n => if N ≤ n then V n else 0) s n := by
    intro n
    by_cases hn : n < N
    · have hn' : ¬ N ≤ n := not_le.mpr hn
      simp [LSeries.term, hn, hn', hVW n hn]
    · have hn' : N ≤ n := not_lt.mp hn
      simp [LSeries.term, hn, hn']
  have hfin : Summable (fun n => if n < N then LSeries.term W s n else 0) := by
    refine summable_of_ne_finset_zero (s := Finset.range N) fun n hn => ?_
    simp [Finset.mem_range] at hn
    simp [not_lt.mpr hn]
  have htail : Summable (LSeries.term (fun n => if N ≤ n then V n else 0) s) := by
    have hV' : Summable (LSeries.term V s) := hV
    refine (hV'.sub hfin).congr fun n => ?_
    show LSeries.term V s n - _ = _
    rw [hterm n]; ring
  have hfinsum : ∑' n : ℕ, (if n < N then LSeries.term W s n else 0) =
      ∑ n ∈ Finset.range N, LSeries.term W s n := by
    rw [tsum_eq_sum (s := Finset.range N) (fun n hn => by
      simp [Finset.mem_range] at hn; simp [not_lt.mpr hn])]
    exact Finset.sum_congr rfl fun n hn => by simp [Finset.mem_range.mp hn]
  unfold LSeries
  rw [tsum_congr hterm, hfin.tsum_add htail, hfinsum]

/-- The level's `cm_window` as the hypothesis of `vonMangoldtOf_window`. -/
private lemma StripLevel.levelArith_window (L : StripLevel T) :
    ∀ n, n < L.N → L.levelArith n = L.c * etaCoeff T n := fun n hn => L.cm_window n hn

/-- **On the window the level's von Mangoldt coefficients are `L(η)`'s**, and the difference vanishes below `N`. -/
private theorem vonMangoldt_level_sub_eta_window (L : StripLevel T) {a' e' : ArithmeticFunction ℂ}
    (ha : L.levelArith * a' = 1) (he : etaCoeff T * e' = 1) :
    ∀ n, n < L.N → (vonMangoldtOf L.levelArith a' - vonMangoldtOf (etaCoeff T) e') n = 0 := by
  intro n hn
  rw [arith_sub_apply,
    vonMangoldtOf_window L.c_ne ha he L.levelArith_window n hn, sub_self]

/-- **Item 2 (window form, no summability of `Λ_η` needed).** For `Re s > 5/2`:
`F'/F (s) = −Σ_{n<N} Λ_η(n) n^{−s} − Σ_{n≥N} Λ_a(n) n^{−s}`, where `Λ_η` is the von Mangoldt function of `L(η)`
(the Brandt row's prime comb) and `Λ_a` that of the level. -/
theorem _root_.P2MW.S_RH_CMStrip_logDeriv_F_eq_vonMangoldt_window.solution (L : StripLevel T) {a' e' : ArithmeticFunction ℂ}
    (ha : L.levelArith * a' = 1) (he : etaCoeff T * e' = 1) {s : ℂ} (hs : 5 / 2 < s.re)
    (hsum' : LSeriesSummable ⇑a' s) :
    logDeriv L.F s =
      -(∑ n ∈ Finset.range L.N, LSeries.term ⇑(vonMangoldtOf (etaCoeff T) e') s n)
        - LSeries (fun n => if L.N ≤ n then vonMangoldtOf L.levelArith a' n else 0) s := by
  rw [logDeriv_F_eq_vonMangoldt L ha hs hsum']
  have hsumV := LSeriesSummable_vonMangoldtOf (L.abscissa_levelArith_lt hs) hsum'
  have hwin := vonMangoldt_level_sub_eta_window L ha he
  have hVW : ∀ n, n < L.N → (⇑(vonMangoldtOf L.levelArith a') : ℕ → ℂ) n =
      (⇑(vonMangoldtOf (etaCoeff T) e') : ℕ → ℂ) n := fun n hn => by
    have := hwin n hn
    rw [arith_sub_apply, sub_eq_zero] at this
    exact this
  rw [LSeries_split_window hsumV hVW]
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
