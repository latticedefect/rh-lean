-- GENERATED from new-physics/brandt_bridge/BrandtBridge/WeilWindow.lean @ 406163015 :: BrandtBridge.Bridge.WeilWindow.primeTermOf_window
-- by skeleton subtraction (Stage 1/2 spans): the node's declaration verbatim with its proof, renamed `solution`, plus its
-- inline helpers [] (each module's skeleton kept: namespaces, variables, opens),
-- declared `private` in their real namespaces (so dot notation finds them and files cannot clash); the node is `_root_.P2MW.S_RH_WeilWindow_primeTermOf_window.solution`;
-- node dependencies imported as their Theorems/ stubs: ['RH_WeilWindow_vonMangoldtOf_window'].
-- Generator: scripts/pipeline/gen.py; config scripts/pipeline/units/unit8.json, wave <= 1 (gen.py --units unit2,unit3,unit8 --wave 1).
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
import Definitions.Def_RH_WeilWindow_VonMangoldt
import Definitions.Def_RH_WeilWindow_EtaCoeff
import Definitions.Def_RH_WeilParity_Weil
import Definitions.Def_RH_WeilParity_Conv
import Definitions.Def_RH_WeilParity_ParityZ
import Definitions.Def_RH_WeilParity_Sectors
import Definitions.Def_RH_WeilParity_WeilCriterion
import Definitions.Def_RH_WeilParity_ArchIntegrable
import Definitions.Def_RH_WeilWindow_WeilOf
import Definitions.Def_RH_WeilWindow_WeilCriterionOf
import Definitions.Def_RH_WeilWindow_WindowPositive
import Definitions.Def_RH_WeilWindow_RowCoeff
import Definitions.Def_RH_BrandtProbe_ShortSum
import Definitions.Def_RH_BrandtProbe_RowSieve
import Definitions.Def_RH_BrandtProbe_ProbeClauses
import Theorems.Thm_RH_WeilWindow_vonMangoldtOf_window
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Algebra.Order.Group.Unbundled.Abs
import Mathlib.Algebra.Order.Monoid.Defs
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.Real.Basic
import Mathlib.NumberTheory.ArithmeticFunction.Defs
import Mathlib.Order.Filter.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.InfiniteSum.SummationFilter
import Mathlib.Topology.Defs.Filter
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UniformSpace.Defs

-- ---- from WeilWindow.lean
namespace RH

noncomputable section
open scoped BigOperators
open Complex Filter Topology ArithmeticFunction

namespace WeilWindow
open WeilParity BrandtProbe BrandtTower CMStrip

/-- **The prime comb on a window is local.** For `g` supported in `|u| < log N`, only `n < N` contribute. -/
theorem _root_.P2MW.S_RH_WeilWindow_primeTermOf_window.solution {a b a' b' : ArithmeticFunction ℂ} {c : ℂ} (hc : c ≠ 0)
    (ha : a * a' = 1) (hb : b * b' = 1) {N : ℕ} (hN : 0 < N) (hw : ∀ n, n < N → a n = c * b n)
    (g : ℝ → ℝ) (hg : ∀ u, Real.log N ≤ |u| → g u = 0) :
    primeTermOf a a' g = primeTermOf b b' g := by
  unfold primeTermOf
  refine tsum_congr fun n => ?_
  by_cases hn : n < N
  · rw [vonMangoldtOf_window hc ha hb hw n hn]
  · have hNn : (N : ℝ) ≤ n := by exact_mod_cast not_lt.mp hn
    have hN1 : (0 : ℝ) < N := by exact_mod_cast hN
    have hlog : Real.log N ≤ Real.log n := Real.log_le_log hN1 hNn
    have hn0 : (0 : ℝ) ≤ Real.log n := le_trans (Real.log_nonneg (by exact_mod_cast hN)) hlog
    have h1 : g (Real.log n) = 0 := hg _ (by rwa [abs_of_nonneg hn0])
    have h2 : g (-Real.log n) = 0 := hg _ (by rwa [abs_neg, abs_of_nonneg hn0])
    simp [h1, h2]

variable {p : ℕ} {B : BrandtTower p} {T : StripTarget}

end WeilWindow

end

end RH
