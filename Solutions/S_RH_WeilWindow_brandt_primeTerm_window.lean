-- GENERATED from new-physics/brandt_bridge/BrandtBridge/WeilWindow.lean @ 406163015 :: BrandtBridge.Bridge.WeilWindow.brandt_primeTerm_window
-- by skeleton subtraction (Stage 1/2 spans): the node's declaration verbatim with its proof, renamed `solution`, plus its
-- inline helpers [] (each module's skeleton kept: namespaces, variables, opens),
-- declared `private` in their real namespaces (so dot notation finds them and files cannot clash); the node is `_root_.P2MW.S_RH_WeilWindow_brandt_primeTerm_window.solution`;
-- node dependencies imported as their Theorems/ stubs: ['RH_WeilWindow_primeTermOf_window'].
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
import Theorems.Thm_RH_WeilWindow_primeTermOf_window
import Mathlib.Algebra.Order.Group.Unbundled.Abs
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Real.Basic
import Mathlib.NumberTheory.ArithmeticFunction.Defs
import Mathlib.Order.Filter.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Defs.Filter

-- ---- from WeilWindow.lean
namespace RH

noncomputable section
open scoped BigOperators
open Complex Filter Topology ArithmeticFunction

namespace WeilWindow
open WeilParity BrandtProbe BrandtTower CMStrip

variable {p : ℕ} {B : BrandtTower p} {T : StripTarget}

/-- **The Brandt level supplies the prime side exactly on its window.** For `g` supported in `|u| < log N`, the prime
comb of the target equals the one computed from the principal row (with `c = 6`), through `primeTermOf_window`. -/
theorem _root_.P2MW.S_RH_WeilWindow_brandt_primeTerm_window.solution (F : RowFamily B T.toTarget) (hN : 0 < F.N) (hc : F.c = 6)
    {a' r' : ArithmeticFunction ℂ} (ha : etaCoeff T * a' = 1) (hr : rowCoeff F hN * r' = 1)
    (g : ℝ → ℝ) (hg : ∀ u, Real.log F.N ≤ |u| → g u = 0) :
    primeTermOf (etaCoeff T) a' g = primeTermOf (rowCoeff F hN) r' g := by
  have hw : ∀ n, n < F.N → rowCoeff F hN n = (6 : ℂ) * etaCoeff T n := by
    intro n hn
    have h := F.window F.principal n hn
    rw [F.principal_target, hc] at h
    exact h
  exact (primeTermOf_window (c := (6 : ℂ)) (by norm_num) hr ha hN hw g hg).symm

end WeilWindow

end

end RH
