-- GENERATED from new-physics/brandt_bridge/BrandtBridge/BrandtProbe.lean @ 406163015
-- by skeleton subtraction (scripts/extract_decl_graph.lean + extract_sketch_info.lean spans). Def bundle Def_RH_BrandtProbe_RowSieve: RowSieve.
-- Generator: scripts/pipeline/gen.py; config scripts/pipeline/units/unit8.json, wave <= 1 (gen.py --units unit2,unit3,unit8 --wave 1).
-- Renaming: the source namespace prefix `BrandtBridge.Bridge.` becomes `RH.` (structure, variables, dot notation kept);
-- `import Mathlib` becomes the Mathlib modules the kept declarations' constants live in (filtered to 0df444a).
-- Module docstring and `#print axioms` lines dropped. Do not edit; regenerate.
import Definitions.Def_RH_Target
import Definitions.Def_RH_Theta
import Definitions.Def_RH_BrandtTower_Tower
import Definitions.Def_RH_BrandtTower_Metric
import Definitions.Def_RH_BrandtTower_Euclid
import Definitions.Def_RH_BrandtProbe_RowFamily
import Definitions.Def_RH_BrandtProbe_DualRow
import Definitions.Def_RH_BrandtProbe_ShortSum
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Order.Filter.Basic
import Mathlib.Order.Interval.Finset.Defs
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace RH

noncomputable section
open scoped BigOperators
open Complex Matrix Filter Asymptotics

namespace BrandtProbe
open BrandtTower

variable {p : ℕ}

variable {B : BrandtTower p} {T : Target} (F : RowFamily B T)

/-! ### Named inputs -/

/-- **The spectral large sieve, in row form (named input).** Deshouillers–Iwaniec for holomorphic weight-2 forms of
level `p`: for every coefficient vector `a` supported below `K`,
`Σ_r |Σ_{1≤n<K} a_n ⟪P_r^c, T n P_r^c⟫|² ≤ C (p + K)^{1+ε} (Σ_{n<K} |a_n|²) (Σ_r cuspMass_r²)`.
A theorem in the literature; not in Mathlib; the Brandt normalization (Eichler weights, `Σ_f w_f = ‖P‖²`) still has to be
matched to the harmonic weights of the sieve. The quantity this bounds is the `(iii)` of LIVE_PROOF §7.1. -/
def RowSieve (F : RowFamily B T) (C ε : ℝ) : Prop :=
  ∀ (K : ℕ) (a : ℕ → ℂ),
    ∑ r, ‖F.shortSum r a K‖ ^ 2 ≤
      C * ((p : ℝ) + K) ^ (1 + ε) * (∑ n ∈ Finset.Ico 1 K, ‖a n‖ ^ 2) * ∑ r, F.cuspMass r ^ 2

/-! ### Work package O1 (O1.3, O1.4) -/

/-! ### Work package O4 (O4.1, O4.2) -/

end BrandtProbe

end

end RH
