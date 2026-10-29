-- GENERATED from new-physics/brandt_bridge/BrandtBridge/WeilParity.lean @ 406163015
-- by skeleton subtraction (scripts/extract_decl_graph.lean + extract_sketch_info.lean spans). Def bundle Def_RH_WeilParity_Sectors: IsTest, WeilPositive, EvenSectorPositive, OddSectorPositive.
-- Generator: scripts/pipeline/gen.py; config scripts/pipeline/units/unit8.json, wave <= 1 (gen.py --units unit2,unit3,unit8 --wave 1).
-- Renaming: the source namespace prefix `BrandtBridge.Bridge.` becomes `RH.` (structure, variables, dot notation kept);
-- `import Mathlib` becomes the Mathlib modules the kept declarations' constants live in (filtered to 0df444a).
-- Module docstring and `#print axioms` lines dropped. Do not edit; regenerate.
import Definitions.Def_RH_WeilParity_Weil
import Definitions.Def_RH_WeilParity_Conv
import Definitions.Def_RH_WeilParity_ParityZ
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.ENat.Defs
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Order.Notation
import Mathlib.Order.TypeTags
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Support
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UniformSpace.Defs

namespace RH

noncomputable section
open MeasureTheory Complex
open scoped ContDiff

namespace WeilParity

/-! ## The Weil distribution, prime side -/

/-! ## The Weil distribution is even -/

/-! ## Convolution squares and their parity -/

/-! ## The parity partition function `Z = g + z·h` has `h = 0` -/

/-! ## The thesis's Lee–Yang engine, re-proved, on the parity partition function -/

/-! ## What is left: the two sectors -/

/-- The test class `C_c^∞(ℝ)`. -/
def IsTest (g : ℝ → ℝ) : Prop := ContDiff ℝ ∞ g ∧ HasCompactSupport g

/-- **Weil positivity:** `W(g ⋆ g̃) ≥ 0` for every test function. -/
def WeilPositive : Prop := ∀ g : ℝ → ℝ, IsTest g → 0 ≤ weil (conv g g)

/-- **The even sector** (receipt 210: the mode rides exactly zero). -/
def EvenSectorPositive : Prop :=
  ∀ g : ℝ → ℝ, IsTest g → (∀ u, g (-u) = g u) → 0 ≤ weil (conv g g)

/-- **The odd sector** (receipt 210: a numerical 15× margin). -/
def OddSectorPositive : Prop :=
  ∀ g : ℝ → ℝ, IsTest g → (∀ u, g (-u) = -g u) → 0 ≤ weil (conv g g)

end WeilParity

end

end RH
