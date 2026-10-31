-- GENERATED from new-physics/brandt_bridge/BrandtBridge/WeilParity.lean @ 406163015 :: BrandtBridge.Bridge.WeilParity.isTest_parts
-- by skeleton subtraction (Stage 1/2 spans): the node's declaration verbatim with its proof, renamed `solution`, plus its
-- inline helpers [] (each module's skeleton kept: namespaces, variables, opens),
-- declared `private` in their real namespaces (so dot notation finds them and files cannot clash); the node is `_root_.P2MW.S_RH_WeilParity_isTest_parts.solution`;
-- node dependencies imported as their Theorems/ stubs: [].
-- Generator: scripts/pipeline/gen.py; config scripts/pipeline/units/unit8.json, wave <= 1 (gen.py --units unit2,unit3,unit8 --wave 1).
-- `import Mathlib` -> the Mathlib modules of the kept constants (translated to 0df444a) + tactic front doors. Do not edit; regenerate.
import Definitions.Def_RH_WeilParity_Weil
import Definitions.Def_RH_WeilParity_Conv
import Definitions.Def_RH_WeilParity_ParityZ
import Definitions.Def_RH_WeilParity_Sectors
import Definitions.Def_RH_WeilParity_WeilCriterion
import Definitions.Def_RH_WeilParity_ArchIntegrable
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.GroupWithZero.Basic
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.Notation.Pi.Defs
import Mathlib.Algebra.Notation.Support
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.ENat.Defs
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Defs
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Order.Notation
import Mathlib.Order.TypeTags
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Algebra.Ring.Basic
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Algebra.Support
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UniformSpace.Defs

-- ---- from WeilParity.lean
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

/-- The even and odd parts of a test function are test functions. -/
theorem _root_.P2MW.S_RH_WeilParity_isTest_parts.solution {g : ℝ → ℝ} (hg : IsTest g) :
    IsTest (fun u => (g u + g (-u)) / 2) ∧ IsTest (fun u => (g u - g (-u)) / 2) := by
  obtain ⟨hs, hc⟩ := hg
  have hsn : ContDiff ℝ ∞ (fun u => g (-u)) := hs.comp contDiff_neg
  have hcn : HasCompactSupport (fun u => g (-u)) := hc.comp_homeomorph (Homeomorph.neg ℝ)
  refine ⟨⟨(hs.add hsn).div_const 2, ?_⟩, ⟨(hs.sub hsn).div_const 2, ?_⟩⟩
  · refine (hc.add hcn).mono fun x hx => ?_
    simp only [Function.mem_support, Pi.add_apply] at hx ⊢
    intro h
    apply hx
    rw [h, zero_div]
  · refine (hc.sub hcn).mono fun x hx => ?_
    simp only [Function.mem_support, Pi.sub_apply] at hx ⊢
    intro h
    apply hx
    rw [h, zero_div]

end WeilParity

end

end RH
