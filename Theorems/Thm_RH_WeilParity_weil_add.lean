-- GENERATED from new-physics/brandt_bridge/BrandtBridge/WeilParity.lean @ 406163015
-- by skeleton subtraction (scripts/extract_decl_graph.lean + extract_sketch_info.lean spans). statement stub of BrandtBridge.Bridge.WeilParity.weil_add as RH.WeilParity.weil_add (proof cut at `:=`, `by sorry`).
-- Generator: scripts/pipeline/gen.py; config scripts/pipeline/units/unit8.json, wave <= 1 (gen.py --units unit2,unit3,unit8 --wave 1).
-- Renaming: the source namespace prefix `BrandtBridge.Bridge.` becomes `RH.` (structure, variables, dot notation kept);
-- `import Mathlib` becomes the Mathlib modules the kept declarations' constants live in (filtered to 0df444a).
-- Module docstring and `#print axioms` lines dropped. Do not edit; regenerate.
import Architect
import P2M.Util
import Solutions.S_RH_WeilParity_weil_add
import Definitions.Def_RH_WeilParity_Weil
import Definitions.Def_RH_WeilParity_Conv
import Definitions.Def_RH_WeilParity_ParityZ
import Definitions.Def_RH_WeilParity_Sectors
import Definitions.Def_RH_WeilParity_WeilCriterion
import Definitions.Def_RH_WeilParity_ArchIntegrable
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.NumberTheory.ArithmeticFunction.Defs
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Topology.Algebra.InfiniteSum.Defs
import Mathlib.Topology.Algebra.InfiniteSum.SummationFilter
import Mathlib.Topology.Algebra.Support
import Mathlib.Topology.Defs.Basic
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

/-- `W` is additive on continuous compactly supported functions with integrable archimedean integrands. -/
@[blueprint "thm:weilparity-weil-add"]
theorem weil_add {f k : ℝ → ℝ} (hf : Continuous f) (hfc : HasCompactSupport f) (hk : Continuous k)
    (hkc : HasCompactSupport k) (haf : ArchIntegrable f) (hak : ArchIntegrable k)
    (hsum : Summable fun n : ℕ => ArithmeticFunction.vonMangoldt n / Real.sqrt n * (f (Real.log n) + f (-Real.log n)))
    (hsumk : Summable fun n : ℕ => ArithmeticFunction.vonMangoldt n / Real.sqrt n * (k (Real.log n) + k (-Real.log n))) :
    weil (fun u => f u + k u) = weil f + weil k := by p2m_exact_reverting @P2MW.S_RH_WeilParity_weil_add.solution

end WeilParity

end

end RH
