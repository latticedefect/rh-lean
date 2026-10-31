-- GENERATED from new-physics/brandt_bridge/BrandtBridge/FreeItems.lean @ 406163015
-- by skeleton subtraction (scripts/extract_decl_graph.lean + extract_sketch_info.lean spans). statement stub of BrandtBridge.Bridge.FreeItems.cosTransform_decay as RH.FreeItems.cosTransform_decay (proof cut at `:=`, `by sorry`).
-- Generator: scripts/pipeline/gen.py; config scripts/pipeline/units/unit8.json, wave <= 1 (gen.py --units unit2,unit3,unit8 --wave 1).
-- Renaming: the source namespace prefix `BrandtBridge.Bridge.` becomes `RH.` (structure, variables, dot notation kept);
-- `import Mathlib` becomes the Mathlib modules the kept declarations' constants live in (filtered to 0df444a).
-- Module docstring and `#print axioms` lines dropped. Do not edit; regenerate.
import Architect
import P2M.Util
import Solutions.S_RH_FreeItems_cosTransform_decay
import Definitions.Def_RH_Target
import Definitions.Def_RH_Theta
import Definitions.Def_RH_CMWindow_Level
import Definitions.Def_RH_CMStrip_StripTarget
import Definitions.Def_RH_CMStrip_StripLevel
import Definitions.Def_RH_CMStrip_DualR
import Definitions.Def_RH_WeilParity_Weil
import Definitions.Def_RH_WeilParity_Conv
import Definitions.Def_RH_WeilParity_ParityZ
import Definitions.Def_RH_WeilParity_Sectors
import Definitions.Def_RH_WeilParity_WeilCriterion
import Definitions.Def_RH_WeilParity_ArchIntegrable
import Definitions.Def_RH_DigammaSeries_LogGammaSeq
import Definitions.Def_RH_Ostmann_DensityDigammaTerm
import Mathlib.Algebra.Order.Group.Unbundled.Abs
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
import Mathlib.Order.Filter.Basic
import Mathlib.Order.Notation
import Mathlib.Order.TypeTags
import Mathlib.Topology.Algebra.Support
import Mathlib.Topology.Defs.Basic
import Mathlib.Topology.Defs.Filter
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UniformSpace.Defs

/-! ## The digamma series on `Re z > 0` (verbatim from PrimeNumberTheoremAnd, Robby Sneiderman) -/

namespace RH.DigammaSeries

open Filter Topology Finset Nat Complex

/-! ## Elementary helper lemmas -/

/-! ## The complex logarithmic Gamma sequence -/

/-! ## The series on the right half-plane -/

end RH.DigammaSeries

/-! ## The sharp digamma bound on the strip `1/8 ≤ Re z ≤ 3` (verbatim from OpenAI's `Ostmann.ZeroDensity`) -/

namespace RH

noncomputable section

namespace FreeItems

/-! ## Item 1: the conductor term of the level's logarithmic derivative -/

/-! ## Item 3: the archimedean integrand of a test function is integrable -/

section Arch
open MeasureTheory Complex
open scoped FourierTransform ContDiff Real
open WeilParity

/-- **Decay of the cosine transform of a test function:** it is continuous and `|ĝ(r)| (1+|r|)³` is bounded
(Schwartz decay of the Fourier transform of a smooth compactly supported function). -/
@[blueprint "thm:freeitems-costransform-decay"]
lemma cosTransform_decay {g : ℝ → ℝ} (hs : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) :
    Continuous (cosTransform g) ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ r, |cosTransform g r| * (1 + |r|) ^ 3 ≤ C := by p2m_exact_reverting @P2MW.S_RH_FreeItems_cosTransform_decay.solution

end Arch

end FreeItems

end

end RH
