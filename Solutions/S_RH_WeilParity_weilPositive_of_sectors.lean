-- GENERATED from new-physics/brandt_bridge/BrandtBridge/WeilParity.lean @ 406163015 :: BrandtBridge.Bridge.WeilParity.weilPositive_of_sectors
-- by skeleton subtraction (Stage 1/2 spans): the node's declaration verbatim with its proof, renamed `solution`, plus its
-- inline helpers [] (each module's skeleton kept: namespaces, variables, opens),
-- declared `private` in their real namespaces (so dot notation finds them and files cannot clash); the node is `_root_.P2MW.S_RH_WeilParity_weilPositive_of_sectors.solution`;
-- node dependencies imported as their Theorems/ stubs: ['RH_WeilParity_conv_continuous', 'RH_WeilParity_conv_hasCompactSupport', 'RH_WeilParity_isTest_parts', 'RH_WeilParity_primeSummable', 'RH_WeilParity_weil_add', 'RH_WeilParity_weil_parity_split'].
-- Generator: scripts/pipeline/gen.py; config scripts/pipeline/units/unit8.json, wave <= 1 (gen.py --units unit2,unit3,unit8 --wave 1).
-- `import Mathlib` -> the Mathlib modules of the kept constants (translated to 0df444a) + tactic front doors. Do not edit; regenerate.
import Definitions.Def_RH_WeilParity_Weil
import Definitions.Def_RH_WeilParity_Conv
import Definitions.Def_RH_WeilParity_ParityZ
import Definitions.Def_RH_WeilParity_Sectors
import Definitions.Def_RH_WeilParity_WeilCriterion
import Definitions.Def_RH_WeilParity_ArchIntegrable
import Theorems.Thm_RH_WeilParity_conv_continuous
import Theorems.Thm_RH_WeilParity_conv_hasCompactSupport
import Theorems.Thm_RH_WeilParity_isTest_parts
import Theorems.Thm_RH_WeilParity_primeSummable
import Theorems.Thm_RH_WeilParity_weil_add
import Theorems.Thm_RH_WeilParity_weil_parity_split
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.GroupWithZero.Basic
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Algebra.Order.Monoid.Defs
import Mathlib.Algebra.Order.Monoid.Unbundled.Basic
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
import Mathlib.Topology.Defs.Basic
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

/-- **Weil positivity is the two sectors' positivity** (given the archimedean integrability of convolution squares of
test functions). -/
theorem _root_.P2MW.S_RH_WeilParity_weilPositive_of_sectors.solution (harch : ∀ g : ℝ → ℝ, IsTest g → ArchIntegrable (conv g g))
    (heven : EvenSectorPositive) (hodd : OddSectorPositive) : WeilPositive := by
  intro g hg
  obtain ⟨hte, hto⟩ := isTest_parts hg
  set ge : ℝ → ℝ := fun u => (g u + g (-u)) / 2 with hge
  set go : ℝ → ℝ := fun u => (g u - g (-u)) / 2 with hgo
  have he : ∀ u, ge (-u) = ge u := fun u => by simp only [hge, neg_neg]; ring
  have ho : ∀ u, go (-u) = -go u := fun u => by simp only [hgo, neg_neg]; ring
  have hsum : g = fun y => ge y + go y := funext fun y => by simp only [hge, hgo]; ring
  have hce := hte.1.continuous
  have hco := hto.1.continuous
  rw [hsum, weil_parity_split hce hte.2 he hco hto.2 ho,
    weil_add (conv_continuous hce hte.2 hce) (conv_hasCompactSupport hte.2 hte.2)
      (conv_continuous hco hto.2 hco) (conv_hasCompactSupport hto.2 hto.2) (harch ge hte) (harch go hto)
      (primeSummable (conv_hasCompactSupport hte.2 hte.2)) (primeSummable (conv_hasCompactSupport hto.2 hto.2))]
  exact add_nonneg (heven ge hte he) (hodd go hto ho)

end WeilParity

end

end RH
