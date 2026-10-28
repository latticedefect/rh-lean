-- GENERATED from openai-math/lean/OAI/Bridge/LeeYangPrimes.lean @ d95f025cd :: OAI.Bridge.LeeYangPrimes.level_euler_sites_nonzero
-- (intake copy intake/raw/openai_bridge/lean/OAI/Bridge/LeeYangPrimes.lean, byte-identical to the source at that commit)
-- by skeleton subtraction (Stage 1/2 spans): the node's declaration verbatim with its proof, renamed; the node is `_root_.P2MW.S_RH_LeeYangPrimes_level_euler_sites_nonzero.solution`;
-- node dependencies imported as their Theorems/ stubs: ['RH_LeeYangPrimes_level_sites_nonzero'].
-- Generator: scripts/pipeline/gen.py (source_kind oai); config scripts/pipeline/units/unit7.json (gen.py --units unit7).
-- Renaming: `OAI.Bridge.` -> `RH.` (wrapper `namespace OAI` -> `namespace RH`, `Bridge.` dropped), fields `ι` -> `iota`; Mathlib imports = the modules of the kept constants (filtered to 0df444a).
-- Module docstring, section comments and `#print axioms` lines dropped. Do not edit; regenerate.
import Definitions.Def_RH_PhotonRenorm_HeckePoly
import Definitions.Def_RH_CMWindow_Level
import Theorems.Thm_RH_LeeYangPrimes_level_sites_nonzero
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Real.Basic
import Mathlib.Data.SetLike.Basic
import Mathlib.Order.Filter.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Defs.Filter

namespace RH

noncomputable section
open Filter Topology Complex

namespace LeeYangPrimes
open PhotonRenorm

/-- **The whole level:** the product over all cusp forms and any finite set of primes is Lee–Yang on `Re s > ½`.
At one prime this is `GraphRH.level_graphRH`. -/
theorem _root_.P2MW.S_RH_LeeYangPrimes_level_euler_sites_nonzero.solution (L : CMWindow.Level) (F : Finset ℕ) (hF : ∀ p ∈ F, p.Prime)
    {s : ℂ} (hs : 1 / 2 < s.re) : ∏ f, ∏ p ∈ F, heckePoly (L.lam f p) p s ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun f _ => level_sites_nonzero L f F hF hs

end LeeYangPrimes

end

end RH
