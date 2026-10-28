-- GENERATED from openai-math/lean/OAI/Bridge/LeeYangPrimes.lean @ d95f025cd
-- (intake copy intake/raw/openai_bridge/lean/OAI/Bridge/LeeYangPrimes.lean, byte-identical to the source at that commit)
-- statement stub of OAI.Bridge.LeeYangPrimes.prod_sites as RH.LeeYangPrimes.prod_sites (proof cut at `:=`, `by sorry`); `@[blueprint "thm:leeyangprimes-prod-sites"]` inserted.
-- Generator: scripts/pipeline/gen.py (source_kind oai); config scripts/pipeline/units/unit7.json (gen.py --units unit7).
-- Renaming: `OAI.Bridge.` -> `RH.` (wrapper `namespace OAI` -> `namespace RH`, `Bridge.` dropped), fields `ι` -> `iota`; Mathlib imports = the modules of the kept constants (filtered to 0df444a).
-- Module docstring, section comments and `#print axioms` lines dropped. Do not edit; regenerate.
import Architect
import P2M.Util
import Solutions.S_RH_LeeYangPrimes_prod_sites
import Definitions.Def_RH_LeeYangPrimes_Sites
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.Data.SetLike.Basic
import Mathlib.Order.Filter.Basic
import Mathlib.Topology.Defs.Filter

namespace RH

noncomputable section
open Filter Topology Complex

namespace LeeYangPrimes

/-- **The induction over sites.** -/
@[blueprint "thm:leeyangprimes-prod-sites"]
theorem prod_sites {ι : Type*} [DecidableEq ι] (F : Finset ι) (c : ι → ℝ) (hc : ∀ i ∈ F, c i ^ 2 ≤ 4) :
    LeeYang (fun z : ι → ℂ => ∏ i ∈ F, (1 - (c i : ℂ) * z i + z i ^ 2)) := by p2m_exact_reverting @P2MW.S_RH_LeeYangPrimes_prod_sites.solution

end LeeYangPrimes

end

end RH
