-- GENERATED from openai-math/lean/OAI/Bridge/LeeYangPrimes.lean @ d95f025cd
-- (intake copy intake/raw/openai_bridge/lean/OAI/Bridge/LeeYangPrimes.lean, byte-identical to the source at that commit)
-- statement stub of OAI.Bridge.LeeYangPrimes.level_euler_sites_nonzero as RH.LeeYangPrimes.level_euler_sites_nonzero (proof cut at `:=`, `by sorry`); `@[blueprint "thm:leeyangprimes-level-euler-sites-nonzero"]` inserted.
-- Generator: scripts/pipeline/gen.py (source_kind oai); config scripts/pipeline/units/unit7.json (gen.py --units unit7).
-- Renaming: `OAI.Bridge.` -> `RH.` (wrapper `namespace OAI` -> `namespace RH`, `Bridge.` dropped), fields `ι` -> `iota`; Mathlib imports = the modules of the kept constants (filtered to 0df444a).
-- Module docstring, section comments and `#print axioms` lines dropped. Do not edit; regenerate.
import Architect
import P2M.Util
import Solutions.S_RH_LeeYangPrimes_level_euler_sites_nonzero
import Definitions.Def_RH_PhotonRenorm_HeckePoly
import Definitions.Def_RH_CMWindow_Level
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.Real.Basic
import Mathlib.Data.SetLike.Basic
import Mathlib.Order.Filter.Basic
import Mathlib.Topology.Defs.Filter

namespace RH

noncomputable section
open Filter Topology Complex

namespace LeeYangPrimes
open PhotonRenorm

/-- **The whole level:** the product over all cusp forms and any finite set of primes is Lee–Yang on `Re s > ½`.
At one prime this is `GraphRH.level_graphRH`. -/
@[blueprint "thm:leeyangprimes-level-euler-sites-nonzero"]
theorem level_euler_sites_nonzero (L : CMWindow.Level) (F : Finset ℕ) (hF : ∀ p ∈ F, p.Prime)
    {s : ℂ} (hs : 1 / 2 < s.re) : ∏ f, ∏ p ∈ F, heckePoly (L.lam f p) p s ≠ 0 := by p2m_exact_reverting @P2MW.S_RH_LeeYangPrimes_level_euler_sites_nonzero.solution

end LeeYangPrimes

end

end RH
