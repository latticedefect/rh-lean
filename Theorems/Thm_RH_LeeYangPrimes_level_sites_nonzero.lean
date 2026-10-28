-- GENERATED from openai-math/lean/OAI/Bridge/LeeYangPrimes.lean @ d95f025cd
-- (intake copy intake/raw/openai_bridge/lean/OAI/Bridge/LeeYangPrimes.lean, byte-identical to the source at that commit)
-- statement stub of OAI.Bridge.LeeYangPrimes.level_sites_nonzero as RH.LeeYangPrimes.level_sites_nonzero (proof cut at `:=`, `by sorry`); `@[blueprint "thm:leeyangprimes-level-sites-nonzero"]` inserted.
-- Generator: scripts/pipeline/gen.py (source_kind oai); config scripts/pipeline/units/unit7.json (gen.py --units unit7).
-- Renaming: `OAI.Bridge.` -> `RH.` (wrapper `namespace OAI` -> `namespace RH`, `Bridge.` dropped), fields `ι` -> `iota`; Mathlib imports = the modules of the kept constants (filtered to 0df444a).
-- Module docstring, section comments and `#print axioms` lines dropped. Do not edit; regenerate.
import Architect
import P2M.Util
import Solutions.S_RH_LeeYangPrimes_level_sites_nonzero
import Definitions.Def_RH_PhotonRenorm_HeckePoly
import Definitions.Def_RH_CMWindow_Level
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Finset.Defs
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

/-- **Lee–Yang on a level's own local data.** Deligne (`GraphRH.deligne_sq_le`, `λ_f(ℓ)² ≤ 4ℓ`) puts every cusp
eigenvalue of every level in the squeezed range, so the Lee–Yang induction runs over any finite set of primes. -/
@[blueprint "thm:leeyangprimes-level-sites-nonzero"]
theorem level_sites_nonzero (L : CMWindow.Level) (f : L.iota) (F : Finset ℕ) (hF : ∀ p ∈ F, p.Prime)
    {s : ℂ} (hs : 1 / 2 < s.re) : ∏ p ∈ F, heckePoly (L.lam f p) p s ≠ 0 := by p2m_exact_reverting @P2MW.S_RH_LeeYangPrimes_level_sites_nonzero.solution

end LeeYangPrimes

end

end RH
