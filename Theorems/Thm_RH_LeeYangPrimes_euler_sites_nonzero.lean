-- GENERATED from openai-math/lean/OAI/Bridge/LeeYangPrimes.lean @ d95f025cd
-- (intake copy intake/raw/openai_bridge/lean/OAI/Bridge/LeeYangPrimes.lean, byte-identical to the source at that commit)
-- statement stub of OAI.Bridge.LeeYangPrimes.euler_sites_nonzero as RH.LeeYangPrimes.euler_sites_nonzero (proof cut at `:=`, `by sorry`); `@[blueprint "thm:leeyangprimes-euler-sites-nonzero"]` inserted.
-- Generator: scripts/pipeline/gen.py (source_kind oai); config scripts/pipeline/units/unit7.json (gen.py --units unit7).
-- Renaming: `OAI.Bridge.` -> `RH.` (wrapper `namespace OAI` -> `namespace RH`, `Bridge.` dropped), fields `ι` -> `iota`; Mathlib imports = the modules of the kept constants (filtered to 0df444a).
-- Module docstring, section comments and `#print axioms` lines dropped. Do not edit; regenerate.
import Architect
import P2M.Util
import Solutions.S_RH_LeeYangPrimes_euler_sites_nonzero
import Definitions.Def_RH_PhotonRenorm_HeckePoly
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
open PhotonRenorm

/-- **Every finite product of squeezed prime factors is nonzero on `Re s > ½`**, through the Lee–Yang induction. -/
@[blueprint "thm:leeyangprimes-euler-sites-nonzero"]
theorem euler_sites_nonzero (F : Finset ℕ) (a : ℕ → ℝ) (hF : ∀ p ∈ F, 1 < p)
    (ha : ∀ p ∈ F, a p ^ 2 ≤ 4 * p) {s : ℂ} (hs : 1 / 2 < s.re) :
    ∏ p ∈ F, heckePoly (a p) p s ≠ 0 := by p2m_exact_reverting @P2MW.S_RH_LeeYangPrimes_euler_sites_nonzero.solution

end LeeYangPrimes

end

end RH
