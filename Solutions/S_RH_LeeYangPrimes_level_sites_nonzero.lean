-- GENERATED from openai-math/lean/OAI/Bridge/LeeYangPrimes.lean @ d95f025cd :: OAI.Bridge.LeeYangPrimes.level_sites_nonzero
-- (intake copy intake/raw/openai_bridge/lean/OAI/Bridge/LeeYangPrimes.lean, byte-identical to the source at that commit)
-- by skeleton subtraction (Stage 1/2 spans): the node's declaration verbatim with its proof, renamed; the node is `_root_.P2MW.S_RH_LeeYangPrimes_level_sites_nonzero.solution`;
-- node dependencies imported as their Theorems/ stubs: ['RH_GraphRH_deligne_sq_le', 'RH_LeeYangPrimes_euler_sites_nonzero'].
-- Generator: scripts/pipeline/gen.py (source_kind oai); config scripts/pipeline/units/unit7.json (gen.py --units unit7).
-- Renaming: `OAI.Bridge.` -> `RH.` (wrapper `namespace OAI` -> `namespace RH`, `Bridge.` dropped), fields `ι` -> `iota`; Mathlib imports = the modules of the kept constants (filtered to 0df444a).
-- Module docstring, section comments and `#print axioms` lines dropped. Do not edit; regenerate.
import Definitions.Def_RH_PhotonRenorm_HeckePoly
import Definitions.Def_RH_CMWindow_Level
import Theorems.Thm_RH_GraphRH_deligne_sq_le
import Theorems.Thm_RH_LeeYangPrimes_euler_sites_nonzero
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

/-- **Lee–Yang on a level's own local data.** Deligne (`GraphRH.deligne_sq_le`, `λ_f(ℓ)² ≤ 4ℓ`) puts every cusp
eigenvalue of every level in the squeezed range, so the Lee–Yang induction runs over any finite set of primes. -/
theorem _root_.P2MW.S_RH_LeeYangPrimes_level_sites_nonzero.solution (L : CMWindow.Level) (f : L.iota) (F : Finset ℕ) (hF : ∀ p ∈ F, p.Prime)
    {s : ℂ} (hs : 1 / 2 < s.re) : ∏ p ∈ F, heckePoly (L.lam f p) p s ≠ 0 :=
  euler_sites_nonzero F (L.lam f) (fun p hp => (hF p hp).one_lt)
    (fun p hp => GraphRH.deligne_sq_le L f (hF p hp)) hs

end LeeYangPrimes

end

end RH
