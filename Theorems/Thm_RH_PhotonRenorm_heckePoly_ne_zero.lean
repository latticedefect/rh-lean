-- GENERATED from openai-math/lean/OAI/Bridge/PhotonRenorm.lean @ d95f025cd
-- (intake copy intake/raw/openai_bridge/lean/OAI/Bridge/PhotonRenorm.lean, byte-identical to the source at that commit)
-- statement stub of OAI.Bridge.PhotonRenorm.heckePoly_ne_zero as RH.PhotonRenorm.heckePoly_ne_zero (proof cut at `:=`, `by sorry`); `@[blueprint "thm:photonrenorm-heckepoly-ne-zero"]` inserted.
-- Generator: scripts/pipeline/gen.py (source_kind oai); config scripts/pipeline/units/unit7.json (gen.py --units unit7).
-- Renaming: `OAI.Bridge.` -> `RH.` (wrapper `namespace OAI` -> `namespace RH`, `Bridge.` dropped), fields `ι` -> `iota`; Mathlib imports = the modules of the kept constants (filtered to 0df444a).
-- Module docstring, section comments and `#print axioms` lines dropped. Do not edit; regenerate.
import Architect
import P2M.Util
import Solutions.S_RH_PhotonRenorm_heckePoly_ne_zero
import Definitions.Def_RH_PhotonRenorm_HeckePoly
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.Order.Filter.Basic
import Mathlib.Topology.Defs.Filter

namespace RH

noncomputable section
open Filter Topology

namespace PhotonRenorm

/-- **Ramanujan local factors are zero-free on `Re s > ½`.** -/
@[blueprint "thm:photonrenorm-heckepoly-ne-zero"]
theorem heckePoly_ne_zero {a : ℝ} {p : ℕ} (hp : 1 < p) (ha : a ^ 2 ≤ 4 * p) {s : ℂ}
    (hs : 1 / 2 < s.re) : heckePoly a p s ≠ 0 := by p2m_exact_reverting @P2MW.S_RH_PhotonRenorm_heckePoly_ne_zero.solution

end PhotonRenorm

end

end RH
