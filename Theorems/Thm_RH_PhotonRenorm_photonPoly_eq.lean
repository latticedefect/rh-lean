-- GENERATED from openai-math/lean/OAI/Bridge/PhotonRenorm.lean @ d95f025cd
-- (intake copy intake/raw/openai_bridge/lean/OAI/Bridge/PhotonRenorm.lean, byte-identical to the source at that commit)
-- statement stub of OAI.Bridge.PhotonRenorm.photonPoly_eq as RH.PhotonRenorm.photonPoly_eq (proof cut at `:=`, `by sorry`); `@[blueprint "thm:photonrenorm-photonpoly-eq"]` inserted.
-- Generator: scripts/pipeline/gen.py (source_kind oai); config scripts/pipeline/units/unit7.json (gen.py --units unit7).
-- Renaming: `OAI.Bridge.` -> `RH.` (wrapper `namespace OAI` -> `namespace RH`, `Bridge.` dropped), fields `ι` -> `iota`; Mathlib imports = the modules of the kept constants (filtered to 0df444a).
-- Module docstring, section comments and `#print axioms` lines dropped. Do not edit; regenerate.
import Architect
import P2M.Util
import Solutions.S_RH_PhotonRenorm_photonPoly_eq
import Definitions.Def_RH_PhotonRenorm_HeckePoly
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Data.Complex.Basic
import Mathlib.Order.Filter.Basic
import Mathlib.Topology.Defs.Filter

namespace RH

noncomputable section
open Filter Topology

namespace PhotonRenorm

/-- It factors as `(1 − ℓ^{−s})(1 − ℓ·ℓ^{−s})`: the Euler factor of `1/(ζ(s) ζ(s − 1))`. -/
@[blueprint "thm:photonrenorm-photonpoly-eq"]
theorem photonPoly_eq (p : ℕ) (s : ℂ) :
    photonPoly p s = (1 - (p : ℂ) ^ (-s)) * (1 - (p : ℂ) * (p : ℂ) ^ (-s)) := by p2m_exact_reverting @P2MW.S_RH_PhotonRenorm_photonPoly_eq.solution

end PhotonRenorm

end

end RH
