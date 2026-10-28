-- GENERATED from openai-math/lean/OAI/Bridge/PhotonRenorm.lean @ d95f025cd :: OAI.Bridge.PhotonRenorm.photonPoly_eq
-- (intake copy intake/raw/openai_bridge/lean/OAI/Bridge/PhotonRenorm.lean, byte-identical to the source at that commit)
-- by skeleton subtraction (Stage 1/2 spans): the node's declaration verbatim with its proof, renamed; the node is `_root_.P2MW.S_RH_PhotonRenorm_photonPoly_eq.solution`;
-- node dependencies imported as their Theorems/ stubs: [].
-- Generator: scripts/pipeline/gen.py (source_kind oai); config scripts/pipeline/units/unit7.json (gen.py --units unit7).
-- Renaming: `OAI.Bridge.` -> `RH.` (wrapper `namespace OAI` -> `namespace RH`, `Bridge.` dropped), fields `ι` -> `iota`; Mathlib imports = the modules of the kept constants (filtered to 0df444a).
-- Module docstring, section comments and `#print axioms` lines dropped. Do not edit; regenerate.
import Definitions.Def_RH_PhotonRenorm_HeckePoly
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic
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
open Filter Topology

namespace PhotonRenorm

/-- It factors as `(1 − ℓ^{−s})(1 − ℓ·ℓ^{−s})`: the Euler factor of `1/(ζ(s) ζ(s − 1))`. -/
theorem _root_.P2MW.S_RH_PhotonRenorm_photonPoly_eq.solution (p : ℕ) (s : ℂ) :
    photonPoly p s = (1 - (p : ℂ) ^ (-s)) * (1 - (p : ℂ) * (p : ℂ) ^ (-s)) := by
  simp only [photonPoly, heckePoly]; push_cast; ring

end PhotonRenorm

end

end RH
