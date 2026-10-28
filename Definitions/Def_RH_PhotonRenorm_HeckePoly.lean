-- GENERATED from openai-math/lean/OAI/Bridge/PhotonRenorm.lean @ d95f025cd
-- (intake copy intake/raw/openai_bridge/lean/OAI/Bridge/PhotonRenorm.lean, byte-identical to the source at that commit)
-- Def bundle Def_RH_PhotonRenorm_HeckePoly: heckePoly, photonPoly.
-- Generator: scripts/pipeline/gen.py (source_kind oai); config scripts/pipeline/units/unit7.json (gen.py --units unit7).
-- Renaming: `OAI.Bridge.` -> `RH.` (wrapper `namespace OAI` -> `namespace RH`, `Bridge.` dropped), fields `ι` -> `iota`; Mathlib imports = the modules of the kept constants (filtered to 0df444a).
-- Module docstring, section comments and `#print axioms` lines dropped. Do not edit; regenerate.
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

/-- The local Hecke polynomial `1 − a p^{−s} + p (p^{−s})²`. -/
def heckePoly (a : ℝ) (p : ℕ) (s : ℂ) : ℂ :=
  1 - (a : ℂ) * (p : ℂ) ^ (-s) + (p : ℂ) * ((p : ℂ) ^ (-s)) ^ 2

/-- The Eisenstein photon's local polynomial `1 − (ℓ+1) ℓ^{−s} + ℓ ℓ^{−2s}`. -/
def photonPoly (p : ℕ) (s : ℂ) : ℂ := heckePoly ((p : ℝ) + 1) p s

end PhotonRenorm

end

end RH
