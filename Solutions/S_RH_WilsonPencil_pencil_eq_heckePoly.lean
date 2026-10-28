-- GENERATED from openai-math/lean/OAI/Bridge/WilsonPencil.lean @ d95f025cd :: OAI.Bridge.WilsonPencil.pencil_eq_heckePoly
-- (intake copy intake/raw/openai_bridge/lean/OAI/Bridge/WilsonPencil.lean, byte-identical to the source at that commit)
-- by skeleton subtraction (Stage 1/2 spans): the node's declaration verbatim with its proof, renamed; the node is `_root_.P2MW.S_RH_WilsonPencil_pencil_eq_heckePoly.solution`;
-- node dependencies imported as their Theorems/ stubs: [].
-- Generator: scripts/pipeline/gen.py (source_kind oai); config scripts/pipeline/units/unit7.json (gen.py --units unit7).
-- Renaming: `OAI.Bridge.` -> `RH.` (wrapper `namespace OAI` -> `namespace RH`, `Bridge.` dropped), fields `ι` -> `iota`; Mathlib imports = the modules of the kept constants (filtered to 0df444a).
-- Module docstring, section comments and `#print axioms` lines dropped. Do not edit; regenerate.
import Definitions.Def_RH_PhotonRenorm_HeckePoly
import Definitions.Def_RH_WilsonPencil_Pencil
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace RH

noncomputable section
open Complex

namespace WilsonPencil
open PhotonRenorm

/-- At `z = 2^{−s}` the pencil is the Bridge's site polynomial at 2. -/
theorem _root_.P2MW.S_RH_WilsonPencil_pencil_eq_heckePoly.solution (l : ℝ) (s : ℂ) : pencil l ((2 : ℂ) ^ (-s)) = heckePoly l 2 s := by
  unfold pencil heckePoly; push_cast; ring

end WilsonPencil

end

end RH
