-- GENERATED from openai-math/lean/OAI/Bridge/WilsonPencil.lean @ d95f025cd :: OAI.Bridge.WilsonPencil.pencil_massless
-- (intake copy intake/raw/openai_bridge/lean/OAI/Bridge/WilsonPencil.lean, byte-identical to the source at that commit)
-- by skeleton subtraction (Stage 1/2 spans): the node's declaration verbatim with its proof, renamed; the node is `_root_.P2MW.S_RH_WilsonPencil_pencil_massless.solution`;
-- node dependencies imported as their Theorems/ stubs: [].
-- Generator: scripts/pipeline/gen.py (source_kind oai); config scripts/pipeline/units/unit7.json (gen.py --units unit7).
-- Renaming: `OAI.Bridge.` -> `RH.` (wrapper `namespace OAI` -> `namespace RH`, `Bridge.` dropped), fields `ι` -> `iota`; Mathlib imports = the modules of the kept constants (filtered to 0df444a).
-- Module docstring, section comments and `#print axioms` lines dropped. Do not edit; regenerate.
import Definitions.Def_RH_WilsonPencil_Pencil
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Data.Complex.Basic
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

/-- At zero mass the pencil is the photon factor at 2. -/
theorem _root_.P2MW.S_RH_WilsonPencil_pencil_massless.solution (s : ℂ) :
    pencil 3 ((2 : ℂ) ^ (-s)) = (1 - (2 : ℂ) ^ (-s)) * (1 - 2 * (2 : ℂ) ^ (-s)) := by
  unfold pencil; ring

end WilsonPencil

end

end RH
