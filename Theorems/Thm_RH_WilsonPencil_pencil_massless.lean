-- GENERATED from openai-math/lean/OAI/Bridge/WilsonPencil.lean @ d95f025cd
-- (intake copy intake/raw/openai_bridge/lean/OAI/Bridge/WilsonPencil.lean, byte-identical to the source at that commit)
-- statement stub of OAI.Bridge.WilsonPencil.pencil_massless as RH.WilsonPencil.pencil_massless (proof cut at `:=`, `by sorry`); `@[blueprint "thm:wilsonpencil-pencil-massless"]` inserted.
-- Generator: scripts/pipeline/gen.py (source_kind oai); config scripts/pipeline/units/unit7.json (gen.py --units unit7).
-- Renaming: `OAI.Bridge.` -> `RH.` (wrapper `namespace OAI` -> `namespace RH`, `Bridge.` dropped), fields `ι` -> `iota`; Mathlib imports = the modules of the kept constants (filtered to 0df444a).
-- Module docstring, section comments and `#print axioms` lines dropped. Do not edit; regenerate.
import Architect
import P2M.Util
import Solutions.S_RH_WilsonPencil_pencil_massless
import Definitions.Def_RH_WilsonPencil_Pencil
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Data.Complex.Basic

namespace RH

noncomputable section
open Complex

namespace WilsonPencil

/-- At zero mass the pencil is the photon factor at 2. -/
@[blueprint "thm:wilsonpencil-pencil-massless"]
theorem pencil_massless (s : ℂ) :
    pencil 3 ((2 : ℂ) ^ (-s)) = (1 - (2 : ℂ) ^ (-s)) * (1 - 2 * (2 : ℂ) ^ (-s)) := by p2m_exact_reverting @P2MW.S_RH_WilsonPencil_pencil_massless.solution

end WilsonPencil

end

end RH
