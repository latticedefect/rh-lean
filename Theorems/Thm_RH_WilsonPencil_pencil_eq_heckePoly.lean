-- GENERATED from openai-math/lean/OAI/Bridge/WilsonPencil.lean @ d95f025cd
-- (intake copy intake/raw/openai_bridge/lean/OAI/Bridge/WilsonPencil.lean, byte-identical to the source at that commit)
-- statement stub of OAI.Bridge.WilsonPencil.pencil_eq_heckePoly as RH.WilsonPencil.pencil_eq_heckePoly (proof cut at `:=`, `by sorry`); `@[blueprint "thm:wilsonpencil-pencil-eq-heckepoly"]` inserted.
-- Generator: scripts/pipeline/gen.py (source_kind oai); config scripts/pipeline/units/unit7.json (gen.py --units unit7).
-- Renaming: `OAI.Bridge.` -> `RH.` (wrapper `namespace OAI` -> `namespace RH`, `Bridge.` dropped), fields `ι` -> `iota`; Mathlib imports = the modules of the kept constants (filtered to 0df444a).
-- Module docstring, section comments and `#print axioms` lines dropped. Do not edit; regenerate.
import Architect
import P2M.Util
import Solutions.S_RH_WilsonPencil_pencil_eq_heckePoly
import Definitions.Def_RH_PhotonRenorm_HeckePoly
import Definitions.Def_RH_WilsonPencil_Pencil
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic

namespace RH

noncomputable section
open Complex

namespace WilsonPencil
open PhotonRenorm

/-- At `z = 2^{−s}` the pencil is the Bridge's site polynomial at 2. -/
@[blueprint "thm:wilsonpencil-pencil-eq-heckepoly"]
theorem pencil_eq_heckePoly (l : ℝ) (s : ℂ) : pencil l ((2 : ℂ) ^ (-s)) = heckePoly l 2 s := by p2m_exact_reverting @P2MW.S_RH_WilsonPencil_pencil_eq_heckePoly.solution

end WilsonPencil

end

end RH
