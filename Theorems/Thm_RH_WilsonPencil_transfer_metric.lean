-- GENERATED from openai-math/lean/OAI/Bridge/WilsonPencil.lean @ d95f025cd
-- (intake copy intake/raw/openai_bridge/lean/OAI/Bridge/WilsonPencil.lean, byte-identical to the source at that commit)
-- statement stub of OAI.Bridge.WilsonPencil.transfer_metric as RH.WilsonPencil.transfer_metric (proof cut at `:=`, `by sorry`); `@[blueprint "thm:wilsonpencil-transfer-metric"]` inserted.
-- Generator: scripts/pipeline/gen.py (source_kind oai); config scripts/pipeline/units/unit7.json (gen.py --units unit7).
-- Renaming: `OAI.Bridge.` -> `RH.` (wrapper `namespace OAI` -> `namespace RH`, `Bridge.` dropped), fields `ι` -> `iota`; Mathlib imports = the modules of the kept constants (filtered to 0df444a).
-- Module docstring, section comments and `#print axioms` lines dropped. Do not edit; regenerate.
import Architect
import P2M.Util
import Solutions.S_RH_WilsonPencil_transfer_metric
import Definitions.Def_RH_WilsonPencil_Pencil
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Defs

namespace RH

noncomputable section
open Complex

namespace WilsonPencil

/-- **`T_λᵀ M_λ T_λ = 2 M_λ`.** -/
@[blueprint "thm:wilsonpencil-transfer-metric"]
theorem transfer_metric (l : ℝ) : (T l).transpose * M l * T l = (2 : ℝ) • M l := by p2m_exact_reverting @P2MW.S_RH_WilsonPencil_transfer_metric.solution

end WilsonPencil

end

end RH
