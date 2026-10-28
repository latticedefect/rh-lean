-- GENERATED from openai-math/lean/OAI/Bridge/WilsonPencil.lean @ d95f025cd
-- (intake copy intake/raw/openai_bridge/lean/OAI/Bridge/WilsonPencil.lean, byte-identical to the source at that commit)
-- statement stub of OAI.Bridge.WilsonPencil.kernel_plus as RH.WilsonPencil.kernel_plus (proof cut at `:=`, `by sorry`); `@[blueprint "thm:wilsonpencil-kernel-plus"]` inserted.
-- Generator: scripts/pipeline/gen.py (source_kind oai); config scripts/pipeline/units/unit7.json (gen.py --units unit7).
-- Renaming: `OAI.Bridge.` -> `RH.` (wrapper `namespace OAI` -> `namespace RH`, `Bridge.` dropped), fields `ι` -> `iota`; Mathlib imports = the modules of the kept constants (filtered to 0df444a).
-- Module docstring, section comments and `#print axioms` lines dropped. Do not edit; regenerate.
import Architect
import P2M.Util
import Solutions.S_RH_WilsonPencil_kernel_plus
import Definitions.Def_RH_WilsonPencil_Pencil
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init

namespace RH

noncomputable section
open Complex

namespace WilsonPencil

/-- `K₊(z) = −z p_λ(z⁻¹)`. -/
@[blueprint "thm:wilsonpencil-kernel-plus"]
theorem kernel_plus (μ z : ℂ) (hz : z ≠ 0) : μ + 3 - z - 2 * z⁻¹ = -z * pencil (3 + μ) z⁻¹ := by p2m_exact_reverting @P2MW.S_RH_WilsonPencil_kernel_plus.solution

end WilsonPencil

end

end RH
