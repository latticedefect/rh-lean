-- GENERATED from openai-math/lean/OAI/Bridge/WilsonPencil.lean @ d95f025cd :: OAI.Bridge.WilsonPencil.kernel_minus
-- (intake copy intake/raw/openai_bridge/lean/OAI/Bridge/WilsonPencil.lean, byte-identical to the source at that commit)
-- by skeleton subtraction (Stage 1/2 spans): the node's declaration verbatim with its proof, renamed; the node is `_root_.P2MW.S_RH_WilsonPencil_kernel_minus.solution`;
-- node dependencies imported as their Theorems/ stubs: [].
-- Generator: scripts/pipeline/gen.py (source_kind oai); config scripts/pipeline/units/unit7.json (gen.py --units unit7).
-- Renaming: `OAI.Bridge.` -> `RH.` (wrapper `namespace OAI` -> `namespace RH`, `Bridge.` dropped), fields `ι` -> `iota`; Mathlib imports = the modules of the kept constants (filtered to 0df444a).
-- Module docstring, section comments and `#print axioms` lines dropped. Do not edit; regenerate.
import Definitions.Def_RH_WilsonPencil_Pencil
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.GroupWithZero.Basic
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.GroupWithZero.NeZero
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Algebra.NeZero
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Nat
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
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

/-- `K₋(z) = −z⁻¹ p_λ(z)`, `λ = 3 + μ`. -/
theorem _root_.P2MW.S_RH_WilsonPencil_kernel_minus.solution (μ z : ℂ) (hz : z ≠ 0) : μ + 3 - 2 * z - z⁻¹ = -z⁻¹ * pencil (3 + μ) z := by
  unfold pencil; field_simp; ring

end WilsonPencil

end

end RH
