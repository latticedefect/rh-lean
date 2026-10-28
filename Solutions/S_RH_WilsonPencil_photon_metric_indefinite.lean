-- GENERATED from openai-math/lean/OAI/Bridge/WilsonPencil.lean @ d95f025cd :: OAI.Bridge.WilsonPencil.photon_metric_indefinite
-- (intake copy intake/raw/openai_bridge/lean/OAI/Bridge/WilsonPencil.lean, byte-identical to the source at that commit)
-- by skeleton subtraction (Stage 1/2 spans): the node's declaration verbatim with its proof, renamed; the node is `_root_.P2MW.S_RH_WilsonPencil_photon_metric_indefinite.solution`;
-- node dependencies imported as their Theorems/ stubs: ['RH_WilsonPencil_det_metric'].
-- Generator: scripts/pipeline/gen.py (source_kind oai); config scripts/pipeline/units/unit7.json (gen.py --units unit7).
-- Renaming: `OAI.Bridge.` -> `RH.` (wrapper `namespace OAI` -> `namespace RH`, `Bridge.` dropped), fields `ι` -> `iota`; Mathlib imports = the modules of the kept constants (filtered to 0df444a).
-- Module docstring, section comments and `#print axioms` lines dropped. Do not edit; regenerate.
import Definitions.Def_RH_WilsonPencil_Pencil
import Theorems.Thm_RH_WilsonPencil_det_metric
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.GroupWithZero.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Nat
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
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

/-- **The photon is the indefinite direction:** `det M₃ = −1/4`. -/
theorem _root_.P2MW.S_RH_WilsonPencil_photon_metric_indefinite.solution : (M 3).det = -1 / 4 ∧ (M 3).det < 0 := by
  rw [det_metric]; constructor <;> norm_num

end WilsonPencil

end

end RH
