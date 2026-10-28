-- GENERATED from openai-math/lean/OAI/Bridge/WilsonPencil.lean @ d95f025cd
-- (intake copy intake/raw/openai_bridge/lean/OAI/Bridge/WilsonPencil.lean, byte-identical to the source at that commit)
-- Def bundle Def_RH_WilsonPencil_Pencil: pencil, T, M. Recorded extra import(s) (config `extra_imports`): ['Mathlib.LinearAlgebra.Matrix.Notation'].
-- Generator: scripts/pipeline/gen.py (source_kind oai); config scripts/pipeline/units/unit7.json (gen.py --units unit7).
-- Renaming: `OAI.Bridge.` -> `RH.` (wrapper `namespace OAI` -> `namespace RH`, `Bridge.` dropped), fields `ι` -> `iota`; Mathlib imports = the modules of the kept constants (filtered to 0df444a).
-- Module docstring, section comments and `#print axioms` lines dropped. Do not edit; regenerate.
import Mathlib.Algebra.Ring.Defs
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.FunLike.Equiv
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Logic.Equiv.Defs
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

/-- The Hecke pencil `p_λ(z) = 1 − λz + 2z²`. -/
def pencil (l z : ℂ) : ℂ := 1 - l * z + 2 * z ^ 2

/-- The companion transfer `T_λ`. -/
def T (l : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![l, -2; 1, 0]

/-- Its invariant metric `M_λ`. -/
def M (l : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![1, -l / 2; -l / 2, 2]

end WilsonPencil

end

end RH
