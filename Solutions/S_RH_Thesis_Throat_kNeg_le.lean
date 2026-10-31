-- GENERATED from intake/raw/plans_2026-10-31/throat/ThroatGram.lean@9f5eb57 (namespace RH.Thesis.Throat) :: RH.Thesis.Throat.kNeg_le
-- (intake copy intake/raw/plans_2026-10-31/throat/ThroatGram.lean: the plan's code block verbatim; compiled at the pin as module Plans.Oct31.ThroatGram = the
-- config preamble + the copy).
-- by skeleton subtraction (Stage 1/2 spans): the node's declaration verbatim with its proof, renamed `_root_.P2MW.S_RH_Thesis_Throat_kNeg_le.solution`;
-- 0 inline helper(s) kept `private` in their source namespaces: [];
-- node dependencies imported as their Theorems/ stubs: []; bundles: ['Def_RH_Thesis_Throat'].
-- Generator: scripts/pipeline/gen.py (source_kind plan); config scripts/pipeline/units/unit14.json (gen.py --units unit14).
-- Renaming: references to node declarations -> their statement names;
-- imports = the rh-lean modules and the Mathlib modules (filtered to 0df444a) of the kept constants + tactic front doors.
-- Each source module in its own section; `#print axioms` lines dropped. Do not edit; regenerate.
import Definitions.Def_RH_Thesis_Throat
import Definitions.Def_RH_Thesis_WeilForm
import Theorems.Thm_RH_Thesis_Golden_archKernel_mono
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Nat
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.Order.Defs.LinearOrder
import Mathlib.Order.Defs.PartialOrder
import Mathlib.Order.Lattice
import Mathlib.Order.MinMax
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Convert
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Set
import Mathlib.Tactic.SimpRw

section

/-!

The archimedean form split into a positive throat square and a negative band (`arch_split`); the negative band confined
to low frequency (`kNeg_eq_zero_of_ge`) and bounded by the zero-frequency depth (`kNeg_le`, `negBand_le`); and the door:
positive side a squared norm, negative side (negative band + prime comb) at most the photon's square ⇒ the leaf
(`zeta_ne_zero_of_throat_gram`). LSP-checked at the pin, pure trio. Intake (not built).

K3 (the window form as a Gram matrix of level vectors with a throat component) is as hard as RH itself: the level sees ζ only through its Eisenstein (photon) vector, whose data are special values of ζ, never its zeros, so an identity built from level data alone that carried level positivity onto ζ's window form would prove RH from theorems already proved; the new input must come on the throat side or in the prime comb.
-/

open RH.Thesis MeasureTheory

namespace RH.Thesis.Throat

theorem _root_.P2MW.S_RH_Thesis_Throat_kNeg_le.solution {τ : ℝ} (hτ : 0 ≤ τ) : 0 ≤ kNeg τ ∧ kNeg τ ≤ max (-archKernel 0) 0 := by
  unfold kNeg
  refine ⟨le_max_right _ _, ?_⟩
  have := RH.Thesis.Golden.archKernel_mono le_rfl hτ
  apply max_le_max _ le_rfl
  linarith

end RH.Thesis.Throat

end
