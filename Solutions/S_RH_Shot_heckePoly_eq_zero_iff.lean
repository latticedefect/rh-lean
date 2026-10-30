-- GENERATED from dag/plans/2026-10-29_closing_shot.md@99066a1 §2b :: RH.Shot.heckePoly_eq_zero_iff
-- (intake copy intake/raw/plans_2026-10-29/closing_shot/S02b_Pencil.lean: the plan's code block verbatim; compiled at the pin as module Plans.ClosingShot.S02b_Pencil = the
-- config preamble + the copy).
-- by skeleton subtraction (Stage 1/2 spans): the node's declaration verbatim with its proof, renamed `_root_.P2MW.S_RH_Shot_heckePoly_eq_zero_iff.solution`;
-- 0 inline helper(s) kept `private` in their source namespaces: [];
-- node dependencies imported as their Theorems/ stubs: []; bundles: [].
-- Generator: scripts/pipeline/gen.py (source_kind plan); config scripts/pipeline/units/unit9.json (gen.py --units unit9).
-- Renaming: namespace `RH.ShotScratch` -> `RH.Shot`; references to node declarations -> their statement names;
-- imports = the rh-lean modules and the Mathlib modules (filtered to 0df444a) of the kept constants + tactic front doors.
-- Each source module in its own section; `#print axioms` lines dropped. Do not edit; regenerate.
import Definitions.Def_RH_PhotonRenorm_HeckePoly
import Mathlib.Algebra.CharZero.Defs
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.GroupWithZero.Basic
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.GroupWithZero.NeZero
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Algebra.NeZero
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic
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

open Real

namespace RH.Shot

theorem _root_.P2MW.S_RH_Shot_heckePoly_eq_zero_iff.solution (a : ℝ) (p : ℕ) (hp : 0 < p) (s : ℂ) :
    RH.PhotonRenorm.heckePoly a p s = 0 ↔ (p : ℂ) ^ s + (p : ℂ) ^ (1 - s) = a := by
  have hp' : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  have hps : (p : ℂ) ^ s ≠ 0 := by simp [hp']
  have hinv : (p : ℂ) ^ (-s) = ((p : ℂ) ^ s)⁻¹ := Complex.cpow_neg _ _
  have h1s : (p : ℂ) ^ (1 - s) = (p : ℂ) * ((p : ℂ) ^ s)⁻¹ := by
    rw [sub_eq_add_neg, Complex.cpow_add _ _ hp', Complex.cpow_one, Complex.cpow_neg]
  unfold RH.PhotonRenorm.heckePoly
  rw [hinv, h1s]
  constructor
  · intro h
    have := congrArg (· * (p : ℂ) ^ s) h
    simp only [zero_mul] at this
    field_simp at this ⊢
    linear_combination this
  · intro h
    rw [← h]
    field_simp
    ring

end RH.Shot

end
