-- GENERATED from dag/plans/2026-10-29_closing_shot.md@99066a1 §2a :: RH.Shot.mul_one_sub_im_eq_zero_iff
-- (intake copy intake/raw/plans_2026-10-29/closing_shot/S02a_Closing.lean: the plan's code block verbatim; compiled at the pin as module Plans.ClosingShot.S02a_Closing = the
-- config preamble + the copy).
-- by skeleton subtraction (Stage 1/2 spans): the node's declaration verbatim with its proof, renamed `_root_.P2MW.S_RH_Shot_mul_one_sub_im_eq_zero_iff.solution`;
-- 0 inline helper(s) kept `private` in their source namespaces: [];
-- node dependencies imported as their Theorems/ stubs: []; bundles: [].
-- Generator: scripts/pipeline/gen.py (source_kind plan); config scripts/pipeline/units/unit9.json (gen.py --units unit9).
-- Renaming: namespace `RH.ShotScratch` -> `RH.Shot`; references to node declarations -> their statement names;
-- imports = the rh-lean modules and the Mathlib modules (filtered to 0df444a) of the kept constants + tactic front doors.
-- Each source module in its own section; `#print axioms` lines dropped. Do not edit; regenerate.
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.GroupWithZero.Basic
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Defs
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.NumberTheory.LSeries.HurwitzZeta
import Mathlib.Order.Lattice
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

open Complex HurwitzZeta MeasureTheory Set Real

namespace RH.Shot

theorem _root_.P2MW.S_RH_Shot_mul_one_sub_im_eq_zero_iff.solution (s : ℂ) : (s * (1 - s)).im = 0 ↔ s.re = 1 / 2 ∨ s.im = 0 := by
  have : (s * (1 - s)).im = s.im * (1 - 2 * s.re) := by
    simp [Complex.mul_im, Complex.sub_re, Complex.sub_im]; ring
  rw [this, mul_eq_zero]
  constructor
  · rintro (h | h)
    · right; exact h
    · left; linarith
  · rintro (h | h)
    · right; rw [h]; norm_num
    · left; exact h

end RH.Shot

end
