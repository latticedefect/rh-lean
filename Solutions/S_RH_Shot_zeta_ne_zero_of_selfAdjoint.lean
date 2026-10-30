-- GENERATED from dag/plans/2026-10-29_closing_shot.md@99066a1 §2a :: RH.Shot.zeta_ne_zero_of_selfAdjoint
-- (intake copy intake/raw/plans_2026-10-29/closing_shot/S02a_Closing.lean: the plan's code block verbatim; compiled at the pin as module Plans.ClosingShot.S02a_Closing = the
-- config preamble + the copy).
-- by skeleton subtraction (Stage 1/2 spans): the node's declaration verbatim with its proof, renamed `_root_.P2MW.S_RH_Shot_zeta_ne_zero_of_selfAdjoint.solution`;
-- 0 inline helper(s) kept `private` in their source namespaces: [];
-- node dependencies imported as their Theorems/ stubs: ['RH_Shot_riemannZeta_ne_zero_of_real', 'RH_Shot_zeta_ne_zero_of_selfAdjoint_of_noRealZero']; bundles: [].
-- Generator: scripts/pipeline/gen.py (source_kind plan); config scripts/pipeline/units/unit9.json (gen.py --units unit9).
-- Renaming: namespace `RH.ShotScratch` -> `RH.Shot`; references to node declarations -> their statement names;
-- imports = the rh-lean modules and the Mathlib modules (filtered to 0df444a) of the kept constants + tactic front doors.
-- Each source module in its own section; `#print axioms` lines dropped. Do not edit; regenerate.
import Theorems.Thm_RH_Shot_riemannZeta_ne_zero_of_real
import Theorems.Thm_RH_Shot_zeta_ne_zero_of_selfAdjoint_of_noRealZero
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.GroupWithZero.Basic
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Nat
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Defs
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.NumberTheory.LSeries.HurwitzZeta
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Order.Defs.LinearOrder
import Mathlib.Order.Defs.PartialOrder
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

/-- **The shot.** The root's open leaf from one input: every zero of `ζ` right of the line has a real
self-adjoint eigenvalue `ρ(1 − ρ)`. The exceptional (real) zeros are excluded unconditionally. -/
theorem _root_.P2MW.S_RH_Shot_zeta_ne_zero_of_selfAdjoint.solution
    (hsa : ∀ s : ℂ, riemannZeta s = 0 → 1 / 2 < s.re → (s * (1 - s)).im = 0)
    (s : ℂ) (hs : 1 / 2 < s.re) : riemannZeta s ≠ 0 :=
  RH.Shot.zeta_ne_zero_of_selfAdjoint_of_noRealZero hsa
    (fun σ h0 h1 => RH.Shot.riemannZeta_ne_zero_of_real σ (by linarith) h1) s hs

end RH.Shot

end
