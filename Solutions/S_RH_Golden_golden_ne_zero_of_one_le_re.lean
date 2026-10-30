-- GENERATED from dag/plans/2026-10-29_golden_closure.md@984198a §2 :: RH.Golden.golden_ne_zero_of_one_le_re
-- (intake copy intake/raw/plans_2026-10-29/golden_closure/S2_Golden.lean: the plan's code block verbatim; compiled at the pin as module Plans.GoldenClosure.S2_Golden = the
-- config preamble + the copy).
-- by skeleton subtraction (Stage 1/2 spans): the node's declaration verbatim with its proof, renamed `_root_.P2MW.S_RH_Golden_golden_ne_zero_of_one_le_re.solution`;
-- 0 inline helper(s) kept `private` in their source namespaces: [];
-- node dependencies imported as their Theorems/ stubs: ['RH_Golden_chi5_ne_one']; bundles: ['Def_RH_Golden_Chi5'].
-- Generator: scripts/pipeline/gen.py (source_kind plan); config scripts/pipeline/units/unit9.json (gen.py --units unit9).
-- Renaming: namespace `RH.ShotScratch` -> `RH.Shot`; references to node declarations -> their statement names;
-- imports = the rh-lean modules and the Mathlib modules (filtered to 0df444a) of the kept constants + tactic front doors.
-- Each source module in its own section; `#print axioms` lines dropped. Do not edit; regenerate.
import Definitions.Def_RH_Golden_Chi5
import Theorems.Thm_RH_Golden_chi5_ne_one
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.GroupWithZero.Basic
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.ZMod.Defs
import Mathlib.NumberTheory.DirichletCharacter.Basic
import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.NumberTheory.MulChar.Basic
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

namespace RH.Golden

theorem _root_.P2MW.S_RH_Golden_golden_ne_zero_of_one_le_re.solution (s : ℂ) (hs : 1 ≤ s.re) :
    riemannZeta s * DirichletCharacter.LFunction chi5 s ≠ 0 :=
  mul_ne_zero (riemannZeta_ne_zero_of_one_le_re hs)
    (DirichletCharacter.LFunction_ne_zero_of_one_le_re chi5 (Or.inl RH.Golden.chi5_ne_one) hs)
end RH.Golden

end
