-- GENERATED from dag/plans/2026-10-29_golden_closure.md@984198a §2 :: RH.Golden.goldenRH_iff
-- (intake copy intake/raw/plans_2026-10-29/golden_closure/S2_Golden.lean: the plan's code block verbatim; compiled at the pin as module Plans.GoldenClosure.S2_Golden = the
-- config preamble + the copy).
-- by skeleton subtraction (Stage 1/2 spans): the node's declaration verbatim with its proof, renamed `_root_.P2MW.S_RH_Golden_goldenRH_iff.solution`;
-- 0 inline helper(s) kept `private` in their source namespaces: [];
-- node dependencies imported as their Theorems/ stubs: ['RH_Golden_zeta_ne_zero_of_goldenRH']; bundles: ['Def_RH_Golden_Chi5'].
-- Generator: scripts/pipeline/gen.py (source_kind plan); config scripts/pipeline/units/unit9.json (gen.py --units unit9).
-- Renaming: namespace `RH.ShotScratch` -> `RH.Shot`; references to node declarations -> their statement names;
-- imports = the rh-lean modules and the Mathlib modules (filtered to 0df444a) of the kept constants + tactic front doors.
-- Each source module in its own section; `#print axioms` lines dropped. Do not edit; regenerate.
import Definitions.Def_RH_Golden_Chi5
import Theorems.Thm_RH_Golden_zeta_ne_zero_of_goldenRH
import Mathlib.Algebra.GroupWithZero.Basic
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic
import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.NumberTheory.LSeries.RiemannZeta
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

theorem _root_.P2MW.S_RH_Golden_goldenRH_iff.solution : GoldenRH ↔ (∀ s : ℂ, 1 / 2 < s.re → riemannZeta s ≠ 0) ∧
    (∀ s : ℂ, 1 / 2 < s.re → DirichletCharacter.LFunction chi5 s ≠ 0) :=
  ⟨fun h => ⟨RH.Golden.zeta_ne_zero_of_goldenRH h, fun s hs => right_ne_zero_of_mul (h s hs)⟩,
   fun ⟨h1, h2⟩ s hs => mul_ne_zero (h1 s hs) (h2 s hs)⟩

end RH.Golden

end
