-- GENERATED from dag/plans/2026-10-29_closing_shot.md@99066a1 §8 :: RH.Shot.real_of_pairing_nonneg
-- (intake copy intake/raw/plans_2026-10-29/closing_shot/S08_WeilForms.lean: the plan's code block verbatim; compiled at the pin as module Plans.ClosingShot.S08_WeilForms = the
-- config preamble + the copy).
-- by skeleton subtraction (Stage 1/2 spans): the node's declaration verbatim with its proof, renamed `_root_.P2MW.S_RH_Shot_real_of_pairing_nonneg.solution`;
-- 1 inline helper(s) kept `private` in their source namespaces: ['pairing'];
-- node dependencies imported as their Theorems/ stubs: []; bundles: [].
-- Generator: scripts/pipeline/gen.py (source_kind plan); config scripts/pipeline/units/unit9.json (gen.py --units unit9).
-- Renaming: namespace `RH.ShotScratch` -> `RH.Shot`; references to node declarations -> their statement names;
-- imports = the rh-lean modules and the Mathlib modules (filtered to 0df444a) of the kept constants + tactic front doors.
-- Each source module in its own section; `#print axioms` lines dropped. Do not edit; regenerate.
import Mathlib.Algebra.Algebra.Defs
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.GroupWithZero.Hom
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Algebra.Order.Group.Unbundled.Basic
import Mathlib.Algebra.Order.Monoid.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Algebra.Ring.Nat
import Mathlib.Algebra.Star.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.NNRat.Defs
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Rat.Init
import Mathlib.Data.Real.Basic
import Mathlib.GroupTheory.GroupAction.Hom
import Mathlib.Order.Defs.PartialOrder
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

open ComplexConjugate

namespace RH.Shot

private noncomputable def pairing {n : ℕ} (σ : Fin n → Fin n) (a : Fin n → ℂ) : ℂ :=
  ∑ j, a j * conj (a (σ j))

/-- **Weil's criterion, finite core.** If `σ` is an involution pairing `γ_j` with `conj γ_j`, and the pairing form has
nonnegative real part for every coefficient vector, then every `γ_j` is real (every zero `½ + iγ_j` is on the line). -/
theorem _root_.P2MW.S_RH_Shot_real_of_pairing_nonneg.solution {n : ℕ} (γ : Fin n → ℂ) (σ : Fin n → Fin n)
    (hσ : ∀ j, γ (σ j) = conj (γ j)) (hinv : ∀ j, σ (σ j) = j)
    (hpos : ∀ a : Fin n → ℂ, 0 ≤ (pairing σ a).re) (j : Fin n) : (γ j).im = 0 := by
  by_contra hne
  have hσj : σ j ≠ j := by
    intro h; apply hne
    have := hσ j; rw [h] at this
    have := congrArg Complex.im this; simp at this; linarith
  set a : Fin n → ℂ := fun k => if k = j then 1 else if k = σ j then -1 else 0 with ha
  have hval : pairing σ a = -2 := by
    unfold pairing
    rw [Fintype.sum_eq_add j (σ j) (Ne.symm hσj) (fun k hk => by simp [ha, hk.1, hk.2])]
    simp [ha, hinv, hσj, Ne.symm hσj]
    norm_num
  have := hpos a; rw [hval] at this; norm_num at this

end RH.Shot

end
