-- GENERATED from intake/raw/plans_2026-10-31/six/CMPoints.lean@0d333c7 (namespace RH.CMPoints) :: RH.CMPoints.fricke_pairing_eq_zero
-- (intake copy intake/raw/plans_2026-10-31/six/CMPoints.lean: the plan's code block verbatim; compiled at the pin as module Plans.Oct31.CMPoints = the
-- config preamble + the copy).
-- by skeleton subtraction (Stage 1/2 spans): the node's declaration verbatim with its proof, renamed `_root_.P2MW.S_RH_CMPoints_fricke_pairing_eq_zero.solution`;
-- 10 inline helper(s) kept `private` in their source namespaces: ['conj_eq_sq', 'one_add_add', 'sum_zmod3', 'swap_cases', 'val0', 'val1', 'val2', 'swap012', 'swap021', 'swap120'];
-- node dependencies imported as their Theorems/ stubs: []; bundles: [].
-- Generator: scripts/pipeline/gen.py (source_kind plan); config scripts/pipeline/units/unit15.json (gen.py --units unit15).
-- Renaming: references to node declarations -> their statement names;
-- imports = the rh-lean modules and the Mathlib modules (filtered to 0df444a) of the kept constants + tactic front doors.
-- Each source module in its own section; `#print axioms` lines dropped. Do not edit; regenerate.
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.GroupWithZero.Hom
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Basic
import Mathlib.Algebra.Star.Basic
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Finset.Range
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.FunLike.Equiv
import Mathlib.Data.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.Defs
import Mathlib.GroupTheory.Perm.Support
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.RingTheory.SimpleRing.Basic
import Mathlib.RingTheory.SimpleRing.Principal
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
`conj ω = ω²`, `1 + ω + ω² = 0`; the three swaps of `ZMod 3` by `decide`; the masses from `normSq_add/sub`, `|ω| = 1`
and the pairing. LSP-checked at the pin, pure trio. Intake (not built).
-/

namespace RH.CMPoints

private lemma conj_eq_sq {ω : ℂ} (hω : IsPrimitiveRoot ω 3) : (starRingEnd ℂ) ω = ω ^ 2 := by
  have h3 : ω ^ 3 = 1 := hω.pow_eq_one
  have hn : ‖ω‖ = 1 := hω.norm'_eq_one (by norm_num)
  have h1 : (starRingEnd ℂ) ω * ω = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hn]; norm_num
  calc (starRingEnd ℂ) ω = (starRingEnd ℂ) ω * ω ^ 3 := by rw [h3, mul_one]
    _ = ((starRingEnd ℂ) ω * ω) * ω ^ 2 := by ring
    _ = ω ^ 2 := by rw [h1, one_mul]

private lemma one_add_add {ω : ℂ} (hω : IsPrimitiveRoot ω 3) : 1 + ω + ω ^ 2 = 0 := by
  have := hω.geom_sum_eq_zero (by norm_num : 1 < 3)
  simpa [Finset.sum_range_succ] using this

private lemma sum_zmod3 {M : Type*} [AddCommMonoid M] (f : ZMod 3 → M) : ∑ k, f k = f 0 + f 1 + f 2 :=
  Fin.sum_univ_three f

private lemma swap_cases {σ : Equiv.Perm (ZMod 3)} (hσ : σ.IsSwap) :
    σ = Equiv.swap 0 1 ∨ σ = Equiv.swap 0 2 ∨ σ = Equiv.swap 1 2 := by
  obtain ⟨a, b, hab, rfl⟩ := hσ
  revert a b; decide

private lemma val0 : (0 : ZMod 3).val = 0 := rfl
private lemma val1 : (1 : ZMod 3).val = 1 := rfl
private lemma val2 : (2 : ZMod 3).val = 2 := rfl
private lemma swap012 : Equiv.swap (0 : ZMod 3) 1 2 = 2 := by decide
private lemma swap021 : Equiv.swap (0 : ZMod 3) 2 1 = 1 := by decide
private lemma swap120 : Equiv.swap (1 : ZMod 3) 2 0 = 0 := by decide

theorem _root_.P2MW.S_RH_CMPoints_fricke_pairing_eq_zero.solution {ω : ℂ} (hω : IsPrimitiveRoot ω 3) {σ : Equiv.Perm (ZMod 3)} (hσ : σ.IsSwap) :
    ∑ k : ZMod 3, (starRingEnd ℂ) (ω ^ k.val) * ω ^ (σ k).val = 0 := by
  have hc := conj_eq_sq hω
  have h3 : ω ^ 3 = 1 := hω.pow_eq_one
  have hs := one_add_add hω
  rw [sum_zmod3]
  rcases swap_cases hσ with rfl | rfl | rfl
  · simp only [map_pow, hc, Equiv.swap_apply_left, Equiv.swap_apply_right, swap012, val0, val1, val2]
    linear_combination hs + (ω ^ 3 + 1) * h3
  · simp only [map_pow, hc, Equiv.swap_apply_left, Equiv.swap_apply_right, swap021, val0, val1, val2]
    linear_combination ω ^ 2 * hs
  · simp only [map_pow, hc, Equiv.swap_apply_left, Equiv.swap_apply_right, swap120, val0, val1, val2]
    linear_combination hs + (ω + ω ^ 2) * h3

end RH.CMPoints

end
