-- GENERATED from intake/raw/plans_2026-10-31/six/CMPoints.lean@0d333c7 (namespace RH.CMPoints) :: RH.CMPoints.fricke_mass_eq_half
-- (intake copy intake/raw/plans_2026-10-31/six/CMPoints.lean: the plan's code block verbatim; compiled at the pin as module Plans.Oct31.CMPoints = the
-- config preamble + the copy).
-- by skeleton subtraction (Stage 1/2 spans): the node's declaration verbatim with its proof, renamed `_root_.P2MW.S_RH_CMPoints_fricke_mass_eq_half.solution`;
-- 0 inline helper(s) kept `private` in their source namespaces: [];
-- node dependencies imported as their Theorems/ stubs: ['RH_CMPoints_fricke_pairing_eq_zero']; bundles: [].
-- Generator: scripts/pipeline/gen.py (source_kind plan); config scripts/pipeline/units/unit15.json (gen.py --units unit15).
-- Renaming: references to node declarations -> their statement names;
-- imports = the rh-lean modules and the Mathlib modules (filtered to 0df444a) of the kept constants + tactic front doors.
-- Each source module in its own section; `#print axioms` lines dropped. Do not edit; regenerate.
import Theorems.Thm_RH_CMPoints_fricke_pairing_eq_zero
import Mathlib.Algebra.Algebra.Defs
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.GroupWithZero.Basic
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.GroupWithZero.Hom
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Algebra.Star.Basic
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Complex.BigOperators
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.FunLike.Equiv
import Mathlib.Data.NNRat.Defs
import Mathlib.Data.Rat.Init
import Mathlib.Data.Real.Basic
import Mathlib.Data.SetLike.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.Defs
import Mathlib.GroupTheory.GroupAction.Hom
import Mathlib.GroupTheory.Perm.Support
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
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

theorem _root_.P2MW.S_RH_CMPoints_fricke_mass_eq_half.solution {ω : ℂ} (hω : IsPrimitiveRoot ω 3) {σ : Equiv.Perm (ZMod 3)} (hσ : σ.IsSwap) :
    ∑ k : ZMod 3, ‖(ω ^ k.val + ω ^ (σ k).val) / 2‖ ^ 2 = 3 / 2 ∧
      ∑ k : ZMod 3, ‖(ω ^ k.val - ω ^ (σ k).val) / 2‖ ^ 2 = 3 / 2 := by
  have hn : ‖ω‖ = 1 := hω.norm'_eq_one (by norm_num)
  have hp := RH.CMPoints.fricke_pairing_eq_zero hω hσ
  have hq : ∑ k : ZMod 3, (ω ^ k.val * (starRingEnd ℂ) (ω ^ (σ k).val)).re = 0 := by
    have : ∑ k : ZMod 3, ω ^ k.val * (starRingEnd ℂ) (ω ^ (σ k).val)
        = (starRingEnd ℂ) (∑ k : ZMod 3, (starRingEnd ℂ) (ω ^ k.val) * ω ^ (σ k).val) := by
      simp [map_sum]
    rw [← Complex.re_sum, this, hp, map_zero, Complex.zero_re]
  have hu : ∀ n : ℕ, Complex.normSq (ω ^ n) = 1 := by
    intro n; rw [Complex.normSq_eq_norm_sq, norm_pow, hn]; simp
  have h4 : Complex.normSq 2 = 4 := by rw [Complex.normSq_ofNat]; norm_num
  constructor
  · calc ∑ k : ZMod 3, ‖(ω ^ k.val + ω ^ (σ k).val) / 2‖ ^ 2
        = ∑ k : ZMod 3, (1 / 2 + (ω ^ k.val * (starRingEnd ℂ) (ω ^ (σ k).val)).re / 2) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_div, Complex.normSq_add, hu, hu, h4]; ring
      _ = 3 / 2 := by
          rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_div, hq]; simp
  · calc ∑ k : ZMod 3, ‖(ω ^ k.val - ω ^ (σ k).val) / 2‖ ^ 2
        = ∑ k : ZMod 3, (1 / 2 - (ω ^ k.val * (starRingEnd ℂ) (ω ^ (σ k).val)).re / 2) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_div, Complex.normSq_sub, hu, hu, h4]; ring
      _ = 3 / 2 := by
          rw [Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.sum_div, hq]; simp

end RH.CMPoints

end
