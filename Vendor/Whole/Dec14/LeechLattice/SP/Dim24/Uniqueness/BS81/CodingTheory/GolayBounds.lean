-- PORT: from the math.inc Sphere-Packing-Lean corpus, thesis copy `intake/raw/thesis_rh/lean_rh_final/SpherePacking/Dim24/Uniqueness/BS81/CodingTheory/GolayBounds.lean`
-- (Lean v4.28.0 there, v4.33.1 / Mathlib 0df444a here). Tom, 2026-12-14: "copy it from sphere packing".
-- PORT: every `-- PORT:` line below marks a change from that file; nothing else differs.
-- PORT: `module` dropped (the tree's Vendor files are not on the module system)
import Mathlib.Data.ZMod.Basic  -- PORT: was `public import Mathlib.Data.ZMod.Basic`

namespace SPPort  -- PORT: every name of this file is under `SPPort` (no clash with Mathlib or the tree)

/-!
# Basic lemmas about `ZMod 2`

This file collects small facts about `ZMod 2` that are reused throughout the BS81 coding-theory
layer.
-/
namespace SpherePacking.Dim24.Uniqueness.BS81.CodingTheory.GolayBounds

/-- Every element of `ZMod 2` is either `0` or `1`. -/
lemma zmod2_eq_zero_or_eq_one (a : ZMod 2) : a = 0 ∨ a = 1 := by  -- PORT: dropped `public` (module visibility)
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 (Nat.lt_succ_iff.1 (ZMod.val_lt a)) with h | h
  · left; simpa [h] using (ZMod.natCast_zmod_val a).symm
  · right; simpa [h] using (ZMod.natCast_zmod_val a).symm

/-- A nonzero element of `ZMod 2` must be `1`. -/
lemma zmod2_eq_one_of_ne_zero (a : ZMod 2) (ha : a ≠ 0) : a = 1 :=  -- PORT: dropped `public` (module visibility)
  (zmod2_eq_zero_or_eq_one a).resolve_left ha

end SpherePacking.Dim24.Uniqueness.BS81.CodingTheory.GolayBounds

end SPPort  -- PORT: see the namespace line
