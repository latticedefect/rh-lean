-- VENDORED from intake/raw/plans_2026-11-02/rh_curves/TriangleGroups.lean@a2aecd06 (whole file; commit a2aecd06, orders of the finite (2,3,n) quotient groups (kernel data)): the module laid out at Gate A as Plans.Nov02.TriangleGroups, minus the
-- declarations frozen in ['Def_RH_Triangle_TriangleGroups'], namespaces {'RH.Plans.RHCurves': 'RH.RHCurves', 'RH.Plans.Horn': 'RH.Horn', 'RH.Plans.HornWick': 'RH.HornWick', 'RH.Plans.SheetSwap': 'RH.SheetSwap', 'RH.Plans.StepanovChase': 'RH.StepanovChase', 'RH.Plans.Screw': 'RH.Screw', 'RH.Plans.Companion': 'RH.Companion', 'RH.Plans.TriangleFamily': 'RH.TriangleFamily', 'RH.Plans.TriangleGeometric': 'RH.TriangleGeometric'} applied, node theorems renamed `_vendored`.
-- Generator: scripts/pipeline/vendor.py unit41. Do not edit; regenerate.
import Mathlib
import Definitions.Def_RH_Triangle_TriangleGroups

/-!
# The (2,3,n) ladder, finite-group rung (2026-11-02)

`S = [[0,-1],[1,0]]`, `T = [[1,1],[0,1]]` in `SL(2, ℤ/n)`.  In `SL₂(ℤ)`: `S² = (ST)³ = -1`, so in `PSL₂(ℤ) = SL₂(ℤ)/±1`
`S² = (ST)³ = 1` and `T` has infinite order; the triangle group `Δ(2,3,n) = ⟨S,T | S², (ST)³, Tⁿ⟩`.

Kernel-checked here (all `decide +kernel`):

* `Nat.card SL(2, ℤ/5) = 120`, `SL(2, ℤ/7) = 336`, `SL(2, ℤ/8) = 384`;
  `Nat.card PSL(2, ZMod 5) = 60`, `PSL(2, ZMod 7) = 168` with Mathlib's `ProjectiveSpecialLinearGroup` (= `SL₂ ⧸ center`),
  the centre having order 2 for `n = 5, 7`.
* For `n = 5, 7, 8`: `S² = -1`, `(ST)³ = -1`, `Tⁿ = 1`, and `T^m ≠ ±1` for `0 < m < n`: so in `SL₂(ℤ/n)/±1` the image of `T` has
  order exactly `n` and the images satisfy the `(2,3,n)` relations.  (For `n = 8` the centre of `SL₂(ℤ/8)` is the four scalars
  `{1,3,5,7}`, so Mathlib's `PSL₂` there has order 96; the quotient by `±1` alone has order 192.  That is why the statement is by `±1`.)
* `S, T` generate `SL₂(ℤ/n)` (`n = 5, 7, 8`) and, in Mathlib's `PSL`, `n = 5, 7` (Cayley-graph BFS, diameter ≤ 15, `closure_eq_top_of_iter`).
* Bolza rung: in `GL(2, 𝔽₃)` (order 48) the elements `s = [[0,1],[1,0]]`, `t = [[0,1],[1,1]]` satisfy `s² = (st)³ = 1`, `t` has order 8,
  and generate: `GL₂(𝔽₃)` is a `(2,3,8)` quotient of order 48 (the automorphism group of the Bolza surface; that identification is
  classical, Bolza 1887 / Broughton 1991, not proved here).
* Riemann–Hurwitz arithmetic: `|G| · (1 − 1/2 − 1/3 − 1/n) = 2g − 2` for `(n, |G|, g) = (5, 60, 0), (7, 168, 3), (8, 48, 2)`.

Not proved: that these quotients are the automorphism groups of the curves (needs the curve as a scheme or Riemann surface).
-/

namespace RH.RHCurves

open Matrix Finset











/-! ## Orders -/

theorem card_SL2_5_vendored : Nat.card (SL2 5) = 120 := by
  rw [Nat.card_eq_fintype_card]; decide +kernel
theorem card_SL2_7_vendored : Nat.card (SL2 7) = 336 := by
  rw [Nat.card_eq_fintype_card]; decide +kernel
theorem card_SL2_8_vendored : Nat.card (SL2 8) = 384 := by
  rw [Nat.card_eq_fintype_card]; decide +kernel

/-- The centre of `SL₂(ℤ/n)`, counted. -/
theorem card_center_5_vendored : Nat.card (Subgroup.center (SL2 5)) = 2 := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  simp only [Subgroup.mem_center_iff]
  decide +kernel
theorem card_center_7_vendored : Nat.card (Subgroup.center (SL2 7)) = 2 := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  simp only [Subgroup.mem_center_iff]
  decide +kernel

theorem card_PSL2_5_vendored : Nat.card (PSL2 5) = 60 := by
  have h := Subgroup.card_eq_card_quotient_mul_card_subgroup (Subgroup.center (SL2 5))
  rw [card_SL2_5_vendored, card_center_5_vendored] at h
  change Nat.card (SL2 5 ⧸ Subgroup.center (SL2 5)) = 60
  omega

theorem card_PSL2_7_vendored : Nat.card (PSL2 7) = 168 := by
  have h := Subgroup.card_eq_card_quotient_mul_card_subgroup (Subgroup.center (SL2 7))
  rw [card_SL2_7_vendored, card_center_7_vendored] at h
  change Nat.card (SL2 7 ⧸ Subgroup.center (SL2 7)) = 168
  omega

/-! ## The (2,3,n) relations in `SL₂(ℤ/n)` modulo `±1` -/




instance (n : ℕ) [NeZero n] : Decidable (TriRel n) := by unfold TriRel; infer_instance

theorem triRel_5_vendored : TriRel 5 := by decide +kernel
theorem triRel_7_vendored : TriRel 7 := by decide +kernel
theorem triRel_8_vendored : TriRel 8 := by decide +kernel

/-! ## Relations in Mathlib's `PSL` (`n = 5, 7`) -/

theorem psl_mk_eq_one_vendored {n : ℕ} (x : SL2 n) :
    (QuotientGroup.mk x : PSL2 n) = 1 ↔ ∀ g : SL2 n, g * x = x * g := by
  rw [QuotientGroup.eq_one_iff, Subgroup.mem_center_iff]

theorem psl_tri_vendored (n : ℕ) [NeZero n]
    (hS : ∀ g : SL2 n, g * S n ^ 2 = S n ^ 2 * g)
    (hST : ∀ g : SL2 n, g * (S n * T n) ^ 3 = (S n * T n) ^ 3 * g)
    (hTn : ∀ g : SL2 n, g * T n ^ n = T n ^ n * g)
    (hTm : ∀ m < n, 0 < m → ¬ ∀ g : SL2 n, g * T n ^ m = T n ^ m * g) :
    (QuotientGroup.mk (S n) : PSL2 n) ^ 2 = 1 ∧
    ((QuotientGroup.mk (S n) : PSL2 n) * QuotientGroup.mk (T n)) ^ 3 = 1 ∧
    orderOf (QuotientGroup.mk (T n) : PSL2 n) = n := by
  refine ⟨?_, ?_, ?_⟩
  · rw [← QuotientGroup.mk_pow, psl_mk_eq_one_vendored]; exact hS
  · rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_pow, psl_mk_eq_one_vendored]; exact hST
  · rw [orderOf_eq_iff (Nat.pos_of_ne_zero (NeZero.ne n))]
    refine ⟨?_, ?_⟩
    · rw [← QuotientGroup.mk_pow, psl_mk_eq_one_vendored]; exact hTn
    · intro m hm h0
      rw [← QuotientGroup.mk_pow, Ne, psl_mk_eq_one_vendored]
      exact hTm m hm h0

/-- The `(2,3,5)` triangle relations in `PSL(2, ZMod 5)` (order 60), `T` of order exactly 5. -/
theorem psl5_tri_vendored :
    (QuotientGroup.mk (S 5) : PSL2 5) ^ 2 = 1 ∧
    ((QuotientGroup.mk (S 5) : PSL2 5) * QuotientGroup.mk (T 5)) ^ 3 = 1 ∧
    orderOf (QuotientGroup.mk (T 5) : PSL2 5) = 5 :=
  psl_tri_vendored 5 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The `(2,3,7)` triangle relations in `PSL(2, ZMod 7)` (order 168), `T` of order exactly 7. -/
theorem psl7_tri_vendored :
    (QuotientGroup.mk (S 7) : PSL2 7) ^ 2 = 1 ∧
    ((QuotientGroup.mk (S 7) : PSL2 7) * QuotientGroup.mk (T 7)) ^ 3 = 1 ∧
    orderOf (QuotientGroup.mk (T 7) : PSL2 7) = 7 :=
  psl_tri_vendored 7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-! ## Generation by Cayley-graph search -/

section Closure

variable {G : Type*} [Group G] [DecidableEq G]




theorem iter_subset_closure_vendored (a b : G) (k : ℕ) :
    (∀ x ∈ ((step a b)^[k] ({1}, {1})).1, x ∈ Subgroup.closure ({a, b} : Set G)) ∧
    (∀ x ∈ ((step a b)^[k] ({1}, {1})).2, x ∈ Subgroup.closure ({a, b} : Set G)) := by
  induction k with
  | zero =>
    have h1 : ∀ x ∈ ({1} : Finset G), x ∈ Subgroup.closure ({a, b} : Set G) := by
      intro x hx
      rw [Finset.mem_singleton] at hx
      subst hx
      exact (Subgroup.closure {a, b}).one_mem
    exact ⟨h1, h1⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    have hnew : ∀ x ∈ ((step a b)^[k] ({1}, {1}) |> fun st =>
        (st.2.image (· * a) ∪ st.2.image (· * b)) \ st.1), x ∈ Subgroup.closure ({a, b} : Set G) := by
      intro x hx
      simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_image] at hx
      rcases hx with ⟨⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩, _⟩
      · exact (Subgroup.closure {a, b}).mul_mem (ih.2 y hy)
          (Subgroup.subset_closure (Set.mem_insert _ _))
      · exact (Subgroup.closure {a, b}).mul_mem (ih.2 y hy)
          (Subgroup.subset_closure (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
    refine ⟨?_, hnew⟩
    intro x hx
    simp only [step, Finset.mem_union] at hx
    rcases hx with hx | hx
    · exact ih.1 x hx
    · exact hnew x hx

/-- If `k` breadth-first steps from `1` reach all of a finite group, `a, b` generate it. -/
theorem closure_eq_top_of_iter_vendored [Fintype G] (a b : G) (k : ℕ)
    (h : ((step a b)^[k] ({1}, {1})).1 = Finset.univ) : Subgroup.closure ({a, b} : Set G) = ⊤ := by
  rw [eq_top_iff]
  intro x _
  exact (iter_subset_closure_vendored a b k).1 x (by rw [h]; exact Finset.mem_univ x)

end Closure

theorem gen_SL2_5_vendored : Subgroup.closure {S 5, T 5} = ⊤ :=
  closure_eq_top_of_iter_vendored _ _ 15 (by decide +kernel)
theorem gen_SL2_7_vendored : Subgroup.closure {S 7, T 7} = ⊤ :=
  closure_eq_top_of_iter_vendored _ _ 15 (by decide +kernel)
theorem gen_SL2_8_vendored : Subgroup.closure {S 8, T 8} = ⊤ :=
  closure_eq_top_of_iter_vendored _ _ 15 (by decide +kernel)

/-- The images of `S, T` generate Mathlib's `PSL(2, ZMod n)` (image of a generating set under a surjection). -/
theorem gen_PSL2_vendored (n : ℕ) (h : Subgroup.closure {S n, T n} = ⊤) :
    Subgroup.closure {(QuotientGroup.mk (S n) : PSL2 n), QuotientGroup.mk (T n)} = ⊤ := by
  have e : ({(QuotientGroup.mk (S n) : PSL2 n), QuotientGroup.mk (T n)} : Set (PSL2 n)) =
      (QuotientGroup.mk' (Subgroup.center (SL2 n))) '' {S n, T n} := by
    rw [Set.image_pair]; rfl
  rw [e, ← MonoidHom.map_closure, h]
  rw [← MonoidHom.range_eq_map, MonoidHom.range_eq_top]
  exact QuotientGroup.mk'_surjective _

theorem gen_PSL2_5_vendored : Subgroup.closure {(QuotientGroup.mk (S 5) : PSL2 5), QuotientGroup.mk (T 5)} = ⊤ :=
  gen_PSL2_vendored 5 gen_SL2_5_vendored
theorem gen_PSL2_7_vendored : Subgroup.closure {(QuotientGroup.mk (S 7) : PSL2 7), QuotientGroup.mk (T 7)} = ⊤ :=
  gen_PSL2_vendored 7 gen_SL2_7_vendored

/-! ## Bolza rung: `GL(2, 𝔽₃)` as a (2,3,8) quotient of order 48 -/









theorem card_GL23_vendored : Nat.card GL23 = 48 := by
  rw [Nat.card_eq_fintype_card]; decide +kernel

theorem bolza_tri_vendored : sB ^ 2 = 1 ∧ (sB * tB) ^ 3 = 1 ∧ tB ^ 8 = 1 ∧
    ∀ m < 8, 0 < m → tB ^ m ≠ 1 := by decide +kernel

theorem bolza_gen_vendored : Subgroup.closure {sB, tB} = ⊤ :=
  closure_eq_top_of_iter_vendored _ _ 15 (by decide +kernel)

/-! ## Riemann–Hurwitz: the areas match -/

/-- `|G| (1 - 1/2 - 1/3 - 1/n) = 2g - 2`: sphere `X(5)`, Klein quartic, Bolza. -/
theorem riemann_hurwitz_vendored :
    (60 : ℚ) * (1 - 1 / 2 - 1 / 3 - 1 / 5) = 2 * 0 - 2 ∧
    (168 : ℚ) * (1 - 1 / 2 - 1 / 3 - 1 / 7) = 2 * 3 - 2 ∧
    (48 : ℚ) * (1 - 1 / 2 - 1 / 3 - 1 / 8) = 2 * 2 - 2 := by
  norm_num

end RH.RHCurves
