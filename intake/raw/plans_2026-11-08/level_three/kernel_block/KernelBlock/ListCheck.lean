import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# ListCheck — kernel-fast checks over data lists, and what they say

The certificate's large tables are data lists the kernel checks entry by entry. The kernel's list access is linear, so the
checks walk the lists with `zip` and folds; these lemmas turn such a check into the indexed statement it encodes: the fold dot
product is the finite sum (`dotZ_eq_sum`), and an `all` over an indexed list gives the predicate at every index (`allIdx_spec`).
-/

namespace RH.LevelThree.KernelBlock

open Finset

/-- `Σ_k l₁[k] l₂[k]` over the common length, by a left fold. -/
def dotZ (l₁ l₂ : List ℤ) : ℤ := (l₁.zip l₂).foldl (fun s p => s + p.1 * p.2) 0

theorem foldl_add_mul_eq (l : List (ℤ × ℤ)) (s : ℤ) :
    l.foldl (fun s p => s + p.1 * p.2) s = s + (l.map fun p => p.1 * p.2).sum := by
  induction l generalizing s with
  | nil => simp
  | cons p rest ih => simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]; ring

theorem dotZ_eq_sum (l₁ l₂ : List ℤ) {n : ℕ} (h₁ : l₁.length = n) (h₂ : n ≤ l₂.length) :
    dotZ l₁ l₂ = ∑ k ∈ range n, l₁.getD k 0 * l₂.getD k 0 := by
  unfold dotZ
  rw [foldl_add_mul_eq, zero_add]
  induction l₁ generalizing l₂ n with
  | nil => subst h₁; simp
  | cons x xs ih =>
    subst h₁
    cases l₂ with
    | nil => simp at h₂
    | cons y ys =>
      simp only [List.zip_cons_cons, List.map_cons, List.sum_cons, List.length_cons] at h₂ ⊢
      rw [Finset.sum_range_succ']
      simp only [List.getD_cons_succ, List.getD_cons_zero]
      rw [ih ys rfl (by omega)]
      ring

/-- An indexed check: `p k (l[k])` for every position `k`. -/
def allIdx {α : Type} (l : List α) (p : ℕ → α → Bool) : Bool :=
  (l.zipIdx).all fun x => p x.2 x.1

theorem allIdx_spec {α : Type} (l : List α) (p : ℕ → α → Bool) (d : α) (h : allIdx l p = true) :
    ∀ k < l.length, p k (l.getD k d) = true := by
  intro k hk
  unfold allIdx at h
  rw [List.all_eq_true] at h
  have hmem : (l.getD k d, k) ∈ l.zipIdx := by
    rw [List.mem_zipIdx_iff_getElem?]
    simp only [zero_add, Nat.sub_zero, List.getD_eq_getElem?_getD]
    rw [List.getElem?_eq_getElem hk]
    simp
  simpa using h _ hmem

end RH.LevelThree.KernelBlock
