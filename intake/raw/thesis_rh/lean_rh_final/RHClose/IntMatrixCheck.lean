import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Algebra.BigOperators.Field

/-!
# Brick 3: integer list computations the kernel can run, bridged to matrix sums

`decide +kernel` cannot evaluate a 45×45 congruence in one step (kernel memory, receipt
`verification/September26Band299/KernelScaleProbe`), but it evaluates one row of list arithmetic in about two
seconds (`KernelRowProbe`). This file proves once, for every `n`, that row-wise list identities give the real matrix
identities and the dominance inequality consumed by `Band299Certificate.hML_of_certificate`.

Data layout (all `List (List ℤ)`, rows of length `n`): `VT` = rows of `Vᵀ`; `M`; `WT` with
`WT[j] = M.map (dot VT[j])` (so `WT = (M V)ᵀ`); `C` with `C[i] = WT.map (dot VT[i])` (so `C = Vᵀ M V`).

* `dot_eq_sum`: the recursive `dot` of two length-`n` lists is the `Fin n` sum.
* `entry_of_rowMap`: an entry of a row-mapped list is the `dot` of the corresponding rows.
* `congr_entry`: the checked `C` entries equal `∑ₖ ∑ₗ V_{k i} M_{k l} V_{l j}`.

Shown search: `dot`/`dotProduct` on `List ℤ` with a `Finset` bridge — none in the five trees; Mathlib has
`List.sum_zipWith`-style lemmas but no `Fin n` bridge for `getD`.
-/

namespace RHClose.IntMatrixCheck

open BigOperators Matrix

/-- Recursive dot product; reduces well in the kernel. -/
def dot : List ℤ → List ℤ → ℤ
  | a :: as, b :: bs => a * b + dot as bs
  | _, _ => 0

/-- Entry `(i, j)` of a list of rows, `0` out of range. -/
def ent (L : List (List ℤ)) (i j : ℕ) : ℤ := (L.getD i []).getD j 0

theorem dot_eq_sum : ∀ (n : ℕ) (a b : List ℤ), a.length = n → b.length = n →
    dot a b = ∑ k : Fin n, a.getD k 0 * b.getD k 0
  | 0, [], [], _, _ => by simp [dot]
  | n + 1, x :: a, y :: b, ha, hb => by
    rw [Fin.sum_univ_succ]
    simp only [dot, List.getD_cons_zero, Fin.val_zero, Fin.val_succ, List.getD_cons_succ]
    rw [dot_eq_sum n a b (by simpa using ha) (by simpa using hb)]
  | 0, _ :: _, _, ha, _ => by simp at ha
  | 0, [], _ :: _, _, hb => by simp at hb
  | _ + 1, [], _, ha, _ => by simp at ha
  | _ + 1, _ :: _, [], _, hb => by simp at hb

/-- All rows of `L` have length `n`, and there are `n` of them. -/
def Square (n : ℕ) (L : List (List ℤ)) : Prop := L.length = n ∧ ∀ r ∈ L, r.length = n

theorem row_length {n : ℕ} {L : List (List ℤ)} (h : Square n L) {i : ℕ} (hi : i < n) :
    (L.getD i []).length = n := by
  have hi' : i < L.length := h.1 ▸ hi
  rw [List.getD_eq_getElem _ _ hi']
  exact h.2 _ (List.getElem_mem hi')

/-- An entry of a row-mapped list: `(L.map (dot u))[j] = dot u L[j]`. -/
theorem getD_map_dot (u : List ℤ) (L : List (List ℤ)) {j : ℕ} (hj : j < L.length) :
    (L.map (dot u)).getD j 0 = dot u (L.getD j []) := by
  rw [List.getD_eq_getElem _ _ (by simpa using hj), List.getElem_map,
    List.getD_eq_getElem _ _ hj]

/-- **The checked congruence entries.** If `WT[j] = M.map (dot VT[j])` and `C[i] = WT.map (dot VT[i])` for all
rows, then `C_{ij} = ∑ₖ ∑ₗ V_{k i} M_{k l} V_{l j}` with `V_{k i} = VT_{i k}`. -/
theorem congr_entry {n : ℕ} {VT M WT C : List (List ℤ)} (hVT : Square n VT) (hM : Square n M)
    (hWT : WT.length = n) (hWrow : ∀ j : Fin n, WT.getD j [] = M.map (dot (VT.getD j [])))
    (hCrow : ∀ i : Fin n, C.getD i [] = WT.map (dot (VT.getD i []))) (i j : Fin n) :
    ent C i j = ∑ k : Fin n, ∑ l : Fin n, ent VT i k * ent M k l * ent VT j l := by
  have hWsq : Square n WT := by
    refine ⟨hWT, fun r hr => ?_⟩
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hr
    have hj' : j < n := hWT ▸ hj
    have := hWrow ⟨j, hj'⟩
    rw [List.getD_eq_getElem _ _ hj] at this
    rw [this, List.length_map, hM.1]
  unfold ent
  rw [hCrow i, getD_map_dot _ _ (by rw [hWT]; exact j.2)]
  rw [dot_eq_sum n _ _ (row_length hVT i.2) (row_length hWsq j.2)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [hWrow j, getD_map_dot _ _ (by rw [hM.1]; exact k.2),
    dot_eq_sum n _ _ (row_length hVT j.2) (row_length hM k.2), Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  ring

/-- Recursive row sum of `|c| + e`. -/
def absAddSum : List ℤ → List ℤ → ℤ
  | c :: cs, e :: es => |c| + e + absAddSum cs es
  | _, _ => 0

theorem absAddSum_eq_sum : ∀ (n : ℕ) (a b : List ℤ), a.length = n → b.length = n →
    absAddSum a b = ∑ k : Fin n, (|a.getD k 0| + b.getD k 0)
  | 0, [], [], _, _ => by simp [absAddSum]
  | n + 1, x :: a, y :: b, ha, hb => by
    rw [Fin.sum_univ_succ]
    simp only [absAddSum, List.getD_cons_zero, Fin.val_zero, Fin.val_succ, List.getD_cons_succ]
    rw [absAddSum_eq_sum n a b (by simpa using ha) (by simpa using hb)]
  | 0, _ :: _, _, ha, _ => by simp at ha
  | 0, [], _ :: _, _, hb => by simp at hb
  | _ + 1, [], _, ha, _ => by simp at ha
  | _ + 1, _ :: _, [], _, hb => by simp at hb

/-- The integer dominance check of row `i`. -/
def domRow (C E : List (List ℤ)) (i : ℕ) : Prop :=
  absAddSum (C.getD i []) (E.getD i []) ≤ 2 * (ent C i i - ent E i i)

instance (C E : List (List ℤ)) (i : ℕ) : Decidable (domRow C E i) := by
  unfold domRow; infer_instance

/-- **Scaled dominance transfers to the reals.** With `s > 0`, the real matrices `ent C / s`, `ent E / s`
satisfy the dominance inequality of `Band299Certificate.hML_of_certificate`. -/
theorem real_dominance {n : ℕ} {C E : List (List ℤ)} (hC : Square n C) (hE : Square n E)
    (s : ℝ) (hs : 0 < s) (hrow : ∀ i : Fin n, domRow C E i) (i : Fin n) :
    ∑ j : Fin n, (|(ent C i j : ℝ) / s| + (ent E i j : ℝ) / s) ≤
      2 * ((ent C i i : ℝ) / s - (ent E i i : ℝ) / s) := by
  have h := hrow i
  unfold domRow at h
  rw [absAddSum_eq_sum n _ _ (row_length hC i.2) (row_length hE i.2)] at h
  have hcast : (∑ k : Fin n, ((|(ent C i k)| + ent E i k : ℤ) : ℝ)) ≤
      ((2 * (ent C i i - ent E i i) : ℤ) : ℝ) := by
    unfold ent at *; exact_mod_cast h
  have hrw : ∑ j : Fin n, (|(ent C i j : ℝ) / s| + (ent E i j : ℝ) / s) =
      (∑ k : Fin n, ((|(ent C i k)| + ent E i k : ℤ) : ℝ)) / s := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [abs_div, abs_of_pos hs]; push_cast; ring
  rw [hrw, div_le_iff₀ hs]
  have : 2 * ((ent C i i : ℝ) / s - (ent E i i : ℝ) / s) * s =
      ((2 * (ent C i i - ent E i i) : ℤ) : ℝ) := by
    push_cast; field_simp
  linarith

/-- **The inverse check.** If `U[i] ⬝ VT[j] = s·δᵢⱼ` row by row, the real `V` (with `V_{k j} = VT_{j k}/sV`) has the
right inverse `U' = U·sV/s`. -/
theorem right_inverse_of_check {n : ℕ} {VT U : List (List ℤ)} (hVT : Square n VT) (hU : Square n U)
    (s : ℤ) (hs : (s : ℝ) ≠ 0) (sV : ℝ) (hsV : sV ≠ 0)
    (hrow : ∀ i j : Fin n, dot (U.getD i []) (VT.getD j []) = if i = j then s else 0) :
    (Matrix.of fun k j : Fin n => (ent VT j k : ℝ) / sV) *
      (Matrix.of fun i k : Fin n => (ent U i k : ℝ) * sV / s) = 1 := by
  apply mul_eq_one_comm.mp
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  have h := hrow i j
  rw [dot_eq_sum n _ _ (row_length hU i.2) (row_length hVT j.2)] at h
  have hsum : ∑ k : Fin n, (ent U i k : ℝ) * sV / s * ((ent VT j k : ℝ) / sV) =
      ((∑ k : Fin n, (U.getD i []).getD k 0 * (VT.getD j []).getD k 0 : ℤ) : ℝ) / s := by
    push_cast
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ => ?_
    unfold ent; field_simp
  simp only [Matrix.of_apply]
  rw [hsum, h]
  split_ifs with hij
  · field_simp
  · simp

/-- Entrywise absolute value of a list of rows. -/
def absRows (L : List (List ℤ)) : List (List ℤ) := L.map (List.map (fun z => |z|))

theorem ent_absRows (L : List (List ℤ)) (i j : ℕ) : ent (absRows L) i j = |ent L i j| := by
  unfold ent absRows
  have h1 : (L.map (List.map (fun z : ℤ => |z|))).getD i [] =
      List.map (fun z : ℤ => |z|) (L.getD i []) := by
    simpa using List.getD_map (l := L) (d := ([] : List ℤ)) (n := i) (List.map fun z : ℤ => |z|)
  rw [h1]
  simpa using List.getD_map (l := L.getD i []) (d := (0 : ℤ)) (n := j) (fun z : ℤ => |z|)

theorem square_absRows {n : ℕ} {L : List (List ℤ)} (h : Square n L) : Square n (absRows L) := by
  refine ⟨by simp [absRows, h.1], fun r hr => ?_⟩
  simp only [absRows, List.mem_map] at hr
  obtain ⟨r', hr', rfl⟩ := hr
  simp [h.2 r' hr']

/-- **The real congruence entry.** With `V_{k i} = VT_{i k}/sV` and `M₀ = M/sM`, the entries of `Vᵀ M₀ V` are the
checked integers `C_{ij}` over `sV² sM`. -/
theorem real_congr_entry {n : ℕ} {VT M WT C : List (List ℤ)} (hVT : Square n VT) (hM : Square n M)
    (hWT : WT.length = n) (hWrow : ∀ j : Fin n, WT.getD j [] = M.map (dot (VT.getD j [])))
    (hCrow : ∀ i : Fin n, C.getD i [] = WT.map (dot (VT.getD i []))) (sV sM : ℝ)
    (hsV : sV ≠ 0) (hsM : sM ≠ 0) (i j : Fin n) :
    ((Matrix.of fun k i : Fin n => (ent VT i k : ℝ) / sV)ᵀ *
        (Matrix.of fun k l : Fin n => (ent M k l : ℝ) / sM) *
        (Matrix.of fun k i : Fin n => (ent VT i k : ℝ) / sV)) i j =
      (ent C i j : ℝ) / (sV ^ 2 * sM) := by
  rw [congr_entry hVT hM hWT hWrow hCrow i j]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Finset.sum_mul]
  push_cast
  rw [Finset.sum_comm, Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun l _ => ?_
  field_simp

/-- The same entry identity for the margin matrix `|V|ᵀ R |V|`, with `|VT|` as data. -/
theorem real_margin_entry {n : ℕ} {VT R WabsT E : List (List ℤ)} (hVT : Square n VT)
    (hR : Square n R) (hW : WabsT.length = n)
    (hWrow : ∀ j : Fin n, WabsT.getD j [] = R.map (dot ((absRows VT).getD j [])))
    (hErow : ∀ i : Fin n, E.getD i [] = WabsT.map (dot ((absRows VT).getD i []))) (sV sM : ℝ)
    (hsV : 0 < sV) (hsM : sM ≠ 0) (i j : Fin n) :
    ((Matrix.of fun k i : Fin n => |(ent VT i k : ℝ) / sV|)ᵀ *
        (Matrix.of fun k l : Fin n => (ent R k l : ℝ) / sM) *
        (Matrix.of fun k i : Fin n => |(ent VT i k : ℝ) / sV|)) i j =
      (ent E i j : ℝ) / (sV ^ 2 * sM) := by
  have hV : (Matrix.of fun k i : Fin n => |(ent VT i k : ℝ) / sV|) =
      Matrix.of fun k i : Fin n => (ent (absRows VT) i k : ℝ) / sV := by
    ext a b; simp [ent_absRows, abs_div, abs_of_pos hsV]
  rw [hV]
  exact real_congr_entry (square_absRows hVT) hR hW hWrow hErow sV sM hsV.ne' hsM i j

end RHClose.IntMatrixCheck

#print axioms RHClose.IntMatrixCheck.dot_eq_sum
#print axioms RHClose.IntMatrixCheck.congr_entry
#print axioms RHClose.IntMatrixCheck.real_dominance
#print axioms RHClose.IntMatrixCheck.right_inverse_of_check
#print axioms RHClose.IntMatrixCheck.real_congr_entry
#print axioms RHClose.IntMatrixCheck.real_margin_entry
