import RHClose.EntryAssembly

/-!
# Brick 4d: summing the 120 panels' row literals

`sumOver f n len` adds the lists `f 0, …, f (n−1)` entrywise (`List.zipWith`), starting from `len` zeros; if every
`f p` has length `len`, entry `d` of the sum is `∑_{p<n}` of the entries `d` (`getD_sumOver`). With the per-panel row
identities `(rowPairs i).map (PCr, PRr) = row` this turns `EntryAssembly.quadSum_encl_panels` into an enclosure by one
literal per entry (`quadSum_encl_rows`).
-/

namespace RHClose.BandTotalsCore

open Finset RHClose.EntryAssembly RHClose.NodeTransform RHClose.CertifiedHurwitz500 RHClose.QuadEntry RHClose.NodeData

def addRow (a b : List (ℤ × ℕ)) : List (ℤ × ℕ) := List.zipWith (fun x y => (x.1 + y.1, x.2 + y.2)) a b

def sumOver (f : ℕ → List (ℤ × ℕ)) (n len : ℕ) : List (ℤ × ℕ) :=
  (List.range n).foldl (fun acc p => addRow acc (f p)) (List.replicate len (0, 0))

theorem sumOver_succ (f : ℕ → List (ℤ × ℕ)) (n len : ℕ) :
    sumOver f (n + 1) len = addRow (sumOver f n len) (f n) := by
  unfold sumOver; rw [List.range_succ, List.foldl_append]; rfl

theorem length_sumOver (f : ℕ → List (ℤ × ℕ)) (len : ℕ) :
    ∀ n, (∀ p < n, (f p).length = len) → (sumOver f n len).length = len
  | 0, _ => by simp [sumOver]
  | n + 1, hf => by
    rw [sumOver_succ]; unfold addRow
    rw [List.length_zipWith, length_sumOver f len n (fun p hp => hf p (by omega)), hf n (by omega), min_self]

theorem getD_sumOver (f : ℕ → List (ℤ × ℕ)) (len : ℕ) :
    ∀ n, (∀ p < n, (f p).length = len) → ∀ d < len,
      ((sumOver f n len).getD d (0, 0)).1 = ∑ p ∈ range n, ((f p).getD d (0, 0)).1 ∧
        ((sumOver f n len).getD d (0, 0)).2 = ∑ p ∈ range n, ((f p).getD d (0, 0)).2
  | 0, _, d, hd => by
    simp [sumOver]
  | n + 1, hf, d, hd => by
    have ih := getD_sumOver f len n (fun p hp => hf p (by omega)) d hd
    have hl1 := length_sumOver f len n (fun p hp => hf p (by omega))
    have hl2 := hf n (by omega)
    rw [sumOver_succ, sum_range_succ, sum_range_succ]
    unfold addRow
    rw [List.getD_eq_getElem _ _ (by rw [List.length_zipWith, hl1, hl2, min_self]; exact hd), List.getElem_zipWith]
    rw [List.getD_eq_getElem _ _ (by rw [hl1]; exact hd)] at ih
    rw [List.getD_eq_getElem _ _ (by rw [hl2]; exact hd)]
    exact ⟨by rw [ih.1], by rw [ih.2]⟩

/-- An entry of a row identity. -/
theorem getD_rowPairs_map (f : ℕ × ℕ → ℤ × ℕ) (row : List (ℤ × ℕ)) (i : ℕ) (h : (rowPairs i).map f = row)
    (d : ℕ) (hd : d < 45 - i) : row.getD d (0, 0) = f (i, i + d) := by
  rw [← h, List.getD_eq_getElem _ _ (by simpa [rowPairs] using hd)]
  simp [rowPairs]

noncomputable section

/-- **An entry's quadrature sum from the summed row literals.** -/
theorem quadSum_encl_rows (recs : ℕ → List NodeRec) (hrecs : ∀ p < 120, ∀ j < 18, nodeRec p j = (recs p).getD j default)
    (rows : ℕ → ℕ → List (ℤ × ℕ))
    (hrow : ∀ p < 120, ∀ i < 45, (rowPairs i).map (fun q => (PCr (recs p) q.1 q.2, PRr (recs p) q.1 q.2)) = rows p i)
    (tot : ℕ → List (ℤ × ℕ)) (htot : ∀ i < 45, sumOver (fun p => rows p i) 120 (45 - i) = tot i)
    (i d : ℕ) (hi : i < 45) (hd : d < 45 - i) :
    |quadSum aw i (i + d) - (((tot i).getD d (0, 0)).1 : ℝ) / 2 ^ 100| ≤ (((tot i).getD d (0, 0)).2 : ℝ) / 2 ^ 100 := by
  have hlen : ∀ p < 120, (rows p i).length = 45 - i := by
    intro p hp; rw [← hrow p hp i hi]; simp [rowPairs]
  obtain ⟨h1, h2⟩ := getD_sumOver (fun p => rows p i) (45 - i) 120 hlen d hd
  rw [htot i hi] at h1 h2
  have hent : ∀ p < 120, (rows p i).getD d (0, 0) = (PCr (recs p) i (i + d), PRr (recs p) i (i + d)) := fun p hp =>
    getD_rowPairs_map _ _ i (hrow p hp i hi) d hd
  have hc : (((tot i).getD d (0, 0)).1 : ℝ) = ∑ p ∈ range 120, (PCr (recs p) i (i + d) : ℝ) := by
    rw [h1]; push_cast
    exact sum_congr rfl fun p hp => by rw [hent p (mem_range.mp hp)]
  have hr : (((tot i).getD d (0, 0)).2 : ℝ) = ∑ p ∈ range 120, (PRr (recs p) i (i + d) : ℝ) := by
    rw [h2]; push_cast
    exact sum_congr rfl fun p hp => by rw [hent p (mem_range.mp hp)]
  rw [hc, hr]
  exact quadSum_encl_panels recs hrecs i (i + d) hi (by omega)

end
end RHClose.BandTotalsCore

#print axioms RHClose.BandTotalsCore.getD_sumOver
#print axioms RHClose.BandTotalsCore.quadSum_encl_rows
