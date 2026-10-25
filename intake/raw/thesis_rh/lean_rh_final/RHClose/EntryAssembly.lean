import RHClose.EntrySum

/-!
# Brick 4d: per-panel sums from certified node records, rounded to `2^{−100}`

A node record is `(gv list, ge list, mv, me)`; `nodeRec p j` is the computed one. For any list `recs` of 18 records with
`nodeRec p j = recs[j]` (each such equality is one `decide +kernel` in a generated panel file), the panel's weighted sum
`(3/16)∑ⱼ ωⱼ (gᵢgₗ(m−μ))(τ_{pj})` lies within `PRr/2^100` of `PCr/2^100` (`panel_encl`), where
`PCr = ⌊∑ⱼ cNodeOf/(10⁴⁸·2^488)⌋` and `PRr = ⌊∑ⱼ rNodeOf/(10⁴⁸·2^488)⌋ + 2` (`DEN = 10⁴⁸·2^588`). Summing panels:
`|quadSum a i l − ∑_p PCr_p/2^100| ≤ ∑_p PRr_p/2^100` (`quadSum_encl_panels`).
-/

namespace RHClose.EntryAssembly

open Finset RHClose.NodeTransform RHClose.NodeData RHClose.RuleData18 RHClose.QuadEntry RHClose.IntegrandBounds
open RHClose.MNode RHClose.CertifiedHurwitz500 RHClose.EntrySum

/-- A node record: `gv` list, `ge` list, `mv`, `me`. -/
abbrev NodeRec := List ℤ × List ℕ × ℤ × ℕ

def nodeRec (p j : ℕ) : NodeRec :=
  ((List.range 45).map (gv p j), (List.range 45).map (ge p j), mv p j, me p j)

def cNodeOf (r : NodeRec) (j i l : ℕ) : ℤ :=
  3 * WN.getD j 0 * ((RHClose.HValue.ALO : ℤ) * r.1.getD i 0) * ((RHClose.HValue.ALO : ℤ) * r.1.getD l 0) * r.2.2.1

def rNodeOf (r : NodeRec) (j i l : ℕ) : ℕ :=
  3 * (WN.getD j 0).natAbs *
    ((((RHClose.HValue.ALO : ℤ) * r.1.getD i 0).natAbs + 10 ^ 24 * r.2.1.getD i 0) *
        (((RHClose.HValue.ALO : ℤ) * r.1.getD l 0).natAbs + 10 ^ 24 * r.2.1.getD l 0) * (r.2.2.1.natAbs + r.2.2.2) -
      ((RHClose.HValue.ALO : ℤ) * r.1.getD i 0).natAbs * ((RHClose.HValue.ALO : ℤ) * r.1.getD l 0).natAbs *
        r.2.2.1.natAbs)

theorem cNode_eq (p j i l : ℕ) (hi : i < 45) (hl : l < 45) : cNode p j i l = cNodeOf (nodeRec p j) j i l := by
  unfold cNode cNodeOf nodeRec GN
  simp only [List.getD_eq_getElem _ _ (by simpa using hi : i < ((List.range 45).map (gv p j)).length),
    List.getD_eq_getElem _ _ (by simpa using hl : l < ((List.range 45).map (gv p j)).length),
    List.getElem_map, List.getElem_range]

theorem rNode_eq (p j i l : ℕ) (hi : i < 45) (hl : l < 45) : rNode p j i l = rNodeOf (nodeRec p j) j i l := by
  unfold rNode rNodeOf nodeRec GN GE
  simp only [List.getD_eq_getElem _ _ (by simpa using hi : i < ((List.range 45).map (gv p j)).length),
    List.getD_eq_getElem _ _ (by simpa using hl : l < ((List.range 45).map (gv p j)).length),
    List.getD_eq_getElem _ _ (by simpa using hi : i < ((List.range 45).map (ge p j)).length),
    List.getD_eq_getElem _ _ (by simpa using hl : l < ((List.range 45).map (ge p j)).length),
    List.getElem_map, List.getElem_range]

/-- The 1 035 entries `i ≤ l < 45`, row by row. -/
def pairs : List (ℕ × ℕ) := (List.range 45).flatMap fun i => (List.range (45 - i)).map fun d => (i, i + d)

/-- The entries of row `i`: `(i, i + d)`, `d < 45 − i`. -/
def rowPairs (i : ℕ) : List (ℕ × ℕ) := (List.range (45 - i)).map fun d => (i, i + d)

/-- `DEN / 2^100`. -/
def RDIV : ℕ := 10 ^ 48 * 2 ^ 488

theorem DEN_eq : DEN = RDIV * 2 ^ 100 := by unfold DEN RDIV; decide +kernel

def PCr (recs : List NodeRec) (i l : ℕ) : ℤ :=
  sumTo (fun j => cNodeOf (recs.getD j default) j i l) 18 / (RDIV : ℤ)

def PRr (recs : List NodeRec) (i l : ℕ) : ℕ :=
  natSumTo (fun j => rNodeOf (recs.getD j default) j i l) 18 / RDIV + 2

noncomputable section

/-- **One panel, from certified records.** -/
theorem panel_encl (p : ℕ) (hp : p < 120) (recs : List NodeRec) (hrecs : ∀ j < 18, nodeRec p j = recs.getD j default)
    (i l : ℕ) (hi : i < 45) (hl : l < 45) :
    |3 / 16 * ∑ j : Fin 18, rω j * (gfun aw i * gfun aw l * mmu) ((2 * p + 1) * (3 / 16) + 3 / 16 * ry j) -
        (PCr recs i l : ℝ) / 2 ^ 100| ≤ (PRr recs i l : ℝ) / 2 ^ 100 := by
  have hc : sumTo (fun j => cNodeOf (recs.getD j default) j i l) 18 = sumTo (fun j => cNode p j i l) 18 := by
    rw [sumTo_eq, sumTo_eq]
    refine sum_congr rfl fun j hj => ?_
    rw [cNode_eq p j i l hi hl, hrecs j (mem_range.mp hj)]
  have hr : natSumTo (fun j => rNodeOf (recs.getD j default) j i l) 18 = natSumTo (fun j => rNode p j i l) 18 := by
    rw [natSumTo_eq, natSumTo_eq]
    refine sum_congr rfl fun j hj => ?_
    rw [rNode_eq p j i l hi hl, hrecs j (mem_range.mp hj)]
  -- the exact panel enclosure
  have hex : |3 / 16 * ∑ j : Fin 18, rω j * (gfun aw i * gfun aw l * mmu) ((2 * p + 1) * (3 / 16) + 3 / 16 * ry j) -
      (sumTo (fun j => cNode p j i l) 18 : ℝ) / DEN| ≤ (natSumTo (fun j => rNode p j i l) 18 : ℝ) / DEN := by
    rw [sumTo_eq, natSumTo_eq]
    push_cast
    rw [Finset.sum_div, Finset.sum_div, Finset.mul_sum,
      ← Fin.sum_univ_eq_sum_range (fun j => (cNode p j i l : ℝ) / DEN) 18,
      ← Fin.sum_univ_eq_sum_range (fun j => (rNode p j i l : ℝ) / DEN) 18, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    exact node_encl' p j i l hp hi hl
  -- rounding
  set C := sumTo (fun j => cNode p j i l) 18
  set R := natSumTo (fun j => rNode p j i l) 18
  have hRD : 0 < RDIV := by unfold RDIV; positivity
  have hS : (0 : ℝ) < 2 ^ 100 := by positivity
  have hDEN : (DEN : ℝ) = (RDIV : ℝ) * 2 ^ 100 := by rw [DEN_eq]; push_cast; ring
  have hfl := abs_div_sub_floor_div_le C hRD
  have hA := div_le_nat_div_add_one R hRD
  unfold PCr PRr
  rw [hc, hr]
  have e1 : (C : ℝ) / DEN = ((C : ℝ) / RDIV) / 2 ^ 100 := by rw [hDEN]; field_simp
  have e2 : (R : ℝ) / DEN = ((R : ℝ) / RDIV) / 2 ^ 100 := by rw [hDEN]; field_simp
  rw [e1, e2] at hex
  have hround : |((C : ℝ) / RDIV) / 2 ^ 100 - ((C / (RDIV : ℤ) : ℤ) : ℝ) / 2 ^ 100| ≤ 1 / 2 ^ 100 := by
    rw [← sub_div, abs_div, abs_of_pos hS]; exact div_le_div_of_nonneg_right hfl hS.le
  have key : 3 / 16 * ∑ j : Fin 18, rω j * (gfun aw i * gfun aw l * mmu) ((2 * p + 1) * (3 / 16) + 3 / 16 * ry j) -
      ((C / (RDIV : ℤ) : ℤ) : ℝ) / 2 ^ 100 =
      (3 / 16 * ∑ j : Fin 18, rω j * (gfun aw i * gfun aw l * mmu) ((2 * p + 1) * (3 / 16) + 3 / 16 * ry j) -
        ((C : ℝ) / RDIV) / 2 ^ 100) + (((C : ℝ) / RDIV) / 2 ^ 100 - ((C / (RDIV : ℤ) : ℤ) : ℝ) / 2 ^ 100) := by ring
  rw [key]
  refine (abs_add_le _ _).trans ?_
  have h3 : ((R : ℝ) / RDIV) / 2 ^ 100 + 1 / 2 ^ 100 ≤ ((R / RDIV + 2 : ℕ) : ℝ) / 2 ^ 100 := by
    rw [← add_div]; apply div_le_div_of_nonneg_right _ hS.le; push_cast at hA ⊢; linarith
  linarith

/-- **The quadrature sum of an entry from all panels.** -/
theorem quadSum_encl_panels (recs : ℕ → List NodeRec) (hrecs : ∀ p < 120, ∀ j < 18, nodeRec p j = (recs p).getD j default)
    (i l : ℕ) (hi : i < 45) (hl : l < 45) :
    |quadSum aw i l - (∑ p ∈ range 120, (PCr (recs p) i l : ℝ)) / 2 ^ 100| ≤
      (∑ p ∈ range 120, (PRr (recs p) i l : ℝ)) / 2 ^ 100 := by
  unfold quadSum
  rw [Finset.sum_div, Finset.sum_div, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p hp => ?_)
  have hp' := mem_range.mp hp
  exact panel_encl p hp' (recs p) (hrecs p hp') i l hi hl

end
end RHClose.EntryAssembly

#print axioms RHClose.EntryAssembly.cNode_eq
#print axioms RHClose.EntryAssembly.panel_encl
#print axioms RHClose.EntryAssembly.quadSum_encl_panels
