import Plans.Nov17.LatticeClasses
import Plans.Dec12.GluedGenus

/-!
# The glued genus as a half-step family

The record's Brandt levels are `YangMills.HalfStepFamily`: a class set, a count table, masses, every row summing to
`q + 1` (ward) and Eichler's balance. A glued genus at a prime `p` where every class has the same number of
`p`-neighbours is one of these, with masses `1 / |Aut|`; reciprocity of the gluing is the balance. So the genus and the
Brandt levels are one kind of object, and the family's results (`walk`, `contracts`, the theta pairing of `ThetaLifts`)
apply to the genus at `p`.

Where the shape stops fitting: `HalfStepFamily.Ramanujan` is the `GL₂` bound `2√q`. For the rank-16 genus at 2 the
gluing has eigenvalue 1800 on a mass-zero vector, and `1800² > 4 · 32894`, so that bound fails; the size of a tempered
`SO₁₆` parameter at 2 is `2⁷ · 16 = 2048`, which 1800 meets.
-/

namespace RH.GluedGenus

open YangMills

/-- The gluing of `G` at `p` as a half-step family, when every class has `q + 1` neighbours at `p` and the gluing is
reciprocal there: counts `nbr p`, masses `1 / |Aut|`. On the gluing picture this makes the genus at `p` the same kind
of object as a Brandt level. -/
noncomputable def toHalfStepFamily (G : GluedGenus) (p q : ℕ) (hward : ∀ i, ∑ j, G.nbr p i j = q + 1)
    (hbal : BalancedAt G p) : HalfStepFamily G.ι where
  q := q
  count := G.nbr p
  mass i := 1 / (G.aut i : ℝ)
  mass_pos i := by
    have := G.aut_pos i
    positivity
  ward := hward
  balance i j := by
    have hi : (0 : ℝ) < G.aut i := by exact_mod_cast G.aut_pos i
    have hj : (0 : ℝ) < G.aut j := by exact_mod_cast G.aut_pos j
    have h : (G.nbr p i j : ℝ) * G.aut j = G.nbr p j i * G.aut i := by exact_mod_cast hbal i j
    field_simp
    linarith

/-- Every class of rank 16 has `32894 + 1` neighbours at 2. -/
theorem ward_rank16_two (nbrOdd : ℕ → Fin 2 → Fin 2 → ℕ) :
    ∀ i, ∑ j, (rank16 nbrOdd).nbr 2 i j = 32894 + 1 := by
  intro i
  fin_cases i <;> simp [Fin.sum_univ_two, nbr16Two]

/-- The rank-16 genus at 2 as a half-step family (`q + 1 = 32895`, masses `1 / |Aut (E8 ⊕ E8)|`, `1 / |Aut D16⁺|`). -/
noncomputable def rank16Two (nbrOdd : ℕ → Fin 2 → Fin 2 → ℕ) : HalfStepFamily (Fin 2) :=
  toHalfStepFamily (rank16 nbrOdd) 2 32894 (ward_rank16_two nbrOdd) (balancedAt_rank16_two nbrOdd)

/-- The `GL₂` bound of a half-step family fails for the rank-16 genus at 2: on the mass-zero vector `(405, -286)` the
gluing has eigenvalue 1800, and `1800² > 4 · 32894`. The genus is a half-step family whose Ramanujan yardstick is not
`2√q`. -/
theorem not_ramanujan_rank16_two (nbrOdd : ℕ → Fin 2 → Fin 2 → ℕ) : ¬ (rank16Two nbrOdd).Ramanujan := by
  intro h
  have := h ![405, -286] (by
    simp [rank16Two, toHalfStepFamily, Fin.sum_univ_two, Nat.factorial]
    norm_num)
  simp [rank16Two, toHalfStepFamily, Fin.sum_univ_two, nbr16Two, Nat.factorial] at this
  norm_num at this

/-- `E8` has at least one neighbour at every `p` (the term `p⁰`). -/
theorem one_le_e8Neighbours (p : ℕ) : 1 ≤ e8Neighbours p := by
  unfold e8Neighbours
  rw [Finset.sum_range_succ', pow_zero]
  exact Nat.le_add_right_of_le (Nat.le_add_left 1 _)

/-- Every lattice of the rank-8 genus has `e8Neighbours p` neighbours at `p`. -/
theorem ward_rank8 (p : ℕ) : ∀ i, ∑ j, rank8.nbr p i j = (e8Neighbours p - 1) + 1 := by
  intro i
  have := one_le_e8Neighbours p
  simp only [Finset.univ_unique, Finset.sum_singleton]
  omega

/-- The rank-8 genus at `p` as a half-step family (one class, `E8`). -/
noncomputable def rank8At (p : ℕ) : HalfStepFamily (Fin 1) :=
  toHalfStepFamily rank8 p (e8Neighbours p - 1) (ward_rank8 p)
    (fun i j => by rw [Subsingleton.elim i j])

/-- With one class there is no mass-zero vector but `0`, so the bound holds at every `p`. -/
theorem ramanujan_rank8 (p : ℕ) : (rank8At p).Ramanujan := by
  intro u hu
  have hu0 : u 0 = 0 := by
    simp [rank8At, toHalfStepFamily] at hu
    exact hu
  have hu' : u = 0 := funext fun i => by rw [Subsingleton.elim i 0, hu0]; rfl
  subst hu'
  simp

end RH.GluedGenus

#print axioms RH.GluedGenus.ward_rank16_two
#print axioms RH.GluedGenus.not_ramanujan_rank16_two
#print axioms RH.GluedGenus.one_le_e8Neighbours
#print axioms RH.GluedGenus.ward_rank8
#print axioms RH.GluedGenus.ramanujan_rank8
