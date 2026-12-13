-- VENDORED from intake/raw/plans_2026-12-12/glued_genus/GenusHalfStep.lean@5319d6615 (whole file; commit 5319d6615, plans 2026-12-12/glued genus: GenusHalfStep): the module laid out at Gate A as Plans.Dec12.GenusHalfStep, minus the
-- declarations frozen in ['Def_U64_GenusHalfStep'], namespaces {} applied, node theorems renamed `_vendored`.
-- Generator: scripts/pipeline/vendor.py unit64. Do not edit; regenerate.
import Vendor.Nov17.LatticeClasses
import Vendor.Dec12.GluedGenus
import Definitions.Def_U64_GenusHalfStep
import Definitions.Def_U64_GluedGenus
import Definitions.Def_U64_LatticeClasses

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










/-- The `GL₂` bound of a half-step family fails for the rank-16 genus at 2: on the mass-zero vector `(405, -286)` the
gluing has eigenvalue 1800, and `1800² > 4 · 32894`. The genus is a half-step family whose Ramanujan yardstick is not
`2√q`. -/
theorem not_ramanujan_rank16_two_vendored (nbrOdd : ℕ → Fin 2 → Fin 2 → ℕ) : ¬ (rank16Two nbrOdd).Ramanujan := by
  intro h
  have := h ![405, -286] (by
    simp [rank16Two, toHalfStepFamily, Fin.sum_univ_two, Nat.factorial]
    norm_num)
  simp [rank16Two, toHalfStepFamily, Fin.sum_univ_two, nbr16Two, Nat.factorial] at this
  norm_num at this










/-- With one class there is no mass-zero vector but `0`, so the bound holds at every `p`. -/
theorem ramanujan_rank8_vendored (p : ℕ) : (rank8At p).Ramanujan := by
  intro u hu
  have hu0 : u 0 = 0 := by
    simp [rank8At, toHalfStepFamily] at hu
    exact hu
  have hu' : u = 0 := funext fun i => by rw [Subsingleton.elim i 0, hu0]; rfl
  subst hu'
  simp

end RH.GluedGenus

#print axioms RH.GluedGenus.ward_rank16_two
#print axioms RH.GluedGenus.not_ramanujan_rank16_two_vendored
#print axioms RH.GluedGenus.one_le_e8Neighbours
#print axioms RH.GluedGenus.ward_rank8
#print axioms RH.GluedGenus.ramanujan_rank8_vendored
