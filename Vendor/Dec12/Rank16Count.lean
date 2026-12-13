-- VENDORED from intake/raw/plans_2026-12-12/glued_genus/Rank16Count.lean@0d502360d (whole file; commit 0d502360d, plans 2026-12-12/glued genus: Rank16Count): the module laid out at Gate A as Plans.Dec12.Rank16Count, minus the
-- declarations frozen in ['Def_U64_Rank16Count'], namespaces {} applied, node theorems renamed `_vendored`.
-- Generator: scripts/pipeline/vendor.py unit64. Do not edit; regenerate.
import Vendor.Dec13.Rank16Holonomy
import Vendor.Dec12.Congruence691
import Definitions.Def_U64_Congruence691
import Definitions.Def_U64_Rank16Count

/-!
# The rank-16 holonomy from the genus's own neighbour count and `ρ_Δ`

`RH.Rank16Holonomy.globalHolonomy_rank16_of_nodes` (`plans_2026-12-13/rank16_holonomy`, compiled read-only here) reduces
`GlobalHolonomy (rank16 nbrOdd)` to two nodes: `CLSpectrum nbrOdd` (the Chenevier–Lannes spectrum at the odd primes) and
`DeligneDelta ℓ` (Deligne's `ρ_Δ`). Here the first node is reduced to the genus's own data:
- Ward and reciprocity (`WardBalanced16`, `Congruence691.lean`): every class has `d16Neighbours p` neighbours at `p`, and
  the gluing is reciprocal;
- one integer per odd prime, the number of `p`-neighbours of `E8 ⊕ E8` that are `D16⁺` (`CountCL`):
  `nbr p 0 1 = 405 · (1 + p + p² + p³)(1 + p¹¹ − τ(p)) / 691`.
With these, `(405, −286)` has eigenvalue `N − 691 t(p) = mu16 p` (`cuspEigen_rank16`, `N16_sub_mu16`), which is
`CLSpectrum` (`clSpectrum_of_count`), and `GlobalHolonomy (rank16 nbrOdd)` follows from `ρ_Δ` alone
(`globalHolonomy_rank16_of_count`). The count formula holds at `p = 2` for the record's measured counts (`count_two`);
at `p = 3` it predicts `4147200` `D16⁺`-neighbours of `E8 ⊕ E8` out of `7176640` (`count_three`, not tested).
-/

namespace RH.GluedGenus

open RH.Rank16Holonomy




/-- `d16Neighbours p` read in `ℚ` is `N16 p`. -/
theorem d16Neighbours_eq_N16_vendored (p : ℕ) : (d16Neighbours p : ℚ) = N16 p := by
  simp [d16Neighbours, N16]

/-- **The spectrum from the count.** Ward and reciprocity at every prime, and the `D16⁺`-neighbour count of `E8 ⊕ E8`
at every odd prime, give `CLSpectrum`: the gluing acts by `N16 p` on the constants and by `mu16 p` on `(405, −286)`. On
the proof path it replaces the cited spectrum by the genus's own neighbour data. -/
theorem clSpectrum_of_count_vendored (nbrOdd : ℕ → Fin 2 → Fin 2 → ℕ) (hW : WardBalanced16 nbrOdd) (hC : CountCL nbrOdd) :
    CLSpectrum nbrOdd := by
  intro p hp hp2
  obtain ⟨hw, hb⟩ := hW p hp
  obtain ⟨hdvd, hcusp⟩ := cuspEigen_rank16_vendored nbrOdd hw hb
  refine ⟨?_, ?_⟩
  · ext i
    have hrow := hw i
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, heckeAt, Matrix.of_apply, Pi.smul_apply, smul_eq_mul]
    have h01 : ![(1 : ℚ), 1] 0 = 1 := rfl
    have h11 : ![(1 : ℚ), 1] 1 = 1 := rfl
    simp only [Fin.sum_univ_two] at hrow
    fin_cases i <;> simp <;> rw [← d16Neighbours_eq_N16_vendored] <;> exact_mod_cast hrow
  · rw [hcusp]
    congr 1
    obtain ⟨k, hk⟩ := hdvd
    have hk' : (((rank16 nbrOdd).nbr p 0 1 / 405 : ℕ) : ℚ) = ((rank16 nbrOdd).nbr p 0 1 : ℚ) / 405 := by
      rw [hk, Nat.mul_div_cancel_left _ (by norm_num)]
      push_cast
      ring
    rw [hk', hC p hp hp2, d16Neighbours_eq_N16_vendored]
    linear_combination N16_sub_mu16_vendored p

/-- **The rank-16 holonomy from the genus and `ρ_Δ`.** If the rank-16 gluing satisfies Ward and reciprocity at every
prime and has the `D16⁺`-neighbour count `CountCL` at every odd prime, and Deligne's `ρ_Δ` exists at one prime `ℓ`, then
`GlobalHolonomy (rank16 nbrOdd)`. On the proof path it is the rank-16 global holonomy with the genus's own neighbour data
and one cited representation, `ρ_Δ`. -/
theorem globalHolonomy_rank16_of_count_vendored (nbrOdd : ℕ → Fin 2 → Fin 2 → ℕ) (hW : WardBalanced16 nbrOdd)
    (hC : CountCL nbrOdd) (ℓ : ℕ) [Fact ℓ.Prime] (hD : DeligneDelta ℓ) : GlobalHolonomy (rank16 nbrOdd) :=
  globalHolonomy_rank16_of_nodes_vendored nbrOdd (clSpectrum_of_count_vendored nbrOdd hW hC) ℓ hD

/-- **The count at 2 is the measured one.** `405 · (1 + 2 + 4 + 8)(1 + 2¹¹ − τ(2)) / 691 = 18225`, the record's
`D16⁺`-neighbour count of `E8 ⊕ E8` at 2 (`nbr16Two 0 1`). On the proof path it checks the count formula against the
receipt at the one prime where the genus's counts are measured. -/
theorem count_two_vendored :
    (nbr16Two 0 1 : ℚ) = 405 * ((1 + 2 + 2 ^ 2 + 2 ^ 3) * (1 + (2 : ℚ) ^ 11 - tau 2)) / 691 := by
  rw [tau_two_vendored]
  norm_num [nbr16Two]

/-- **The prediction at 3.** `405 · (1 + 3 + 9 + 27)(1 + 3¹¹ − τ(3)) / 691 = 4147200` `D16⁺`-neighbours of `E8 ⊕ E8` at
3, out of `d16Neighbours 3 = 7176640`. On the proof path it is the value a 3-neighbour count would test. -/
theorem count_three_vendored :
    405 * ((1 + 3 + 3 ^ 2 + 3 ^ 3) * (1 + (3 : ℚ) ^ 11 - tau 3)) / 691 = 4147200 ∧ d16Neighbours 3 = 7176640 := by
  rw [tau_three_vendored]
  refine ⟨by norm_num, by decide⟩

end RH.GluedGenus

#print axioms RH.GluedGenus.d16Neighbours_eq_N16_vendored
#print axioms RH.GluedGenus.clSpectrum_of_count_vendored
#print axioms RH.GluedGenus.globalHolonomy_rank16_of_count_vendored
#print axioms RH.GluedGenus.count_two_vendored
#print axioms RH.GluedGenus.count_three_vendored
