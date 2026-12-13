-- VENDORED from intake/raw/plans_2026-12-12/glued_genus/Ladder.lean@5319d6615 (whole file; commit 5319d6615, plans 2026-12-12/glued genus: Ladder): the module laid out at Gate A as Plans.Dec12.Ladder, minus the
-- declarations frozen in ['Def_U64_Ladder'], namespaces {} applied, node theorems renamed `_vendored`.
-- Generator: scripts/pipeline/vendor.py unit64. Do not edit; regenerate.
import Vendor.Dec12.GluedGenus
import Theorems.Thm_RH_LadderRing_tau_values
import Theorems.Thm_RH_LadderRing_qExpansion_discriminant_coeff_tau
import Definitions.Def_U64_GluedGenus
import Definitions.Def_U64_Ladder

/-!
# The `n − 1` centre: gluing eigenvalues as ladders

For a genus of rank `2n`, every gluing eigenvalue at `p` is `p^{n−1}` times the trace of a sum of ladders: `[d]` is the
`d`-step ladder with exponents `(d−1)/2, (d−3)/2, …, −(d−1)/2` of `p`. In terms of `s = √p` its trace is
`ladder d s = ∑_{j<d} s^{2j−(d−1)}`, with integer exponents of `s`.
- The photon (constant eigenvector) has parameter `[2n−1] ⊕ [1]`, eigenvalue `p^{n−1}(tr[2n−1] + 1)`, which is
  `1 + p + ⋯ + p^{2n−2} + p^{n−1}` (`photon_centre`). At rank 8 it is `e8Neighbours` (`photonEigen_four`); at rank 16 and
  `p = 2` it is `32895`, the measured constant eigenvalue (`hecke_rank16_two_photon`).
- The matter of rank 16 has parameter `Δ₁₁[4] ⊕ [7] ⊕ [1]` (Chenevier–Lannes; cited, not checked here). With Deligne's
  normalisation `τ(p) p^{−11/2}` of `Δ`, clearing the `√p`'s gives `τ(p)(1 + p + p² + p³) + p⁴ + ⋯ + p¹⁰ + p⁷`
  (`matter16_centre`). At `p = 2`, with `τ(2) = −24` read off Mathlib's `Δ` (`discriminant_coeff_two`), it is `1800`, the
  measured cusp eigenvalue (`hecke_rank16_two_matter`). At `p = 3` the formula predicts `100800` (`matterEigen16_three`);
  not tested by a 3-neighbour count.
-/

namespace RH.GluedGenus

open Finset




/-- **Centring a ladder.** `s^{d−1} · tr[d] = 1 + s² + ⋯ + s^{2(d−1)}`: multiplying the `d`-step ladder by the top of its
own spin clears the half-integer exponents. On the proof path it is the step from a ladder to an integer eigenvalue. -/
theorem centre_ladder_vendored (d : ℕ) (hd : 1 ≤ d) {s : ℝ} (hs : s ≠ 0) :
    s ^ (d - 1) * ladder d s = ∑ j ∈ range d, (s ^ 2) ^ j := by
  rw [ladder, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [← zpow_natCast, ← zpow_add₀ hs, ← pow_mul, ← zpow_natCast]
  congr 1
  push_cast [Nat.cast_sub hd]
  ring

/-- `tr[1] = 1`. -/
theorem ladder_one_vendored (s : ℝ) : ladder 1 s = 1 := by simp [ladder]




/-- **The photon at the centre `n − 1`.** For `n ≥ 1` and `p = s²`, `s ≠ 0`: `p^{n−1} · (tr[2n−1] + tr[1])` is
`1 + p + ⋯ + p^{2n−2} + p^{n−1}`. On the proof path it reads the constant eigenvalue of a rank-`2n` genus as the parameter
`[2n−1] ⊕ [1]` centred at `n − 1`. -/
theorem photon_centre_vendored (n : ℕ) (hn : 1 ≤ n) {s : ℝ} (hs : s ≠ 0) :
    (s ^ 2) ^ (n - 1) * (ladder (2 * n - 1) s + ladder 1 s) =
      ∑ j ∈ range (2 * n - 1), (s ^ 2) ^ j + (s ^ 2) ^ (n - 1) := by
  have h := centre_ladder_vendored (2 * n - 1) (by omega) hs
  have he : (s ^ 2) ^ (n - 1) = s ^ (2 * n - 1 - 1) := by
    rw [← pow_mul]
    congr 1
    omega
  rw [ladder_one_vendored, mul_add, mul_one, he, h]

/-- **The photon at the centre, with `s = √p`.** For a natural `p > 0`, `p^{n−1} · (tr[2n−1] + tr[1])` at `s = √p` is
`photonEigen n p`. -/
theorem photon_centre_sqrt_vendored (n : ℕ) (hn : 1 ≤ n) (p : ℕ) (hp : 0 < p) :
    (p : ℝ) ^ (n - 1) * (ladder (2 * n - 1) (Real.sqrt p) + ladder 1 (Real.sqrt p)) = (photonEigen n p : ℝ) := by
  have hs : Real.sqrt p ≠ 0 := (Real.sqrt_pos.2 (by exact_mod_cast hp)).ne'
  have h2 : Real.sqrt p ^ 2 = (p : ℝ) := Real.sq_sqrt (by positivity)
  have := photon_centre_vendored n hn hs
  rw [h2] at this
  rw [this, photonEigen]
  push_cast
  rfl

/-- At rank 8 the photon eigenvalue is `e8Neighbours`: `1 + p + ⋯ + p⁶ + p³`. -/
theorem photonEigen_four_vendored (p : ℕ) : photonEigen 4 p = e8Neighbours p := rfl

/-- At rank 16 and `p = 2` the photon eigenvalue is `32895`. -/
theorem photonEigen_eight_two_vendored : photonEigen 8 2 = 32895 := by decide

/-- **The rank-16 photon at 2.** The constant vector is an eigenvector of the rank-16 gluing at 2 with eigenvalue
`photonEigen 8 2`. On the proof path it matches the measured eigenvalue with `[15] ⊕ [1]` centred at `7`. -/
theorem hecke_rank16_two_photon_vendored (nbrOdd : ℕ → Fin 2 → Fin 2 → ℕ) :
    (heckeAt (rank16 nbrOdd) 2).mulVec ![1, 1] = ((photonEigen 8 2 : ℕ) : ℚ) • ![1, 1] := by
  rw [photonEigen_eight_two_vendored]
  exact_mod_cast hecke_rank16_two_const_vendored nbrOdd




/-- **The rank-16 matter at the centre `7`.** For `p = s²`, `s ≠ 0`, and any `t`: `p⁷ · (t p^{−11/2} tr[4] + tr[7] +
tr[1])` is `t(1 + p + p² + p³) + p⁴ + ⋯ + p¹⁰ + p⁷`. On the proof path it clears the `√p`'s of the parameter
`Δ₁₁[4] ⊕ [7] ⊕ [1]` (with Deligne's normalisation `τ(p) p^{−11/2}` of `Δ`) into the integer eigenvalue. -/
theorem matter16_centre_vendored (t : ℝ) {s : ℝ} (hs : s ≠ 0) :
    (s ^ 2) ^ 7 * (t * s ^ (-11 : ℤ) * ladder 4 s + ladder 7 s + ladder 1 s) =
      t * (1 + s ^ 2 + (s ^ 2) ^ 2 + (s ^ 2) ^ 3) + ∑ j ∈ range 7, (s ^ 2) ^ (j + 4) + (s ^ 2) ^ 7 := by
  simp only [ladder, sum_range_succ, sum_range_zero]
  norm_num
  field_simp

/-- `RH.LadderRing.tauc 2 = −24` and `tauc 3 = 252`. -/
theorem tauc_two_three_vendored : RH.LadderRing.tauc 2 = -24 ∧ RH.LadderRing.tauc 3 = 252 := by
  have h2 := congrArg (fun l => l.getD 2 0) RH.LadderRing.tau_values
  have h3 := congrArg (fun l => l.getD 3 0) RH.LadderRing.tau_values
  simp only [RH.LadderRing.lst] at h2 h3
  exact ⟨by simpa using h2, by simpa using h3⟩

open UpperHalfPlane MatrixGroups ModularForm EisensteinSeries ModularFormClass in
/-- **`τ(2) = −24` from Mathlib's `Δ`.** The `q²`-coefficient of `ModularForm.discriminant` is `−24`
(`RH.LadderRing.qExpansion_discriminant_coeff_tau`, `RH.LadderRing.tau_values`). On the proof path it is the matter's
`Δ`-input at `p = 2`. -/
theorem discriminant_coeff_two_vendored :
    (qExpansion 1 ModularForm.discriminant).coeff 2 = (-24 : ℂ) := by
  rw [RH.LadderRing.qExpansion_discriminant_coeff_tau 2 (by norm_num), tauc_two_three_vendored.1]
  push_cast
  rfl

/-- At `p = 2` with `τ(2) = −24` the matter eigenvalue is `1800`. -/
theorem matterEigen16_two_vendored : matterEigen16 (RH.LadderRing.tauc 2) 2 = 1800 := by
  rw [tauc_two_three_vendored.1]
  norm_num [matterEigen16, sum_range_succ]

/-- **The rank-16 matter at 2.** The vector `(405, −286)` is an eigenvector of the rank-16 gluing at 2 with eigenvalue
`matterEigen16 (τ(2)) 2`. On the proof path it matches the measured cusp eigenvalue with `Δ₁₁[4] ⊕ [7] ⊕ [1]` centred
at `7`. -/
theorem hecke_rank16_two_matter_vendored (nbrOdd : ℕ → Fin 2 → Fin 2 → ℕ) :
    (heckeAt (rank16 nbrOdd) 2).mulVec ![405, -286] =
      matterEigen16 (RH.LadderRing.tauc 2) 2 • ![405, -286] := by
  rw [matterEigen16_two_vendored]
  exact hecke_rank16_two_cusp_vendored nbrOdd

/-- **The prediction at 3.** With `τ(3) = 252` the matter eigenvalue of rank 16 at `p = 3` is
`252 · 40 + 81 · 1093 + 2187 = 100800`. On the proof path it is the value a 3-neighbour count would test. -/
theorem matterEigen16_three_vendored : matterEigen16 (RH.LadderRing.tauc 3) 3 = 100800 := by
  rw [tauc_two_three_vendored.2]
  norm_num [matterEigen16, sum_range_succ]

/-- **The two spins fit.** `Δ`'s own spin `(12 − 1)/2` plus the top step `(4 − 1)/2` of its 4-ladder is the centre
`8 − 1` of rank 16: `11/2 + 3/2 = 7`. On the proof path it is why the matter's `Δ` (weight 12, Frobenius radius
`p^{11/2}`, Deligne) sits at the genus's centre `n − 1 = 7` once its 4-ladder is climbed. -/
theorem spins_fit_vendored : ((12 : ℚ) - 1) / 2 + ((4 : ℚ) - 1) / 2 = 8 - 1 := by norm_num

end RH.GluedGenus

#print axioms RH.GluedGenus.centre_ladder_vendored
#print axioms RH.GluedGenus.ladder_one_vendored
#print axioms RH.GluedGenus.photon_centre_vendored
#print axioms RH.GluedGenus.photon_centre_sqrt_vendored
#print axioms RH.GluedGenus.photonEigen_four_vendored
#print axioms RH.GluedGenus.photonEigen_eight_two_vendored
#print axioms RH.GluedGenus.hecke_rank16_two_photon_vendored
#print axioms RH.GluedGenus.matter16_centre_vendored
#print axioms RH.GluedGenus.discriminant_coeff_two_vendored
#print axioms RH.GluedGenus.tauc_two_three_vendored
#print axioms RH.GluedGenus.matterEigen16_two_vendored
#print axioms RH.GluedGenus.hecke_rank16_two_matter_vendored
#print axioms RH.GluedGenus.matterEigen16_three_vendored
#print axioms RH.GluedGenus.spins_fit_vendored
