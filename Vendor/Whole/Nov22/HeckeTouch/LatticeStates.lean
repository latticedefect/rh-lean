-- MOVED from intake/raw/plans_2026-11-22/hecke_touch/LatticeStates.lean@b75b7a677 (whole file, raw).
import Vendor.Nov22.ErgoTemp
import Vendor.Whole.Nov16.HawkingPage
import Theorems.Thm_RH_FoldOrbits_rungDefinite_of_gt_four
import Theorems.Thm_RH_FoldOrbits_not_rungDefinite_twelve_add

/-!
# The lattice states: ground `8`, transition `16`, excited `24`

The lattice rungs `D = 8, 16, 24` (the theta series of `E₈`, of `E₈ ⊕ E₈` and `D₁₆⁺`, of the Niemeier lattices) as three states
of one cycle `8 → 16 → 24 → 16 → 8`:
- each is deconfined and defect-free: no zero of its rung function on its corner line (`states_free`);
- between them the only defects are the rungs `12` and `20` (`defects_between`), trivial zeros of `ζ` on the corner;
- each is a Kerr hole with inner horizon `½` and outer horizon (spin axis) `7/2`, `15/2`, `23/2` (`state_horizons`), surface
  gravity `3/28`, `7/120`, `11/276` (`state_kappa`, the ground hottest) and horizon area over four `14π`, `60π`, `138π`
  (`state_entropy`);
- gluing adds spin axes plus one half: `16 = 8 + 8`, `24 = 16 + 8` (`state_gluing`, from `RH.HawkingPage.rung_join`);
- the Hawking–Page temperature `2^{D/4} + 2^{1−D/4}` of the three states is `9/2`, `129/8`, `2049/32`, the photon's Hecke eigenvalue
  `1 + 2^{D/2−1}` at `2` scaled by `2^{1−D/4}` (`state_temperature`).
-/

set_option autoImplicit false

noncomputable section

namespace RH.LatticeStates

/-- **The three states are deconfined and defect-free**: for `D = 8, 16, 24` the free theory on `S³` is past its Hagedorn point
(`1 < z(y_D)`) and the rung is definite, with no zero of `ζ(w) ζ(w − D/2 + 1)` on its corner line `Re w = D/4`
(`RH.HawkingPage.lattice_rungs_deconfined`). -/
theorem states_free :
    (1 < RH.HawkingPage.z (RH.HawkingPage.yRung 8) ∧ RH.FoldOrbits.RungDefinite 8) ∧
      (1 < RH.HawkingPage.z (RH.HawkingPage.yRung 16) ∧ RH.FoldOrbits.RungDefinite 16) ∧
      (1 < RH.HawkingPage.z (RH.HawkingPage.yRung 24) ∧ RH.FoldOrbits.RungDefinite 24) := by
  obtain ⟨h, -⟩ := RH.HawkingPage.lattice_rungs_deconfined
  refine ⟨?_, ?_, ?_⟩
  · have := h 1 le_rfl; norm_num at this; exact this
  · have := h 2 (by norm_num); norm_num at this; exact this
  · have := h 3 (by norm_num); norm_num at this; exact this

/-- **Between the states the only defects are `12` and `20`**: the rungs `12` and `20` are not definite (a trivial zero of `ζ`
on the corner, `RH.FoldOrbits.not_rungDefinite_twelve_add`), and every other rung from the ground `8` to the excited `24` is
definite (`RH.FoldOrbits.rungDefinite_of_gt_four`). -/
theorem defects_between :
    ¬ RH.FoldOrbits.RungDefinite 12 ∧ ¬ RH.FoldOrbits.RungDefinite 20 ∧
      ∀ D : ℝ, 8 ≤ D → D ≤ 24 → D ≠ 12 → D ≠ 20 → RH.FoldOrbits.RungDefinite D := by
  refine ⟨?_, ?_, ?_⟩
  · have := RH.FoldOrbits.not_rungDefinite_twelve_add 0; norm_num at this; exact this
  · have := RH.FoldOrbits.not_rungDefinite_twelve_add 1; norm_num at this; exact this
  · intro D h8 h24 h12 h20
    refine RH.FoldOrbits.rungDefinite_of_gt_four (by linarith) fun n hn => ?_
    rcases Nat.lt_or_ge n 2 with h | h
    · interval_cases n
      · exact h12 (by rw [hn]; norm_num)
      · exact h20 (by rw [hn]; norm_num)
    · have : (2 : ℝ) ≤ n := by exact_mod_cast h
      linarith

/-- **The three states as Kerr holes**: the hole of the rung `D` (`M = D/4`, `a = √(D − 1)/2`) has inner horizon `½` and outer
horizon `(D − 1)/2`, so `7/2`, `15/2`, `23/2` for `D = 8, 16, 24` (`RH.Bootstrap.Kerr.rung_horizons`). -/
theorem state_horizons :
    (RH.KerrComplexTime.rp 2 (Real.sqrt 7 / 2) = 7 / 2 ∧ RH.KerrComplexTime.rm 2 (Real.sqrt 7 / 2) = 1 / 2) ∧
      (RH.KerrComplexTime.rp 4 (Real.sqrt 15 / 2) = 15 / 2 ∧ RH.KerrComplexTime.rm 4 (Real.sqrt 15 / 2) = 1 / 2) ∧
      (RH.KerrComplexTime.rp 6 (Real.sqrt 23 / 2) = 23 / 2 ∧ RH.KerrComplexTime.rm 6 (Real.sqrt 23 / 2) = 1 / 2) := by
  have h7 := RH.Bootstrap.Kerr.rung_horizons (p := 7) (by norm_num)
  have h15 := RH.Bootstrap.Kerr.rung_horizons (p := 15) (by norm_num)
  have h23 := RH.Bootstrap.Kerr.rung_horizons (p := 23) (by norm_num)
  norm_num at h7 h15 h23
  exact ⟨h7, h15, h23⟩

/-- **Their surface gravities**: `κ₊ = 3/28`, `7/120`, `11/276` for `D = 8, 16, 24` (`RH.ErgoTemp.surface_gravity_prime` at
`p = 7, 15, 23`), strictly decreasing: the ground state is the hottest of the three. -/
theorem state_kappa :
    RH.KerrComplexTime.kp 2 (Real.sqrt 7 / 2) = 3 / 28 ∧ RH.KerrComplexTime.kp 4 (Real.sqrt 15 / 2) = 7 / 120 ∧
      RH.KerrComplexTime.kp 6 (Real.sqrt 23 / 2) = 11 / 276 ∧ (11 / 276 : ℝ) < 7 / 120 ∧ (7 / 120 : ℝ) < 3 / 28 := by
  have h7 := (RH.ErgoTemp.surface_gravity_prime (p := 7) (by norm_num)).1
  have h15 := (RH.ErgoTemp.surface_gravity_prime (p := 15) (by norm_num)).1
  have h23 := (RH.ErgoTemp.surface_gravity_prime (p := 23) (by norm_num)).1
  norm_num at h7 h15 h23
  exact ⟨h7, h15, h23, by norm_num, by norm_num⟩

/-- **Their horizon areas over four**: `r₊² + a² = 14`, `60`, `138` for `D = 8, 16, 24`, so `S = A/4 = π(r₊² + a²)` is `14π`,
`60π`, `138π` (units `G = c = ħ = k = 1`). -/
theorem state_entropy :
    (7 / 2 : ℝ) ^ 2 + (Real.sqrt 7 / 2) ^ 2 = 14 ∧ (15 / 2 : ℝ) ^ 2 + (Real.sqrt 15 / 2) ^ 2 = 60 ∧
      (23 / 2 : ℝ) ^ 2 + (Real.sqrt 23 / 2) ^ 2 = 138 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [div_pow (Real.sqrt 7), Real.sq_sqrt (by norm_num)]; norm_num
  · rw [div_pow (Real.sqrt 15), Real.sq_sqrt (by norm_num)]; norm_num
  · rw [div_pow (Real.sqrt 23), Real.sq_sqrt (by norm_num)]; norm_num

/-- **Gluing adds spin axes plus one half**: `spinAxis 16 = spinAxis 8 + spinAxis 8 + ½` and
`spinAxis 24 = spinAxis 16 + spinAxis 8 + ½` (`RH.HawkingPage.rung_join`); the spin axes are `7/2`, `15/2`, `23/2`, and without the
half they count `3`, `7`, `11` rotation planes. -/
theorem state_gluing :
    RH.FoldOrbits.spinAxis 16 = RH.FoldOrbits.spinAxis 8 + RH.FoldOrbits.spinAxis 8 + 1 / 2 ∧
      RH.FoldOrbits.spinAxis 24 = RH.FoldOrbits.spinAxis 16 + RH.FoldOrbits.spinAxis 8 + 1 / 2 ∧
      RH.FoldOrbits.spinAxis 8 - 1 / 2 = 3 ∧ RH.FoldOrbits.spinAxis 16 - 1 / 2 = 7 ∧
      RH.FoldOrbits.spinAxis 24 - 1 / 2 = 11 := by
  have j1 := (RH.HawkingPage.rung_join (D₁ := 8) (D₂ := 8) (by norm_num) (by norm_num)).2.1
  have j2 := (RH.HawkingPage.rung_join (D₁ := 16) (D₂ := 8) (by norm_num) (by norm_num)).2.1
  norm_num at j1 j2
  refine ⟨j1, j2, ?_, ?_, ?_⟩ <;> unfold RH.FoldOrbits.spinAxis <;> norm_num

/-- **Their Hawking–Page temperatures are the photon's Hecke eigenvalues**: `rungTemp D = 2^{D/4} + 2^{1−D/4}` is `9/2`, `129/8`,
`2049/32` for `D = 8, 16, 24`, that is `(1 + 2^{D/2−1}) · 2^{1−D/4}` with `1 + 2^{D/2−1} = 9, 129, 2049` the eigenvalue of `T₂` on
the Eisenstein (photon) vector of weight `D/2`. -/
theorem state_temperature :
    RH.HorizonWindow.rungTemp 8 = 9 / 2 ∧ RH.HorizonWindow.rungTemp 16 = 129 / 8 ∧
      RH.HorizonWindow.rungTemp 24 = 2049 / 32 ∧
      (9 / 2 : ℝ) = (1 + 2 ^ 3) * 2 ^ (-1 : ℤ) ∧ (129 / 8 : ℝ) = (1 + 2 ^ 7) * 2 ^ (-3 : ℤ) ∧
      (2049 / 32 : ℝ) = (1 + 2 ^ 11) * 2 ^ (-5 : ℤ) := by
  have e : ∀ (a : ℕ) (b : ℕ), RH.HorizonWindow.rungTemp (4 * a) = (2 : ℝ) ^ a + (2 : ℝ) ^ (1 - (a : ℝ)) := by
    intro a b
    unfold RH.HorizonWindow.rungTemp
    rw [show (4 * (a : ℝ)) / 4 = (a : ℝ) by ring, Real.rpow_natCast]
  have h8 := e 2 0; have h16 := e 4 0; have h24 := e 6 0
  norm_num at h8 h16 h24
  refine ⟨?_, ?_, ?_, by norm_num, by norm_num, by norm_num⟩
  · rw [show (8 : ℝ) = 4 * (2 : ℕ) by norm_num, e 2 0]
    rw [show (1 : ℝ) - ((2 : ℕ) : ℝ) = -1 by norm_num, Real.rpow_neg_one]; norm_num
  · rw [show (16 : ℝ) = 4 * (4 : ℕ) by norm_num, e 4 0]
    rw [show (1 : ℝ) - ((4 : ℕ) : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by norm_num), Real.rpow_natCast]
    norm_num
  · rw [show (24 : ℝ) = 4 * (6 : ℕ) by norm_num, e 6 0]
    rw [show (1 : ℝ) - ((6 : ℕ) : ℝ) = -((5 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by norm_num), Real.rpow_natCast]
    norm_num

end RH.LatticeStates
