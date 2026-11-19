-- VENDORED from intake/raw/plans_2026-11-19/coin_door/CoinDoor.lean@d43ab88ef (whole file, sealed as it is; source sha256 b43007c2b65414ab1b3e30aa5a179dec1f8f9882b992f4f0965b7a51eab28253): only the import lines are mapped to the
-- build's modules.
-- Generator: scripts/seal_whole.py. Do not edit; regenerate.
import Mathlib
import Vendor.Nov01.Hadamard
import Theorems.Thm_RH_Thesis_Xi_xi_zero_iff
import Theorems.Thm_RH_Counting_C_completedRiemannZeta_critical_im
import Theorems.Thm_RH_riemann_hypothesis_of_zeta_ne_zero

/-!
# The coin door

The completed zeta function on the critical line is real (`completedRiemannZeta_critical_im`), so it is a real function of
the height, the coin `coin t = Λ(½ + it)`. Its zeros are exactly the zeros of `ζ` on the critical line (`coin_eq_zero_iff`),
and a flip of the coin is a zero across which it changes sign. The owed zeros up to height `T` are the zeros of `ζ` in the
critical strip with `|Im| ≤ T`; there are finitely many (`owed_finite`). The door `riemannHypothesis_of_flips_pay` says that
if, at every height, the coin flips at least as often as there are owed zeros, then the Riemann hypothesis holds: every flip
is a zero on the line, and a finite set of zeros that the zeros on the line already match in number has no zero off it.
`rh_iff_coin_pays` says the same with the coin's zeros in place of its flips, as an equivalence.
-/

set_option autoImplicit false
noncomputable section

namespace RH.CoinDoor

open Complex Set

/-- The coin: the completed zeta function `Λ(½ + it)` at height `t`, a real number because `Λ` is real on the critical
line. It is the real function whose sign changes the route counts. -/
def coin (t : ℝ) : ℝ := (completedRiemannZeta (1 / 2 + (t : ℂ) * I)).re

/-- The coin's value is the completed zeta function itself: its imaginary part vanishes. Part of the coin route. -/
theorem coin_eq (t : ℝ) : ((coin t : ℝ) : ℂ) = completedRiemannZeta (1 / 2 + (t : ℂ) * I) := by
  apply Complex.ext
  · simp only [coin, Complex.ofReal_re]
  · rw [Complex.ofReal_im]; exact (RH.Counting.C.completedRiemannZeta_critical_im t).symm

/-- The coin vanishes at height `t` exactly when `ζ(½ + it) = 0`. Part of the coin route: the coin's zeros are the zeros
of `ζ` on the critical line. -/
theorem coin_eq_zero_iff (t : ℝ) : coin t = 0 ↔ riemannZeta (1 / 2 + (t : ℂ) * I) = 0 := by
  have hre : (0 : ℝ) < (1 / 2 + (t : ℂ) * I).re := by simp
  have hne : (1 / 2 + (t : ℂ) * I) ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this
  have hG := Complex.Gammaℝ_ne_zero_of_re_pos hre
  rw [riemannZeta_def_of_ne_zero hne, div_eq_zero_iff, or_iff_left hG, ← coin_eq, Complex.ofReal_eq_zero]

/-- A flip of a real function `f` at `t`: `f t = 0`, and on some interval around `t` the values of `f` just left of `t`
and just right of `t` have opposite strict signs. The event the coin route counts. -/
def FlipAt (f : ℝ → ℝ) (t : ℝ) : Prop :=
  f t = 0 ∧ ∃ δ > 0, ∀ a ∈ Ioo (t - δ) t, ∀ b ∈ Ioo t (t + δ), f a * f b < 0

/-- The owed zeros up to height `T`: the zeros of `ζ` in the critical strip `0 < Re < 1` with `|Im| ≤ T`. The count the
coin's flips have to match. -/
def Owed (T : ℝ) : Set ℂ := {ρ | riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T}

/-- The coin's zeros up to height `T`: the heights `t ∈ [−T, T]` with `coin t = 0`. Part of the coin route. -/
def Paid (T : ℝ) : Set ℝ := {t | t ∈ Icc (-T) T ∧ coin t = 0}

/-- The coin's flips up to height `T`: the heights `t ∈ [−T, T]` at which the coin flips. Part of the coin route. -/
def Flips (T : ℝ) : Set ℝ := {t | t ∈ Icc (-T) T ∧ FlipAt coin t}

/-- The point `½ + it` of the critical line at height `t`. -/
def linePt (t : ℝ) : ℂ := 1 / 2 + (t : ℂ) * I

/-- Every flip of the coin is a zero of the coin. Part of the coin route. -/
theorem flips_subset_paid (T : ℝ) : Flips T ⊆ Paid T := fun _ ht => ⟨ht.1, ht.2.1⟩

/-- The coin's zeros, placed on the critical line, are owed zeros. Part of the coin route. -/
theorem linePt_paid_subset_owed (T : ℝ) : linePt '' Paid T ⊆ Owed T := by
  rintro _ ⟨t, ⟨⟨h1, h2⟩, hz⟩, rfl⟩
  refine ⟨(coin_eq_zero_iff t).1 hz, by simp [linePt], by norm_num [linePt], ?_⟩
  simp only [linePt, add_im, mul_im, ofReal_re, ofReal_im, I_re, I_im]
  norm_num
  exact abs_le.2 ⟨h1, h2⟩

/-- Distinct heights give distinct points of the critical line. Part of the coin route. -/
theorem linePt_injective : Function.Injective linePt := by
  intro a b h
  have := congrArg Complex.im h
  simpa [linePt] using this

/-- There are finitely many owed zeros up to any height: they are zeros of `ξ` in a ball. Part of the coin route. -/
theorem owed_finite (T : ℝ) : (Owed T).Finite := by
  have hfin := (RH.Thesis.Xi.xiZeros_finite_norm_le (1 + |T|)).image Subtype.val
  refine hfin.subset ?_
  rintro ρ ⟨hz, h0, h1, hT⟩
  have hxi : RH.Thesis.Xi.xi ρ = 0 := (RH.Thesis.Xi.xi_zero_iff ρ).2 ⟨hz, h0, h1⟩
  refine ⟨⟨ρ, hxi⟩, ?_, rfl⟩
  show ‖ρ‖ ≤ 1 + |T|
  calc ‖ρ‖ ≤ |ρ.re| + |ρ.im| := Complex.norm_le_abs_re_add_abs_im ρ
    _ ≤ 1 + |T| := by
      have : |ρ.re| ≤ 1 := abs_le.2 ⟨by linarith, h1.le⟩
      have : |ρ.im| ≤ |T| := hT.trans (le_abs_self T)
      linarith

/-- If the owed zeros up to height `T` are no more than the coin's zeros there, every owed zero up to `T` is on the
critical line. Part of the coin route: the count closes the gap. -/
theorem owed_eq_of_le (T : ℝ) (h : (Owed T).encard ≤ (Paid T).encard) : Owed T = linePt '' Paid T := by
  refine ((owed_finite T).eq_of_subset_of_encard_le' (linePt_paid_subset_owed T) ?_).symm
  rw [(linePt_injective.injOn).encard_image]
  exact h

/-- **The coin door.** If at every height `T ≥ 0` the owed zeros (the zeros of `ζ` in the critical strip with
`|Im| ≤ T`) are no more in number than the coin's flips up to `T`, then Mathlib's `RiemannHypothesis` holds. This is the
door of the coin route: the phase owes a flip for every zero in the strip, and the open input is that the real coin
`Λ(½ + it)` pays every flip it owes. -/
theorem riemannHypothesis_of_flips_pay
    (h : ∀ T : ℝ, 0 ≤ T → (Owed T).encard ≤ (Flips T).encard) : RiemannHypothesis := by
  apply RH.riemann_hypothesis_of_zeta_ne_zero
  intro s hs hz
  have hs1 : s.re < 1 := by
    by_contra hge
    exact riemannZeta_ne_zero_of_one_le_re (not_lt.1 hge) hz
  set T := |s.im| with hT
  have hmem : s ∈ Owed T := ⟨hz, by linarith, hs1, le_rfl⟩
  have hle : (Owed T).encard ≤ (Paid T).encard :=
    (h T (abs_nonneg _)).trans (Set.encard_le_encard (flips_subset_paid T))
  rw [owed_eq_of_le T hle] at hmem
  obtain ⟨t, -, rfl⟩ := hmem
  simp [linePt] at hs

/-- **The coin door, as an equivalence.** Mathlib's `RiemannHypothesis` holds exactly when at every height `T ≥ 0` the
owed zeros are no more in number than the coin's zeros up to `T`. On the coin route it says the coin's zeros pay every
owed zero exactly when the Riemann hypothesis holds; with flips in place of zeros only one direction is stated
(`riemannHypothesis_of_flips_pay`), since a zero of even order is not a flip. -/
theorem rh_iff_coin_pays :
    RiemannHypothesis ↔ ∀ T : ℝ, 0 ≤ T → (Owed T).encard ≤ (Paid T).encard := by
  constructor
  · intro hRH T _
    have hsub : Owed T ⊆ linePt '' Paid T := by
      rintro ρ ⟨hz, h0, h1, hT⟩
      have hre : ρ.re = 1 / 2 := by
        refine hRH ρ hz ?_ ?_
        · rintro ⟨n, rfl⟩
          have : (-2 * ((n : ℂ) + 1)).re < 0 := by simp; linarith
          linarith
        · rintro rfl; norm_num at h1
      refine ⟨ρ.im, ⟨⟨(abs_le.1 hT).1, (abs_le.1 hT).2⟩, ?_⟩, ?_⟩
      · rw [coin_eq_zero_iff]
        have : (1 / 2 + (ρ.im : ℂ) * I) = ρ := by
          apply Complex.ext <;> simp [hre]
        rw [this]; exact hz
      · apply Complex.ext <;> simp [linePt, hre]
    calc (Owed T).encard ≤ (linePt '' Paid T).encard := Set.encard_le_encard hsub
      _ = (Paid T).encard := (linePt_injective.injOn).encard_image
  · intro h
    apply RH.riemann_hypothesis_of_zeta_ne_zero
    intro s hs hz
    have hs1 : s.re < 1 := by
      by_contra hge
      exact riemannZeta_ne_zero_of_one_le_re (not_lt.1 hge) hz
    have hmem : s ∈ Owed |s.im| := ⟨hz, by linarith, hs1, le_rfl⟩
    rw [owed_eq_of_le _ (h _ (abs_nonneg _))] at hmem
    obtain ⟨t, -, rfl⟩ := hmem
    simp [linePt] at hs

end RH.CoinDoor

#print axioms RH.CoinDoor.coin_eq_zero_iff
#print axioms RH.CoinDoor.owed_finite
#print axioms RH.CoinDoor.riemannHypothesis_of_flips_pay
#print axioms RH.CoinDoor.rh_iff_coin_pays
