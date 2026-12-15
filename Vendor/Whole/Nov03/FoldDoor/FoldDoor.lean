-- MOVED from intake/raw/plans_2026-11-03/fold_door/FoldDoor.lean@b75b7a677 (whole file, raw).
import Mathlib

/-!
# The fold door (fold_door, 2026-11-03)

For real `D > 2` the rung function is `M_D(w) := ζ(w) · ζ(w − D/2 + 1)` (the Eisenstein ladder):
the zeros of `ζ` appear on `Re w = ½` and, copied by the shift `D/2 − 1`, on `Re w = (D−1)/2` (the spin axis);
the midpoint of the two lines is `D/4`.  `RungDefinite D` says `M_D` has no zero on the midpoint line.

Proved (Mathlib only, standard axioms):
* `rungDefinite_gt_four_iff`: for `D > 4`, `RungDefinite D` holds exactly when `D ∉ {8n+12}`
  (at `D = 8n+12`, `t = 0` the shifted `ζ` meets the trivial zero `−2(n+1)`).  So the base
  `rungDefinite_of_gt_four` needs the hypothesis `∀ n, D ≠ 8n+12`; on `(4, 5]` it is unconditional
  (`rungDefinite_of_mem_Ioc_four_five`).
* `rh_of_foldStep`, `foldStep_of_rh`, `foldStep_iff_rh`: the downward-propagation door is exactly RH.
* `rungDefinite_iff_completed`: on the midpoint line `M_D = 0` iff the photon-free multiplier
  `(2π)^{-w} Γ(w) M_D(w)` of `attack_curves/Rung.lean` (`D = 8m`, `w = 2m + it`) vanishes.
* the spin-axis arithmetic: `S = (D−1)/2`, the shift `D/2 − 1 = S − ½`, the midpoint `D/4 = (½ + S)/2`.

The open step is the named Prop `FoldStep` (RH-strength, see `foldStep_iff_rh`).
-/

open Complex

namespace RH.FoldDoor

/-- The rung function `M_D(w) = ζ(w) ζ(w − D/2 + 1)`. -/
noncomputable def rungM (D : ℝ) (w : ℂ) : ℂ :=
  riemannZeta w * riemannZeta (w - (D : ℂ) / 2 + 1)

/-- The rung is definite: no zero of `M_D` on the midpoint line `Re w = D/4`. -/
def RungDefinite (D : ℝ) : Prop :=
  ∀ t : ℝ, rungM D ((D : ℂ) / 4 + t * I) ≠ 0

/-- **The fold step.**  Definiteness propagates downward in `D`: if every rung above `D` (up to `4 + 1`)
is definite, then definiteness holds on a whole interval `(D − ε, D]` just below.  (The pointwise form
`FoldStepPointwise` is weaker and does not by itself give an induction over the reals.) -/
def FoldStep : Prop :=
  ∀ D : ℝ, 2 < D → D ≤ 4 → (∀ D' : ℝ, D < D' → D' ≤ 4 + 1 → RungDefinite D') →
    ∃ ε : ℝ, 0 < ε ∧ ∀ D'' : ℝ, 2 < D'' → D - ε < D'' → D'' ≤ D → RungDefinite D''

/-- The literal pointwise form of the fold step (weaker). -/
def FoldStepPointwise : Prop :=
  ∀ D : ℝ, 2 < D → D ≤ 4 → (∀ D' : ℝ, D < D' → D' ≤ 4 + 1 → RungDefinite D') → RungDefinite D

/-! ## Spin-axis arithmetic -/

/-- Tom's spin count: `S = (D − 1)/2` spin planes (half-integers allowed). -/
noncomputable def spinAxis (D : ℝ) : ℝ := (D - 1) / 2

theorem spinAxis_shift (D : ℝ) : spinAxis D - 1 / 2 = D / 2 - 1 := by unfold spinAxis; ring

theorem spinAxis_midpoint (D : ℝ) : (1 / 2 + spinAxis D) / 2 = D / 4 := by unfold spinAxis; ring

theorem spinAxis_eight : spinAxis 8 = 7 / 2 := by unfold spinAxis; norm_num
theorem spinAxis_four : spinAxis 4 = 3 / 2 := by unfold spinAxis; norm_num
theorem spinAxis_two : spinAxis 2 = 1 / 2 := by unfold spinAxis; norm_num
theorem spinAxis_sixteen : spinAxis 16 = 15 / 2 := by unfold spinAxis; norm_num
theorem spinAxis_twentyfour : spinAxis 24 = 23 / 2 := by unfold spinAxis; norm_num

theorem rungM_eq_spin (D : ℝ) (w : ℂ) :
    rungM D w = riemannZeta w * riemannZeta (w - ((spinAxis D - 1 / 2 : ℝ) : ℂ)) := by
  unfold rungM
  rw [spinAxis_shift]
  congr 2
  push_cast; ring

/-- A zero `ρ` of `ζ` is copied to `ρ + (S − ½)`: a zero of `M_D` (on `Re = S` when `Re ρ = ½`). -/
theorem rungM_copy_zero (D : ℝ) {ρ : ℂ} (hρ : riemannZeta ρ = 0) :
    rungM D ρ = 0 ∧ rungM D (ρ + ((spinAxis D - 1 / 2 : ℝ) : ℂ)) = 0 := by
  constructor
  · unfold rungM; rw [hρ, zero_mul]
  · rw [rungM_eq_spin]; simp [hρ]

theorem copy_re (D : ℝ) (ρ : ℂ) :
    (ρ + ((spinAxis D - 1 / 2 : ℝ) : ℂ)).re = ρ.re + (spinAxis D - 1 / 2) := by simp

/-! ## The midpoint-line form -/

theorem rungDefinite_iff (D : ℝ) :
    RungDefinite D ↔ ∀ t : ℝ, riemannZeta ((D : ℂ) / 4 + t * I) ≠ 0 ∧
      riemannZeta (1 - (D : ℂ) / 4 + t * I) ≠ 0 := by
  unfold RungDefinite rungM
  refine forall_congr' fun t => ?_
  have : (D : ℂ) / 4 + t * I - (D : ℂ) / 2 + 1 = 1 - (D : ℂ) / 4 + t * I := by ring
  rw [this, mul_ne_zero_iff]

/-- The completed (photon-free) multiplier `(2π)^{-w} Γ(w) M_D(w)`. -/
noncomputable def completedRung (D : ℝ) (w : ℂ) : ℂ :=
  (2 * (Real.pi : ℂ)) ^ (-w) * Gamma w * rungM D w

/-- On the midpoint line (`D > 0`) the completed multiplier vanishes iff `M_D` does. -/
theorem rungDefinite_iff_completed {D : ℝ} (hD : 0 < D) :
    RungDefinite D ↔ ∀ t : ℝ, completedRung D ((D : ℂ) / 4 + t * I) ≠ 0 := by
  refine forall_congr' fun t => ?_
  have hre : 0 < ((D : ℂ) / 4 + t * I).re := by simp; linarith
  have h1 : (2 * (Real.pi : ℂ)) ^ (-((D : ℂ) / 4 + t * I)) ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff]
    push Not
    intro h; exfalso; simp [Real.pi_ne_zero] at h
  have h2 : Gamma ((D : ℂ) / 4 + t * I) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hre
  unfold completedRung
  constructor
  · exact mul_ne_zero (mul_ne_zero h1 h2)
  · intro h hz; apply h; rw [hz, mul_zero]

/-! ## Zeta facts -/

/-- `ζ` has no zero in `Re s ≤ 0` other than the trivial ones. -/
theorem zeta_ne_zero_of_re_nonpos {s : ℂ} (h : s.re ≤ 0) (htriv : ¬∃ n : ℕ, s = -2 * (n + 1)) :
    riemannZeta s ≠ 0 := by
  by_cases h0 : s = 0
  · rw [h0, riemannZeta_zero]; norm_num
  intro hz
  have hre : 1 ≤ (1 - s).re := by simp; linarith
  have hs1 : ∀ n : ℕ, (1 - s) ≠ -n := by
    intro n hn
    have := congrArg Complex.re hn
    simp at this
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  have hs2 : (1 - s) ≠ 1 := by
    intro hn; apply h0; linear_combination -hn
  have key := riemannZeta_one_sub hs1 hs2
  rw [sub_sub_cancel, hz] at key
  have hpi : (2 * (Real.pi : ℂ)) ≠ 0 := by simp [Real.pi_ne_zero]
  have hc : (2 * (Real.pi : ℂ)) ^ (-(1 - s)) ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff]; tauto
  have hG : Gamma (1 - s) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by linarith)
  have hZ : riemannZeta (1 - s) ≠ 0 := riemannZeta_ne_zero_of_one_le_re hre
  have hcos : Complex.cos (Real.pi * (1 - s) / 2) = 0 := by
    have h' : 2 * (2 * (Real.pi : ℂ)) ^ (-(1 - s)) * Gamma (1 - s) * Complex.cos (Real.pi * (1 - s) / 2)
        * riemannZeta (1 - s) = 0 := key.symm
    rcases mul_eq_zero.1 h' with h1 | h1
    · rcases mul_eq_zero.1 h1 with h2 | h2
      · exact absurd h2 (mul_ne_zero (mul_ne_zero two_ne_zero hc) hG)
      · exact h2
    · exact absurd h1 hZ
  obtain ⟨k, hk⟩ := Complex.cos_eq_zero_iff.1 hcos
  have hpi' : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hs : s = -2 * (k : ℂ) := by
    have : (Real.pi : ℂ) * (1 - s) = (2 * k + 1) * Real.pi := by linear_combination 2 * hk
    have := mul_right_cancel₀ hpi' (by linear_combination this : (1 - s) * (Real.pi : ℂ) = (2 * k + 1) * Real.pi)
    linear_combination -this
  have hkre : 0 ≤ k := by
    have := congrArg Complex.re hs
    simp at this
    have : (0 : ℝ) ≤ (k : ℝ) := by linarith
    exact_mod_cast this
  rcases (Int.eq_ofNat_of_zero_le hkre) with ⟨n, hn⟩
  subst hn
  rcases n with _ | n
  · apply h0; rw [hs]; simp
  · apply htriv
    exact ⟨n, by rw [hs]; push_cast; ring⟩

/-- Under RH, `ζ` has no zero with `0 ≤ Re s`, `Re s ≠ ½`. -/
theorem zeta_ne_zero_of_rh (hRH : RiemannHypothesis) {s : ℂ} (h0 : 0 ≤ s.re) (hne : s.re ≠ 1 / 2) :
    riemannZeta s ≠ 0 := by
  rcases le_or_gt 1 s.re with h1 | h1
  · exact riemannZeta_ne_zero_of_one_le_re h1
  rcases eq_or_lt_of_le h0 with h | h
  · apply zeta_ne_zero_of_re_nonpos h.symm.le
    rintro ⟨n, hn⟩
    have := congrArg Complex.re hn
    simp at this
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  intro hz
  apply hne
  refine hRH s hz ?_ ?_
  · rintro ⟨n, hn⟩
    have := congrArg Complex.re hn
    simp at this
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  · intro h; rw [h] at h1; simp at h1

/-! ## The base -/

theorem rungDefinite_gt_four_iff {D : ℝ} (hD : 4 < D) :
    RungDefinite D ↔ ∀ n : ℕ, D ≠ 8 * n + 12 := by
  rw [rungDefinite_iff]
  constructor
  · intro h n hn
    have := (h 0).2
    apply this
    have e : 1 - (D : ℂ) / 4 + ((0 : ℝ) : ℂ) * I = -2 * ((n + 1 : ℕ) - 1 + 1 : ℂ) := by
      rw [hn]; push_cast; ring
    rw [e]
    have := riemannZeta_neg_two_mul_nat_add_one n
    convert this using 2
    push_cast; ring
  · intro hex t
    constructor
    · apply riemannZeta_ne_zero_of_one_lt_re
      simp; linarith
    · apply zeta_ne_zero_of_re_nonpos
      · simp; linarith
      · rintro ⟨n, hn⟩
        have hr := congrArg Complex.re hn
        have hi := congrArg Complex.im hn
        simp at hr hi
        apply hex n
        have : (D : ℝ) = 8 * n + 12 := by linarith
        exact this

/-- **Base.**  For `D > 4`, `RungDefinite D` unless `D = 8n + 12` (trivial zero on the axis). -/
theorem rungDefinite_of_gt_four {D : ℝ} (hD : 4 < D) (hex : ∀ n : ℕ, D ≠ 8 * n + 12) :
    RungDefinite D := (rungDefinite_gt_four_iff hD).2 hex

theorem rungDefinite_of_mem_Ioc_four_five {D : ℝ} (h1 : 4 < D) (h2 : D ≤ 4 + 1) : RungDefinite D := by
  refine rungDefinite_of_gt_four h1 fun n hn => ?_
  have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  linarith

theorem not_rungDefinite_twelve_add (n : ℕ) : ¬ RungDefinite (8 * n + 12) := by
  intro h
  exact (((rungDefinite_gt_four_iff (by have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith)).1 h) n) rfl

/-! ## RH ⇔ definiteness on (2, 4] -/

theorem rungDefinite_of_rh (hRH : RiemannHypothesis) {D : ℝ} (h2 : 2 < D) (h4 : D ≤ 4) :
    RungDefinite D := by
  rw [rungDefinite_iff]
  intro t
  constructor
  · apply zeta_ne_zero_of_rh hRH
    · simp; linarith
    · simp; linarith
  · apply zeta_ne_zero_of_rh hRH
    · simp; linarith
    · simp; linarith

theorem rh_of_rungDefinite (h : ∀ D : ℝ, 2 < D → D ≤ 4 → RungDefinite D) : RiemannHypothesis := by
  intro s hz htriv hs1
  by_contra hne
  -- a zero in the open right half `1/2 < Re ≤ 1` contradicts definiteness
  have right : ∀ s : ℂ, riemannZeta s = 0 → 1 / 2 < s.re → s.re ≤ 1 → False := by
    intro s hz h1 h2
    have hD := h (4 * s.re) (by linarith) (by linarith) s.im
    apply hD
    have : ((4 * s.re : ℝ) : ℂ) / 4 + (s.im : ℂ) * I = s := by
      apply Complex.ext <;> simp
    unfold rungM
    rw [this, hz, zero_mul]
  rcases le_or_gt 1 s.re with h1 | h1
  · exact riemannZeta_ne_zero_of_one_le_re h1 hz
  rcases le_or_gt s.re 0 with h0 | h0
  · exact zeta_ne_zero_of_re_nonpos h0 htriv hz
  rcases lt_or_gt_of_ne hne with hl | hr
  · -- reflect
    have hs : ∀ n : ℕ, s ≠ -n := by
      intro n hn
      have := congrArg Complex.re hn
      simp at this
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith
    have key := riemannZeta_one_sub hs hs1
    rw [hz, mul_zero] at key
    exact right (1 - s) key (by simp; linarith) (by simp; linarith)
  · exact right s hz hr h1.le

/-- **The door is RH-strength, upward direction.** -/
theorem rh_of_foldStep (hF : FoldStep) : RiemannHypothesis := by
  apply rh_of_rungDefinite
  by_contra hcon
  push Not at hcon
  obtain ⟨D0, hD0a, hD0b, hD0c⟩ := hcon
  set N : Set ℝ := {D | 2 < D ∧ D ≤ 4 ∧ ¬ RungDefinite D} with hN
  have hne : N.Nonempty := ⟨D0, hD0a, hD0b, hD0c⟩
  have hbdd : BddAbove N := ⟨4, fun x hx => hx.2.1⟩
  set s := sSup N with hs
  have hle : ∀ x ∈ N, x ≤ s := fun x hx => le_csSup hbdd hx
  have hs2 : 2 < s := lt_of_lt_of_le hD0a (hle D0 ⟨hD0a, hD0b, hD0c⟩)
  have hs4 : s ≤ 4 := csSup_le hne fun x hx => hx.2.1
  have hab : ∀ D' : ℝ, s < D' → D' ≤ 4 + 1 → RungDefinite D' := by
    intro D' h1 h2
    by_cases h4 : D' ≤ 4
    · by_contra hc
      have := hle D' ⟨by linarith, h4, hc⟩
      linarith
    · exact rungDefinite_of_mem_Ioc_four_five (by linarith) h2
  obtain ⟨ε, hε, hall⟩ := hF s hs2 hs4 hab
  have : s ≤ s - ε := by
    apply csSup_le hne
    intro x hx
    by_contra hlt
    push Not at hlt
    exact hx.2.2 (hall x hx.1 hlt (hle x hx))
  linarith

theorem foldStep_of_rh (hRH : RiemannHypothesis) : FoldStep := by
  intro D hD2 hD4 _
  exact ⟨1, one_pos, fun D'' h2 _ h3 => rungDefinite_of_rh hRH h2 (le_trans h3 hD4)⟩

theorem foldStep_iff_rh : FoldStep ↔ RiemannHypothesis := ⟨rh_of_foldStep, foldStep_of_rh⟩

theorem foldStepPointwise_of_foldStep (hF : FoldStep) : FoldStepPointwise := by
  intro D h2 h4 hab
  obtain ⟨ε, hε, hall⟩ := hF D h2 h4 hab
  exact hall D h2 (by linarith) le_rfl

end RH.FoldDoor
