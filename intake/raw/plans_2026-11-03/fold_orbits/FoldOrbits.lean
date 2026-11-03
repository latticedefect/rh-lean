import Mathlib

/-!
# Fold orbits and the three axes (fold_orbits, 2026-11-03)

Tom: "the spin axes split the pairs into orbits"; "the [111] is the line but the others sit on other
spin axes in higher dimensions".  Gap-queue items 16 (orbit lemmas) and 17 (the three axes).
Mathlib only; propext, Classical.choice, Quot.sound only; no new open hypothesis except the named Prop `LambdaGRH`
(GRH for a cusp form's completed L-function, never assumed).

Everything under `## Copied from fold_door` is copied verbatim from `fold_door/FoldDoor.lean`
(namespace renamed to `RH.FoldOrbits`) so that this file stands alone.

## 1. Orbits (test 16)
* `rungOrbit D ρ`: the 8 zeros of `M_D` produced by a strip zero `ρ` of `ζ` (the `ζ`-orbit under
  `s ↦ 1−s`, conjugation, on both copies); `rungOrbit_eq_grp_union`: it is the union of the `⟨σ, c⟩`-orbits
  of `ρ` and `1−ρ`, `σ_D(w) = D/2 − w` the rung symmetry (`rungRefl_mem_rungOrbit`, `conj_mem_rungOrbit`,
  `rungM_rungRefl_zero`).
* `orbitLines_onAxis`: an on-axis orbit occupies exactly `{½, S}`.  `re_image_rungOrbit`: an orbit of
  `β + iγ` occupies `{β, 1−β, β+S−½, S+½−β}`; `orbitLines_nodup_iff`: four distinct lines iff `β ≠ ½`,
  `D ≠ 2`, `D ≠ 4β`, `D ≠ 4(1−β)`; `orbitLines_reflect`: symmetric about `D/4`.
* `midpoint_mem_orbitLines_iff`, `rungOrbit_meets_midpoint_iff`: the midpoint `D/4` meets the orbit iff
  `D = 4β` or `D = 4(1−β)`; `onAxis_not_meets_midpoint`; `meets_midpoint_offAxis`.
* `onAxes_iff`: `OnAxes D ρ ↔ Re ρ = ½` (every `D`).  `noSplit_iff_rh`: `NoSplit D ↔ RiemannHypothesis`.
* `rungDefinite_iff_orbitDefinite` (`0 < D ≤ 5`), `orbitFoldStep_iff_foldStep`,
  `foldStep_iff_noSplit`, `rh_iff_no_badRung`, `badRung_offAxis`.

## 2. The three axes (test 17)
* `threeAxes_order/equidistant/merge_iff/distinct`; `cuspReflection_eq_rungRefl` (`s ↦ k − s` is `σ_{2k}`).
* Mathlib has `ModularForm.Λ`, `ModularForm.L`: `levelOne_funcEq` (`Λ(k−s) = i^k Λ(s)` for level one cusp
  forms), `levelOne_L_zero_symm`, `discriminant_funcEq` (`Δ`, `D = 24`).  `LambdaGRH` is a named Prop.
* `rungM_eq_LSeries_sigma`: `M_{2k}(w) = Σ σ_{k−1}(n) n^{−w}` (the Eisenstein L-series), `Re w > k`.
* `onAxis_moved`: Eisenstein zero lines `{½, S}` are swapped by `σ_D`; cusp zeros sit on its fixed line `D/4`.
-/

open Complex

namespace RH.FoldOrbits

/-! ## Copied from fold_door -/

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


/-! ## 1. Orbits of zeros -/

/-- A zero of `ζ` in the open critical strip. -/
def StripZero (ρ : ℂ) : Prop := riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1

/-- The shift `S − ½ = D/2 − 1` carrying the first copy of `ζ` to the second. -/
theorem spinAxis_sub_half (D : ℝ) : spinAxis D - 1 / 2 = D / 2 - 1 := spinAxis_shift D

/-- A strip zero reflects: `ζ(1 − ρ) = 0`. -/
theorem StripZero.one_sub {ρ : ℂ} (h : StripZero ρ) : StripZero (1 - ρ) := by
  obtain ⟨hz, h0, h1⟩ := h
  refine ⟨?_, by simp; linarith, by simp; linarith⟩
  have hs : ∀ n : ℕ, ρ ≠ -n := by
    intro n hn
    have := congrArg Complex.re hn
    simp at this
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  have hs1 : ρ ≠ 1 := by
    intro h; rw [h] at h1; simp at h1
  have key := riemannZeta_one_sub hs hs1
  rw [hz, mul_zero] at key
  exact key

/-- A strip zero conjugates: `ζ(ρ̄) = 0`. -/
theorem StripZero.conj {ρ : ℂ} (h : StripZero ρ) : StripZero ((starRingEnd ℂ) ρ) := by
  obtain ⟨hz, h0, h1⟩ := h
  refine ⟨?_, by simpa using h0, by simpa using h1⟩
  rw [riemannZeta_conj, hz, map_zero]

/-- The orbit of `ρ` under the functional equation `s ↦ 1 − s` and conjugation (the zeta-side symmetry). -/
def zetaOrbit (ρ : ℂ) : Set ℂ := {ρ, 1 - ρ, (starRingEnd ℂ) ρ, 1 - (starRingEnd ℂ) ρ}

/-- The zeros of the rung `M_D` generated by the `ζ`-zero `ρ`: the `ζ`-orbit on the first copy
(lines `β, 1 − β`) and its translate by `S − ½` on the second copy (lines `β + S − ½`, `S + ½ − β`). -/
def rungOrbit (D : ℝ) (ρ : ℂ) : Set ℂ :=
  zetaOrbit ρ ∪ (fun w => w + ((spinAxis D - 1 / 2 : ℝ) : ℂ)) '' zetaOrbit ρ

theorem mem_rungOrbit {D : ℝ} {ρ w : ℂ} :
    w ∈ rungOrbit D ρ ↔ w ∈ zetaOrbit ρ ∨ w - ((spinAxis D - 1 / 2 : ℝ) : ℂ) ∈ zetaOrbit ρ := by
  unfold rungOrbit
  constructor
  · rintro (h | ⟨u, hu, rfl⟩)
    · exact Or.inl h
    · right; simpa using hu
  · rintro (h | h)
    · exact Or.inl h
    · right; exact ⟨_, h, by simp⟩

/-- Every point of the orbit is a zero of `M_D`, if `ρ` is a strip zero. -/
theorem zetaOrbit_zero {ρ w : ℂ} (hρ : StripZero ρ) (hw : w ∈ zetaOrbit ρ) : riemannZeta w = 0 := by
  unfold zetaOrbit at hw
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
  rcases hw with rfl | rfl | rfl | rfl
  · exact hρ.1
  · exact hρ.one_sub.1
  · exact hρ.conj.1
  · exact hρ.conj.one_sub.1

theorem rungM_zero_of_mem_rungOrbit (D : ℝ) {ρ w : ℂ} (hρ : StripZero ρ) (hw : w ∈ rungOrbit D ρ) :
    rungM D w = 0 := by
  rcases mem_rungOrbit.1 hw with h | h
  · unfold rungM; rw [zetaOrbit_zero hρ h, zero_mul]
  · rw [rungM_eq_spin, zetaOrbit_zero hρ h, mul_zero]

/-! ### The lines of an orbit -/

/-- The four lines `Re = β, 1 − β, β + (S − ½), S + ½ − β` of the orbit of a zero with real part `β`. -/
def orbitLines (D β : ℝ) : Set ℝ :=
  {β, 1 - β, β + (spinAxis D - 1 / 2), spinAxis D + 1 / 2 - β}

/-- The real parts of the orbit of `ρ` are exactly the four lines of `ρ.re`. -/
theorem re_image_rungOrbit (D : ℝ) (ρ : ℂ) :
    (fun w : ℂ => w.re) '' rungOrbit D ρ = orbitLines D ρ.re := by
  ext x
  simp only [Set.mem_image, mem_rungOrbit, orbitLines, Set.mem_insert_iff, Set.mem_singleton_iff,
    zetaOrbit]
  constructor
  · rintro ⟨w, (h | h), rfl⟩
    · rcases h with h | h | h | h <;>
      · have hre := congrArg Complex.re h
        try simp at hre
        first
          | exact Or.inl (by linarith)
          | exact Or.inr (Or.inl (by linarith))
          | exact Or.inr (Or.inr (Or.inl (by linarith)))
          | exact Or.inr (Or.inr (Or.inr (by linarith)))
    · rcases h with h | h | h | h <;>
      · have hre := congrArg Complex.re h
        try simp at hre
        first
          | exact Or.inl (by linarith)
          | exact Or.inr (Or.inl (by linarith))
          | exact Or.inr (Or.inr (Or.inl (by linarith)))
          | exact Or.inr (Or.inr (Or.inr (by linarith)))
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨ρ, Or.inl (by simp), rfl⟩
    · exact ⟨1 - ρ, Or.inl (by simp), by simp⟩
    · refine ⟨ρ + ((spinAxis D - 1 / 2 : ℝ) : ℂ), Or.inr ?_, by simp⟩
      simp
    · refine ⟨1 - ρ + ((spinAxis D - 1 / 2 : ℝ) : ℂ), Or.inr ?_, ?_⟩
      · simp
      · simp; ring

/-- **On-axis orbits.**  A zero on the critical line (`β = ½`) occupies exactly the two spin axes `{½, S}`. -/
theorem orbitLines_onAxis (D : ℝ) : orbitLines D (1 / 2) = {1 / 2, spinAxis D} := by
  ext x
  simp only [orbitLines, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro (h | h | h | h)
    · exact Or.inl h
    · left; linarith
    · right; linarith
    · right; linarith
  · rintro (h | h)
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inl (by linarith)))

/-- The lines of the orbit are symmetric about the midpoint `D/4`: `x ↦ D/2 − x` permutes them. -/
theorem orbitLines_reflect {D β x : ℝ} (hx : x ∈ orbitLines D β) : D / 2 - x ∈ orbitLines D β := by
  simp only [orbitLines, spinAxis, Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
  rcases hx with h | h | h | h
  · right; right; right; linarith
  · right; right; left; linarith
  · right; left; linarith
  · left; linarith

/-- **The midpoint meets an orbit exactly at `D = 4β` or `D = 4(1 − β)`.** -/
theorem midpoint_mem_orbitLines_iff (D β : ℝ) :
    D / 4 ∈ orbitLines D β ↔ D = 4 * β ∨ D = 4 * (1 - β) := by
  simp only [orbitLines, spinAxis, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro (h | h | h | h)
    · left; linarith
    · right; linarith
    · right; linarith
    · left; linarith
  · rintro (h | h)
    · exact Or.inl (by linarith)
    · exact Or.inr (Or.inl (by linarith))

/-- The same statement for the orbit of a complex zero `ρ`: the orbit has a point on the midpoint line
iff `D = 4β` or `D = 4(1 − β)`, `β = Re ρ`. -/
theorem rungOrbit_meets_midpoint_iff (D : ℝ) (ρ : ℂ) :
    (∃ w ∈ rungOrbit D ρ, w.re = D / 4) ↔ D = 4 * ρ.re ∨ D = 4 * (1 - ρ.re) := by
  rw [← midpoint_mem_orbitLines_iff, ← re_image_rungOrbit]
  simp only [Set.mem_image]

/-- An on-axis orbit never meets the midpoint, except at `D = 2` where the three lines coincide. -/
theorem onAxis_not_meets_midpoint {D : ℝ} (hD : D ≠ 2) :
    D / 4 ∉ orbitLines D (1 / 2) := by
  rw [midpoint_mem_orbitLines_iff]
  rintro (h | h) <;> apply hD <;> linarith

/-- The four lines are pairwise distinct exactly when the zero is off the critical line, `D ≠ 2`, and the
midpoint `D/4` is not one of the lines (`D ≠ 4β`, `D ≠ 4(1 − β)`): the two pairs of lines cross at `D/4`. -/
theorem orbitLines_nodup_iff (D β : ℝ) :
    [β, 1 - β, β + (spinAxis D - 1 / 2), spinAxis D + 1 / 2 - β].Nodup ↔
      β ≠ 1 / 2 ∧ D ≠ 2 ∧ D ≠ 4 * β ∧ D ≠ 4 * (1 - β) := by
  simp only [spinAxis, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true, List.mem_singleton, not_false_eq_true]
  constructor
  · rintro ⟨⟨h1, h2, h3⟩, ⟨h4, h5⟩, h6⟩
    refine ⟨fun h => h1 (by linarith), fun h => h2 (by linarith), fun h => h3 (by linarith),
      fun h => h4 (by linarith)⟩
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨⟨fun h => h1 (by linarith), fun h => h2 (by linarith), fun h => h3 (by linarith)⟩,
      ⟨fun h => h4 (by linarith), fun h => h2 (by linarith)⟩, fun h => h1 (by linarith)⟩

/-- An off-axis orbit is not contained in the spin axes `{½, S}`. -/
theorem orbitLines_not_subset_of_offAxis {D β : ℝ} (hβ : β ≠ 1 / 2) :
    ¬ orbitLines D β ⊆ {1 / 2, spinAxis D} := by
  intro hsub
  have h1 : β ∈ ({1 / 2, spinAxis D} : Set ℝ) := hsub (by simp [orbitLines])
  have h2 : 1 - β ∈ ({1 / 2, spinAxis D} : Set ℝ) := hsub (by simp [orbitLines])
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h1 h2
  rcases h1 with h1 | h1
  · exact hβ h1
  · rcases h2 with h2 | h2
    · exact hβ (by linarith)
    · exact hβ (by linarith)

/-! ### The rung symmetry group `⟨σ, c⟩` -/

/-- The rung reflection `σ_D(w) = D/2 − w` (for the lattice theta of dimension `D`, weight `k = D/2`, this is
the cusp-form functional equation `s ↦ k − s`). -/
noncomputable def rungRefl (D : ℝ) (w : ℂ) : ℂ := (D : ℂ) / 2 - w

theorem rungRefl_invol (D : ℝ) (w : ℂ) : rungRefl D (rungRefl D w) = w := by
  unfold rungRefl; ring

theorem rungRefl_conj (D : ℝ) (w : ℂ) :
    rungRefl D ((starRingEnd ℂ) w) = (starRingEnd ℂ) (rungRefl D w) := by
  unfold rungRefl; simp [map_ofNat]

theorem re_rungRefl (D : ℝ) (w : ℂ) : (rungRefl D w).re = D / 2 - w.re := by
  unfold rungRefl; simp

/-- `σ` fixes the midpoint line `Re = D/4` (as a set of real parts) and swaps `½ ↔ S`. -/
theorem rungRefl_axes (D : ℝ) :
    D / 2 - D / 4 = D / 4 ∧ D / 2 - 1 / 2 = spinAxis D ∧ D / 2 - spinAxis D = 1 / 2 := by
  unfold spinAxis; refine ⟨by ring, by ring, by ring⟩

/-- The second factor of `M_D` at `σ w` is the first factor of `M_D` at `1 − w`, and vice versa. -/
theorem rungM_rungRefl (D : ℝ) (w : ℂ) :
    rungM D (rungRefl D w) = riemannZeta ((D : ℂ) / 2 - w) * riemannZeta (1 - w) := by
  unfold rungM rungRefl
  congr 2; ring

/-- **`σ` preserves the strip zeros of `M_D`.**  If `M_D(w) = 0` through a strip zero of either factor,
then `M_D(D/2 − w) = 0`. -/
theorem rungM_rungRefl_zero (D : ℝ) {w : ℂ}
    (h : StripZero w ∨ StripZero (w - (D : ℂ) / 2 + 1)) : rungM D (rungRefl D w) = 0 := by
  rcases h with h | h
  · rw [rungM_rungRefl, (h.one_sub).1, mul_zero]
  · have e : rungRefl D w = 1 - (w - (D : ℂ) / 2 + 1) := by unfold rungRefl; ring
    unfold rungM
    rw [e, h.one_sub.1, zero_mul]

/-- The orbit of `ρ` is stable under `σ`. -/
theorem rungRefl_mem_rungOrbit {D : ℝ} {ρ w : ℂ} (hw : w ∈ rungOrbit D ρ) :
    rungRefl D w ∈ rungOrbit D ρ := by
  have hS := spinAxis_sub_half D
  have closed : ∀ u ∈ zetaOrbit ρ, 1 - u ∈ zetaOrbit ρ := by
    intro u hu
    unfold zetaOrbit at hu ⊢
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu ⊢
    rcases hu with rfl | rfl | rfl | rfl
    · right; left; rfl
    · left; ring
    · right; right; right; rfl
    · right; right; left; ring
  rw [mem_rungOrbit] at hw ⊢
  rcases hw with h | h
  · right
    have : rungRefl D w - ((spinAxis D - 1 / 2 : ℝ) : ℂ) = 1 - w := by
      unfold rungRefl; rw [hS]; push_cast; ring
    rw [this]; exact closed _ h
  · left
    have : rungRefl D w = 1 - (w - ((spinAxis D - 1 / 2 : ℝ) : ℂ)) := by
      unfold rungRefl; rw [hS]; push_cast; ring
    rw [this]; exact closed _ h

/-- The orbit of `ρ` is stable under conjugation. -/
theorem conj_mem_rungOrbit {D : ℝ} {ρ w : ℂ} (hw : w ∈ rungOrbit D ρ) :
    (starRingEnd ℂ) w ∈ rungOrbit D ρ := by
  have closed : ∀ u ∈ zetaOrbit ρ, (starRingEnd ℂ) u ∈ zetaOrbit ρ := by
    intro u hu
    unfold zetaOrbit at hu ⊢
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu ⊢
    rcases hu with rfl | rfl | rfl | rfl
    · right; right; left; rfl
    · right; right; right; simp
    · left; simp
    · right; left; simp
  rw [mem_rungOrbit] at hw ⊢
  have hδ : (starRingEnd ℂ) ((spinAxis D - 1 / 2 : ℝ) : ℂ) = ((spinAxis D - 1 / 2 : ℝ) : ℂ) :=
    Complex.conj_ofReal _
  rcases hw with h | h
  · exact Or.inl (closed _ h)
  · right
    have := closed _ h
    rwa [map_sub, hδ] at this

/-- **Group form.**  The `⟨σ, c⟩`-orbit of a point `w`. -/
def grpOrbit (D : ℝ) (w : ℂ) : Set ℂ :=
  {w, (starRingEnd ℂ) w, rungRefl D w, rungRefl D ((starRingEnd ℂ) w)}

/-- The orbit generated by a strip zero `ρ` is the union of the `⟨σ, c⟩`-orbits of `ρ` and of `1 − ρ`
(`1 − ρ` is `ρ` moved by the zeta-side functional equation, which is not a symmetry of `M_D`). -/
theorem rungOrbit_eq_grp_union (D : ℝ) (ρ : ℂ) :
    rungOrbit D ρ = grpOrbit D ρ ∪ grpOrbit D (1 - ρ) := by
  have hS := spinAxis_sub_half D
  ext w
  rw [mem_rungOrbit]
  simp only [zetaOrbit, grpOrbit, rungRefl, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff,
    sub_eq_iff_eq_add, map_sub, map_one, map_div₀, Complex.conj_ofReal]
  rw [hS]
  push_cast
  constructor
  · rintro ((h | h | h | h) | (h | h | h | h)) <;> subst h
    · exact Or.inl (Or.inl rfl)
    · exact Or.inr (Or.inl (by ring))
    · exact Or.inl (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inl (by ring)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (by ring))))
    · exact Or.inl (Or.inr (Or.inr (Or.inl (by ring))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (by ring))))
    · exact Or.inl (Or.inr (Or.inr (Or.inr (by ring))))
  · rintro ((h | h | h | h) | (h | h | h | h)) <;> subst h
    · exact Or.inl (Or.inl rfl)
    · exact Or.inl (Or.inr (Or.inr (Or.inl rfl)))
    · exact Or.inr (Or.inr (Or.inl (by ring)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (by ring))))
    · exact Or.inl (Or.inr (Or.inl (by ring)))
    · exact Or.inl (Or.inr (Or.inr (Or.inr (by ring))))
    · exact Or.inr (Or.inl (by ring))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (by ring))))

/-! ### "No orbit splits off the spin axes" -/

/-- The orbit of `ρ` lies on the two spin axes `{½, S}`. -/
def OnAxes (D : ℝ) (ρ : ℂ) : Prop := ∀ w ∈ rungOrbit D ρ, w.re = 1 / 2 ∨ w.re = spinAxis D

/-- **An orbit is on the spin axes iff its zero is on the critical line**, for every `D`. -/
theorem onAxes_iff (D : ℝ) (ρ : ℂ) : OnAxes D ρ ↔ ρ.re = 1 / 2 := by
  have hr : ∀ x, x ∈ orbitLines D ρ.re ↔ ∃ w ∈ rungOrbit D ρ, w.re = x := by
    intro x
    rw [← re_image_rungOrbit]; simp only [Set.mem_image]
  constructor
  · intro h
    have h1 : ρ.re = 1 / 2 ∨ ρ.re = spinAxis D :=
      h ρ ((mem_rungOrbit).2 (Or.inl (by simp [zetaOrbit])))
    have h2 : 1 - ρ.re = 1 / 2 ∨ 1 - ρ.re = spinAxis D := by
      have := h (1 - ρ) ((mem_rungOrbit).2 (Or.inl (by simp [zetaOrbit])))
      simpa using this
    rcases h1 with h1 | h1
    · exact h1
    · rcases h2 with h2 | h2 <;> linarith
  · intro h w hw
    have : w.re ∈ orbitLines D ρ.re := (hr _).2 ⟨w, hw, rfl⟩
    rw [h, orbitLines_onAxis] at this
    simpa using this

/-- **No orbit splits off the spin axes** (at rung `D`): every zero of `ζ` in the strip has its whole
orbit on `{½, S}`. -/
def NoSplit (D : ℝ) : Prop := ∀ ρ : ℂ, StripZero ρ → OnAxes D ρ

/-- `RiemannHypothesis` is exactly "every strip zero is on the critical line". -/
theorem rh_iff_strip : RiemannHypothesis ↔ ∀ ρ : ℂ, StripZero ρ → ρ.re = 1 / 2 := by
  constructor
  · intro hRH ρ ⟨hz, h0, h1⟩
    refine hRH ρ hz ?_ ?_
    · rintro ⟨n, hn⟩
      have := congrArg Complex.re hn
      simp at this
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith
    · intro h; rw [h] at h1; simp at h1
  · intro H s hz htriv hs1
    rcases le_or_gt 1 s.re with h1 | h1
    · exact absurd hz (riemannZeta_ne_zero_of_one_le_re h1)
    rcases le_or_gt s.re 0 with h0 | h0
    · exact absurd hz (zeta_ne_zero_of_re_nonpos h0 htriv)
    exact H s ⟨hz, h0, h1⟩

/-- **`NoSplit D` is RiemannHypothesis**, at every rung `D`. -/
theorem noSplit_iff_rh (D : ℝ) : NoSplit D ↔ RiemannHypothesis := by
  rw [rh_iff_strip]
  exact forall_congr' fun ρ => imp_congr_right fun _ => onAxes_iff D ρ

/-- An orbit that meets the midpoint of a rung `D ≠ 2` is off-axis. -/
theorem meets_midpoint_offAxis {D : ℝ} (hD : D ≠ 2) {ρ : ℂ}
    (h : ∃ w ∈ rungOrbit D ρ, w.re = D / 4) : ¬ OnAxes D ρ := by
  rw [onAxes_iff]
  intro hρ
  rcases (rungOrbit_meets_midpoint_iff D ρ).1 h with h | h <;> apply hD <;> rw [hρ] at h <;> linarith

/-! ### Definiteness, orbitwise -/

/-- The rung `D` is **orbit-definite**: no orbit of a strip zero has a point on the midpoint line `Re = D/4`. -/
def OrbitDefinite (D : ℝ) : Prop :=
  ∀ ρ : ℂ, StripZero ρ → ∀ w ∈ rungOrbit D ρ, w.re ≠ D / 4

/-- The rungs at which some orbit meets the midpoint: `D = 4β` or `D = 4(1 − β)` for `β` the real part
of a strip zero. -/
def badRungs : Set ℝ := {D | ∃ ρ : ℂ, StripZero ρ ∧ (D = 4 * ρ.re ∨ D = 4 * (1 - ρ.re))}

theorem orbitDefinite_iff_not_mem_badRungs (D : ℝ) : OrbitDefinite D ↔ D ∉ badRungs := by
  unfold OrbitDefinite badRungs
  simp only [Set.mem_setOf_eq, not_exists, not_and]
  refine forall_congr' fun ρ => imp_congr_right fun _ => ?_
  rw [← rungOrbit_meets_midpoint_iff]
  push Not
  rfl

theorem orbitDefinite_of_four_le {D : ℝ} (h : 4 ≤ D) : OrbitDefinite D := by
  rw [orbitDefinite_iff_not_mem_badRungs]
  rintro ⟨ρ, ⟨_, h0, h1⟩, hD | hD⟩ <;> linarith

theorem rungDefinite_four : RungDefinite 4 := by
  rw [rungDefinite_iff]
  intro t
  constructor
  · apply riemannZeta_ne_zero_of_one_le_re
    simp
  · apply zeta_ne_zero_of_re_nonpos
    · simp
    · rintro ⟨n, hn⟩
      have hr := congrArg Complex.re hn
      simp at hr
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith

/-- **Definiteness is orbit-definiteness**, for `0 < D ≤ 5`. -/
theorem rungDefinite_iff_orbitDefinite {D : ℝ} (h0 : 0 < D) (h5 : D ≤ 5) :
    RungDefinite D ↔ OrbitDefinite D := by
  rcases lt_or_ge D 4 with h4 | h4
  · rw [rungDefinite_iff]
    constructor
    · intro H ρ ⟨hz, hρ0, hρ1⟩ w hw hre
      have hm : ∃ w ∈ rungOrbit D ρ, w.re = D / 4 := ⟨w, hw, hre⟩
      rcases (rungOrbit_meets_midpoint_iff D ρ).1 hm with h | h
      · have hre' : ρ.re = D / 4 := by linarith
        have e : (D : ℂ) / 4 + (ρ.im : ℂ) * I = ρ := by
          apply Complex.ext <;> simp [hre']
        apply (H ρ.im).1
        rw [e]; exact hz
      · have hre' : ρ.re = 1 - D / 4 := by linarith
        have e : 1 - (D : ℂ) / 4 + (ρ.im : ℂ) * I = ρ := by
          apply Complex.ext <;> simp [hre']
        apply (H ρ.im).2
        rw [e]; exact hz
    · intro H t
      constructor
      · intro hz
        have hsz : StripZero ((D : ℂ) / 4 + t * I) :=
          ⟨hz, by simp; linarith, by simp; linarith⟩
        exact H _ hsz ((D : ℂ) / 4 + t * I) (mem_rungOrbit.2 (Or.inl (by simp [zetaOrbit]))) (by simp)
      · intro hz
        have hsz : StripZero (1 - (D : ℂ) / 4 + t * I) :=
          ⟨hz, by simp; linarith, by simp; linarith⟩
        refine H _ hsz (1 - (D : ℂ) / 4 + t * I + ((spinAxis D - 1 / 2 : ℝ) : ℂ)) ?_ ?_
        · rw [mem_rungOrbit]; right; simp [zetaOrbit]
        · simp [spinAxis]; ring
  · refine ⟨fun _ => orbitDefinite_of_four_le h4, fun _ => ?_⟩
    rcases eq_or_lt_of_le h4 with h | h
    · rw [← h]; exact rungDefinite_four
    · exact rungDefinite_of_mem_Ioc_four_five h (by linarith)

/-- **`FoldStep`, orbitwise.**  Same statement as `FoldStep` with `RungDefinite` replaced by "no orbit
meets the midpoint". -/
def OrbitFoldStep : Prop :=
  ∀ D : ℝ, 2 < D → D ≤ 4 → (∀ D' : ℝ, D < D' → D' ≤ 4 + 1 → OrbitDefinite D') →
    ∃ ε : ℝ, 0 < ε ∧ ∀ D'' : ℝ, 2 < D'' → D - ε < D'' → D'' ≤ D → OrbitDefinite D''

theorem orbitFoldStep_iff_foldStep : OrbitFoldStep ↔ FoldStep := by
  have key : ∀ D : ℝ, 2 < D → D ≤ 5 → (RungDefinite D ↔ OrbitDefinite D) :=
    fun D h2 h5 => rungDefinite_iff_orbitDefinite (by linarith) h5
  constructor
  · intro H D h2 h4 hab
    obtain ⟨ε, hε, hall⟩ := H D h2 h4 fun D' h1 h5 => (key D' (by linarith) (by linarith)).1 (hab D' h1 h5)
    exact ⟨ε, hε, fun D'' a b c => (key D'' a (by linarith)).2 (hall D'' a b c)⟩
  · intro H D h2 h4 hab
    obtain ⟨ε, hε, hall⟩ := H D h2 h4 fun D' h1 h5 => (key D' (by linarith) (by linarith)).2 (hab D' h1 h5)
    exact ⟨ε, hε, fun D'' a b c => (key D'' a (by linarith)).1 (hall D'' a b c)⟩

/-- **`FoldStep` = "no orbit splits off the spin axes".**  Equivalent, in order: the orbitwise fold step, the
fold step, RiemannHypothesis, `NoSplit D` at every rung of `(2, 4]` (and then at every `D`). -/
theorem foldStep_iff_noSplit : FoldStep ↔ ∀ D : ℝ, 2 < D → D ≤ 4 → NoSplit D := by
  rw [foldStep_iff_rh]
  constructor
  · intro H D _ _; exact (noSplit_iff_rh D).2 H
  · intro H; exact (noSplit_iff_rh 3).1 (H 3 (by norm_num) (by norm_num))

/-- The same, through the bad rungs: RH iff no rung of `(2, 4]` is bad. -/
theorem rh_iff_no_badRung : RiemannHypothesis ↔ ∀ D : ℝ, 2 < D → D ≤ 4 → D ∉ badRungs := by
  constructor
  · intro hRH D h2 h4
    rw [← orbitDefinite_iff_not_mem_badRungs, ← rungDefinite_iff_orbitDefinite (by linarith) (by linarith)]
    exact rungDefinite_of_rh hRH h2 h4
  · intro H
    apply rh_of_rungDefinite
    intro D h2 h4
    rw [rungDefinite_iff_orbitDefinite (by linarith) (by linarith), orbitDefinite_iff_not_mem_badRungs]
    exact H D h2 h4

/-- A bad rung `D ∈ (2, 4)` is carried by an off-axis orbit: some strip zero with `Re ≠ ½` has `D/4` as one
of its four lines. -/
theorem badRung_offAxis {D : ℝ} (hD : D ∈ badRungs) (h2 : D ≠ 2) :
    ∃ ρ : ℂ, StripZero ρ ∧ ρ.re ≠ 1 / 2 ∧ D / 4 ∈ orbitLines D ρ.re := by
  obtain ⟨ρ, hρ, h⟩ := hD
  refine ⟨ρ, hρ, ?_, (midpoint_mem_orbitLines_iff D _).2 h⟩
  rcases h with h | h <;> intro hh <;> apply h2 <;> rw [hh] at h <;> linarith

/-! ## 2. The three axes

At rung `D` the lattice theta has weight `k = D/2`.  Three vertical lines:

* `Re = ½`, the photon line: where `ζ` has its zeros (first copy of `M_D`);
* `Re = S = (D−1)/2`: where `ζ`'s copy `ζ(w − (S − ½))` has them (second copy);
* `Re = D/4 = k/2`: the critical line of a weight-`k` cusp form, fixed by the cusp functional equation
  `s ↦ k − s = D/2 − s = σ_D`.

The Eisenstein `L`-function of weight `k` is `M_D` itself (`eis_dirichlet`, `rungM_eq_LSeries_sigma`), and its
zero lines `{½, S}` are *swapped* by `σ_D`; a cusp form's zeros are *fixed* by `σ_D` exactly on `Re = D/4`.
-/

/-- The weight of the rung's lattice theta: `k = D/2`. -/
noncomputable def rungWeight (D : ℝ) : ℝ := D / 2

/-- The critical line of a weight-`k` form, `k/2`, is the midpoint `D/4`. -/
theorem cuspLine_eq_midpoint (D : ℝ) : rungWeight D / 2 = D / 4 := by unfold rungWeight; ring

/-- The three axes are ordered `½ < D/4 < S` for `D > 2`, and `D/4` is their midpoint. -/
theorem threeAxes_order {D : ℝ} (hD : 2 < D) : 1 / 2 < D / 4 ∧ D / 4 < spinAxis D := by
  unfold spinAxis; constructor <;> linarith

theorem threeAxes_equidistant (D : ℝ) : spinAxis D - D / 4 = D / 4 - 1 / 2 := by
  unfold spinAxis; ring

/-- The three axes coincide pairwise only at `D = 2` (and then all three are `½`). -/
theorem threeAxes_merge_iff (D : ℝ) :
    (1 / 2 = D / 4 ↔ D = 2) ∧ (D / 4 = spinAxis D ↔ D = 2) ∧ (1 / 2 = spinAxis D ↔ D = 2) := by
  unfold spinAxis; refine ⟨?_, ?_, ?_⟩ <;> constructor <;> intro h <;> linarith

theorem threeAxes_distinct {D : ℝ} (hD : D ≠ 2) : 1 / 2 ≠ D / 4 ∧ D / 4 ≠ spinAxis D ∧ 1 / 2 ≠ spinAxis D :=
  ⟨fun h => hD ((threeAxes_merge_iff D).1.1 h), fun h => hD ((threeAxes_merge_iff D).2.1.1 h),
    fun h => hD ((threeAxes_merge_iff D).2.2.1 h)⟩

/-- The cusp-form functional equation `s ↦ k − s` is the rung reflection `σ_D` at `D = 2k`. -/
theorem cuspReflection_eq_rungRefl (k : ℤ) (s : ℂ) :
    (k : ℂ) - s = rungRefl (2 * (k : ℝ)) s := by
  unfold rungRefl; push_cast; ring

/-- A real part is fixed by `σ_D` iff it is the midpoint `D/4`; `σ_D` swaps `½` and `S`. -/
theorem rungRefl_fixed_iff (D : ℝ) (s : ℂ) : (rungRefl D s).re = s.re ↔ s.re = D / 4 := by
  rw [re_rungRefl]; constructor <;> intro h <;> linarith

/-- An on-axis zero (`Re = ½`) is moved off its line by `σ_D` unless `D = 2`: the Eisenstein zero lines
are swapped, not fixed. -/
theorem onAxis_moved {D : ℝ} (hD : D ≠ 2) {ρ : ℂ} (h : ρ.re = 1 / 2) :
    (rungRefl D ρ).re = spinAxis D ∧ (rungRefl D ρ).re ≠ ρ.re := by
  have h1 : (rungRefl D ρ).re = spinAxis D := by rw [re_rungRefl, h]; unfold spinAxis; ring
  refine ⟨h1, fun h2 => ?_⟩
  have := (rungRefl_fixed_iff D ρ).1 h2
  apply hD; rw [h] at this; linarith

/-! ### Eisenstein: `M_D` is the Dirichlet series of `σ_{k−1}` -/

theorem term_pow_eq (m : ℕ) (w : ℂ) :
    LSeries.term (fun n : ℕ => ((ArithmeticFunction.pow m n : ℕ) : ℂ)) w =
      LSeries.term (fun n : ℕ => ((ArithmeticFunction.zeta n : ℕ) : ℂ)) (w - m) := by
  funext n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [LSeries.term_of_ne_zero hn.ne', LSeries.term_of_ne_zero hn.ne']
    have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
    rw [cpow_sub _ _ hn', cpow_natCast]
    simp [ArithmeticFunction.pow_apply, hn.ne']

/-- **`Σ σ_m(n) n^{-w} = ζ(w) ζ(w − m)`** for `Re w > m + 1`. -/
theorem eis_dirichlet (m : ℕ) {w : ℂ} (hw : (m : ℝ) + 1 < w.re) :
    LSeries (fun n : ℕ => ((ArithmeticFunction.sigma m n : ℕ) : ℂ)) w =
      riemannZeta w * riemannZeta (w - m) := by
  have hw1 : 1 < w.re := by have : (0:ℝ) ≤ m := Nat.cast_nonneg m; linarith
  have hw2 : 1 < (w - m).re := by simp; linarith
  have hsz : LSeriesSummable (fun n : ℕ => ((ArithmeticFunction.zeta n : ℕ) : ℂ)) w :=
    ArithmeticFunction.LSeriesSummable_zeta_iff.mpr hw1
  have hsp : LSeriesSummable (fun n : ℕ => ((ArithmeticFunction.pow m n : ℕ) : ℂ)) w := by
    unfold LSeriesSummable
    rw [term_pow_eq]
    exact ArithmeticFunction.LSeriesSummable_zeta_iff.mpr hw2
  have hmul := ArithmeticFunction.LSeries_mul'
    (f := ((ArithmeticFunction.zeta : ArithmeticFunction ℕ) : ArithmeticFunction ℂ))
    (g := ((ArithmeticFunction.pow m : ArithmeticFunction ℕ) : ArithmeticFunction ℂ)) (s := w)
    (by simpa using hsz) (by simpa using hsp)
  rw [← ArithmeticFunction.natCoe_mul, ArithmeticFunction.zeta_mul_pow_eq_sigma] at hmul
  have e1 : LSeries (fun n : ℕ => ((ArithmeticFunction.zeta n : ℕ) : ℂ)) w = riemannZeta w :=
    ArithmeticFunction.LSeries_zeta_eq_riemannZeta hw1
  have e2 : LSeries (fun n : ℕ => ((ArithmeticFunction.pow m n : ℕ) : ℂ)) w = riemannZeta (w - m) := by
    unfold LSeries
    rw [term_pow_eq]
    exact ArithmeticFunction.LSeries_zeta_eq_riemannZeta hw2
  simp only [ArithmeticFunction.natCoe_apply] at hmul
  rw [hmul, e1, e2]

/-- **The rung function at `D = 2k` is the Eisenstein `L`-series of weight `k`:**
`M_{2k}(w) = Σ σ_{k−1}(n) n^{-w}` for `Re w > k`.  (The `q`-expansion coefficients of the weight-`k`
Eisenstein series are `σ_{k−1}(n)` up to normalisation, Mathlib `tsum_eisSummand_eq_tsum_sigma_mul_cexp_pow`.) -/
theorem rungM_eq_LSeries_sigma (k : ℕ) (hk : 1 ≤ k) {w : ℂ} (hw : (k : ℝ) < w.re) :
    rungM (2 * (k : ℝ)) w = LSeries (fun n : ℕ => ((ArithmeticFunction.sigma (k - 1) n : ℕ) : ℂ)) w := by
  have hm : ((k - 1 : ℕ) : ℝ) + 1 < w.re := by rw [Nat.cast_sub hk]; push_cast; linarith
  rw [eis_dirichlet (k - 1) hm]
  unfold rungM
  congr 2
  rw [Nat.cast_sub hk]; push_cast; ring

section CuspForms

open UpperHalfPlane hiding I
open ModularForm CongruenceSubgroup MatrixGroups

/-- **The functional equation of a level-one cusp form** (weight `k > 0`): `Λ(k − s) = i^k Λ(s)`.
Mathlib has the completed `L`-function `ModularForm.Λ` and the abstract Mellin functional equation;
this is the level-one specialisation (`f ∣[k] S = f`, so the dual Fricke pair is the pair itself). -/
theorem levelOne_funcEq {k : ℤ} (hk : 0 < k) (f : CuspForm 𝒮ℒ k) (s : ℂ) :
    ModularForm.Λ hk f ((k : ℂ) - s) = Complex.I ^ k * ModularForm.Λ hk f s := by
  have hP := CuspForm.isStrongFEPair hk f
  have h := (ModularForm.weakFEPair hk f).functional_equation s
  have hS : (⇑f) ∣[k] (ModularGroup.S : GL (Fin 2) ℝ) = ⇑f := by
    refine SlashInvariantForm.slash_action_eqn f _ ?_
    exact ⟨ModularGroup.S, rfl⟩
  have hsymm : (ModularForm.weakFEPair hk f).symm.Λ = ModularForm.Λ hk f := by
    rw [hP.symm_Λ_eq, CuspForm.Λ_eq_mellin]
    congr 1
    funext t
    simp only [ModularForm.weakFEPair_g]
    rw [ModularForm.coe_translate]
    rw [hS]
  rw [hsymm] at h
  have hk' : (((ModularForm.weakFEPair hk f).k : ℝ) : ℂ) = (k : ℂ) := by simp [ModularForm.weakFEPair]
  have he : (ModularForm.weakFEPair hk f).ε = Complex.I ^ k := rfl
  rw [hk', he, smul_eq_mul] at h
  exact h

/-- The zeros of `Λ(f, ·)` are symmetric under the rung reflection `σ_{2k}`. -/
theorem levelOne_Λ_zero_iff {k : ℤ} (hk : 0 < k) (f : CuspForm 𝒮ℒ k) (s : ℂ) :
    ModularForm.Λ hk f (rungRefl (2 * (k : ℝ)) s) = 0 ↔ ModularForm.Λ hk f s = 0 := by
  rw [← cuspReflection_eq_rungRefl, levelOne_funcEq hk f s]
  have : (Complex.I : ℂ) ^ k ≠ 0 := zpow_ne_zero _ Complex.I_ne_zero
  simp [this]

/-- For `Re s > 0` the `L`-function `L(f, s)` and the completed `Λ(f, s)` have the same zeros. -/
theorem levelOne_L_zero_iff {k : ℤ} (hk : 0 < k) (f : CuspForm 𝒮ℒ k) {s : ℂ} (hs : 0 < s.re) :
    ModularForm.L hk f s = 0 ↔ ModularForm.Λ hk f s = 0 := by
  have hG : Complex.Gammaℂ s ≠ 0 := by
    unfold Complex.Gammaℂ
    have h1 : (2 * (Real.pi : ℂ)) ^ (-s) ≠ 0 := by
      rw [Ne, Complex.cpow_eq_zero_iff]; push Not; intro h; exfalso; simp [Real.pi_ne_zero] at h
    exact mul_ne_zero (mul_ne_zero two_ne_zero h1) (Complex.Gamma_ne_zero_of_re_pos hs)
  unfold ModularForm.L
  have : (2 : ℂ) / Complex.Gammaℂ s ≠ 0 := div_ne_zero two_ne_zero hG
  simp [this]

/-- **The zeros of `L(f, ·)` in the strip `0 < Re s < k` are symmetric under `σ_{2k}`**: the reflection
`s ↦ k − s`, whose only fixed line is `Re s = k/2 = D/4`. -/
theorem levelOne_L_zero_symm {k : ℤ} (hk : 0 < k) (f : CuspForm 𝒮ℒ k) {s : ℂ}
    (h0 : 0 < s.re) (hk' : s.re < k) :
    ModularForm.L hk f s = 0 ↔ ModularForm.L hk f (rungRefl (2 * (k : ℝ)) s) = 0 := by
  have h1 : 0 < (rungRefl (2 * (k : ℝ)) s).re := by rw [re_rungRefl]; linarith
  rw [levelOne_L_zero_iff hk f h0, levelOne_L_zero_iff hk f h1, levelOne_Λ_zero_iff]

/-- **The generalised Riemann hypothesis for the completed `Λ(f, ·)`**, as a named proposition (open): every
zero lies on the critical line `Re s = k/2 = D/4`. -/
def LambdaGRH {k : ℤ} (hk : 0 < k) (f : CuspForm 𝒮ℒ k) : Prop :=
  ∀ s : ℂ, ModularForm.Λ hk f s = 0 → s.re = (k : ℝ) / 2

/-- Under `LambdaGRH` all zeros of `Λ(f,·)` are fixed (as to their line) by `σ_{2k}`, in contrast with the
Eisenstein zeros (`onAxis_moved`). -/
theorem lambdaGRH_fixed {k : ℤ} (hk : 0 < k) (f : CuspForm 𝒮ℒ k) (H : LambdaGRH hk f) {s : ℂ}
    (hs : ModularForm.Λ hk f s = 0) : (rungRefl (2 * (k : ℝ)) s).re = s.re := by
  rw [rungRefl_fixed_iff]; have := H s hs; rw [this]; ring

/-- **Weight 12, `D = 24`.**  Ramanujan's `Δ` (Leech lattice, `D = 24`): `Λ(Δ, 12 − s) = Λ(Δ, s)`; its
critical line is `Re s = 6 = 24/4`; the Eisenstein lines of the same rung are `½` and `S = 23/2`. -/
theorem discriminant_funcEq (s : ℂ) :
    ModularForm.Λ (by norm_num : (0 : ℤ) < 12) CuspForm.discriminant (12 - s) =
      ModularForm.Λ (by norm_num : (0 : ℤ) < 12) CuspForm.discriminant s := by
  have := levelOne_funcEq (by norm_num : (0 : ℤ) < 12) CuspForm.discriminant s
  have e : Complex.I ^ (12 : ℤ) = 1 := by
    rw [show (12 : ℤ) = ((12 : ℕ) : ℤ) from rfl, zpow_natCast]
    rw [show (12 : ℕ) = 4 * 3 from rfl, pow_mul, Complex.I_pow_four]; simp
  simpa [e] using this

theorem discriminant_axes :
    rungRefl 24 = (fun s => 12 - s) ∧ (24 : ℝ) / 4 = 6 ∧ spinAxis 24 = 23 / 2 := by
  refine ⟨?_, by norm_num, spinAxis_twentyfour⟩
  funext s; unfold rungRefl; push_cast; ring

end CuspForms

end RH.FoldOrbits
