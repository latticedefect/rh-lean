import Vendor.Nov01.ConnectWeil

/-!
# Door 1: widen_core as matrix inertia (skeleton, 2026-11-01)

Intake file, not built, `sorry` allowed. Conclusion: Mathlib's `RiemannHypothesis`, through the sealed
`RH.Stitch.riemannHypothesis_of_widen_core_vendored`.

The pole-free form is `Aq x g = Bq x g g`, `Bq x g h = (1/π) ∫ ĝĥk − 2 Σ_{m ≤ x} Λ(m) m^{-1/2} A_{g,h}(log m)`, so that
`weilForm x g = Aq x g + 2 M₀(g)²`. On a finite family `Bq` is the Gram matrix `A₀` of `ConnectWeil`.

Chain (S = open `sorry`, F = filled here):
* F  `widenCore_of_noNegPlane_ghost`: `NoNegPlane n (n+1)` (index ≤ 1) and `GhostApprox n (n+1)` (a negative vector that
     represents the pole functional `M₀` in the weak sense) give `WidenCore n`. The 2×2 argument, no x₀ needed.
* F  `noNegPlane_of_widenCore`: conversely `WidenCore n → NoNegPlane n (n+1)`; so the index half is necessary (RH-strength).
* F  `noNegPlane_succ_iff`: level independence, `NoNegPlane (n+1) (n+1) ↔ NoNegPlane n (n+1)`.
* F  `noNegPlane_two`: the base, from the sealed `photonFree_le_two_vendored`.
* S  `noNegPlane_step`: `NoNegPlane n n → NoNegPlane n (n+1)` (no new negative plane when the support widens).
* S  `ghost_approx`: `GhostApprox n (n+1)`.
-/

set_option linter.unusedSectionVars false

open Matrix
open RH.Thesis RH.ConnectWeil

namespace RH.Door1

/-- The pole-free bilinear form: the Gram entry `A₀ᵢⱼ` of `ConnectWeil.gram` for a pair of windows. -/
noncomputable def Bq (x : ℝ) (g h : ℝ → ℝ) : ℝ :=
  (1 / Real.pi) * archBilin g h - 2 * primeBilin x g h

/-- The pole-free quadratic form `A(g) = W_x(g) − 2 M₀(g)²`. -/
noncomputable def Aq (x : ℝ) (g : ℝ → ℝ) : ℝ := Bq x g g

/-- Level-`y` windows carry no negative plane for the pole-free form at prime cut `x`: every pair has a nontrivial
combination with `A ≥ 0` (the matrix statement "`A₀` has no 2-dimensional negative subspace"). -/
def NoNegPlane (x y : ℝ) : Prop :=
  ∀ g h : ℝ → ℝ, IsWindow y g → IsWindow y h →
    ∃ a b : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧ 0 ≤ Aq x (fun w => a * g w + b * h w)

/-- A weak ghost: a uniformly negative vector `e` whose pairing with any given pole-free window `w` is as small as we
like (the pole functional `M₀` is approximated by `Bq e ·` while `A(e) ≤ -δ`; on a pole-free `w`, `M₀(w) = 0`). -/
def GhostApprox (x y : ℝ) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ w : ℝ → ℝ, IsWindow y w → poleMoment w = 0 → ∀ ε : ℝ, 0 < ε →
    ∃ e : ℝ → ℝ, IsWindow y e ∧ Aq x e ≤ -δ ∧ |Bq x e w| < ε

section Algebra

theorem weilForm_eq_Aq_add (x : ℝ) (g : ℝ → ℝ) :
    weilForm x g = Aq x g + 2 * poleMoment g ^ 2 := by
  rw [weilForm_eq_weilBilin_vendored]
  unfold weilBilin Aq Bq
  ring

theorem isWindow_lin2 {y : ℝ} {g h : ℝ → ℝ} (hg : IsWindow y g) (hh : IsWindow y h) (a b : ℝ) :
    IsWindow y (fun w => a * g w + b * h w) := by
  have key : ∀ i : Fin 2, IsWindow y ((![g, h] : Fin 2 → ℝ → ℝ) i) := by
    intro i; fin_cases i <;> simpa
  have := isWindow_combo key ![a, b]
  convert this using 1
  ext w; simp [combo, Fin.sum_univ_two]

/-- Expansion of `Aq` on a two-term combination. -/
theorem Aq_lin2 {y : ℝ} (x : ℝ) {g h : ℝ → ℝ} (hg : IsWindow y g) (hh : IsWindow y h) (a b : ℝ) :
    Aq x (fun w => a * g w + b * h w) =
      a ^ 2 * Aq x g + 2 * a * b * Bq x g h + b ^ 2 * Aq x h := by
  have key : ∀ i : Fin 2, IsWindow y ((![g, h] : Fin 2 → ℝ → ℝ) i) := by
    intro i; fin_cases i <;> simpa
  have hcomb : (fun w => a * g w + b * h w) = combo ![g, h] ![a, b] := by
    ext w; simp [combo, Fin.sum_univ_two]
  have h1 := weilForm_combo_all_vendored key x ![a, b]
  have h2 := poleMoment_combo' key ![a, b]
  have hT := congrFun (congrFun (gram_transpose (x := x) key) 0) 1
  have h3 := weilForm_eq_Aq_add x (combo ![g, h] ![a, b])
  rw [hcomb]
  rw [h1, h2] at h3
  have e01 : gram x ![g, h] 0 1 = Bq x g h := rfl
  have e10 : gram x ![g, h] 1 0 = Bq x h g := rfl
  have e00 : gram x ![g, h] 0 0 = Aq x g := rfl
  have e11 : gram x ![g, h] 1 1 = Aq x h := rfl
  simp only [Matrix.transpose_apply, e01, e10] at hT
  have : Aq x (combo ![g, h] ![a, b]) =
      ![a, b] ⬝ᵥ (gram x ![g, h] *ᵥ ![a, b]) := by linarith
  rw [this]
  simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two, e01, e10, e00, e11, ← hT]
  ring

end Algebra

section Reductions

/-- **Index ≤ 1 plus a weak ghost gives photon-free positivity.** No `x₀` and no `R` appear. -/
theorem widenCore_of_noNegPlane_ghost {n : ℕ}
    (hN : NoNegPlane (n : ℝ) ((n : ℝ) + 1)) (hG : GhostApprox (n : ℝ) ((n : ℝ) + 1)) : WidenCore n := by
  intro g hg hM
  by_contra hneg
  have hA : Aq (n : ℝ) g < 0 := by
    have := weilForm_eq_Aq_add (n : ℝ) g
    rw [hM] at this
    linarith
  obtain ⟨δ, hδ, hgh⟩ := hG
  set d := -Aq (n : ℝ) g with hd
  have hdpos : 0 < d := by linarith
  have hεpos : 0 < min 1 (δ * d / 2) := lt_min one_pos (by positivity)
  obtain ⟨e, he, hAe, hBe⟩ := hgh g hg hM _ hεpos
  set B := Bq (n : ℝ) e g with hB
  have hB1 : |B| < 1 := lt_of_lt_of_le hBe (min_le_left _ _)
  have hB2 : |B| < δ * d / 2 := lt_of_lt_of_le hBe (min_le_right _ _)
  have hδd : 0 < δ * d := mul_pos hδ hdpos
  have hBsq : B ^ 2 < δ * d := by
    have : B ^ 2 ≤ |B| := by
      rw [← sq_abs]; nlinarith [abs_nonneg B]
    linarith
  obtain ⟨a, b, hab, hnn⟩ := hN e g he hg
  rw [Aq_lin2 _ he hg] at hnn
  -- δ a² - 2 a b B + d b² > 0 unless a = b = 0
  have hpos : 0 < δ * a ^ 2 - 2 * a * b * B + d * b ^ 2 := by
    have hδ' : 0 < δ := hδ
    have : δ * (δ * a ^ 2 - 2 * a * b * B + d * b ^ 2) =
        (δ * a - B * b) ^ 2 + (δ * d - B ^ 2) * b ^ 2 := by ring
    by_cases hb : b = 0
    · subst hb
      have ha : a ≠ 0 := by rcases hab with h | h; exact h; exact absurd rfl h
      have : 0 < δ * a ^ 2 := by positivity
      simpa using this
    · have h1 : 0 < (δ * d - B ^ 2) * b ^ 2 := mul_pos (by linarith) (by positivity)
      have h2 : 0 < δ * (δ * a ^ 2 - 2 * a * b * B + d * b ^ 2) := by
        rw [this]; nlinarith [sq_nonneg (δ * a - B * b)]
      exact pos_of_mul_pos_right h2 hδ'.le
  have hAg : Aq (n : ℝ) g = -d := by rw [hd]; ring
  rw [hAg] at hnn
  nlinarith [sq_nonneg a, hAe]

/-- Photon-free positivity at cut `x` on level-`y` windows gives no negative plane. -/
theorem noNegPlane_of_pf {x y : ℝ}
    (hc : ∀ g : ℝ → ℝ, IsWindow y g → poleMoment g = 0 → 0 ≤ weilForm x g) : NoNegPlane x y := by
  intro g h hg hh
  by_cases h0 : poleMoment g = 0 ∧ poleMoment h = 0
  · refine ⟨1, 0, Or.inl one_ne_zero, ?_⟩
    have hw : IsWindow y (fun w => 1 * g w + 0 * h w) := isWindow_lin2 hg hh 1 0
    have hm : poleMoment (fun w => 1 * g w + 0 * h w) = 0 := by simpa using h0.1
    have := hc _ hw hm
    rw [weilForm_eq_Aq_add, hm] at this
    simpa using this
  · refine ⟨poleMoment h, -poleMoment g, ?_, ?_⟩
    · by_contra hcon
      push Not at hcon
      exact h0 ⟨by simpa using hcon.2, hcon.1⟩
    · have hw := isWindow_lin2 hg hh (poleMoment h) (-poleMoment g)
      have key : ∀ i : Fin 2, IsWindow y ((![g, h] : Fin 2 → ℝ → ℝ) i) := by
        intro i; fin_cases i <;> simpa
      have hm : poleMoment (fun w => poleMoment h * g w + -poleMoment g * h w) = 0 := by
        have hcomb : (fun w => poleMoment h * g w + -poleMoment g * h w) =
            combo ![g, h] ![poleMoment h, -poleMoment g] := by
          ext w; simp [combo, Fin.sum_univ_two]
        rw [hcomb, poleMoment_combo' key]
        simp [poleVec, dotProduct, Fin.sum_univ_two]
        ring
      have := hc _ hw hm
      rw [weilForm_eq_Aq_add, hm] at this
      simpa using this

/-- The index half is necessary: `WidenCore n` gives `NoNegPlane`. (So `NoNegPlane` at all levels is RH-strength.) -/
theorem noNegPlane_of_widenCore {n : ℕ} (hc : WidenCore n) : NoNegPlane (n : ℝ) ((n : ℝ) + 1) :=
  noNegPlane_of_pf hc

/-- Level independence: the pole-free form at cut `n + 1` equals the one at cut `n` on level-`n+1` windows. -/
theorem Aq_succ {n : ℕ} (hn : 1 ≤ n) {g : ℝ → ℝ} (hg : IsWindow ((n : ℝ) + 1) g) :
    Aq ((n : ℝ) + 1) g = Aq (n : ℝ) g := by
  unfold Aq Bq
  rw [primeBilin_succ hn hg hg]

theorem noNegPlane_succ_iff {n : ℕ} (hn : 1 ≤ n) :
    NoNegPlane ((n : ℝ) + 1) ((n : ℝ) + 1) ↔ NoNegPlane (n : ℝ) ((n : ℝ) + 1) := by
  unfold NoNegPlane
  constructor <;> intro H g h hg hh
  · obtain ⟨a, b, hab, h1⟩ := H g h hg hh
    exact ⟨a, b, hab, by rwa [← Aq_succ hn (isWindow_lin2 hg hh a b)]⟩
  · obtain ⟨a, b, hab, h1⟩ := H g h hg hh
    exact ⟨a, b, hab, by rwa [Aq_succ hn (isWindow_lin2 hg hh a b)]⟩

/-- Base: photon-free positivity at level 2 (sealed `photonFree_le_two_vendored`) gives no negative plane. -/
theorem noNegPlane_two : NoNegPlane 2 2 :=
  noNegPlane_of_pf fun g hg hM => RH.Stitch.B2.photonFree_le_two_vendored 2 (by norm_num) le_rfl g hg hM

end Reductions

section Chain

/-- **(S1, open)** No new negative plane when the support widens from level `n` to level `n + 1`, the prime cut staying
at `n`. By `noNegPlane_of_widenCore` and `widenCore_of_noNegPlane_ghost` this is RH-strength given `ghost_approx`:
equivalent to photon-free positivity at level `n + 1`. -/
theorem noNegPlane_step {n : ℕ} (hn : 2 ≤ n) (h : NoNegPlane (n : ℝ) (n : ℝ)) :
    NoNegPlane (n : ℝ) ((n : ℝ) + 1) := by
  sorry

/-- **(S2, open)** The weak ghost. Believed true (numerically `R = -1/2` at every level tested, `Aq e ≈ -1/2` for the
approximate Euler-Lagrange window `Bq e · ≈ M₀`); no zero-location information enters, so not RH-strength by its
appearance; unproved. -/
theorem ghost_approx {n : ℕ} (hn : 2 ≤ n) : GhostApprox (n : ℝ) ((n : ℝ) + 1) := by
  sorry

/-- A negative vector exists (necessary for the ghost). Filled direction: ghost gives it. -/
theorem negExists_of_ghost {x y : ℝ} (hG : GhostApprox x y) : ∃ g, IsWindow y g ∧ Aq x g < 0 := by
  obtain ⟨δ, hδ, h⟩ := hG
  -- w = 0 is a pole-free window
  have h0 : IsWindow y (fun _ : ℝ => (0 : ℝ)) :=
    ⟨contDiff_const, fun _ => rfl, fun _ _ => rfl⟩
  have hm : poleMoment (fun _ : ℝ => (0 : ℝ)) = 0 := by simp [poleMoment]
  obtain ⟨e, he, hAe, _⟩ := h _ h0 hm 1 one_pos
  exact ⟨e, he, by linarith⟩

theorem noNegPlane_all : ∀ n : ℕ, 2 ≤ n → NoNegPlane (n : ℝ) ((n : ℝ) + 1) := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => exact noNegPlane_step le_rfl (by simpa using noNegPlane_two)
  | succ n hn ih =>
    have h1 : NoNegPlane (((n + 1 : ℕ) : ℝ)) (((n + 1 : ℕ) : ℝ)) := by
      have := (noNegPlane_succ_iff (n := n) (by omega)).mpr ih
      simpa using this
    exact noNegPlane_step (by omega) h1

/-- **RH from the two open statements `noNegPlane_step` and `ghost_approx`.** -/
theorem riemannHypothesis_door1 : _root_.RiemannHypothesis :=
  RH.Stitch.riemannHypothesis_of_widen_core_vendored fun n hn _ g hg hM =>
    widenCore_of_noNegPlane_ghost (noNegPlane_all n hn) (ghost_approx hn) g hg hM

end Chain

end RH.Door1
