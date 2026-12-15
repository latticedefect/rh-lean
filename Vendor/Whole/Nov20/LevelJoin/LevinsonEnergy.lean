-- MOVED from intake/raw/plans_2026-11-20/level_join/LevinsonEnergy.lean@b75b7a677 (whole file, raw).
import Mathlib
import Vendor.Whole.Nov18.Reflection
import Vendor.Whole.Nov19.BoundGivesHeat
import Vendor.Whole.Nov19.SecondDiffDoor
import Vendor.Whole.Nov19.BrandtLatch

/-!
# The Hecke deficit at `q` is a Levinson energy times one minus a reflection coefficient

For a real sequence `t`, one step of Levinson's recursion (`RH.LevinsonReflection`, with `k = 1` translate in the middle)
has prediction error `err 1 t = t 0 − t 1² / t 0` and innovation `innov 1 t = t 2 − t 1² / t 0`, so
`t 0 − t 2 = err 1 t · (1 − refl 1 t)` whenever `err 1 t ≠ 0`. On the translates of a bump `v` at spacing `log q`
(`t = tseq v (log q)`), the record's Hecke step `heckeW q v = √q (v(· + log q) + v(· − log q))` has
`4q · W(v) − W(T_q v) = 2q (t 0 − t 2)`, the lag-two difference at spacing `log q` (the translate distance `2 log q` of the
second-difference door). So the deficit at `q` is `2q · err 1 t · (1 − refl 1 t)`, and the window bound `RamanujanAt q`
follows from nonnegativity of the stationary form on three translates at spacing `log q` of every bump.
-/

set_option autoImplicit false
noncomputable section

open Matrix

namespace RH.LevelJoin.Levinson

open RH.LevinsonReflection RH.LevinsonStep RH.Thesis RH.BoundGivesHeat

/-! ## E1: one step of the recursion on an arbitrary sequence -/

lemma toep_one_inv (t : ℕ → ℝ) (i j : Fin 1) : (toep 1 t)⁻¹ i j = (t 0)⁻¹ := by
  have hi : i = 0 := Subsingleton.elim _ _
  have hj : j = 0 := Subsingleton.elim _ _
  subst hi hj
  rw [Matrix.inv_def, Matrix.adjugate_fin_one, Matrix.det_unique]
  simp [toep, Ring.inverse_eq_inv']

/-- The Levinson energy after one step: the prediction error of an end against its neighbour is `t 0 − t 1² / t 0`. On
the proof path it is the energy factor of the Hecke deficit at `q`. -/
theorem err_one (t : ℕ → ℝ) : err 1 t = t 0 - t 1 ^ 2 / t 0 := by
  unfold err pred
  simp only [Matrix.mul_apply, Fin.sum_univ_one, conjTranspose_apply, star_trivial, toep_one_inv, bord]
  simp
  ring

/-- The innovation after one step: `t 2 − t 1² / t 0`. On the proof path it is the numerator of the second reflection
coefficient, the one the Hecke deficit at `q` measures. -/
theorem innov_one (t : ℕ → ℝ) : innov 1 t = t 2 - t 1 ^ 2 / t 0 := by
  unfold innov pred
  simp only [Matrix.mul_apply, Fin.sum_univ_one, conjTranspose_apply, star_trivial, toep_one_inv, bord]
  simp
  ring

/-- **E1.** For a real sequence with nonzero one-step energy, `t 0 − t 2 = err 1 t · (1 − refl 1 t)`: the lag-two
difference is the energy after one step times one minus the second reflection coefficient. On the proof path it turns the
Hecke deficit at `q` into Levinson coordinates. -/
theorem sub_two_eq_err_mul (t : ℕ → ℝ) (he : err 1 t ≠ 0) : t 0 - t 2 = err 1 t * (1 - refl 1 t) := by
  unfold RH.LevinsonReflection.refl
  rw [mul_sub, mul_one, mul_div_cancel₀ _ he, err_one, innov_one]
  ring

/-- The quadratic form of the `3 × 3` Toeplitz matrix on `(a, b, c)`. -/
lemma toep_three_quad (t : ℕ → ℝ) (a b c : ℝ) :
    ![a, b, c] ⬝ᵥ (toep 3 t *ᵥ ![a, b, c])
      = t 0 * (a ^ 2 + b ^ 2 + c ^ 2) + 2 * t 1 * (a * b + b * c) + 2 * t 2 * (a * c) := by
  simp [dotProduct, mulVec, Fin.sum_univ_three, toep]
  ring

/-- **E1, the bound.** If the `3 × 3` Toeplitz matrix of `t` is positive definite, `|t 2| < t 0`. On the proof path it is
the strict deficit at `q` from positivity on three translates at spacing `log q`. -/
theorem abs_two_lt_of_posDef (t : ℕ → ℝ) (h : (toep 3 t).PosDef) : |t 2| < t 0 := by
  have h1 := h.dotProduct_mulVec_pos (x := ![1, 0, 1]) (by
    intro hc; have := congrFun hc 0; simp at this)
  have h2 := h.dotProduct_mulVec_pos (x := ![1, 0, -1]) (by
    intro hc; have := congrFun hc 0; simp at this)
  rw [star_trivial, toep_three_quad] at h1 h2
  rw [abs_lt]
  constructor <;> nlinarith

/-! ## E2: the Hecke deficit at `q` on the translate sequence -/

lemma tseq_eq_pairAt (g : ℝ → ℝ) (δ : ℝ) (m : ℕ) : tseq g δ m = pairAt g (m * δ) := rfl

lemma isBump_sym {W : ℝ} {v : ℝ → ℝ} (hv : IsBump 0 W v) : IsBump (-|W|) |W| v :=
  hv.mono (by linarith [abs_nonneg W]) (le_abs_self W)

/-- **E2, stationary form.** For a bump `v` on `[0, W]` and any `q`, with `t = tseq v (log q)`:
`4q · weilS v − weilS (heckeW q v) = 2q (t 0 − t 2)`. The record's Hecke step is `√q` times the two translates by
`± log q`, which sit `2 log q` apart: lag two at spacing `log q`. On the proof path it is the one-prime door's deficit
written on Levinson's translate sequence. -/
theorem deficit_eq_tseq {W : ℝ} {v : ℝ → ℝ} (hv : IsBump 0 W v) (q : ℕ) :
    4 * q * weilS v - weilS (RH.NaturalHodge.heckeW q v)
      = 2 * q * (tseq v (Real.log q) 0 - tseq v (Real.log q) 2) := by
  set L := Real.log q
  have hc := isBump_sym hv
  have hf : IsBump (-(|W| + |L| + |-L|)) (|W| + |L| + |-L|) (fun w => shift (-L) v w + shift L v w) :=
    (isBump_shift_wide hc (by linarith [abs_nonneg L])).add (isBump_shift_wide hc (by linarith [abs_nonneg (-L)]))
  have eT : RH.NaturalHodge.heckeW q v = fun w => Real.sqrt q * (shift (-L) v w + shift L v w) := by
    rw [RH.OneSided.heckeW_eq_smul_dilSym, dilSym_eq_shifts]; rfl
  have hw : weilS v = pairAt v 0 := by rw [← weilS_shift_eq hc 0, shift_zero']
  rw [eT, weilS_smul hf, Real.sq_sqrt (Nat.cast_nonneg q), weilS_two hc, tseq_eq_pairAt, tseq_eq_pairAt, hw]
  simp only [Nat.cast_zero, zero_mul, Nat.cast_ofNat]
  rw [show L - -L = 2 * L by ring]
  ring

lemma isBump_of_window {y : ℝ} {v : ℝ → ℝ} (hv : IsWindow y v) :
    IsBump (-(Real.log y / 2)) (Real.log y / 2) v :=
  ⟨hv.smooth, fun w hw => hv.support w (by rcases hw with h | h <;> [exact lt_abs.2 (Or.inr (by linarith)); exact lt_abs.2 (Or.inl h)])⟩

/-- **E2, windows.** For a window `v` of level `y > 0` whose Hecke image is a window of that level, the record's deficit
`zetaDeficit q y v = 4q · W(v) − W(T_q v)` is `2q (Q(0) − Q(2 log q))`, `Q(d)` the pairing of `v` with its translate by
`d`. On the proof path it is the input of the one-prime door as a lag-two difference. -/
theorem zetaDeficit_eq_pairAt {q : ℕ} {y : ℝ} (hy : 0 < y) {v : ℝ → ℝ} (hv : IsWindow y v)
    (hTv : IsWindow y (RH.NaturalHodge.heckeW q v)) :
    RH.BrandtLatch.zetaDeficit q y v = 2 * q * (pairAt v 0 - pairAt v (2 * Real.log q)) := by
  set L := Real.log q
  set r := Real.log y / 2
  have hc : IsBump (-r) r v := isBump_of_window hv
  have hf : IsBump (-(r + |L| + |-L|)) (r + |L| + |-L|) (fun w => shift (-L) v w + shift L v w) :=
    (isBump_shift_wide hc (by linarith [abs_nonneg L])).add (isBump_shift_wide hc (by linarith [abs_nonneg (-L)]))
  have eT : RH.NaturalHodge.heckeW q v = fun w => Real.sqrt q * (shift (-L) v w + shift L v w) := by
    rw [RH.OneSided.heckeW_eq_smul_dilSym, dilSym_eq_shifts]; rfl
  have hw : weilS v = pairAt v 0 := by rw [← weilS_shift_eq hc 0, shift_zero']
  unfold RH.BrandtLatch.zetaDeficit
  rw [← RH.LevinsonStep.weilS_eq_weilForm hy hv, ← RH.LevinsonStep.weilS_eq_weilForm hy hTv, eT,
    weilS_smul hf, Real.sq_sqrt (Nat.cast_nonneg q), weilS_two hc, hw]
  rw [show L - -L = 2 * L by ring]
  ring

/-! ## E3: the deficit as energy times one minus the reflection coefficient -/

/-- **E3.** For a bump `v` on `[0, W]` whose one-step energy at spacing `log q` is nonzero, the Hecke deficit at `q` is
`2q · err 1 t · (1 − refl 1 t)`, `t = tseq v (log q)`. On the proof path it reads the one-prime door's input as a Levinson
energy times one minus the second reflection coefficient. -/
theorem deficit_eq_err_mul {W : ℝ} {v : ℝ → ℝ} (hv : IsBump 0 W v) (q : ℕ)
    (he : err 1 (tseq v (Real.log q)) ≠ 0) :
    4 * q * weilS v - weilS (RH.NaturalHodge.heckeW q v)
      = 2 * q * (err 1 (tseq v (Real.log q)) * (1 - refl 1 (tseq v (Real.log q)))) := by
  rw [deficit_eq_tseq hv q, sub_two_eq_err_mul _ he]

/-- **E3, positivity gives the deficit.** If the stationary form is positive on every nonzero combination of three
translates at spacing `log q` of a bump `v`, the Hecke deficit at `q ≥ 1` on `v` is positive. On the proof path it is the
Levinson side supplying the one-prime door's inequality on one bump. -/
theorem deficit_pos_of_spanPos {W : ℝ} {v : ℝ → ℝ} (hv : IsBump 0 W v) {q : ℕ} (hq : 1 ≤ q)
    (h : ∀ c : Fin 3 → ℝ, c ≠ 0 → 0 < weilS (fun w => ∑ i : Fin 3, c i * trans v (Real.log q) i w)) :
    0 < 4 * q * weilS v - weilS (RH.NaturalHodge.heckeW q v) := by
  have hδ : 0 ≤ Real.log q := Real.log_natCast_nonneg q
  have hpd : (toep 3 (tseq v (Real.log q))).PosDef :=
    (posDef_toep_iff _ 2).2 ((spanPos_iff_refl hv hδ 2).1 h)
  have := abs_two_lt_of_posDef _ hpd
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  rw [deficit_eq_tseq hv q]
  have := le_abs_self (tseq v (Real.log q) 2)
  have : 0 < tseq v (Real.log q) 0 - tseq v (Real.log q) 2 := by linarith
  positivity

/-- **E3, the deficit bounds the reflection coefficient.** A nonnegative Hecke deficit at `q ≥ 1` on a bump `v` with
positive one-step energy at spacing `log q` gives `refl 1 (tseq v (log q)) ≤ 1`. On the proof path it is the one-prime
door's inequality read as Levinson's upper reflection bound at lag two. -/
theorem refl_le_one_of_deficit {W : ℝ} {v : ℝ → ℝ} (hv : IsBump 0 W v) {q : ℕ} (hq : 1 ≤ q)
    (he : 0 < err 1 (tseq v (Real.log q)))
    (hd : 0 ≤ 4 * q * weilS v - weilS (RH.NaturalHodge.heckeW q v)) :
    refl 1 (tseq v (Real.log q)) ≤ 1 := by
  rw [deficit_eq_err_mul hv q he.ne'] at hd
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have h2 : 0 ≤ err 1 (tseq v (Real.log q)) * (1 - refl 1 (tseq v (Real.log q))) := by
    by_contra hn
    push Not at hn
    nlinarith
  have := (mul_nonneg_iff_of_pos_left he).1 h2
  linarith

/-! ## The door -/

/-- **Nonnegativity on three translates at spacing `log q`**: for every bump `g`, the stationary form is nonnegative on
every combination of `g`, `g(· − log q)`, `g(· − 2 log q)`. On the proof path it is the Levinson-side input of the
one-prime door. -/
def ThreeTranslatesNonneg (q : ℕ) : Prop :=
  ∀ (W : ℝ) (g : ℝ → ℝ), IsBump 0 W g → ∀ c : Fin 3 → ℝ,
    0 ≤ weilS (fun w => ∑ i : Fin 3, c i * trans g (Real.log q) i w)

/-- For a bump `g` on `[0, W]`, the combination `g − g(· − 2δ)` of three translates at spacing `δ ≥ 0` has stationary
form `2 (t 0 − t 2)`, `t = tseq g δ`. A step of the door. -/
lemma weilS_ends (g : ℝ → ℝ) {W δ : ℝ} (hg : IsBump 0 W g) (hδ : 0 ≤ δ) :
    weilS (fun w => ∑ i : Fin 3, ![1, 0, -1] i * trans g δ i w) = 2 * (tseq g δ 0 - tseq g δ 2) := by
  rw [weilS_span hg hδ, toep_three_quad]
  ring

/-- The pairing of a translate `v(· − r)` with its translate by `d` is the pairing of `v` with its translate by `d`.
A step of the door. -/
lemma pairAt_shift {v : ℝ → ℝ} {r : ℝ} (hc : IsBump (-r) r v) (s d : ℝ) :
    pairAt (shift s v) d = pairAt v d := by
  unfold pairAt
  rw [shift_shift, weilSB_shift_shift hc, show d + s - s = d by ring]
  rfl

/-- **The window bound at `q` from three translates.** Nonnegativity of the stationary form on three translates at
spacing `log q` of every bump gives `RamanujanAt q`. On the proof path it joins Levinson's recursion at lag two to the
one-prime door: the deficit on a window is `q` times the form of `u − u(· − 2 log q)`, `u` the window moved to `[0, log y]`. -/
theorem ramanujanAt_of_threeTranslates {q : ℕ} (H : ThreeTranslatesNonneg q) : RamanujanAt q := by
  intro y hy v hv hTv _
  have hy0 : 0 < y := by linarith
  set r := Real.log y / 2
  have hr : 0 ≤ r := by have := Real.log_pos hy; positivity
  have hc : IsBump (-r) r v := isBump_of_window hv
  have hu : IsBump 0 (r + r) (shift r v) := by simpa using hc.shift r
  have hδ : 0 ≤ Real.log q := Real.log_natCast_nonneg q
  have h3 := H _ _ hu ![1, 0, -1]
  rw [weilS_ends _ hu hδ, tseq_eq_pairAt, tseq_eq_pairAt, pairAt_shift hc, pairAt_shift hc] at h3
  have hD := zetaDeficit_eq_pairAt hy0 hv hTv
  unfold RH.BrandtLatch.zetaDeficit at hD
  simp only [Nat.cast_zero, zero_mul, Nat.cast_ofNat] at h3
  have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  nlinarith

/-- **The three-translate door.** For a prime `q`, nonnegativity of the stationary form on three translates at spacing
`log q` of every bump gives Mathlib's `RiemannHypothesis`, through `riemannHypothesis_of_ramanujanAt`. On the proof path it
is Levinson's recursion at lag two entering the one-prime door. -/
theorem riemannHypothesis_of_threeTranslates {q : ℕ} (hq : q.Prime) (H : ThreeTranslatesNonneg q) :
    _root_.RiemannHypothesis :=
  riemannHypothesis_of_ramanujanAt hq (ramanujanAt_of_threeTranslates H)

/-- The same hypothesis gives the second-difference door's input at the step `2 log q`. On the proof path it places the
three-translate condition under `rh_iff_secondDiff`. -/
theorem secondDiff_of_threeTranslates {q : ℕ} (hq : q.Prime) (H : ThreeTranslatesNonneg q) :
    RH.SecondDiffDoor.SecondDiffBounded (2 * Real.log q) :=
  RH.SecondDiffDoor.secondDiff_of_ramanujanAt hq (ramanujanAt_of_threeTranslates H)

/-- Stationary positivity at every length gives nonnegativity on three translates at every spacing `log q`. On the proof
path it places the three-translate condition between `StatPos` and `RamanujanAt q`. -/
theorem threeTranslates_of_statPos (h : ∀ L : ℝ, 0 < L → StatPos L) (q : ℕ) : ThreeTranslatesNonneg q := by
  intro W g hg c
  have hδ : 0 ≤ Real.log q := Real.log_natCast_nonneg q
  have he : ∀ i : Fin 3, IsBump 0 (|W| + 2 * Real.log q + 1) (trans g (Real.log q) i) := fun i =>
    (isBump_trans hg hδ (N := 2) i (by omega)).mono le_rfl (by
      have := le_abs_self W; push_cast; linarith)
  have hs := isBump_sum Finset.univ c he
  exact h _ (by positivity) _ hs

end RH.LevelJoin.Levinson

#print axioms RH.LevelJoin.Levinson.err_one
#print axioms RH.LevelJoin.Levinson.innov_one
#print axioms RH.LevelJoin.Levinson.sub_two_eq_err_mul
#print axioms RH.LevelJoin.Levinson.abs_two_lt_of_posDef
#print axioms RH.LevelJoin.Levinson.deficit_eq_tseq
#print axioms RH.LevelJoin.Levinson.zetaDeficit_eq_pairAt
#print axioms RH.LevelJoin.Levinson.deficit_eq_err_mul
#print axioms RH.LevelJoin.Levinson.deficit_pos_of_spanPos
#print axioms RH.LevelJoin.Levinson.refl_le_one_of_deficit
#print axioms RH.LevelJoin.Levinson.ramanujanAt_of_threeTranslates
#print axioms RH.LevelJoin.Levinson.riemannHypothesis_of_threeTranslates
#print axioms RH.LevelJoin.Levinson.secondDiff_of_threeTranslates
#print axioms RH.LevelJoin.Levinson.threeTranslates_of_statPos
