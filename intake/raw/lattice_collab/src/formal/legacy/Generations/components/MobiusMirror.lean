import Mathlib

/-!
# The desert and the mirror of Möbius's one-height dynamics (V74)

At height `t`, Möbius's zero-residual law `Σ_{k ≤ N} k^{-s} M_{N/k}(s) = 1` (`moebius_height_law`) is balanced
by the desert integers `k ≤ √(t/2π)` and by one mirror term per ring of the integers. Its characteristic function
is the desert walk plus its mirror, `F_M(s) = D_M(s) + χ(s) D_M(1-s)`.

* `desertWalk M s = Σ_{n ≤ M} n^{-s}`; `desertMirror M s = D_M(s) + χ(s) D_M(1-s)`.
* `chiZ_mul_chiZ_one_sub`: `χ(s) χ(1-s) = 1` in the strip.
* **`desertMirror_closure`**: the complete desert + mirror is exactly self-mirrored, `F_M(s) = χ(s) F_M(1-s)`.
  [NUM, V74] With any ring missing it is not, and the desert's unstable modes stay off the line until the last
  ring closes the mirror. In every order tested they land on the line together at closure.
* `desertMirror_zero_mirror`: after closure, a mode at `s` forces one at `1 - s`, so off-line modes of the closed
  system can only occur in mirror pairs.
* **`weightedMirror_closure`**, `weightedMirror_zero_mirror`: the same holds for ANY weights `w_n` used on both sides
  (fair-share seals, other coefficient sequences). Symmetry is automatic, so it cannot be what decides; the
  coefficients do.
* **`selfRatio_no_bubble`** (+ `selfRatio_no_bubble_nonvacuous`): for a single species (the Euler self-ratio `R_X`,
  holomorphic and nonvanishing in the strip), `|R_X| = 1` on the frontier of a bounded region in the strip forces
  `|R_X| = 1` throughout it. No balance bubbles: off-line balance curves must reach the strip's edge.
-/

open Finset

namespace Generations

/-- The desert walk `D_M(s) = Σ_{1 ≤ n ≤ M} n^{-s}`. -/
noncomputable def desertWalk (M : ℕ) (s : ℂ) : ℂ := ∑ n ∈ Icc 1 M, (n : ℂ) ^ (-s)

/-- The closed desert + mirror `F_M(s) = D_M(s) + χ(s) D_M(1-s)`. -/
noncomputable def desertMirror (M : ℕ) (s : ℂ) : ℂ := desertWalk M s + chiZ s * desertWalk M (1 - s)

/-- `χ(s) χ(1-s) = 1` in the strip. -/
lemma chiZ_mul_chiZ_one_sub {s : ℂ} (h0 : 0 < s.re) (h1 : s.re < 1) : chiZ s * chiZ (1 - s) = 1 := by
  have hg : Complex.Gammaℝ s ≠ 0 := Complex.Gammaℝ_ne_zero_of_re_pos h0
  have hg' : Complex.Gammaℝ (1 - s) ≠ 0 := Complex.Gammaℝ_ne_zero_of_re_pos (by simp; linarith)
  unfold chiZ
  rw [sub_sub_cancel]
  field_simp

/-- **Closure**: the complete desert + mirror is exactly self-mirrored, `F_M(s) = χ(s)·F_M(1-s)`. -/
theorem desertMirror_closure (M : ℕ) {s : ℂ} (h0 : 0 < s.re) (h1 : s.re < 1) :
    desertMirror M s = chiZ s * desertMirror M (1 - s) := by
  unfold desertMirror
  rw [sub_sub_cancel, mul_add, ← mul_assoc, chiZ_mul_chiZ_one_sub h0 h1, one_mul, add_comm]

/-- After closure, modes come in mirror pairs: a zero at `s` forces a zero at `1 - s`. -/
theorem desertMirror_zero_mirror (M : ℕ) {s : ℂ} (h0 : 0 < s.re) (h1 : s.re < 1)
    (hz : desertMirror M s = 0) : desertMirror M (1 - s) = 0 := by
  have h := desertMirror_closure M h0 h1
  rw [hz] at h
  exact (mul_eq_zero.mp h.symm).resolve_left (chiZ_ne_zero h0 h1)


/-- A weighted desert mirrored with the same weights: `F_w(s) = Σ_{n ≤ M} w_n n^{-s} + χ(s) Σ_{n ≤ M} w_n n^{s-1}`.
This covers the fair-share seal and every coefficient choice tested in V74. -/
noncomputable def weightedMirror (M : ℕ) (w : ℕ → ℂ) (s : ℂ) : ℂ :=
  ∑ n ∈ Icc 1 M, w n * (n : ℂ) ^ (-s) + chiZ s * ∑ n ∈ Icc 1 M, w n * (n : ℂ) ^ (-(1 - s))

/-- **Any weighting, mirrored with the same weights, is exactly self-mirrored**: `F_w(s) = χ(s) F_w(1-s)`.
So symmetry alone cannot be what puts modes on the line: the coefficients decide (V74: ζ's unit weights 0% off
the line; other ±1 weights 18–30%). -/
theorem weightedMirror_closure (M : ℕ) (w : ℕ → ℂ) {s : ℂ} (h0 : 0 < s.re) (h1 : s.re < 1) :
    weightedMirror M w s = chiZ s * weightedMirror M w (1 - s) := by
  unfold weightedMirror
  rw [sub_sub_cancel, mul_add, ← mul_assoc, chiZ_mul_chiZ_one_sub h0 h1, one_mul, add_comm]

/-- After closure, the modes of any weighted mirror come in pairs `s ↔ 1 - s`. -/
theorem weightedMirror_zero_mirror (M : ℕ) (w : ℕ → ℂ) {s : ℂ} (h0 : 0 < s.re) (h1 : s.re < 1)
    (hz : weightedMirror M w s = 0) : weightedMirror M w (1 - s) = 0 := by
  have h := weightedMirror_closure M w h0 h1
  rw [hz] at h
  exact (mul_eq_zero.mp h.symm).resolve_left (chiZ_ne_zero h0 h1)


/-! ### Single species: no bubbles at the Euler level -/

/-- **No bubbles for a single species.** The Euler self-ratio `R_X(s) = χ(s) E_X(1-s)/E_X(s)` is holomorphic and never
zero in the strip (`differentiableOn_selfRatio`, `selfRatio_ne_zero`). So if `|R_X| = 1` on the frontier of a bounded
region whose closure lies in the strip, then `|R_X| = 1` on the whole closure (maximum modulus for `R_X` and `1/R_X`).
The balance set `|R_X| = 1` encloses no region where the Euler half and its mirror are unbalanced. Off-line balance
curves of a single species cannot close into bubbles; they must run to the edge of the strip. A two-species
combination (Davenport–Heilbronn) has pockets in the strip and bubbles around them (V76). -/
theorem selfRatio_no_bubble (X : ℕ) {U : Set ℂ} (hU : Bornology.IsBounded U)
    (hUs : closure U ⊆ {s : ℂ | 0 < s.re ∧ s.re < 1})
    (hfr : ∀ z ∈ frontier U, ‖selfRatio X z‖ = 1) {z : ℂ} (hz : z ∈ closure U) :
    ‖selfRatio X z‖ = 1 := by
  have hd : DiffContOnCl ℂ (selfRatio X) U := ((differentiableOn_selfRatio X).mono hUs).diffContOnCl
  have hne : ∀ x ∈ closure U, selfRatio X x ≠ 0 := fun x hx => selfRatio_ne_zero X (hUs hx).1 (hUs hx).2
  have hle : ‖selfRatio X z‖ ≤ 1 :=
    Complex.norm_le_of_forall_mem_frontier_norm_le hU hd (fun w hw => (hfr w hw).le) hz
  have hle' : ‖(selfRatio X)⁻¹ z‖ ≤ 1 :=
    Complex.norm_le_of_forall_mem_frontier_norm_le hU (hd.inv hne)
      (fun w hw => by rw [Pi.inv_apply, norm_inv, hfr w hw, inv_one]) hz
  rw [Pi.inv_apply, norm_inv] at hle'
  have hpos : 0 < ‖selfRatio X z‖ := norm_pos_iff.mpr (hne z hz)
  exact le_antisymm hle ((inv_le_one₀ hpos).mp hle')

/-- Non-vacuity: the hypotheses of `selfRatio_no_bubble` hold for a region with nonempty closure (a point of the critical
line, where `|R_X| = 1`). -/
theorem selfRatio_no_bubble_nonvacuous (X : ℕ) (t : ℝ) :
    ∃ U : Set ℂ, Bornology.IsBounded U ∧ (closure U).Nonempty ∧
      closure U ⊆ {s : ℂ | 0 < s.re ∧ s.re < 1} ∧ ∀ z ∈ frontier U, ‖selfRatio X z‖ = 1 := by
  refine ⟨{(1 / 2 : ℂ) + t * Complex.I}, Bornology.isBounded_singleton, ?_, ?_, ?_⟩
  · rw [isClosed_singleton.closure_eq]; exact Set.singleton_nonempty _
  · rw [isClosed_singleton.closure_eq]
    intro s hs
    rw [Set.mem_singleton_iff] at hs
    subst hs
    constructor <;> norm_num
  · intro z hz
    have hz' : z ∈ closure ({(1 / 2 : ℂ) + t * Complex.I} : Set ℂ) := frontier_subset_closure hz
    rw [isClosed_singleton.closure_eq, Set.mem_singleton_iff] at hz'
    subst hz'
    rw [selfRatio_on_line,
      show -(2 * (zetaSievePhase X t : ℂ)) * Complex.I = ((-(2 * zetaSievePhase X t) : ℝ) : ℂ) * Complex.I by
        push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _

end Generations
