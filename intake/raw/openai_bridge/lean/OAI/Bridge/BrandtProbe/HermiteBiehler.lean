import OAI.Bridge.BrandtProbe.StripRow

/-!
# The open input as Hermite–Biehler domination of the Fricke pair (2026-10-24 night)

Sage (`research/sage_2026-10-24/forward_zeros/RESULTS.md`, levels 5003, 20021, 50021, D = −108): the η row's cusp theta
is positive and log-concave on `(0, ∞)`; the row is not self-dual (`Λ_S(s) = Λ_D(2 − s)` with `D ≠ S`, since `D` vanishes
on the window); and the Fricke pair has the Hermite–Biehler structure: `‖Λ_D(s)‖ < ‖Λ_S(s)‖` on `Re s > 1` (maxima
0.956, 0.942, 0.934 of the ratio), with all zeros of `Λ_S` on `Re s < 1`. Inside the front the zeros of `Λ_S` sit at
`½ + iγ_η` to `1e−7`.

Domination is a finite-level, zero-free mechanism that never looks at `L(η)`: where the dual is strictly smaller, the
main function cannot vanish. So the chain's open input (the forward levels eventually zero-free on compacts of
`Re s > θ`, `brandt_rows_zeroFree_iff`) is implied by **Hermite–Biehler domination of the Fricke pair right of `θ`,
eventually in the level**. Here `Λ_S = completed S D q` and `Λ_D = completed D S q` (`CMStrip.completed`).

* `HBDominant L θ`: `‖completed D S q s‖ < ‖completed S D q s‖` for all `θ < Re s`.
* `F_ne_zero_of_HB` (proved): a dominated level has no zero on `Re s > θ`.
* `LFunction_ne_zero_of_HB` (proved): if the levels are eventually dominated right of `θ ≥ ½`, `L(η) ≠ 0` on `Re s > θ`.
* `HBDominantOn`: the same on a compact `K`, the form `strip_zeroFree_iff_at` consumes.

What is measured: domination on `Re s > 1`. What is open: the region `½ < Re s ≤ 1` (Sage running). The thesis's
de Branges / Sonin material (`RHProof/Sonin.lean`, `Prolate.lean`, axioms) is the Hermite–Biehler theory this input
belongs to; the Krein involution (bit 4) is the Fricke swap `S ↔ D`.
-/

/-!
## Correction (2026-10-24, late)

`HBDominant L θ` is **false for every `θ < 1`** on a level with real coefficients: the Fricke identity gives
`completed D S q (2 − s) = −completed S D q s`, so `‖Λ_D(2 − s)‖ = ‖Λ_S(s)‖` for all `s`, and with real coefficients
`‖Λ_D(s)‖ = ‖Λ_S(s)‖` on the whole line `Re s = 1`, which lies in `Re s > θ`. So `LFunction_ne_zero_of_HB` is vacuous
below `1`. Domination below the level's line can only be stated with the reflection across `Re s = θ`
(`‖Λ_S(2θ − s)‖ < ‖Λ_S(s)‖`), and by Phragmén–Lindelöf that is equivalent to `Λ_S` having no zeros right of `θ`: a
restatement of the open input, not a mechanism. Kept for the record; the open input stands as in `brandt_rows_zeroFree_iff`.
-/

namespace OAI

noncomputable section
open Filter Topology Complex Set

namespace Bridge.CMStrip
open SevenEighths SevenEighths.HeckeFamily

variable {η : Character}

/-- Hermite–Biehler domination of the Fricke pair right of `θ`: the dual completed function is strictly smaller than
the main one. -/
def HBDominant (L : StripLevel η) (θ : ℝ) : Prop :=
  ∀ s : ℂ, θ < s.re → ‖completed L.D L.coeff L.q s‖ < ‖completed L.coeff L.D L.q s‖

/-- Domination on a set. -/
def HBDominantOn (L : StripLevel η) (K : Set ℂ) : Prop :=
  ∀ s ∈ K, ‖completed L.D L.coeff L.q s‖ < ‖completed L.coeff L.D L.q s‖

lemma StripLevel.completed_ne_zero_of_lt (L : StripLevel η) {s : ℂ}
    (h : ‖completed L.D L.coeff L.q s‖ < ‖completed L.coeff L.D L.q s‖) :
    completed L.coeff L.D L.q s ≠ 0 := by
  intro h0
  rw [h0, norm_zero] at h
  exact absurd h (not_lt.2 (norm_nonneg _))

/-- **A dominated level has no zero.** `F = completed S D q s / ((√q/2π)^s Γ(s)) / c`, and every factor is nonzero
for `Re s > 0`. -/
theorem StripLevel.F_ne_zero_of_lt (L : StripLevel η) {s : ℂ} (hs : 0 < s.re)
    (h : ‖completed L.D L.coeff L.q s‖ < ‖completed L.coeff L.D L.q s‖) : L.F s ≠ 0 := by
  unfold StripLevel.F
  have hX : (((Real.sqrt L.q / (2 * Real.pi) : ℝ) : ℂ) ^ s) ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff, not_and_or]
    left
    exact_mod_cast (div_pos (Real.sqrt_pos.2 L.q_pos) (by positivity)).ne'
  have hΓ : Complex.Gamma s ≠ 0 := by
    apply Complex.Gamma_ne_zero
    intro m hm
    have : s.re = -(m : ℝ) := by rw [hm]; simp
    linarith [this, (Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  exact div_ne_zero (div_ne_zero (L.completed_ne_zero_of_lt h) (mul_ne_zero hX hΓ)) L.c_ne

theorem StripLevel.F_ne_zero_of_HB (L : StripLevel η) {θ : ℝ} (hθ : 0 ≤ θ) (h : HBDominant L θ) {s : ℂ} (hs : θ < s.re) :
    L.F s ≠ 0 :=
  L.F_ne_zero_of_lt (by linarith) (h s hs)

/-- **The open input in Hermite–Biehler form.** If the strip levels are eventually dominated on every compact of
`Re s > θ`, `L(η)` is zero-free there. -/
theorem LFunction_ne_zero_of_HBOn (hη : η.residue ≠ 1) (levels : ℕ → StripLevel η) (hc : ∀ k, (levels k).c = 6)
    (hq : Tendsto (fun k => (levels k).q) atTop atTop)
    (hNlog : Tendsto (fun k => ((levels k).N : ℝ) / (Real.sqrt (levels k).q * Real.log (levels k).q))
      atTop atTop) {θ : ℝ} (hθ : 1 / 2 ≤ θ)
    (hHB : ∀ K ⊆ {s : ℂ | θ < s.re}, IsCompact K → ∀ᶠ k in atTop, HBDominantOn (levels k) K)
    (s : ℂ) (hs : θ < s.re) : LFunction η s ≠ 0 := by
  refine (strip_zeroFree_iff_at hη levels hc hq hNlog hθ).2 ?_ s hs
  intro K hK hKc
  filter_upwards [hHB K hK hKc] with k hk z hz
  have hz' : θ < z.re := hK hz
  exact (levels k).F_ne_zero_of_lt (by linarith) (hk z hz)

/-- The uniform form: eventually dominated on the whole half-plane. -/
theorem LFunction_ne_zero_of_HB (hη : η.residue ≠ 1) (levels : ℕ → StripLevel η) (hc : ∀ k, (levels k).c = 6)
    (hq : Tendsto (fun k => (levels k).q) atTop atTop)
    (hNlog : Tendsto (fun k => ((levels k).N : ℝ) / (Real.sqrt (levels k).q * Real.log (levels k).q))
      atTop atTop) {θ : ℝ} (hθ : 1 / 2 ≤ θ) (hHB : ∀ᶠ k in atTop, HBDominant (levels k) θ)
    (s : ℂ) (hs : θ < s.re) : LFunction η s ≠ 0 := by
  refine LFunction_ne_zero_of_HBOn hη levels hc hq hNlog hθ ?_ s hs
  intro K hK _
  filter_upwards [hHB] with k hk z hz
  exact hk z (hK hz)

end Bridge.CMStrip

end

end OAI

#print axioms OAI.Bridge.CMStrip.StripLevel.F_ne_zero_of_HB
#print axioms OAI.Bridge.CMStrip.LFunction_ne_zero_of_HB
