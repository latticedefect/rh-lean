import OAI.Bridge.MotiveHecke

/-!
# From a range of boundaries to `½` (2026-10-23)

`MotiveHecke.beta_le_of_photonSplitZeroAt` holds at every boundary `½ ≤ θ ≤ 41999/48000`, and
`riemannHypothesis_of_photonSplitZero_half` needs its input exactly at `θ = ½`, where the walls are
(`HalfRepair.half_rows_conflict`: every design constraint is tight). RH only needs every `θ > ½`, with the offset `c`
and hence OpenAI's geometry chosen per `θ`:

* `PhotonSplitZeroRange`: for every `½ < θ ≤ 41999/48000` some `c` with `PhotonSplitZeroAt θ c`.
* **`zeta_ne_zero_of_range`**, **`riemannHypothesis_of_range`** (proved, standard axioms): that range gives `ζ ≠ 0` on
  `Re s > ½`, then Mathlib's `RiemannHypothesis`.

The open input is OpenAI's three probe clauses and the no-common-zero condition at each `θ > ½`, at a geometry that
may depend on `θ`; it never has to hold at `½` itself.
-/

namespace OAI

namespace Bridge.HalfRange
open MotiveHecke MotiveSpine

/-- The `½` spine's input over a range: every boundary `½ < θ ≤ 41999/48000`, with its own offset `c`. -/
def PhotonSplitZeroRange : Prop :=
  ∀ θ : ℝ, 1 / 2 < θ → θ ≤ 41999 / 48000 → ∃ c : ℝ, PhotonSplitZeroAt θ c

/-- **`ζ ≠ 0` on `Re s > ½` from the range**: at `s`, use the boundary `θ = min((½ + Re s)/2, 41999/48000)`. -/
theorem zeta_ne_zero_of_range (h : PhotonSplitZeroRange) (s : ℂ) (hs : 1 / 2 < s.re) :
    riemannZeta s ≠ 0 := by
  set θ : ℝ := min ((1 / 2 + s.re) / 2) (41999 / 48000)
  have h1 : 1 / 2 < θ := lt_min (by linarith) (by norm_num)
  have h2 : θ ≤ 41999 / 48000 := min_le_right _ _
  have h3 : θ < s.re := by
    rcases le_or_gt s.re (41999 / 48000) with h' | h'
    · exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
    · exact lt_of_le_of_lt h2 h'
  obtain ⟨c, hc⟩ := h θ h1 h2
  exact zeta_ne_zero_of_photonSplitMotiveAt h1.le h2 (photonSplitMotiveAt_of_zero h1.le hc) s h3

/-- **Mathlib's `RiemannHypothesis` from the range.** -/
theorem riemannHypothesis_of_range (h : PhotonSplitZeroRange) : RiemannHypothesis :=
  CMTower.riemannHypothesis_of_zeta_ne_zero (zeta_ne_zero_of_range h)

end Bridge.HalfRange

end OAI

#print axioms OAI.Bridge.HalfRange.riemannHypothesis_of_range
