-- MOVED from intake/raw/plans_2026-11-01/paths/WeilRiemannRoch.lean@b75b7a677 (whole file, raw).
import Theorems.Thm_RH_Hub_leaf_iff_photonFree
import Theorems.Thm_RH_Hub_leaf_iff_mathlibRH

/-!
# Hodge index for the Weil form from a Riemann–Roch effectivity (2026-11-01)
Tom: "the hodge index is right there".

The proof of the Hodge index theorem for surfaces (`hodge/Hodge.lean`, `hodge_index_surface`) uses one geometric input,
Riemann–Roch effectivity: if `D² > 0` then `D` or `−D` is effective, and effective classes pair positively with the ample
class `H`. The same argument runs verbatim for the Weil form, with `B = −W_x`, the photon (pole moment) as `H`, and any notion
of "effective window" with those two properties (`WeilRR`). Then the Hodge index for the Weil form, i.e. photon-free
positivity, follows (`physical_of_weilRR`), and RH follows from `WeilRR` at every support (`rh_of_weilRR`).

So the whole Hodge-index route is reduced to one statement: a Riemann–Roch effectivity for windows. Candidates for
"effective": positive-definite windows (autocorrelations `h ⋆ h̃`), whose pole moment is `|ĥ(i/2)|² ≥ 0`. The open content is the
second property, `rr`: a window with positive `B`-square, or its negative, must be effective. That is the analogue of
Riemann–Roch on `C × C`, and it is where RH now sits on this route.
-/

namespace RH.Paths.RiemannRoch

open RH.Thesis

/-- A **Riemann–Roch effectivity for the Weil form** at support `x`: a class `Eff` of windows that pair positively with the
photon (`eff_pole`), and such that every window with positive `B = −W_x` square, or its negative, is in it (`rr`). -/
structure WeilRR (x : ℝ) where
  Eff : (ℝ → ℝ) → Prop
  eff_pole : ∀ g, IsWindow x g → Eff g → 0 < poleMoment g
  rr : ∀ g, IsWindow x g → 0 < -(weilForm x g) → Eff g ∨ Eff (fun w => -g w)

theorem isWindow_neg {x : ℝ} {g : ℝ → ℝ} (hg : IsWindow x g) : IsWindow x (fun w => -g w) where
  smooth := hg.smooth.neg
  even := fun w => by simp [hg.even w]
  support := fun w hw => by simp [hg.support w hw]

theorem poleMoment_neg (g : ℝ → ℝ) : poleMoment (fun w => -g w) = -poleMoment g := by
  unfold poleMoment
  simp only [neg_mul]
  exact MeasureTheory.integral_neg _

/-- **Hodge index for the Weil form, from Riemann–Roch effectivity:** the same proof as for surfaces. -/
theorem physical_of_weilRR {x : ℝ} (R : WeilRR x) :
    ∀ g : ℝ → ℝ, IsWindow x g → poleMoment g = 0 → 0 ≤ weilForm x g := by
  intro g hg hM
  by_contra hneg
  push Not at hneg
  rcases R.rr g hg (by linarith) with h | h
  · have := R.eff_pole g hg h; linarith
  · have := R.eff_pole _ (isWindow_neg hg) h
    rw [poleMoment_neg, hM] at this; linarith

/-- **RH from a Riemann–Roch effectivity for windows at every support.** -/
theorem rh_of_weilRR (R : ∀ x : ℝ, 1 < x → WeilRR x) : _root_.RiemannHypothesis := by
  rw [← RH.Hub.leaf_iff_mathlibRH, RH.Hub.leaf_iff_photonFree]
  intro x hx g hg hM
  exact physical_of_weilRR (R x hx) g hg hM

/-- Conversely RH supplies a (trivial) effectivity: take `Eff` to be "positive pole moment". So `WeilRR` at every support is
equivalent to RH; the content is finding a natural `Eff` (positive-definite windows) satisfying `rr`. -/
def weilRR_of_rh (hRH : _root_.RiemannHypothesis) (x : ℝ) (hx : 1 < x) : WeilRR x where
  Eff g := 0 < poleMoment g
  eff_pole _ _ h := h
  rr g hg hpos := by
    have hP := (RH.Hub.leaf_iff_photonFree.mp (RH.Hub.leaf_iff_mathlibRH.mpr hRH)) x hx g hg
    rcases lt_trichotomy (poleMoment g) 0 with h | h | h
    · right; rw [poleMoment_neg]; linarith
    · exact absurd (hP h) (by linarith)
    · left; exact h

end RH.Paths.RiemannRoch
