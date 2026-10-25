import ClassicalRH.Confluence.ExplicitFormulaWindows
import ClassicalRH.Confluence.MirrorSplit

/-!
# `SplitSquareBridge` probe — wiring the named split-square twins into a theorem

The `SplitSquareDictionary` docstring NAMES the window twins of the packing
split square but states the correspondence only as a COMMENT.  This probe makes
the honest, TRUE part a theorem on the window side, composed entirely from the
existing proved pieces (zero new analysis):

  * `ExplicitFormulaWindows.zeroTransform_sq`      — the perfect square, at every ρ
  * `ExplicitFormulaWindows.zeroTransform_reflect` — the FE involution ρ ↦ 1−ρ
  * `MirrorSplit.legs_coincide_iff_half`           — the mirror legs' fixed locus
-/

namespace RiemannHypothesis.SplitSquareBridge

open ClassicalRH.Confluence.ExplicitFormulaWindows
open ClassicalRH.Confluence.StabilityTheorem
open ClassicalRH.Confluence.MirrorSplit

/-- **The window split-square law under the FE involution** `ρ ↦ 1 − ρ`.
The zero-side transform is a perfect square at every `ρ`
(`zeroTransform_sq`), and the involution carries that square to itself
(`zeroTransform_reflect`); hence the involuted square equals the un-involuted
square, and the root `mellinWindow` is invariant up to sign.  This is the
window-side reading of the packing split square `φ₀ = (E₂E₄−E₆)²/Δ`: a perfect
square, hit by an involution, re-completes as a square. -/
theorem window_split_square_involution
    (x : ℝ) (g : ℝ → ℝ) (hg : IsWindow x g) (ρ : ℂ) :
    zeroTransform g (1 - ρ) = (mellinWindow g ρ) ^ 2 ∧
      (mellinWindow g (1 - ρ)) ^ 2 = (mellinWindow g ρ) ^ 2 := by
  refine ⟨?_, ?_⟩
  · rw [zeroTransform_reflect g ρ, zeroTransform_sq x g hg ρ]
  · rw [← zeroTransform_sq x g hg (1 - ρ), zeroTransform_reflect g ρ,
      zeroTransform_sq x g hg ρ]

/-- **The involution's fixed point IS the mirror legs' coincidence value.**
The FE involution `ρ ↦ 1 − ρ` fixes exactly `ρ = ½` (over `ℂ`), and by
`legs_coincide_iff_half` the two mirror legs `e^{−σw}`, `e^{−(1−σ)w}` coincide
exactly at `σ = ½` — the same critical value.  This ties the involution acting
on the window square (`zeroTransform_reflect`) to the pole-leg mechanism
(`MirrorSplit.legs_coincide_iff_half`): the fixed locus is the critical line. -/
theorem critical_line_is_involution_fixpoint (σ : ℝ) :
    ((1 : ℂ) - (σ : ℂ) = (σ : ℂ) ↔ σ = 1 / 2) ∧
      ((fun w : ℝ => Real.exp (-σ * w)) = (fun w => Real.exp (-(1 - σ) * w))
        ↔ σ = 1 / 2) := by
  refine ⟨?_, legs_coincide_iff_half σ⟩
  constructor
  · intro h
    have hc : (σ : ℂ) = ((1 / 2 : ℝ) : ℂ) := by push_cast; linear_combination (-1 / 2 : ℂ) * h
    exact_mod_cast hc
  · intro h; subst h; push_cast; ring

end RiemannHypothesis.SplitSquareBridge
