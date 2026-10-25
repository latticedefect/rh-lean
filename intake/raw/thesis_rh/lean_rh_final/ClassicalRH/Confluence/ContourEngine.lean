import SpherePacking.Contour.MobiusInv.Basic
import SpherePacking.Contour.MobiusInv.ContourChange

/-!
# `ContourEngine` — the Möbius involution at the integral level

Wraps the package's `SpherePacking.Contour.MobiusInv` development: `z ↦ −1/z` preserves the
upper half-plane, its weight-2 Jacobian `1/z²`, the segment-transport derivative identity, and
the two curve-integral change-of-variables lemmas (minus/plus derivative forms) gated by the
`SegmentHyp` typeclass. This is the engine under `eig_b`'s leg permutations (the `PermJ12`
contour surgery) and the contour half of W3's Mellin bridge — the involution that turns a
segment integral into its Möbius-transported twin. Statements are wrappers over package
theorems; fillers adjust name resolution only, reported verbatim.
-/

namespace ClassicalRH.Confluence.ContourEngine

noncomputable section

open scoped Interval
open MeasureTheory

/-- **ℍ-preservation**: if `z` is in the upper half-plane, so is `−1/z` (package
`SpherePacking.mobiusInv_im_pos`). -/
theorem mobiusInv_im_pos (z : ℂ) (hz : 0 < z.im) : 0 < (SpherePacking.mobiusInv z).im :=
  SpherePacking.mobiusInv_im_pos z hz

/-- **The weight-2 Jacobian**: `d/dz (−1/z) = 1/z²` (package
`SpherePacking.deriv_mobiusInv`). -/
theorem deriv_mobiusInv (z : ℂ) :
    deriv SpherePacking.mobiusInv z = (1 : ℂ) / z ^ (2 : ℕ) :=
  SpherePacking.deriv_mobiusInv z

/-- **Segment-transport derivative**: the derivative of `mobiusInv` composed with a line
segment `AffineMap.lineMap a b` (package `SpherePacking.hasDerivAt_mobiusInv_comp_lineMap`). -/
theorem hasDerivAt_mobiusInv_comp_lineMap (a b : ℂ) (t : ℝ)
    (h0 : AffineMap.lineMap a b t ≠ 0) :
    HasDerivAt (fun s : ℝ => SpherePacking.mobiusInv (AffineMap.lineMap a b s))
      ((b - a) / (AffineMap.lineMap a b t) ^ (2 : ℕ)) t :=
  SpherePacking.hasDerivAt_mobiusInv_comp_lineMap a b t h0

/-- **Segment transport, minus-derivative form**: a curve integral on `Path.segment a b` under
the `−(deriv mobiusInv) · Ψ'` identity rewrites (with a sign flip) as the curve integral of `Ψ'`
along the Möbius-mapped segment. Gated by `SegmentHyp a b` (the upper-half-plane containment and
continuity hypotheses); wrapped at the same generality (package
`SpherePacking.MobiusInv.curveIntegral_segment_neg_inv`). -/
theorem curveIntegral_segment_neg_inv
    {Ψ₁_fourier Ψ₁' : ℝ → ℂ → ℂ}
    (a b : ℂ)
    [hs : SpherePacking.MobiusInv.SegmentHyp (a := a) (b := b)]
    (Ψ₁_fourier_eq_neg_deriv_mul :
      ∀ r : ℝ, ∀ z : ℂ, 0 < z.im →
        Ψ₁_fourier r z = -(deriv SpherePacking.mobiusInv z) * Ψ₁' r (SpherePacking.mobiusInv z))
    (r : ℝ) :
    (∫ᶜ z in Path.segment a b, MagicFunction.scalarOneForm (Ψ₁_fourier r) z) =
      -∫ᶜ z in
        (Path.segment a b).map' (f := SpherePacking.mobiusInv)
          (hs.continuousOn_mobiusInv_segment),
        MagicFunction.scalarOneForm (Ψ₁' r) z :=
  SpherePacking.MobiusInv.curveIntegral_segment_neg_inv a b Ψ₁_fourier_eq_neg_deriv_mul r

/-- **Segment transport, plus-derivative form**: the variant of
`curveIntegral_segment_neg_inv` where the Fourier-side identity uses `+(deriv mobiusInv)`, so the
sign flip cancels (package `SpherePacking.MobiusInv.curveIntegral_segment_pos_inv`). -/
theorem curveIntegral_segment_pos_inv
    {Ψ₁_fourier Ψ₁' : ℝ → ℂ → ℂ}
    (a b : ℂ)
    [hs : SpherePacking.MobiusInv.SegmentHyp (a := a) (b := b)]
    (Ψ₁_fourier_eq_deriv_mul :
      ∀ r : ℝ, ∀ z : ℂ, 0 < z.im →
        Ψ₁_fourier r z = (deriv SpherePacking.mobiusInv z) * Ψ₁' r (SpherePacking.mobiusInv z))
    (r : ℝ) :
    (∫ᶜ z in Path.segment a b, MagicFunction.scalarOneForm (Ψ₁_fourier r) z) =
      ∫ᶜ z in
        (Path.segment a b).map' (f := SpherePacking.mobiusInv)
          (hs.continuousOn_mobiusInv_segment),
        MagicFunction.scalarOneForm (Ψ₁' r) z :=
  SpherePacking.MobiusInv.curveIntegral_segment_pos_inv a b Ψ₁_fourier_eq_deriv_mul r

end

end ClassicalRH.Confluence.ContourEngine
