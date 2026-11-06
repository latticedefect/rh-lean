import RiemannHypothesis.ArchWeld
import RiemannHypothesis.ExplicitFormulaWindows

/-!
# The Γ-term of the explicit formula: the arch block IS the Γ-factor's log-derivative

`ArchWeld.lean` proved the *pointwise* weld
`archKernel τ = 2·Re(logDeriv Γℝ(½ + iτ))` (`archKernel_eq_two_re_logDeriv_Gammaℝ`).
This file carries that weld *through the integral* of the `weilForm`'s
archimedean block and composes it with the window's Mellin root
(`ExplicitFormulaWindows.mellinWindow`), delivering the explicit formula's
Γ-term in the form the classical statement demands:

* `archIntegral_eq_two_re_logDeriv_Gammaℝ` — the raw integral weld: the arch
  integrand `ĝ(τ)²·k(τ)` over the critical half-line equals
  `ĝ(τ)²·(2 Re logDeriv Γℝ(½+iτ))`, by `setIntegral_congr_fun` through the
  pointwise weld;
* `archBlock_eq_two_re_logDeriv_Gammaℝ` — the same after the `1/π` scaling, i.e.
  the exact arch block of `weilForm`;
* `weilForm_arch_eq_logDeriv_Gammaℝ` — the full `weilForm` rewritten with the
  Γ-factor's log-derivative replacing the raw kernel;
* `cosTransform_sq_eq_normSq_mellinWindow` — `ĝ(τ)² = ‖M_g(½+iτ)‖²`, the cosine
  transform IS the squared norm of the window's Mellin root on the line
  (`mellinWindow_critical` + `‖(r:ℂ)‖ = |r|`);
* `archIntegrand_eq_normSq_mul_logDeriv` / `archIntegral_eq_normSq_logDeriv` —
  the strongest composition: on a window the arch integrand is
  `‖M_g(½+iτ)‖² · 2 Re(logDeriv Γℝ(½+iτ))` — window-transform-squared times the
  archimedean place's log-derivative, the Γ-contribution to `−ξ′/ξ` on the line.

## Physical reading (the disguise map)

The vacuum's archimedean payment (`weilForm`'s middle block) is a spectral
integral of the window's own transform against the ∞-place's log-derivative.
`ArchWeld` identified the density; here that identity is transported to the
*energy* — the block itself — and the density is paired with `‖M_g‖²`, the
per-mode weight. One completed object ξ, one log-derivative: the Γ-factor's
share of the explicit formula is `(1/π)∫ ‖M_g(½+iτ)‖² · 2 Re logDeriv Γℝ(½+iτ)`.

Provenance (2026-07-05): stands on the corpus reductions
`MeasureTheory.setIntegral_congr_fun` (Mathlib, `Integral/Bochner/Set.lean`),
`Complex.norm_real` (Mathlib), and the in-project welds
`RiemannHypothesis.ArchWeld.archKernel_eq_two_re_logDeriv_Gammaℝ` and
`RiemannHypothesis.ExplicitFormulaWindows.mellinWindow_critical`. No
sphere-packing overlap for the composite (searched: `setIntegral_congr`,
`integral_congr`, `logDeriv Gamma` — the composite is this short derivation).
-/

namespace RiemannHypothesis.ArchWeldForm

open RiemannHypothesis RiemannHypothesis.ArchWeld RiemannHypothesis.ExplicitFormulaWindows
open Complex MeasureTheory

/-- **The integral weld**: on the critical half-line the arch integrand
`ĝ(τ)²·k(τ)` equals `ĝ(τ)²·(2 Re logDeriv Γℝ(½+iτ))` — the pointwise weld
`archKernel_eq_two_re_logDeriv_Gammaℝ` carried through the integral. -/
theorem archIntegral_eq_two_re_logDeriv_Gammaℝ (g : ℝ → ℝ) :
    (∫ τ in Set.Ioi (0 : ℝ), cosTransform g τ ^ 2 * archKernel τ)
      = ∫ τ in Set.Ioi (0 : ℝ),
          cosTransform g τ ^ 2 * (2 * (logDeriv Gammaℝ (1 / 2 + τ * I)).re) := by
  apply MeasureTheory.setIntegral_congr_fun measurableSet_Ioi
  intro τ _
  simp only [archKernel_eq_two_re_logDeriv_Gammaℝ]

/-- **The arch block** of `weilForm` (with the `1/π` scaling) written through the
Γ-factor's log-derivative. -/
theorem archBlock_eq_two_re_logDeriv_Gammaℝ (g : ℝ → ℝ) :
    (1 / Real.pi) * (∫ τ in Set.Ioi (0 : ℝ), cosTransform g τ ^ 2 * archKernel τ)
      = (1 / Real.pi) * ∫ τ in Set.Ioi (0 : ℝ),
          cosTransform g τ ^ 2 * (2 * (logDeriv Gammaℝ (1 / 2 + τ * I)).re) := by
  rw [archIntegral_eq_two_re_logDeriv_Gammaℝ]

/-- **The full `weilForm`** with the Γ-factor's log-derivative in place of the raw
archimedean kernel — the pole square, the Γ-term, the prime comb. -/
theorem weilForm_arch_eq_logDeriv_Gammaℝ (x : ℝ) (g : ℝ → ℝ) :
    weilForm x g = 2 * poleMoment g ^ 2
      + (1 / Real.pi) * (∫ τ in Set.Ioi (0 : ℝ),
          cosTransform g τ ^ 2 * (2 * (logDeriv Gammaℝ (1 / 2 + τ * I)).re))
      - 2 * primeComb x g := by
  unfold weilForm
  rw [archIntegral_eq_two_re_logDeriv_Gammaℝ]

/-- **The cosine transform is the Mellin root's squared norm** on the line:
`ĝ(τ)² = ‖M_g(½+iτ)‖²`, from `mellinWindow_critical` and `‖(r:ℂ)‖ = |r|`. -/
theorem cosTransform_sq_eq_normSq_mellinWindow (x : ℝ) (g : ℝ → ℝ) (hg : IsWindow x g)
    (τ : ℝ) :
    cosTransform g τ ^ 2 = ‖mellinWindow g (1 / 2 + (τ : ℂ) * Complex.I)‖ ^ 2 := by
  rw [mellinWindow_critical x g hg τ, Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- **The strongest composition, pointwise**: on a window the arch integrand is
`‖M_g(½+iτ)‖² · 2 Re(logDeriv Γℝ(½+iτ))` — window-transform-squared times the
Γ-factor's log-derivative on the critical line. -/
theorem archIntegrand_eq_normSq_mul_logDeriv (x : ℝ) (g : ℝ → ℝ) (hg : IsWindow x g)
    (τ : ℝ) :
    cosTransform g τ ^ 2 * archKernel τ
      = ‖mellinWindow g (1 / 2 + (τ : ℂ) * Complex.I)‖ ^ 2
          * (2 * (logDeriv Gammaℝ (1 / 2 + τ * I)).re) := by
  rw [archKernel_eq_two_re_logDeriv_Gammaℝ τ, cosTransform_sq_eq_normSq_mellinWindow x g hg τ]

/-- **The strongest composition, integral form**: the arch block of `weilForm` on a
window is `∫ ‖M_g(½+iτ)‖² · 2 Re(logDeriv Γℝ(½+iτ))` — the explicit formula's
Γ-term as a spectral pairing of the window's transform with the ∞-place. -/
theorem archIntegral_eq_normSq_logDeriv (x : ℝ) (g : ℝ → ℝ) (hg : IsWindow x g) :
    (∫ τ in Set.Ioi (0 : ℝ), cosTransform g τ ^ 2 * archKernel τ)
      = ∫ τ in Set.Ioi (0 : ℝ),
          ‖mellinWindow g (1 / 2 + (τ : ℂ) * Complex.I)‖ ^ 2
            * (2 * (logDeriv Gammaℝ (1 / 2 + τ * I)).re) := by
  apply MeasureTheory.setIntegral_congr_fun measurableSet_Ioi
  intro τ _
  exact archIntegrand_eq_normSq_mul_logDeriv x g hg τ

end RiemannHypothesis.ArchWeldForm
