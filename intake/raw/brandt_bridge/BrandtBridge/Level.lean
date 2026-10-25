import Mathlib

/-!
# One level of the twisted CM tower, in spectral form (clean port of `OAI.Bridge.CMWindow.Level`)

Exactly the fields and the coefficient definition of OpenAI-side `CMWindow.Level`
(`openai-math/lean/OAI/Bridge/CMWindow.lean`), with no dependence on OpenAI's tree.
-/

namespace BrandtBridge

noncomputable section
open scoped Classical BigOperators
open Complex

namespace Bridge.CMWindow

/-- **One level of the twisted CM tower, in spectral form.** -/
structure Level where
  ι : Type
  [fin : Fintype ι]
  /-- `w_f = |⟨P_η, f⟩|²/‖f‖²` -/
  w : ι → ℝ
  w_nonneg : ∀ f, 0 ≤ w f
  /-- `Σ_f w_f = ‖P_η‖² = h·w = 6` -/
  mass : ∑ f, w f = 6
  /-- Hecke eigenvalues of the weight-2 cusp forms (arithmetic normalization) -/
  lam : ι → ℕ → ℝ
  lam_one : ∀ f, lam f 1 = 1
  /-- **Deligne (1974), input:** `|λ_f(n)| ≤ d(n)√n` -/
  deligne : ∀ f n, |lam f n| ≤ (n.divisors.card : ℝ) * Real.sqrt n

attribute [instance] Level.fin

namespace Level

variable (L : Level)

/-- The level's coefficients `S(n) = Σ_f w_f λ_f(n)`. -/
def coeff (n : ℕ) : ℂ := ∑ f, ((L.w f : ℝ) : ℂ) * ((L.lam f n : ℝ) : ℂ)

end Level

end Bridge.CMWindow

end

end BrandtBridge
