-- GENERATED from new-physics/brandt_bridge/BrandtBridge/Level.lean @ 677706748
-- by skeleton subtraction (scripts/extract_decl_graph.lean + extract_sketch_info.lean spans). Def bundle Def_RH_CMWindow_Level: Level, coeff.
-- Renaming: the source namespace prefix `BrandtBridge.Bridge.` becomes `RH.` (structure, variables, dot notation kept);
-- `import Mathlib` becomes the Mathlib modules the kept declarations' constants live in (filtered to 0df444a).
-- Module docstring and `#print axioms` lines dropped. Do not edit; regenerate.
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Order.Group.Unbundled.Abs
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Real.Basic
import Mathlib.Logic.Basic
import Mathlib.NumberTheory.Divisors
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace RH

noncomputable section
open scoped Classical BigOperators
open Complex

namespace CMWindow

/-- **One level of the twisted CM tower, in spectral form.** -/
structure Level where
  iota : Type
  [fin : Fintype iota]
  /-- `w_f = |⟨P_η, f⟩|²/‖f‖²` -/
  w : iota → ℝ
  w_nonneg : ∀ f, 0 ≤ w f
  /-- `Σ_f w_f = ‖P_η‖² = h·w = 6` -/
  mass : ∑ f, w f = 6
  /-- Hecke eigenvalues of the weight-2 cusp forms (arithmetic normalization) -/
  lam : iota → ℕ → ℝ
  lam_one : ∀ f, lam f 1 = 1
  /-- **Deligne (1974), input:** `|λ_f(n)| ≤ d(n)√n` -/
  deligne : ∀ f n, |lam f n| ≤ (n.divisors.card : ℝ) * Real.sqrt n

attribute [instance] Level.fin

namespace Level

variable (L : Level)

/-- The level's coefficients `S(n) = Σ_f w_f λ_f(n)`. -/
def coeff (n : ℕ) : ℂ := ∑ f, ((L.w f : ℝ) : ℂ) * ((L.lam f n : ℝ) : ℂ)

end Level

end CMWindow

end

end RH
