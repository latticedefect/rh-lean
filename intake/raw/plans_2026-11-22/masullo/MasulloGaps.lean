import RH_GRHWire

/-!
# Masullo's multiple-zero lines at `ℚ`, from GRH

mccorvie/riemann-masullo states, as one of its two open halves of the multiple-zeros gap of Proposition 10.2.2.2 (issue #7220,
`spectralStripJet_order_and_margin_multiple_zero_lines_finite`), that the multiple zeros of the completed Hecke `L`-functions
lie on finitely many vertical lines, over all components of the norm-one dual. Over `ℚ` the components are the primitive
Dirichlet characters, and the completed `L`-function has zeros only in the open critical strip. In Mathlib's objects that half is
the set below: the real parts `σ ∈ (0, 1)` at which some primitive `L(χ, ·)` has a zero of order at least 2. From the GRH root
statement `RH.AlpoClose.EveryCharacter` it is contained in `{½}` (`RH.GRHWire.grhChi_of_everyCharacter`), so it is finite.
The other half, one bound for all multiplicities, is not touched.
-/

set_option autoImplicit false

noncomputable section

namespace RH.MasulloGaps

open Formalism.BasicNotions Formalism.MainNotions GlobalTheory.Fc

/-- The real parts in the open critical strip at which some primitive Dirichlet `L`-function has a multiple zero: Masullo's
multiple-zero lines over `ℚ`, in Mathlib's objects. -/
def MultipleZeroLines : Set ℝ :=
  {σ | 0 < σ ∧ σ < 1 ∧ ∃ (q : ℕ) (_ : NeZero q) (χ : DirichletCharacter ℂ q), χ.IsPrimitive ∧
    ∃ t : ℝ, 1 < analyticOrderAt (DirichletCharacter.LFunction χ) ((σ : ℂ) + (t : ℂ) * Complex.I)}

/-- **From GRH every multiple zero of the strip is on the line**: `MultipleZeroLines ⊆ {½}`. On the Masullo comparison: the
lines half of his multiple-zeros step, which GRH supplies over `ℚ`. -/
theorem multipleZeroLines_subset_half (h : RH.AlpoClose.EveryCharacter) : MultipleZeroLines ⊆ {1 / 2} := by
  rintro σ ⟨h0, h1, q, hq, χ, hχ, t, hord⟩
  have hne : analyticOrderAt (DirichletCharacter.LFunction χ) ((σ : ℂ) + (t : ℂ) * Complex.I) ≠ 0 := by
    intro e
    rw [e] at hord
    exact absurd hord (by simp)
  have hz := apply_eq_zero_of_analyticOrderAt_ne_zero hne
  have hre : ((σ : ℂ) + (t : ℂ) * Complex.I).re = σ := by simp
  have := RH.GRHWire.grhChi_of_everyCharacter h χ hχ ((σ : ℂ) + (t : ℂ) * Complex.I) (by rw [hre]; exact h0)
    (by rw [hre]; exact h1) hz
  rw [hre] at this
  exact this

/-- **Door: from GRH the multiple zeros over `ℚ` lie on finitely many lines** (one). On the Masullo comparison: his
multiple-zero lines step at `F = ℚ`, in Mathlib's objects. -/
theorem multipleZeroLines_finite (h : RH.AlpoClose.EveryCharacter) : MultipleZeroLines.Finite :=
  (Set.finite_singleton _).subset (multipleZeroLines_subset_half h)

/-- The same from the outside proof's two inputs (`RH.AlpoTopShape.everyCharacter_of_vWin_hyps`). -/
theorem multipleZeroLines_finite_of_vWin_hyps (hV : UpperTheory.Top.VWin)
    (hH : Nonempty (HypsAlt (fun 𝒞 => Closed 𝒞 fun Fm _ => LinkN Fm) DefiniteSideCondition)) :
    MultipleZeroLines.Finite :=
  multipleZeroLines_finite (RH.AlpoTopShape.everyCharacter_of_vWin_hyps hV hH)

end RH.MasulloGaps
