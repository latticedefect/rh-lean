import RH_SmoothedPsi
import TopDoor
import Development.AbelianVarietyTheory.Proofs.IwasawaDecomposition.DirichletLZeroSymmetryStatement

/-!
# GRH wired: from the outside tree's statement to every zero on the line

`RH.AlpoClose.EveryCharacter` (the outside tree's `UpperTheory.EveryCharacter`, `RH.AlpoTopShape.everyCharacter_eq`) says no
Dirichlet `L`-function vanishes right of the critical line. Its zeros are symmetric for a primitive `χ`
(`GlobalTheory.T.dirichlet_L_zero_symmetry`: `L(χ, ρ) = 0` iff `L(χ⁻¹, 1 − ρ) = 0` in the strip). So a zero left of the line
would give one of `χ⁻¹` right of it, and every zero of the strip is on `Re ρ = ½`: `RH.ExplicitPull.GRHChi`.

With it the deep RH statements of this folder hold from `EveryCharacter`, and through the compiled `TopShape` door from the
outside construction's two inputs (`VWin` and a family record `HypsAlt`):
- `psi_grh_bound`: the sharp `ψ₀(χ, x) = O(√x log² x)`;
- `avgPsi_grh_bound`, `avgPsi_littleO`: the front-averaged `ψ₀(χ, x) = O(√x)`, meeting Conrad's condition.
-/

set_option autoImplicit false

namespace RH.GRHWire

open Filter Topology Formalism.BasicNotions Formalism.MainNotions GlobalTheory.Fc

/-- **GRH for a primitive character from `EveryCharacter`**: every zero of `L(s, χ)` in the strip is on `Re s = ½`. On the
deep RH route: it turns the outside tree's statement right of the line into the hypothesis `GRHChi` of `ExplicitPull`,
`ZeroSq` and `SmoothedPsi`. -/
theorem grhChi_of_everyCharacter (h : RH.AlpoClose.EveryCharacter) {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) : RH.ExplicitPull.GRHChi χ := by
  intro ρ h0 h1 hz
  rcases lt_trichotomy ρ.re (1 / 2) with hlt | heq | hgt
  · have hs := ((GlobalTheory.T.dirichlet_L_zero_symmetry q χ hχ ρ h0 h1).1).1 hz
    refine absurd hs (h q χ⁻¹ (1 - ρ) (by rw [Complex.sub_re, Complex.one_re]; linarith) (Or.inr ?_))
    intro e
    have : ρ = 0 := by linear_combination -e
    rw [this, Complex.zero_re] at h0
    exact lt_irrefl _ h0
  · exact heq
  · refine absurd hz (h q χ ρ hgt (Or.inr ?_))
    intro e
    rw [e, Complex.one_re] at h1
    exact lt_irrefl _ h1

/-- **The sharp bound from `EveryCharacter`**: `ψ₀(χ, x) = O(√x log² x)` for every primitive `χ`. -/
theorem psi_bound_of_everyCharacter (h : RH.AlpoClose.EveryCharacter) : ∃ C : ℝ, ∀ (q : ℕ) [NeZero q]
    (χ : DirichletCharacter ℂ q), χ.IsPrimitive → ∀ u : ℝ, 2 ≤ u → ‖GlobalTheoryTheory.psi0 χ u‖ ≤
      C * (Real.sqrt u * ((q : ℝ) ^ 2 * Real.log (3 * q) ^ 2 + Real.log (q * u) ^ 2) + Real.log (q * u * u) ^ 2 +
        Real.log (q * u) + (q : ℝ) ^ 2 * Real.log (3 * q) ^ 2) := by
  obtain ⟨C, hC⟩ := RH.ExplicitPull.psi_grh_bound
  exact ⟨C, fun q _ χ hχ u hu => hC q χ hχ (grhChi_of_everyCharacter h χ hχ) u hu⟩

/-- **The front-averaged bound from `EveryCharacter`**: `(1/x) ∫ₓ^{2x} ψ₀(χ, u) du = O(√x)` for every primitive `χ`. -/
theorem avgPsi_bound_of_everyCharacter (h : RH.AlpoClose.EveryCharacter) : ∃ C : ℝ, ∀ (q : ℕ) [NeZero q]
    (χ : DirichletCharacter ℂ q), χ.IsPrimitive → ∀ x : ℝ, 2 ≤ x →
      ‖RH.SmoothedPsi.avgPsi χ x‖ ≤ C * (Real.sqrt x * (Real.log (3 * q) + 1) + Real.log (2 * q * x * x) ^ 2 +
        Real.log (2 * q * x) + (q : ℝ) ^ 2 * Real.log (3 * q) ^ 2) := by
  obtain ⟨C, hC⟩ := RH.SmoothedPsi.avgPsi_grh_bound
  exact ⟨C, fun q _ χ hχ x hx => hC q χ hχ (grhChi_of_everyCharacter h χ hχ) x hx⟩

/-- **Smoothed deep RH at the centre from `EveryCharacter`**: for every primitive `χ` the front-averaged prime sum meets
Conrad's condition. On the deep RH route: the smoothed half, from the outside tree's GRH. -/
theorem avgPsi_littleO_of_everyCharacter (h : RH.AlpoClose.EveryCharacter) {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) :
    Tendsto (fun x : ℝ => ‖RH.SmoothedPsi.avgPsi χ x‖ / (Real.sqrt x * Real.log x)) atTop (𝓝 0) :=
  RH.SmoothedPsi.avgPsi_littleO χ hχ (grhChi_of_everyCharacter h χ hχ)

/-- **Smoothed deep RH at the centre from the outside construction's two inputs**: through the compiled `TopShape` door
(`RH.AlpoTopShape.everyCharacter_of_vWin_hyps`), `VWin` and a family record give it for every primitive `χ`. -/
theorem avgPsi_littleO_of_vWin_hyps (hV : UpperTheory.Top.VWin)
    (hH : Nonempty (HypsAlt (fun 𝒞 => Closed 𝒞 fun Fm _ => LinkN Fm) DefiniteSideCondition)) {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) :
    Tendsto (fun x : ℝ => ‖RH.SmoothedPsi.avgPsi χ x‖ / (Real.sqrt x * Real.log x)) atTop (𝓝 0) :=
  avgPsi_littleO_of_everyCharacter (RH.AlpoTopShape.everyCharacter_of_vWin_hyps hV hH) χ hχ

end RH.GRHWire
