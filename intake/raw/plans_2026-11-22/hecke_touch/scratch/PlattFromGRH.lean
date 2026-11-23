import RH_StoppedHole

/-! Quick test: `PlattGRH`, copied word for word from calr3/ternary-goldbach `TernaryGoldbach/Statement.lean` (a Mathlib-only
`Prop`, one of the two hypotheses of `TernaryGoldbach.ternary_goldbach_of_hypotheses`), follows from the GRH root statement
`RH.AlpoClose.EveryCharacter` through `RH.GRHWire.grhChi_of_everyCharacter`. -/

set_option autoImplicit false

namespace RH.GoldbachInput

open Formalism.BasicNotions Formalism.MainNotions GlobalTheory.Fc

/-- D. Platt [Plab, Thm 7.1], [H, §9.6]: for every primitive character `χ` of conductor `q`, GRH
holds for `L(s, χ)` up to height `10⁸/q` if `q ≤ 3·10⁵` is odd, and up to height
`max(10⁸/q, 200 + 7.5·10⁷/q)` if `q ≤ 4·10⁵` is even. -/
def PlattGRH : Prop :=
  ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive →
    (Odd q → q ≤ 300000 → ∀ ρ : ℂ, χ.LFunction ρ = 0 → 0 < ρ.re → ρ.re < 1 →
      |ρ.im| ≤ 1e8 / q → ρ.re = 1 / 2) ∧
    (Even q → q ≤ 400000 → ∀ ρ : ℂ, χ.LFunction ρ = 0 → 0 < ρ.re → ρ.re < 1 →
      |ρ.im| ≤ max (1e8 / q : ℝ) (200 + 7.5e7 / q) → ρ.re = 1 / 2)

theorem plattGRH_of_everyCharacter (h : RH.AlpoClose.EveryCharacter) : PlattGRH :=
  fun _ _ χ hχ =>
    ⟨fun _ _ ρ hz h0 h1 _ => RH.GRHWire.grhChi_of_everyCharacter h χ hχ ρ h0 h1 hz,
      fun _ _ ρ hz h0 h1 _ => RH.GRHWire.grhChi_of_everyCharacter h χ hχ ρ h0 h1 hz⟩

theorem plattGRH_of_vWin_hyps (hV : UpperTheory.Top.VWin)
    (hH : Nonempty (HypsAlt (fun 𝒞 => Closed 𝒞 fun Fm _ => LinkN Fm) DefiniteSideCondition)) : PlattGRH :=
  plattGRH_of_everyCharacter (RH.AlpoTopShape.everyCharacter_of_vWin_hyps hV hH)

end RH.GoldbachInput

#print axioms RH.GoldbachInput.plattGRH_of_everyCharacter
#print axioms RH.GoldbachInput.plattGRH_of_vWin_hyps
