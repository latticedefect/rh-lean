import Mathlib
import AngleValuation
import Rank16Defs

/-!
# DeltaAngles: the Satake angles of Ramanujan's `Δ` are linearly independent over `π`

Tom, 2026-12-13: "Wire the valuation lemma for Delta's angles".

`Δ`'s angle at `p` is `θ_p = arccos(τ(p)/(2p^{11/2}))` (`deltaAngle`), with `τ` the record's `RH.Rank16Holonomy.tau` (the
coefficients of `q ∏ (1 − qᵏ)²⁴`, computed in Lean). Its Satake roots `α_p, β_p` have `α_p + β_p = τ(p)`, `α_p β_p = p¹¹`.

* `deltaAngles_linearIndependent_of`: for any finite family of distinct primes with Ramanujan's bound `τ(p)² ≤ 4p¹¹` and
  `p¹¹ ∤ τ(p)²` at each, `π` and the `θ_p` are linearly independent over `ℚ` (`heckeAngles_linearIndependent` at `m = 11`).
  Ramanujan's bound at every `p` is Deligne's theorem, a hypothesis here; `p¹¹ ∤ τ(p)²` is `p⁶ ∤ τ(p)`.
* `deltaAngles_lt_twenty_linearIndependent`: at the eight primes below 20 both are checked (`τ` by `decide +kernel`), so `π`,
  `θ₂, …, θ₁₉` are linearly independent over `ℚ`, unconditionally.
* `deltaAngles_lt_twenty_of_logIndependence` (door from `OAILogIndependence`): they are algebraically independent over `ℚ`.

On the proof path: `Δ` is the cusp part of the rank-16 genus holonomy (`RH.Rank16Holonomy.mu16`: `ρ_Δ ⊗ (1 ⊕ ε ⊕ ε² ⊕ ε³)`).
Its Frobenius angles are twists (matter); the cyclotomic part `εᵏ` has the real eigenvalues `pᵏ`, boosts with no angle (photon).
-/

set_option autoImplicit false

noncomputable section

namespace RH.PhaseIndependence

open RH.Rank16Holonomy
open scoped Real

set_option maxRecDepth 100000 in
theorem tau_five : tau 5 = 4830 := by decide +kernel

set_option maxRecDepth 100000 in
theorem tau_seven : tau 7 = -16744 := by decide +kernel

set_option maxRecDepth 100000 in
theorem tau_eleven : tau 11 = 534612 := by decide +kernel

set_option maxRecDepth 100000 in
theorem tau_thirteen : tau 13 = -577738 := by decide +kernel

set_option maxRecDepth 100000 in
theorem tau_seventeen : tau 17 = -6905934 := by decide +kernel

set_option maxRecDepth 100000 in
theorem tau_nineteen : tau 19 = 10661420 := by decide +kernel

/-- `Δ`'s Satake angle at `p`: `arccos(τ(p)/(2√(p¹¹)))`. -/
def deltaAngle (p : ℕ) : ℝ := heckeAngle (tau p) (p ^ 11)

/-- **`Δ`'s angles at distinct primes are linearly independent with `π`**, given Ramanujan's bound and `p¹¹ ∤ τ(p)²` at each
prime. On the phase route: the input of the holonomy door for the cusp part of the rank-16 holonomy. -/
theorem deltaAngles_linearIndependent_of {ι : Type*} [Fintype ι] (p : ι → ℕ) (hp : ∀ j, (p j).Prime)
    (hinj : Function.Injective p) (hram : ∀ j, (tau (p j) : ℝ) ^ 2 ≤ 4 * ((p j ^ 11 : ℕ) : ℝ))
    (hdiv : ∀ j, ¬ ((p j : ℤ) ^ 11 ∣ tau (p j) ^ 2)) :
    LinearIndependent ℚ (fun o : Option ι => Option.elim o π (fun j => deltaAngle (p j))) :=
  heckeAngles_linearIndependent p hp hinj (fun _ => 11) (fun j => tau (p j)) hram hdiv

/-- The eight primes below 20. -/
def primesLtTwenty : Fin 8 → ℕ := ![2, 3, 5, 7, 11, 13, 17, 19]

theorem primesLtTwenty_prime (j : Fin 8) : (primesLtTwenty j).Prime := by
  fin_cases j <;> norm_num [primesLtTwenty]

theorem primesLtTwenty_injective : Function.Injective primesLtTwenty := by
  intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [primesLtTwenty]

theorem tau_primesLtTwenty (j : Fin 8) :
    tau (primesLtTwenty j) = ![-24, 252, 4830, -16744, 534612, -577738, -6905934, 10661420] j := by
  fin_cases j <;> simp [primesLtTwenty, tau_two, tau_three, tau_five, tau_seven, tau_eleven, tau_thirteen,
    tau_seventeen, tau_nineteen]

/-- **`Δ`'s angles below 20 with `π` are linearly independent over `ℚ`**: `π, θ₂, θ₃, …, θ₁₉`, unconditionally (Ramanujan's
bound and `p¹¹ ∤ τ(p)²` checked at each of the eight primes). -/
theorem deltaAngles_lt_twenty_linearIndependent :
    LinearIndependent ℚ (fun o : Option (Fin 8) => Option.elim o π (fun j => deltaAngle (primesLtTwenty j))) := by
  refine deltaAngles_linearIndependent_of primesLtTwenty primesLtTwenty_prime primesLtTwenty_injective ?_ ?_
  · intro j
    rw [tau_primesLtTwenty]
    fin_cases j <;> norm_num [primesLtTwenty]
  · intro j
    rw [tau_primesLtTwenty]
    fin_cases j <;> decide

/-- **`Δ`'s angles below 20, algebraically** (door from `OAILogIndependence`): `π, θ₂, …, θ₁₉` are algebraically independent
over `ℚ`. -/
theorem deltaAngles_lt_twenty_of_logIndependence (hL : OAILogIndependence.{0}) :
    AlgebraicIndependent ℚ (fun o : Option (Fin 8) => Option.elim o π (fun j => deltaAngle (primesLtTwenty j))) := by
  refine holonomy_heckeAngles_of_logIndependence hL primesLtTwenty primesLtTwenty_prime primesLtTwenty_injective
    (fun _ => 11) (fun j => tau (primesLtTwenty j)) ?_ ?_
  · intro j
    rw [tau_primesLtTwenty]
    fin_cases j <;> norm_num [primesLtTwenty]
  · intro j
    rw [tau_primesLtTwenty]
    fin_cases j <;> decide

end RH.PhaseIndependence
