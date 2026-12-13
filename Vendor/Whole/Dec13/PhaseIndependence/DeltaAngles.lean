import Mathlib
import Vendor.Whole.Dec13.PhaseIndependence.AngleValuation
import Vendor.Dec13.Rank16Defs
import Theorems.Thm_RH_PhaseIndependence_heckeAngle_spec
import Theorems.Thm_RH_Rank16Holonomy_tau_three
import Theorems.Thm_RH_Rank16Holonomy_tau_two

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
* Deligne and Lehmer at every finite set of primes: `delta_touch_of_deligne` (Deligne's bound puts `Δ`'s roots at `p` on the
  circle, `e^{iθ_p}` algebraic), `not_dvd_tau_sq`, `delta_phases_of_deligne_lehmer` (with `LehmerTau`, `τ(p) ≠ 0`, as a node:
  `π` and the `θ_p` are linearly independent over `ℚ`), `delta_phases_algebraic` (with also log-independence).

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

/-! ## Deligne's touch and Lehmer: the phases at every finite set of primes -/

local notation "ℚ̄" => algebraicClosure ℚ ℂ

/-- **Lehmer's conjecture at the primes** (a node): `τ(p) ≠ 0`. On the phase route: no angle `θ_p` of `Δ` sits at the closed
angle `π/2`. -/
def LehmerTau : Prop := ∀ p : ℕ, p.Prime → tau p ≠ 0

/-- Deligne's bound squared: `|τ(p)| ≤ 2p^{11/2}` gives `τ(p)² ≤ 4p¹¹`. -/
theorem tau_sq_le_of_deligne {p : ℕ} (hDB : |(tau p : ℝ)| ≤ 2 * (p : ℝ) ^ ((11 : ℝ) / 2)) :
    (tau p : ℝ) ^ 2 ≤ 4 * ((p ^ 11 : ℕ) : ℝ) := by
  have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  have e : ((p : ℝ) ^ ((11 : ℝ) / 2)) ^ 2 = (p : ℝ) ^ 11 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hp0]; norm_num
  have h := pow_le_pow_left₀ (abs_nonneg _) hDB 2
  rw [sq_abs, mul_pow, e] at h
  push_cast
  linarith

/-- Deligne's bound and `τ(p) ≠ 0` exclude `p¹¹ ∣ τ(p)²`: otherwise `p⁶ ∣ τ(p)`, so `p⁶ ≤ |τ(p)| ≤ 2p^{11/2}`, false for
`p ≥ 5`; at `2` and `3`, `τ(2) = −24` and `τ(3) = 252`. On the phase route: the valuation input of
`deltaAngles_linearIndependent_of` at every prime. -/
theorem not_dvd_tau_sq {p : ℕ} (hp : p.Prime) (hDB : |(tau p : ℝ)| ≤ 2 * (p : ℝ) ^ ((11 : ℝ) / 2))
    (hL : tau p ≠ 0) : ¬ ((p : ℤ) ^ 11 ∣ tau p ^ 2) := by
  have : Fact p.Prime := ⟨hp⟩
  intro h
  rcases lt_or_ge p 5 with h5 | h5
  · interval_cases p
    · norm_num at hp
    · norm_num at hp
    · revert h; rw [tau_two]; decide
    · revert h; rw [tau_three]; decide
    · norm_num at hp
  have hv : 11 ≤ padicValInt p (tau p ^ 2) :=
    ((padicValInt_dvd_iff 11 _).mp h).resolve_left (pow_ne_zero 2 hL)
  rw [pow_two, padicValInt.mul hL hL] at hv
  have h6 : (p : ℤ) ^ 6 ∣ tau p := (padicValInt_dvd_iff 6 _).mpr (Or.inr (by omega))
  have hge : ((p : ℤ) ^ 6 : ℤ) ≤ |tau p| := Int.le_of_dvd (abs_pos.mpr hL) ((dvd_abs _ _).mpr h6)
  have hge' : (p : ℝ) ^ 6 ≤ |(tau p : ℝ)| := by exact_mod_cast hge
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have e : (p : ℝ) ^ 6 = (p : ℝ) ^ ((11 : ℝ) / 2) * Real.sqrt p := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hp0, ← Real.rpow_natCast]; norm_num
  have hs : 2 < Real.sqrt p := by
    rw [show (2 : ℝ) = Real.sqrt 4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by exact_mod_cast (by omega : 4 < p))
  have hpos : 0 < (p : ℝ) ^ ((11 : ℝ) / 2) := Real.rpow_pos_of_pos hp0 _
  nlinarith [hge', hDB, e, hs, hpos]

/-- **`Δ`'s matter touches, by Deligne** (not by ERH): under Deligne's bound (`RH.Rank16Holonomy.DeligneBound`), at every
prime `τ(p) = 2√(p¹¹) cos θ_p` at the real angle `θ_p = deltaAngle p`, and `e^{iθ_p}` is algebraic. On the phase route: both
Frobenius roots of `ρ_Δ` at `p` lie on `|z| = p^{11/2}`, the matter inside the touch. -/
theorem delta_touch_of_deligne (hDB : ∀ p : ℕ, p.Prime → |(tau p : ℝ)| ≤ 2 * (p : ℝ) ^ ((11 : ℝ) / 2)) {p : ℕ}
    (hp : p.Prime) :
    (tau p : ℝ) = 2 * Real.sqrt ((p ^ 11 : ℕ) : ℝ) * Real.cos (deltaAngle p) ∧
      Complex.exp ((deltaAngle p : ℂ) * Complex.I) ∈ ℚ̄ :=
  heckeAngle_spec (pow_pos hp.pos 11) (tau_sq_le_of_deligne (hDB p hp))

/-- **`Δ`'s phases are independent, by Deligne and Lehmer**: for any finite family of distinct primes, `π` and the angles
`θ_p` are linearly independent over `ℚ`. Below 20 this holds with no hypothesis (`deltaAngles_lt_twenty_linearIndependent`).
Lehmer is needed: `τ(p) = 0` would put `θ_p = π/2`. -/
theorem delta_phases_of_deligne_lehmer (hDB : ∀ p : ℕ, p.Prime → |(tau p : ℝ)| ≤ 2 * (p : ℝ) ^ ((11 : ℝ) / 2))
    (hL : LehmerTau) {ι : Type*} [Fintype ι] (p : ι → ℕ) (hp : ∀ j, (p j).Prime) (hinj : Function.Injective p) :
    LinearIndependent ℚ (fun o : Option ι => Option.elim o π (fun j => deltaAngle (p j))) :=
  deltaAngles_linearIndependent_of p hp hinj (fun j => tau_sq_le_of_deligne (hDB _ (hp j)))
    (fun j => not_dvd_tau_sq (hp j) (hDB _ (hp j)) (hL _ (hp j)))

/-- **`Δ`'s phases, algebraically** (door from log-independence): with Deligne and Lehmer, `π` and the angles `θ_p` at any
finite family of distinct primes are algebraically independent over `ℚ`. On the phase route: the cusp part of the rank-16
holonomy has no algebraic relation among its angles. -/
theorem delta_phases_algebraic (hLog : OAILogIndependence.{0})
    (hDB : ∀ p : ℕ, p.Prime → |(tau p : ℝ)| ≤ 2 * (p : ℝ) ^ ((11 : ℝ) / 2)) (hL : LehmerTau) {ι : Type}
    [Fintype ι] (p : ι → ℕ) (hp : ∀ j, (p j).Prime) (hinj : Function.Injective p) :
    AlgebraicIndependent ℚ (fun o : Option ι => Option.elim o π (fun j => deltaAngle (p j))) :=
  holonomy_heckeAngles_of_logIndependence hLog p hp hinj (fun _ => 11) (fun j => tau (p j))
    (fun j => tau_sq_le_of_deligne (hDB _ (hp j))) (fun j => not_dvd_tau_sq (hp j) (hDB _ (hp j)) (hL _ (hp j)))

end RH.PhaseIndependence
