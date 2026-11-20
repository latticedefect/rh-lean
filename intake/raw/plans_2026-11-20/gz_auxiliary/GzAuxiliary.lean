import Vendor.Whole.Nov20.GzDoor
import Vendor.Whole.Nov20.StepanovM5

/-!
# GzAuxiliary — the Stepanov count joined to the `Gz` door

`RH.StepanovM5.sum_mult_log_le_log_abs`: a nonzero integer divisible by `p^{ℓ_p}` for the primes `p ∈ S` has
`Σ ℓ_p log p ≤ log |N|`. `RH.GzDoor.riemannHypothesis_of_Gz_bound`: a bound from above on
`Gz x = Sz x − x log x + (1 + γ) x`, `Sz x = Σ_{n ≤ x} Λ(n)(x/n − 1)`, by `C x^{1/2+ε}` for every `ε` gives the Riemann
hypothesis. Joined: an integer whose divisibility dominates `Sz x` and whose logarithm is at most
`x log x − (1 + γ) x + E` gives `Gz x ≤ E`, and such integers with `E = C x^{1/2+ε}` at every large `x` give RH.
-/

set_option autoImplicit false

namespace RH.GzAuxiliary

open RH.GzDoor

/-- An auxiliary integer for the Guinand–Weil sum at `x` with excess `E`: a nonzero integer `N` divisible by `p^{mult p}`
for the primes `p ∈ S`, the divisibility dominating `Sz x`, and `log |N| ≤ x log x − (1 + γ) x + E`. On the proof path it is
the input of the Stepanov count on the `Gz` door: the object a construction supplies. -/
structure GzAux (x E : ℝ) where
  S : Finset ℕ
  prime : ∀ p ∈ S, p.Prime
  mult : ℕ → ℕ
  N : ℤ
  ne_zero : N ≠ 0
  dvd : ∀ p ∈ S, ((p ^ mult p : ℕ) : ℤ) ∣ N
  count : Sz x ≤ ∑ p ∈ S, (mult p : ℝ) * Real.log p
  size : Real.log |(N : ℝ)| ≤ x * Real.log x - (1 + Real.eulerMascheroniConstant) * x + E

/-- An auxiliary integer at `x` with excess `E` gives `Gz x ≤ E`. On the proof path it is the Stepanov count applied to the
Guinand–Weil sum. -/
theorem Gz_le_of_aux {x E : ℝ} (A : GzAux x E) : Gz x ≤ E := by
  have h := RH.StepanovM5.sum_mult_log_le_log_abs A.prime A.mult A.ne_zero A.dvd
  have h1 := A.count
  have h2 := A.size
  unfold Gz
  linarith

/-- **Door: auxiliary integers with excess `C x^{1/2+ε}` at every large `x`, for every `ε > 0`, give the Riemann
hypothesis.** On the proof path it is the characteristic-0 Stepanov count feeding the `Gz` door from above. -/
theorem riemannHypothesis_of_gzAux
    (h : ∀ ε : ℝ, 0 < ε → ∃ C X0 : ℝ, ∀ x : ℝ, X0 ≤ x → Nonempty (GzAux x (C * x ^ (1 / 2 + ε)))) :
    _root_.RiemannHypothesis := by
  refine riemannHypothesis_of_Gz_bound 1 (Or.inl rfl) fun ε hε => ?_
  obtain ⟨C, X0, hX⟩ := h ε hε
  refine ⟨C, X0, fun x hx => ?_⟩
  obtain ⟨A⟩ := hX x hx
  simpa using Gz_le_of_aux A

end RH.GzAuxiliary
