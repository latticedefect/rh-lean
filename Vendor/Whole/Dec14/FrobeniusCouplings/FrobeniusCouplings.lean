import Vendor.Whole.Dec13.BoostRotation.BoostRotation

/-!
# Frobenius traces as couplings: a gap at several primes at once

New-physics `thesis_final` Chapter 9 §9.3.7 (lines 899–919) couples the Hecke operators of several primes at once, with the
form `I − Σ_q z_q T_q`, couplings `z_q ≥ 0`. Its critical (deconfinement) surface is where the vacuum mode hits zero,
`Σ z_q (q + 1) = 1`; a cusp mode of a form `f` sees `1 − Σ z_q a_f(q)`, with `a_f(q)` the form's Frobenius traces.

Here, over any finite set of primes `S` (any finite index type, with degrees `q s > 0`):

* `surface_identity`: on the surface, `1 − Σ z_q a_q = Σ z_q (q + 1 − a_q)`;
* `multi_prime_gap`: if every `a_q ≤ 2√q` (Ramanujan), the gap is at least `Σ z_q (√q − 1)²`, from
  `RH.BoostRotation.gap_ge` prime by prime;
* `multi_prime_gap_pos`: it is positive as soon as one prime with `q ≠ 1` has `z_q > 0`;
* `multi_prime_gap_boost`: for traces `a_q = 2√q cos θ_q` the gap is `Σ z_q 2√q (cosh η_q − cos θ_q)`, the lag between
  boost and rotation summed over the primes;
* `uniform_over_forms`: one bound for every form at once: it depends only on the couplings and the degrees.

The bound holds for every eigensystem that satisfies Ramanujan at the primes of `S`: on the shtuka that is every gluing
eigensystem at rank 8 (proved, `GlobalHolonomy rank8`) and at rank 16 through `DeligneDelta`.
-/

set_option autoImplicit false

namespace RH.FrobeniusCouplings

open Real RH.BoostRotation

variable {ι : Type*} (S : Finset ι) (q z a : ι → ℝ)

/-- **On the critical surface the cusp gap is the sum of the prime gaps.** -/
theorem surface_identity (hsurf : ∑ s ∈ S, z s * (q s + 1) = 1) :
    1 - ∑ s ∈ S, z s * a s = ∑ s ∈ S, z s * ((q s + 1) - a s) := by
  have e : ∑ s ∈ S, z s * ((q s + 1) - a s) = ∑ s ∈ S, z s * (q s + 1) - ∑ s ∈ S, z s * a s := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun s _ => by ring
  rw [e, hsurf]

/-- **The gap at several primes at once**: under Ramanujan at every prime of `S`, `1 − Σ z_q a_q ≥ Σ z_q (√q − 1)²`. -/
theorem multi_prime_gap (hsurf : ∑ s ∈ S, z s * (q s + 1) = 1) (hq : ∀ s ∈ S, 0 < q s) (hz : ∀ s ∈ S, 0 ≤ z s)
    (hR : ∀ s ∈ S, a s ≤ 2 * √(q s)) :
    ∑ s ∈ S, z s * (√(q s) - 1) ^ 2 ≤ 1 - ∑ s ∈ S, z s * a s := by
  rw [surface_identity S q z a hsurf]
  exact Finset.sum_le_sum fun s hs => mul_le_mul_of_nonneg_left (gap_ge (hq s hs) (hR s hs)) (hz s hs)

/-- The gap is positive as soon as one prime with `q ≠ 1` carries a positive coupling. -/
theorem multi_prime_gap_pos (hsurf : ∑ s ∈ S, z s * (q s + 1) = 1) (hq : ∀ s ∈ S, 0 < q s)
    (hz : ∀ s ∈ S, 0 ≤ z s) (hR : ∀ s ∈ S, a s ≤ 2 * √(q s)) {s₀ : ι} (hs₀ : s₀ ∈ S) (hz₀ : 0 < z s₀)
    (hq₀ : q s₀ ≠ 1) : 0 < 1 - ∑ s ∈ S, z s * a s := by
  refine lt_of_lt_of_le ?_ (multi_prime_gap S q z a hsurf hq hz hR)
  have h1 : √(q s₀) ≠ 1 := by
    intro h
    apply hq₀
    have := sq_sqrt (hq s₀ hs₀).le
    rw [h] at this
    linarith
  have hpos : 0 < z s₀ * (√(q s₀) - 1) ^ 2 := mul_pos hz₀ (by positivity)
  refine lt_of_lt_of_le hpos ?_
  exact Finset.single_le_sum (f := fun s => z s * (√(q s) - 1) ^ 2)
    (fun s hs => mul_nonneg (hz s hs) (sq_nonneg _)) hs₀

/-- **The gap as boost against rotation, summed over the primes.** -/
theorem multi_prime_gap_boost (θ : ι → ℝ) (hsurf : ∑ s ∈ S, z s * (q s + 1) = 1) (hq : ∀ s ∈ S, 0 < q s) :
    1 - ∑ s ∈ S, z s * (2 * √(q s) * cos (θ s)) =
      ∑ s ∈ S, z s * (2 * √(q s) * (cosh (rapidity (q s)) - cos (θ s))) := by
  rw [surface_identity S q z _ hsurf]
  exact Finset.sum_congr rfl fun s hs => by rw [gap_eq (hq s hs)]

/-- **One bound for every form**: for any family of eigensystems `a f` satisfying Ramanujan at the primes of `S`, every
cusp mode on the surface has gap at least `Σ z_q (√q − 1)²`, a bound that does not depend on the form. -/
theorem uniform_over_forms {F : Type*} (A : F → ι → ℝ) (hsurf : ∑ s ∈ S, z s * (q s + 1) = 1)
    (hq : ∀ s ∈ S, 0 < q s) (hz : ∀ s ∈ S, 0 ≤ z s) (hR : ∀ f, ∀ s ∈ S, A f s ≤ 2 * √(q s)) :
    ∀ f, ∑ s ∈ S, z s * (√(q s) - 1) ^ 2 ≤ 1 - ∑ s ∈ S, z s * A f s :=
  fun f => multi_prime_gap S q z (A f) hsurf hq hz (hR f)

end RH.FrobeniusCouplings
