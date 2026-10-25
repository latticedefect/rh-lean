import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Complex

/-!
# `DressingIdentity` — the classical Hurwitz zeta, and script 85's dressing identity

Script 85 (`sage/85_dressing_identity_eta_norm.sage`, part A, verified to 1e-22 relative
error): `ζ(z,x) - ζ(z,x+1) = x^{-z}` for the CLASSICAL (unreduced) Hurwitz zeta at real
`x > 0`. Mathlib's `HurwitzZeta.hurwitzZeta` takes `a : UnitAddCircle` (reduced mod 1),
so it cannot directly express this — `x` and `x+1` have the same image in `UnitAddCircle`.
This file defines the classical, unreduced series `Σ_n (x+n)^{-s}` and proves the
telescoping identity directly from its definition.

Connecting this to `RiemannHypothesis.EtaNormPSeries.eta_norm_summable_iff` (the η-norm
of the actual BBM eigenfunction, not just an abstract p-series) is the natural next step
but is NOT done in this file — an attempt introduced cast-normalization errors that
weren't worth forcing through; left for a fresh, careful pass rather than a rushed one.
-/

namespace RiemannHypothesis.DressingIdentity

open Complex

/-- The classical (unreduced) Hurwitz zeta at real `x > 0`: `Σ_n (x+n)^{-s}`. -/
noncomputable def hurwitzZetaClassical (s : ℂ) (x : ℝ) : ℂ :=
  ∑' n : ℕ, ((x + n : ℝ) : ℂ) ^ (-s)

/-- **Summability** of the defining series for `Re(s) > 1`, `x > 0`. -/
theorem summable_hurwitzZetaClassical_term {s : ℂ} (hs : 1 < s.re) {x : ℝ} (hx : 0 < x) :
    Summable (fun n : ℕ => ((x + n : ℝ) : ℂ) ^ (-s)) := by
  apply Summable.of_norm
  have key : ∀ n : ℕ, ‖((x + n : ℝ) : ℂ) ^ (-s)‖ = 1 / |(n : ℝ) + x| ^ s.re := by
    intro n
    have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have hpos : (0 : ℝ) < x + n := by linarith
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hpos, Complex.neg_re, Real.rpow_neg hpos.le,
      one_div, abs_of_pos (show (0 : ℝ) < (n : ℝ) + x by linarith), add_comm (n : ℝ) x]
  exact ((Real.summable_one_div_nat_add_rpow x s.re).mpr hs).congr fun n => (key n).symm

/-- **The dressing identity** (script 85, part A): `ζ(z,x) - ζ(z,x+1) = x^{-z}`, for the
classical Hurwitz zeta, `Re(s) > 1`, `x > 0`. Pure telescoping: the sum defining `ζ(s,x)`
is its own `n=0` term (`= x^{-s}`) plus the sum re-indexed by `n ↦ n+1`, which is exactly
`ζ(s,x+1)`. -/
theorem dressing_identity {s : ℂ} (hs : 1 < s.re) {x : ℝ} (hx : 0 < x) :
    hurwitzZetaClassical s x - hurwitzZetaClassical s (x + 1) = (x : ℂ) ^ (-s) := by
  have hsum : Summable (fun n : ℕ => ((x + n : ℝ) : ℂ) ^ (-s)) :=
    summable_hurwitzZetaClassical_term hs hx
  have key : hurwitzZetaClassical s x
      = (x : ℂ) ^ (-s) + hurwitzZetaClassical s (x + 1) := by
    simp only [hurwitzZetaClassical]
    rw [hsum.tsum_eq_zero_add]
    congr 1
    · norm_num
    · refine tsum_congr fun n => ?_
      congr 1
      push_cast
      ring
  rw [key]
  ring

end RiemannHypothesis.DressingIdentity
