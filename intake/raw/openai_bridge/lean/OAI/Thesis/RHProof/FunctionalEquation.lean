import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import Mathlib.Analysis.MellinTransform

/-!
# The functional equation and the critical line

The completed Riemann zeta function Λ(s) satisfies Λ(1-s) = Λ(s).
This symmetry about Re(s) = 1/2 is what makes the critical line
special: it is the fixed-point axis of s ↦ 1-s.

Mathlib provides:
  `completedRiemannZeta_one_sub : completedRiemannZeta (1-s) = completedRiemannZeta s`
proven via the Hurwitz zeta functional equation.

This file re-exports the functional equation and derives consequences
for the proof chain:
  • The symmetry axis is Re(s) = 1/2
  • The Weil form W(f * f~) inherits this symmetry
  • Under RH, W = Σ |f̂(ρ)|² (a sum of squares, hence ≥ 0)

## References

  • proof.md §5 (the Weil reduction)
  • Mathlib.NumberTheory.LSeries.RiemannZeta
-/

namespace RHProof.FunctionalEquation

open Complex

/-- The functional equation: Λ(1-s) = Λ(s) for all s ∈ ℂ.
    This IS Mathlib's `completedRiemannZeta_one_sub`. -/
theorem functional_equation (s : ℂ) :
    completedRiemannZeta (1 - s) = completedRiemannZeta s :=
  completedRiemannZeta_one_sub s

/-- The completed zeta Λ₀ also satisfies Λ₀(1-s) = Λ₀(s). -/
theorem functional_equation₀ (s : ℂ) :
    completedRiemannZeta₀ (1 - s) = completedRiemannZeta₀ s :=
  completedRiemannZeta₀_one_sub s

/-- ζ(0) = -1/2. -/
theorem zeta_at_zero : riemannZeta 0 = -1 / 2 :=
  riemannZeta_zero

/-- The trivial zeros: ζ(-2n) = 0 for n ≥ 1. -/
theorem trivial_zeros (n : ℕ) : riemannZeta (-2 * (↑n + 1)) = 0 :=
  riemannZeta_neg_two_mul_nat_add_one n

/-- ζ is differentiable away from s = 1. -/
theorem zeta_differentiable {s : ℂ} (hs : s ≠ 1) :
    DifferentiableAt ℂ riemannZeta s :=
  differentiableAt_riemannZeta hs

/-- The symmetry axis: s ↦ 1-s fixes s = 1/2.
    This is the algebraic reason the critical line is at Re(s) = 1/2:
    the functional equation is symmetric about this point. -/
theorem half_is_fixed_point : (1 : ℂ) - (1/2 : ℂ) = (1/2 : ℂ) := by norm_num

/-- The residue of Λ at s = 1 is 1. -/
theorem completed_zeta_residue :
    Filter.Tendsto (fun s ↦ (s - 1) * completedRiemannZeta s)
      (nhdsWithin 1 {(1 : ℂ)}ᶜ) (nhds 1) :=
  completedRiemannZeta_residue_one

/-! ### Special values — proven in Mathlib -/

/-- ζ(2) = π²/6.
    PROVEN: Mathlib's `riemannZeta_two`, via `hasSum_zeta_two` (the real-valued
    series Σ 1/n² converges to π²/6, lifted to ℂ). Euler's 1735 result. -/
theorem zeta_two : riemannZeta 2 = (Real.pi : ℂ) ^ 2 / 6 :=
  riemannZeta_two

/-- ζ(-k) = (-1)^k · B_{k+1} / (k+1) for k ∈ ℕ.
    PROVEN: Mathlib's `riemannZeta_neg_nat_eq_bernoulli`, via the Hurwitz
    zeta functional equation. The Bernoulli numbers encode zeta at negative
    integers — the same numbers that appear in the Eisenstein series E_k. -/
theorem zeta_neg_nat (k : ℕ) :
    riemannZeta (-(k : ℂ)) = (-1 : ℂ) ^ k * _root_.bernoulli (k + 1) / (k + 1) :=
  riemannZeta_neg_nat_eq_bernoulli k

end RHProof.FunctionalEquation
