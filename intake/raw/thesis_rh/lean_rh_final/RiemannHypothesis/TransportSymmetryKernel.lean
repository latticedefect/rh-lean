import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# `TransportSymmetryKernel` — the dressed operator's symmetry mechanism, isolated

## Context

`RiemannHypothesis/Transport.lean`'s `TransportHypothesis` is the operator route's
open joint: *"There is a complex inner-product space `V` ... and a symmetric linear
operator `A` on `V` (the dressed BBM difference operator ...) ... The open
mathematics: construct `V`, construct `A`, prove symmetry."* `sage/174_boundary_
deficiency.py` (read in full, 2026-07-07) numerically probes exactly this
symmetry, for the concrete operator `D f := u·f' + f/2` on theta-differences
`ψ_{a,b}(u) = θ_a(u) - θ_b(u)`, by checking whether `R(s) := I(s) + (s+1)J(s)` is
zero on an `s`-grid (`I` the operator-symmetry integral, `J` the plain overlap).

## The mechanism, isolated

Tom's point, direct: don't leave the cancellation as a numerical trend — write
the equation and watch it collapse. It does: for any `f, g` differentiable at `u`,

  (D f)(u)·g(u) + f(u)·(D g)(u) = d/du [u · f(u) · g(u)]

`(D f)g + f(D g)` is EXACTLY the derivative of `u·f·g` — proved below by the
product rule alone, zero sorry, zero custom axioms. This is why `D` is
formally/pointwise symmetric: the symmetrized bilinear combination is a total
derivative, so its integral over any interval is pure boundary term.

## Honest scope — what this closes and what it doesn't

This closes exactly ONE of four layers standing between here and
`TransportHypothesis`:

1. **`D` is pointwise symmetric (the symmetrized combination is a total
   derivative).** PROVED here, zero sorry.
2. **The boundary term vanishes** at `u → 0` and `u → ∞` for the actual
   theta-difference functions `ψ_{a,b}` — needs real decay estimates on theta
   functions, NOT done here. `sage/174_boundary_deficiency.py`'s own data
   (read and analyzed 2026-07-07, `proof.md`) shows this is close to but not
   exactly zero on the tested `s`-grid (`R/J - 1` ranges from `~3.7e-6` to
   `~2.5e-2` depending on the pair and `s`) — small and structured, not yet
   proved to vanish.
3. **Symmetric ⟹ self-adjoint (deficiency indices (0,0))** — needs Weyl's
   limit-point criterion applied to this specific operator. Not done here.
4. **Self-adjoint ⟹ eigenvalues are `i(2z-1)` for zeta zeros `z`** — the
   Hilbert-Pólya-shaped identification underneath the whole route. Not done
   here; this is `TransportHypothesis`'s own existential content beyond
   symmetry.

This file is layer 1 only, landed because it is true, proved, and the exact
mechanism the numerical script's `R(s) = I(s)+(s+1)J(s) → 0` check is built to
detect (layers 2-4 remain open, exactly as `Transport.lean`'s own docstring
already states — this file does not change that docstring or `TransportHypothesis`'s
statement).
-/

namespace RiemannHypothesis.TransportSymmetryKernel

/-- **The dressed operator's symmetrized combination is a total derivative** —
the pointwise mechanism behind `D`'s formal symmetry, `D h := u·h' + h/2`. For
any `f, g : ℝ → ℝ` differentiable at `u` with derivatives `f', g'`:

  (u·f' + f/2)·g + f·(u·g' + g/2) = d/du [u·f·g]

Proved by the product rule alone (`HasDerivAt.mul` composed twice), zero sorry,
zero custom axioms. This is `R(s) = I(s)+(s+1)J(s)`'s target identity at the
pointwise (pre-integration) level: `I`'s integrand IS the left side here, so
`I(s) = ∫(d/du[u·f·g])·u^s du`, reducing "is `D` symmetric" to "does the
resulting boundary term vanish" — layer 2 above, not this theorem. -/
theorem symmetrized_combination_eq_total_deriv (f g : ℝ → ℝ) (u : ℝ) (f' g' : ℝ)
    (hf : HasDerivAt f f' u) (hg : HasDerivAt g g' u) :
    HasDerivAt (fun u => u * f u * g u)
      ((u * f' + f u / 2) * g u + f u * (u * g' + g u / 2)) u := by
  have h1 : HasDerivAt (fun u => u * f u) (1 * f u + u * f') u :=
    (hasDerivAt_id u).mul hf
  have h2 : HasDerivAt (fun u => u * f u * g u)
      ((1 * f u + u * f') * g u + (u * f u) * g') u := h1.mul hg
  convert h2 using 1
  ring

end RiemannHypothesis.TransportSymmetryKernel
