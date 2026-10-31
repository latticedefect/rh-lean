-- GENERATED definitions from new-physics thesis_final/16_riemann_hypothesis/lean_rh_final/RiemannHypothesis/Xi.lean@677706748 :: RiemannHypothesis.Xi.xi
-- (intake copy intake/raw/thesis_rh/lean_rh_final/RiemannHypothesis/Xi.lean; laid out at the pin as module RiemannHypothesis.Xi = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit11 (Stage 2 spans; namespaces `RiemannHypothesis` -> `RH.Thesis`).
-- Do not edit; frozen at Gate A.
import Mathlib.Algebra.Group.Defs
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.NumberTheory.LSeries.RiemannZeta

namespace RH.Thesis.Xi

open Complex

/-- **ξ, entire**: `ξ(s) = s(s−1)/2·Λ₀(s) + ½`, which equals
`s(s−1)/2 · completedRiemannZeta s` away from `{0, 1}` and has
`ξ(0) = ξ(1) = ½`. Zeros of ξ = nontrivial zeros of ζ. -/
noncomputable def xi (s : ℂ) : ℂ :=
  s * (s - 1) / 2 * completedRiemannZeta₀ s + 1 / 2

end RH.Thesis.Xi
