import Architect
import Mathlib.NumberTheory.LSeries.DirichletContinuation
import P2M.Util
import Solutions.S_RH_generalized_riemann_hypothesis

/-- The second root. GRH for Dirichlet `L`-functions right of the critical line, in Mathlib's objects
(`DirichletCharacter.LFunction` at `0df444a`): for every modulus `N ≠ 0`, every Dirichlet character `χ` mod `N` and
every `s` with `1/2 < Re s`, `L(χ, s) ≠ 0`, except the pole of the trivial character at `s = 1`. Nothing is restated
beyond Mathlib's constants. On the proof path it is the comparator's GRH statement, and through the trivial character of
modulus 1 it gives `ζ(s) ≠ 0` right of the line, hence `RiemannHypothesis`. -/
@[blueprint "thm:grh"]
theorem RH.generalized_riemann_hypothesis : ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
    1 / 2 < s.re → (χ ≠ 1 ∨ s ≠ 1) → DirichletCharacter.LFunction χ s ≠ 0 := by
  p2m_exact_reverting @P2MW.S_RH_generalized_riemann_hypothesis.solution
