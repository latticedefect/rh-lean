import Mathlib

open MeasureTheory Set

namespace DeBruijnNewman

/-- The super-exponentially decaying function
`Φ(u) = ∑_{n ≥ 1} (2 π² n⁴ e^{9u} − 3 π n² e^{5u}) exp(−π n² e^{4u})`
of Rodgers–Tao, equation (3).  The index `n` below runs over `ℕ`, with the
summand evaluated at `n + 1`, so the sum is over the positive integers. -/
noncomputable def Phi (u : ℝ) : ℝ :=
  ∑' n : ℕ,
    (2 * Real.pi ^ 2 * ((n : ℝ) + 1) ^ 4 * Real.exp (9 * u)
        - 3 * Real.pi * ((n : ℝ) + 1) ^ 2 * Real.exp (5 * u))
      * Real.exp (-(Real.pi * ((n : ℝ) + 1) ^ 2 * Real.exp (4 * u)))

/-- The entire function `H t z = ∫_0^∞ e^{t u²} Φ(u) cos(z u) du`
of Rodgers–Tao, equation (4). -/
noncomputable def H (t : ℝ) (z : ℂ) : ℂ :=
  ∫ u in Ioi (0 : ℝ), ((Real.exp (t * u ^ 2) * Phi u : ℝ) : ℂ) * Complex.cos (z * (u : ℂ))

/-- `H t` has purely real zeros. -/
def HasOnlyRealZeros (t : ℝ) : Prop := ∀ z : ℂ, H t z = 0 → z.im = 0

/-- The de Bruijn–Newman constant `Λ`, defined as the infimum of the set of
times `t` for which `H t` has purely real zeros.  By a theorem of Newman this
set is exactly the ray `[Λ, ∞)`. -/
noncomputable def Lambda : ℝ := sInf {t : ℝ | HasOnlyRealZeros t}

end DeBruijnNewman
