import Mathlib
import ClassicalRH.PerLevel

/-!
# Hasse bound → per-level nonvanishing

The Hasse bound `|a| ≤ 2√q` for the trace of Frobenius of an elliptic
curve over 𝔽_q implies the discriminant `a² - 4q ≤ 0`, placing all
roots of the local polynomial `qu² - au + 1` on the critical circle
`|u| = 1/√q`.

The Hasse bound itself is stated as an axiom (Hasse 1933 / Deligne 1974).
The deduction from the bound to nonvanishing is PROVED using PerLevel.
-/

namespace ClassicalRH.Hasse

open ClassicalRH.PerLevel

/-- From the Hasse/Ramanujan bound |a| ≤ 2√q, the local polynomial
    `qu² - au + 1` has all roots on `|u| = 1/√q`. -/
theorem roots_on_circle_of_bound (q : ℝ) (hq : 0 < q) (a : ℝ)
    (h : |a| ≤ 2 * Real.sqrt q) :
    ∀ u : ℂ, (q * u ^ 2 - a * u + 1 = 0) → ‖u‖ = 1 / Real.sqrt q :=
  cuspidal_on_critical_circle q hq a (ihara_discriminant_nonpos q (le_of_lt hq) a h)

/-- From the Hasse/Ramanujan bound, no roots inside the critical circle. -/
theorem nonvanishing_inside_of_bound (q : ℝ) (hq : 0 < q) (a : ℝ)
    (h : |a| ≤ 2 * Real.sqrt q) :
    ∀ u : ℂ, ‖u‖ < 1 / Real.sqrt q → q * u ^ 2 - a * u + 1 ≠ 0 :=
  fun u hu => cuspidal_nonvanishing_inside q hq a
    (ihara_discriminant_nonpos q (le_of_lt hq) a h) u hu

end ClassicalRH.Hasse
