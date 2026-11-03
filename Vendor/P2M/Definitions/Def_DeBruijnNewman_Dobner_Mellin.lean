import Vendor.P2M.Definitions.Def_DeBruijnNewman_Dobner

open MeasureTheory

namespace DeBruijnNewman.Dobner

/-- The Gaussian–Mellin coefficient `B_{t,n+1}(s)` from Dobner, Section 4.
The vertical line `Re z = 2` is parametrized by `z = 2 + i v`; its
Jacobian `i` cancels the `1/i` in the contour normalization. -/
noncomputable def mellinTerm (t : ℝ) (s : ℂ) (n : ℕ) : ℂ :=
  (1 / (Real.sqrt (Real.pi * |t|) : ℂ)) *
    ∫ v : ℝ, gammaFactor (2 + (v : ℂ) * Complex.I) *
      Complex.exp
        ((J t s - (2 + (v : ℂ) * Complex.I)) ^ 2 / ((|t| : ℝ) : ℂ)
          - (2 + (v : ℂ) * Complex.I) * (Real.log ((n : ℝ) + 1) : ℂ))

/-- The normalized individual Mellin coefficient. -/
noncomputable def normalizedMellinTerm (t : ℝ) (s : ℂ) (n : ℕ) : ℂ :=
  mellinTerm t s n / gammaT t s

/-- The `n+1` summand of the Gaussian-damped zeta Dirichlet series. -/
noncomputable def zetaTerm (t : ℝ) (s : ℂ) (n : ℕ) : ℂ :=
  Complex.exp
    (((t / 4 * Real.log ((n : ℝ) + 1) ^ 2 : ℝ) : ℂ)
      - s * (Real.log ((n : ℝ) + 1) : ℂ))

end DeBruijnNewman.Dobner
