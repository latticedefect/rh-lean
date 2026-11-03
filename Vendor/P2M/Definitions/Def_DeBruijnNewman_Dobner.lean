import Vendor.P2M.Definitions.Def_DeBruijnNewman_core

/-!
The auxiliary functions from Alexander Dobner,
`A proof of Newman's conjecture for the extended Selberg class`,
arXiv:2005.05142, specialized to the Riemann zeta function.

The paper's Fourier kernel is four times `DeBruijnNewman.Phi`; evenness
introduces another factor of two. Thus its xi deformation in s coordinates
is `8 * H t (-I * (2 * s - 1))`, with exactly the same time parameter.
-/

namespace DeBruijnNewman.Dobner

/-- The everywhere convergent Dirichlet series of the paper, for `t < 0`.
The summation variable represents the positive integer `n + 1`. -/
noncomputable def zetaT (t : ℝ) (s : ℂ) : ℂ :=
  ∑' n : ℕ, Complex.exp
    (((t / 4 * Real.log ((n : ℝ) + 1) ^ 2 : ℝ) : ℂ)
      - s * (Real.log ((n : ℝ) + 1) : ℂ))

/-- The change of coordinates from the introduction and Theorem 4. -/
noncomputable def J (t : ℝ) (s : ℂ) : ℂ :=
  s + ((|t| / 4 : ℝ) : ℂ) * Complex.log (s / ((2 * Real.pi : ℝ) : ℂ))

/-- The factor multiplying zeta in the completed Riemann xi function. -/
noncomputable def gammaFactor (s : ℂ) : ℂ :=
  s * (s - 1) / 2 * Complex.exp (-(s / 2) * (Real.log Real.pi : ℂ))
    * Complex.Gamma (s / 2)

/-- The modified gamma factor in Theorem 4. -/
noncomputable def gammaT (t : ℝ) (s : ℂ) : ℂ :=
  gammaFactor s * Complex.exp ((s - J t s) ^ 2 / ((|t| : ℝ) : ℂ))

/-- The paper's deformed xi function, with the platform's normalization. -/
noncomputable def xiT (t : ℝ) (s : ℂ) : ℂ :=
  8 * H t (-Complex.I * (2 * s - 1))

/-- The holomorphic normalized function used in Section 3.1. -/
noncomputable def normalizedXi (t : ℝ) (s : ℂ) : ℂ :=
  xiT t (J t s) / gammaT t s

end DeBruijnNewman.Dobner
