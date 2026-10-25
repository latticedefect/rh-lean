/-
  GoldenIdentity.lean

  The golden ratio identity φ² = φ + 1, then connection to the framework's
  golden eigenform: characteristic polynomial T² - T - 1, eigenvalue φ.

  This appears in the framework as the eigenvalue τ = (1+√5)/2 of the
  golden-ratio eigenform component of B₂(167).
-/

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.NumberTheory.Real.GoldenRatio
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Eval.Defs

open Real Polynomial

/-- The golden ratio squared equals itself plus one. -/
theorem golden_squared (φ : ℝ) (hφ : φ = (1 + Real.sqrt 5) / 2) :
    φ^2 = φ + 1 := by
  rw [hφ]
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num : (5:ℝ) ≥ 0)
  nlinarith [h5, Real.sqrt_nonneg 5]

/-- The golden ratio is a root of T² - T - 1. -/
theorem golden_is_root (φ : ℝ) (hφ : φ = (1 + Real.sqrt 5) / 2) :
    Polynomial.eval φ (X^2 - X - 1 : ℝ[X]) = 0 := by
  simp
  have := golden_squared φ hφ
  linarith
