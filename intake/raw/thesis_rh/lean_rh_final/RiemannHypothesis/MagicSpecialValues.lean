import SpherePacking.Dim24.MagicFunction.A.SpecialValues.Radial
import SpherePacking.Dim24.MagicFunction.B.SpecialValues.Final
import SpherePacking.Dim24.MagicFunction.F.SpecialValues
import SpherePacking.Dim24.MagicFunction.F.Constants
import SpherePacking.Dim8.MagicFunction.a.SpecialValues
import SpherePacking.Dim8.MagicFunction.b.SpecialValues
import SpherePacking.Dim8.MagicFunction.g.Basic

/-!
# `MagicSpecialValues` — the magic functions' special-value table, imported

Receipt 127 verified the integer anatomy in Sage; this module imports the
same values as kernel theorems (wave-3 dossier, statements verbatim from
the package). The framework readings (ledger, A1-d24 + 127): the d24
assembly constants carry 5·7·13 = S·b·N₊ (a(0) = 113218560·I/π =
2¹⁰3⁵·5·7·13·I/π); the derivative denominators are 4095 = 5·7·9·13 and
117 = 9·13; **29 = H(349) rides both b-derivatives** (928 = 2⁵·29,
−8π at 2 with 464 = 2⁴·29 at the profile level); f̂ has a DOUBLE root at
the Leech radius where f's is simple; the d8 assembly
g = (πI/8640)·a − (I/(240π))·b has 8640 = 12³·5 and b(0) = 0 pinning
g(0) = 1 (wrapped as `PackingCell.cell_normalization`; the Fourier-side
normalization is new here). Wrappers only; fillers adjust name
resolution only, reported verbatim.

Provenance: `lean_rh_v428/ClassicalRH/Confluence/MagicSpecialValues.lean`,
ported 2026-07-03, statements unchanged (`SpherePacking.*` imports point
at the identical vendored corpus present in both trees).
-/

namespace RiemannHypothesis.MagicSpecialValues

noncomputable section

open SpherePacking
open scoped FourierTransform

/-! ## d24: the a-side (values carry the assembly integers) -/

theorem aRadial_zero :
    Dim24.aRadial 0 = (113218560 : ℂ) * Complex.I / (Real.pi : ℂ) := by
  exact Dim24.aRadial_zero

theorem aRadial_sqrtTwo :
    Dim24.aRadial (Real.sqrt 2) = (725760 : ℂ) * Complex.I / (Real.pi : ℂ) := by
  exact Dim24.aRadial_sqrtTwo

theorem aRadial_hasDerivAt_sqrtTwo :
    HasDerivAt Dim24.aRadial
      (-(4437504 : ℝ) * Real.sqrt 2 * Complex.I / (Real.pi : ℂ)) (Real.sqrt 2) := by
  exact Dim24.aRadial_hasDerivAt_sqrtTwo

theorem aRadial_two : Dim24.aRadial 2 = 0 := by
  exact Dim24.aRadial_two

theorem aRadial_hasDerivAt_two :
    HasDerivAt Dim24.aRadial ((-3456 : ℂ) * Complex.I / (Real.pi : ℂ)) 2 := by
  exact Dim24.aRadial_hasDerivAt_two

/-! ## d24: the b-side (29 = H(349) rides the derivatives) -/

theorem bRadial_zero : Dim24.bRadial 0 = 0 := by
  exact Dim24.bRadial_zero

theorem bRadial_sqrtTwo : Dim24.bRadial (Real.sqrt 2) = 0 := by
  exact Dim24.bRadial_sqrtTwo

theorem bRadial_hasDerivAt_sqrtTwo :
    HasDerivAt Dim24.bRadial
      ((928 : ℝ) * (Real.pi : ℝ) * Real.sqrt 2 * Complex.I) (Real.sqrt 2) := by
  exact Dim24.bRadial_hasDerivAt_sqrtTwo

theorem bRadial_two : Dim24.bRadial 2 = 0 := by
  exact Dim24.bRadial_two

theorem bRadial_hasDerivAt_two :
    HasDerivAt Dim24.bRadial ((-8 : ℝ) * (Real.pi : ℝ) * Complex.I) 2 := by
  exact Dim24.bRadial_hasDerivAt_two

/-! ## d24: the assembled f (normalizations, derivative denominators,
the double root at the Leech radius) -/

theorem fRadial_zero : Dim24.fRadial 0 = 1 := by
  exact Dim24.fRadial_zero

theorem fhatRadial_zero : Dim24.fhatRadial 0 = 1 := by
  exact Dim24.fhatRadial_zero

theorem fRadial_hasDerivAt_sqrtTwo :
    HasDerivAt Dim24.fRadial (-(146 : ℝ) * Real.sqrt 2 / 4095 : ℂ) (Real.sqrt 2) := by
  exact Dim24.fRadial_hasDerivAt_sqrtTwo

theorem fRadial_two : Dim24.fRadial 2 = 0 := by
  exact Dim24.fRadial_two

theorem fRadial_hasDerivAt_two :
    HasDerivAt Dim24.fRadial (-(1 : ℝ) / 16380 : ℂ) 2 := by
  exact Dim24.fRadial_hasDerivAt_two

theorem fhatRadial_hasDerivAt_sqrtTwo :
    HasDerivAt Dim24.fhatRadial (-(5 : ℝ) * Real.sqrt 2 / 117 : ℂ) (Real.sqrt 2) := by
  exact Dim24.fhatRadial_hasDerivAt_sqrtTwo

theorem fhatRadial_two : Dim24.fhatRadial 2 = 0 := by
  exact Dim24.fhatRadial_two

/-- **The double root**: f̂'s zero at the Leech radius has vanishing
derivative — where f's root is simple (fRadial_hasDerivAt_two ≠ 0). The
transform pair is asymmetric at the cell boundary. -/
theorem fhatRadial_hasDerivAt_two : HasDerivAt Dim24.fhatRadial 0 2 := by
  exact Dim24.fhatRadial_hasDerivAt_two

/-! ## d24: the LP-ratio constants -/

theorem scaledF_ratio_toNNReal :
    (Dim24.scaledF 0).re.toNNReal /
        (𝓕 (⇑Dim24.scaledF) 0).re.toNNReal = ((2 : ENNReal) ^ (24 : ℕ)) := by
  exact Dim24.scaledF_ratio_toNNReal

theorem twoPow24_mul_volume_ball_half :
    ((2 : ENNReal) ^ (24 : ℕ)) * MeasureTheory.volume
        (Metric.ball (0 : EuclideanSpace ℝ (Fin 24)) (1 / 2 : ℝ)) =
      ENNReal.ofReal Real.pi ^ 12 / (Nat.factorial 12) := by
  exact Dim24.twoPow24_mul_volume_ball_half

/-! ## d8: the assembly's endpoints -/

theorem a8_zero :
    MagicFunction.FourierEigenfunctions.a (0 : EuclideanSpace ℝ (Fin 8)) =
      -8640 * Complex.I / Real.pi := by
  exact MagicFunction.a.SpecialValues.a_zero

theorem b8_zero :
    MagicFunction.FourierEigenfunctions.b (0 : EuclideanSpace ℝ (Fin 8)) = 0 := by
  exact MagicFunction.b.SpecialValues.b_zero

theorem fourier_g8_zero :
    FourierTransform.fourierCLE ℂ (SchwartzMap (EuclideanSpace ℝ (Fin 8)) ℂ)
      g 0 = 1 := by
  exact fourier_g_zero

end

end RiemannHypothesis.MagicSpecialValues
