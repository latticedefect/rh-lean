import OAI.NumberTheory.DirichletL.GaussSum.CubicNormalization
import OAI.NumberTheory.DirichletL.QuadraticSieve.InitialBound

/-!
# Chirality on OpenAI's cubic objects (scratch test, 2026-10-20)

1. Mirror rule (Mathlib `star_gaussSum_eq`): conjugation inverts both characters of a Gauss sum.
2. On OpenAI's normalized cubic Gauss sum `breveGamma2` (cube = `-(angle of p)`, `breveGamma2_cube`)
   the chiral image is a cube root of the chiral image of the angle: the sheet on the 6π cover flips.
3. Gamma reflection: OpenAI's multiplier R(s) = Γ(7/6+s)Γ(5/6+s)/(Γ(7/6−s)Γ(5/6−s)) satisfies
   R(−s) = R(s)⁻¹ (`gammaMultiplier_neg`), and on the imaginary axis (complex time) it is a pure phase.
-/

/-- Mathlib's mirror rule, restated. -/
example {R : Type*} [CommRing R] [Fintype R] (χ : MulChar R ℂ) (ψ : AddChar R ℂ) :
    star (gaussSum χ ψ) = gaussSum χ⁻¹ ψ⁻¹ :=
  star_gaussSum_eq χ ψ

namespace OAI.ActualEisensteinCubic

open EisensteinEmbedding ConcreteTraceCRT

/-- The chiral image of OpenAI's normalized cubic Gauss sum is a cube root of the chiral image
of the angle: chirality flips the sheet. -/
theorem breveGamma2_star_cube (P : Ideal O) [P.IsMaximal]
    (hgood : lambda ∉ P) (p : O) (hP : P = Ideal.span {p})
    (hp : p ≠ 0) (hprimary : lambda ^ 2 ∣ p - 1) :
    (star (breveGamma2 P hgood p hP hp)) ^ 3 =
      -(star (eisEmbedding p)) / (‖eisEmbedding p‖ : ℂ) := by
  have h := congrArg star (breveGamma2_cube P hgood p hP hp hprimary)
  rw [star_pow] at h
  rw [h, star_div₀, star_neg, Complex.star_def, Complex.conj_ofReal]

end OAI.ActualEisensteinCubic

-- Gamma reflection in complex time is already OpenAI's: `gammaMultiplier_neg`,
-- `gammaMultiplier_norm_imaginary` (QuadraticSieve/InitialBound.lean).
#check @OAI.CubicReflectionKernel.gammaMultiplier_norm_imaginary

#print axioms OAI.ActualEisensteinCubic.breveGamma2_star_cube
#print axioms OAI.CubicReflectionKernel.gammaMultiplier_neg
#print axioms OAI.CubicReflectionKernel.gammaMultiplier_norm_imaginary
