import RHClose.GoldenHorizonWeylShares
import RHClose.GoldenWeylPhotonSpinor

/-!
# GoldenInvolutionTowerWeyl -- the four photon channels as nested mirrors

The horizon mirror determines the two ratio-channel probabilities.  The
midpoint mirror similarly determines the two throat-channel probabilities.
The Pólya variance density fixes the positive split between the throat and
ratio sectors.  The four products are exactly the normalized squares of the
four Weyl amplitudes

`exp(t/2), exp(-u/4), exp(u/4), exp(-t/2)`.

The known `(3,4,5)` vector is carried to the dynamic sector amplitudes by an
explicit `SO(2)` rotation.  This turns the proposed involution tower into
explicit finite algebra.  It does not derive that rotation from Kerr geometry,
construct the all-level window wave, or prove the Pólya gap/RH.
-/

namespace RHClose.GoldenInvolutionTowerWeyl

open RHClose.GoldenHorizonWeylShares

noncomputable section

/-- Positive-orientation conditional share inside the throat sector. -/
def forwardThroatShare (t : ℝ) : ℝ :=
  Real.exp t / (2 * Real.cosh t)

/-- Reflected conditional share inside the throat sector. -/
def reflectedThroatShare (t : ℝ) : ℝ :=
  Real.exp (-t) / (2 * Real.cosh t)

theorem throatShares_add (t : ℝ) :
    forwardThroatShare t + reflectedThroatShare t = 1 := by
  unfold forwardThroatShare reflectedThroatShare
  rw [Real.cosh_eq]
  field_simp [(Real.cosh_pos t).ne']

theorem forwardThroatShare_pos (t : ℝ) : 0 < forwardThroatShare t := by
  unfold forwardThroatShare
  exact div_pos (Real.exp_pos _) (mul_pos (by norm_num) (Real.cosh_pos _))

theorem reflectedThroatShare_pos (t : ℝ) : 0 < reflectedThroatShare t := by
  unfold reflectedThroatShare
  exact div_pos (Real.exp_pos _) (mul_pos (by norm_num) (Real.cosh_pos _))

/-- The throat/ratio sector denominator. -/
def weylSectorMass (t u : ℝ) : ℝ :=
  Real.cosh t + Real.cosh (u / 2)

theorem weylSectorMass_pos (t u : ℝ) : 0 < weylSectorMass t u := by
  unfold weylSectorMass
  exact add_pos (Real.cosh_pos _) (Real.cosh_pos _)

/-- Share of the same-sign (midpoint/throat) pair in the full photon. -/
def throatSectorShare (t u : ℝ) : ℝ :=
  Real.cosh t / weylSectorMass t u

/-- Share of the opposite-sign (displacement/ratio) pair in the full
photon. -/
def ratioSectorShare (t u : ℝ) : ℝ :=
  Real.cosh (u / 2) / weylSectorMass t u

theorem sectorShares_add (t u : ℝ) :
    throatSectorShare t u + ratioSectorShare t u = 1 := by
  unfold throatSectorShare ratioSectorShare weylSectorMass
  field_simp [(add_pos (Real.cosh_pos t) (Real.cosh_pos (u / 2))).ne']

theorem throatSectorShare_pos (t u : ℝ) : 0 < throatSectorShare t u := by
  unfold throatSectorShare
  exact div_pos (Real.cosh_pos _) (weylSectorMass_pos t u)

theorem ratioSectorShare_pos (t u : ℝ) : 0 < ratioSectorShare t u := by
  unfold ratioSectorShare
  exact div_pos (Real.cosh_pos _) (weylSectorMass_pos t u)

/-! ## The Pythagorean outer split

The Chapter 4 FCC brick is the fixed mode-count identity `3^2 + 4^2 = 5^2`.
The Weyl photon has the same *form* pointwise, but with dynamical legs
`sqrt (cosh t)` and `sqrt (cosh (u/2))`.  The fixed `3:4` ratio is therefore a
special calibration locus, not an identity that may be imposed for every
`(t,u)`.
-/

/-- The three-mode squared share in the normalized `(3,4,5)` triangle. -/
def fccThreeLegShare : ℝ := 9 / 25

/-- The four-mode squared share in the normalized `(3,4,5)` triangle. -/
def fccFourLegShare : ℝ := 16 / 25

/-- The existing Chapter 4 mode-count Pythagorean identity, cast in `ℝ` for
comparison with the Weyl density. -/
theorem fcc_pythagorean_345 : (3 : ℝ) ^ 2 + 4 ^ 2 = 5 ^ 2 := by
  norm_num

theorem fccModeShares_add : fccThreeLegShare + fccFourLegShare = 1 := by
  norm_num [fccThreeLegShare, fccFourLegShare]

/-- The two positive dynamical legs whose squared hypotenuse is the Weyl
sector mass. -/
def throatPythagoreanLeg (t : ℝ) : ℝ := Real.sqrt (Real.cosh t)

def ratioPythagoreanLeg (u : ℝ) : ℝ := Real.sqrt (Real.cosh (u / 2))

/-- The full Weyl sector mass is literally a Pythagorean norm-square. -/
theorem weylSectorMass_pythagorean (t u : ℝ) :
    throatPythagoreanLeg t ^ 2 + ratioPythagoreanLeg u ^ 2 =
      weylSectorMass t u := by
  unfold throatPythagoreanLeg ratioPythagoreanLeg weylSectorMass
  rw [Real.sq_sqrt (Real.cosh_pos t).le,
    Real.sq_sqrt (Real.cosh_pos (u / 2)).le]

/-- If the four-mode FCC leg is assigned to the throat sector, it agrees with
the dynamical Weyl split exactly on this hyperbolic ratio locus. -/
theorem throatSectorShare_eq_fccFourLeg_iff (t u : ℝ) :
    throatSectorShare t u = fccFourLegShare ↔
      9 * Real.cosh t = 16 * Real.cosh (u / 2) := by
  unfold throatSectorShare fccFourLegShare
  constructor
  · intro h
    rw [div_eq_iff (weylSectorMass_pos t u).ne'] at h
    unfold weylSectorMass at h
    nlinarith
  · intro h
    rw [div_eq_iff (weylSectorMass_pos t u).ne']
    unfold weylSectorMass
    nlinarith

/-- If the three-mode FCC leg is assigned to the throat sector, the opposite
orientation gives the reciprocal calibration locus. -/
theorem throatSectorShare_eq_fccThreeLeg_iff (t u : ℝ) :
    throatSectorShare t u = fccThreeLegShare ↔
      16 * Real.cosh t = 9 * Real.cosh (u / 2) := by
  unfold throatSectorShare fccThreeLegShare
  constructor
  · intro h
    rw [div_eq_iff (weylSectorMass_pos t u).ne'] at h
    unfold weylSectorMass at h
    nlinarith
  · intro h
    rw [div_eq_iff (weylSectorMass_pos t u).ne']
    unfold weylSectorMass
    nlinarith

/-! ## The canonical rotation from the fixed FCC triangle to the Weyl legs -/

/-- Positive amplitude of the ratio/displacement sector. -/
def ratioSectorAmplitude (t u : ℝ) : ℝ :=
  Real.sqrt (ratioSectorShare t u)

/-- Positive amplitude of the throat/midpoint sector. -/
def throatSectorAmplitude (t u : ℝ) : ℝ :=
  Real.sqrt (throatSectorShare t u)

theorem ratioSectorAmplitude_sq (t u : ℝ) :
    ratioSectorAmplitude t u ^ 2 = ratioSectorShare t u := by
  exact Real.sq_sqrt (ratioSectorShare_pos t u).le

theorem throatSectorAmplitude_sq (t u : ℝ) :
    throatSectorAmplitude t u ^ 2 = throatSectorShare t u := by
  exact Real.sq_sqrt (throatSectorShare_pos t u).le

/-- The positive Weyl sector-amplitude vector is a unit vector. -/
theorem sectorAmplitudes_normSquare (t u : ℝ) :
    ratioSectorAmplitude t u ^ 2 + throatSectorAmplitude t u ^ 2 = 1 := by
  rw [ratioSectorAmplitude_sq, throatSectorAmplitude_sq]
  nlinarith [sectorShares_add t u]

/-- Cosine of the orientation-preserving rotation carrying the normalized
FCC `(3,4,5)` legs to a target vector `(x,y)`. -/
def fccRotationCos (x y : ℝ) : ℝ := (3 * x + 4 * y) / 5

/-- Sine of the same rotation. -/
def fccRotationSin (x y : ℝ) : ℝ := (3 * y - 4 * x) / 5

/-- The explicit rotation sends `(3/5,4/5)` exactly to `(x,y)`. -/
theorem fccRotation_maps_345 (x y : ℝ) :
    fccRotationCos x y * (3 / 5 : ℝ) -
          fccRotationSin x y * (4 / 5 : ℝ) = x ∧
      fccRotationSin x y * (3 / 5 : ℝ) +
          fccRotationCos x y * (4 / 5 : ℝ) = y := by
  constructor <;> unfold fccRotationCos fccRotationSin <;> ring

/-- A unit target makes the explicit transport matrix an `SO(2)` rotation. -/
theorem fccRotation_unit {x y : ℝ} (hxy : x ^ 2 + y ^ 2 = 1) :
    fccRotationCos x y ^ 2 + fccRotationSin x y ^ 2 = 1 := by
  calc
    fccRotationCos x y ^ 2 + fccRotationSin x y ^ 2 = x ^ 2 + y ^ 2 := by
      unfold fccRotationCos fccRotationSin
      ring
    _ = 1 := hxy

/-- The same explicit `SO(2)` matrix preserves the norm of every vector, not
only the `(3/5,4/5)` reference direction. -/
theorem fccRotation_preserves_norm {x y : ℝ} (hxy : x ^ 2 + y ^ 2 = 1)
    (a b : ℝ) :
    (fccRotationCos x y * a - fccRotationSin x y * b) ^ 2 +
        (fccRotationSin x y * a + fccRotationCos x y * b) ^ 2 =
      a ^ 2 + b ^ 2 := by
  have hrot := fccRotation_unit hxy
  calc
    (fccRotationCos x y * a - fccRotationSin x y * b) ^ 2 +
          (fccRotationSin x y * a + fccRotationCos x y * b) ^ 2 =
        (fccRotationCos x y ^ 2 + fccRotationSin x y ^ 2) *
          (a ^ 2 + b ^ 2) := by ring
    _ = a ^ 2 + b ^ 2 := by rw [hrot]; ring

/-- The `(3,4,5)` reference frame is transported to the dynamic Weyl sector
amplitudes without a fitted scalar.  Assigning the three-leg to the ratio
sector and the four-leg to the throat sector is the geometric convention used
in this statement; Lean proves the exact rotation, not that physical
assignment. -/
theorem fccRotation_maps_345_to_weylSectors (t u : ℝ) :
    fccRotationCos (ratioSectorAmplitude t u) (throatSectorAmplitude t u) *
          (3 / 5 : ℝ) -
        fccRotationSin (ratioSectorAmplitude t u) (throatSectorAmplitude t u) *
          (4 / 5 : ℝ) = ratioSectorAmplitude t u ∧
      fccRotationSin (ratioSectorAmplitude t u) (throatSectorAmplitude t u) *
          (3 / 5 : ℝ) +
        fccRotationCos (ratioSectorAmplitude t u) (throatSectorAmplitude t u) *
          (4 / 5 : ℝ) = throatSectorAmplitude t u :=
  fccRotation_maps_345 _ _

theorem fccWeylRotation_unit (t u : ℝ) :
    fccRotationCos (ratioSectorAmplitude t u) (throatSectorAmplitude t u) ^ 2 +
        fccRotationSin (ratioSectorAmplitude t u) (throatSectorAmplitude t u) ^ 2 = 1 := by
  exact fccRotation_unit (sectorAmplitudes_normSquare t u)

/-- The forced FCC-to-Weyl transport preserves every two-sector energy. -/
theorem fccWeylRotation_preserves_norm (t u a b : ℝ) :
    (fccRotationCos (ratioSectorAmplitude t u) (throatSectorAmplitude t u) * a -
          fccRotationSin (ratioSectorAmplitude t u) (throatSectorAmplitude t u) * b) ^ 2 +
        (fccRotationSin (ratioSectorAmplitude t u) (throatSectorAmplitude t u) * a +
          fccRotationCos (ratioSectorAmplitude t u) (throatSectorAmplitude t u) * b) ^ 2 =
      a ^ 2 + b ^ 2 := by
  exact fccRotation_preserves_norm (sectorAmplitudes_normSquare t u) a b

/-! ## Pointwise transport of a complete finite wave

The two entries below may already contain the full coherent sum over every
`Q^e ≤ P`.  Rotating only after that sum is formed retains all cross-prime
interference terms.  The next theorem is deliberately pointwise in the window
coordinate, so the Weyl rapidities may vary across the window.
-/

/-- Ratio component of the pointwise FCC-to-Weyl rotation. -/
def rotateCompleteWaveRatio {ι : Type*} (t u a b : ι → ℝ) (i : ι) : ℝ :=
  fccRotationCos (ratioSectorAmplitude (t i) (u i))
      (throatSectorAmplitude (t i) (u i)) * a i -
    fccRotationSin (ratioSectorAmplitude (t i) (u i))
      (throatSectorAmplitude (t i) (u i)) * b i

/-- Throat component of the pointwise FCC-to-Weyl rotation. -/
def rotateCompleteWaveThroat {ι : Type*} (t u a b : ι → ℝ) (i : ι) : ℝ :=
  fccRotationSin (ratioSectorAmplitude (t i) (u i))
      (throatSectorAmplitude (t i) (u i)) * a i +
    fccRotationCos (ratioSectorAmplitude (t i) (u i))
      (throatSectorAmplitude (t i) (u i)) * b i

/-- The pointwise Weyl rotation preserves the weighted norm of an already
assembled two-sector finite wave.  No sign condition on `weight` is required:
this is an exact algebraic equality, not an inequality. -/
theorem rotateCompleteWave_weightedNorm {ι : Type*} [Fintype ι]
    (weight t u a b : ι → ℝ) :
    (∑ i, weight i *
        (rotateCompleteWaveRatio t u a b i ^ 2 +
          rotateCompleteWaveThroat t u a b i ^ 2)) =
      ∑ i, weight i * (a i ^ 2 + b i ^ 2) := by
  apply Finset.sum_congr rfl
  intro i _
  unfold rotateCompleteWaveRatio rotateCompleteWaveThroat
  rw [fccWeylRotation_preserves_norm]

/-- `(+,+)` probability: throat sector followed by forward throat
orientation. -/
def throatForwardProbability (t u : ℝ) : ℝ :=
  throatSectorShare t u * forwardThroatShare t

/-- `(-,-)` probability: throat sector followed by reflected throat
orientation. -/
def throatReflectedProbability (t u : ℝ) : ℝ :=
  throatSectorShare t u * reflectedThroatShare t

/-- `(-,+)` probability: ratio sector followed by the forward horizon
orientation. -/
def ratioForwardProbability (t u : ℝ) : ℝ :=
  ratioSectorShare t u * forwardHorizonShare u

/-- `(+,-)` probability: ratio sector followed by the reflected horizon
orientation. -/
def ratioReflectedProbability (t u : ℝ) : ℝ :=
  ratioSectorShare t u * reflectedHorizonShare u

theorem throatForwardProbability_eq (t u : ℝ) :
    throatForwardProbability t u =
      Real.exp t / (2 * weylSectorMass t u) := by
  unfold throatForwardProbability throatSectorShare forwardThroatShare
  field_simp [(Real.cosh_pos t).ne', (weylSectorMass_pos t u).ne']

theorem throatReflectedProbability_eq (t u : ℝ) :
    throatReflectedProbability t u =
      Real.exp (-t) / (2 * weylSectorMass t u) := by
  unfold throatReflectedProbability throatSectorShare reflectedThroatShare
  field_simp [(Real.cosh_pos t).ne', (weylSectorMass_pos t u).ne']

theorem ratioForwardProbability_eq (t u : ℝ) :
    ratioForwardProbability t u =
      Real.exp (u / 2) / (2 * weylSectorMass t u) := by
  unfold ratioForwardProbability ratioSectorShare forwardHorizonShare
  field_simp [(Real.cosh_pos (u / 2)).ne', (weylSectorMass_pos t u).ne']

theorem ratioReflectedProbability_eq (t u : ℝ) :
    ratioReflectedProbability t u =
      Real.exp (-u / 2) / (2 * weylSectorMass t u) := by
  unfold ratioReflectedProbability ratioSectorShare reflectedHorizonShare
  field_simp [(Real.cosh_pos (u / 2)).ne', (weylSectorMass_pos t u).ne']

/-- The nested sector and orientation splits give a probability vector on
the four Weyl channels. -/
theorem fourWeylProbabilities_add (t u : ℝ) :
    throatForwardProbability t u + ratioReflectedProbability t u +
        ratioForwardProbability t u + throatReflectedProbability t u = 1 := by
  have ht := throatShares_add t
  have hr := horizonShares_add u
  have hs := sectorShares_add t u
  unfold throatForwardProbability throatReflectedProbability
    ratioForwardProbability ratioReflectedProbability
  calc
    throatSectorShare t u * forwardThroatShare t +
          ratioSectorShare t u * reflectedHorizonShare u +
          ratioSectorShare t u * forwardHorizonShare u +
          throatSectorShare t u * reflectedThroatShare t =
        throatSectorShare t u *
            (forwardThroatShare t + reflectedThroatShare t) +
          ratioSectorShare t u *
            (forwardHorizonShare u + reflectedHorizonShare u) := by ring
    _ = throatSectorShare t u + ratioSectorShare t u := by rw [ht, hr]; ring
    _ = 1 := hs

theorem fourWeylProbabilities_nonneg (t u : ℝ) :
    0 ≤ throatForwardProbability t u ∧
      0 ≤ ratioReflectedProbability t u ∧
      0 ≤ ratioForwardProbability t u ∧
      0 ≤ throatReflectedProbability t u := by
  exact ⟨
    mul_nonneg (throatSectorShare_pos t u).le (forwardThroatShare_pos t).le,
    mul_nonneg (ratioSectorShare_pos t u).le (reflectedHorizonShare_pos u).le,
    mul_nonneg (ratioSectorShare_pos t u).le (forwardHorizonShare_pos u).le,
    mul_nonneg (throatSectorShare_pos t u).le (reflectedThroatShare_pos t).le⟩

/-- Unit-normalized `(+,+)` Weyl amplitude. -/
def throatForwardAmplitude (t u : ℝ) : ℝ :=
  Real.exp (t / 2) / Real.sqrt (2 * weylSectorMass t u)

/-- Unit-normalized `(+,-)` Weyl amplitude. -/
def ratioReflectedAmplitude (t u : ℝ) : ℝ :=
  Real.exp (-u / 4) / Real.sqrt (2 * weylSectorMass t u)

/-- Unit-normalized `(-,+)` Weyl amplitude. -/
def ratioForwardAmplitude (t u : ℝ) : ℝ :=
  Real.exp (u / 4) / Real.sqrt (2 * weylSectorMass t u)

/-- Unit-normalized `(-,-)` Weyl amplitude. -/
def throatReflectedAmplitude (t u : ℝ) : ℝ :=
  Real.exp (-t / 2) / Real.sqrt (2 * weylSectorMass t u)

theorem throatForwardAmplitude_sq (t u : ℝ) :
    throatForwardAmplitude t u ^ 2 = throatForwardProbability t u := by
  rw [throatForwardProbability_eq]
  unfold throatForwardAmplitude
  rw [div_pow,
    Real.sq_sqrt (mul_nonneg (by norm_num) (weylSectorMass_pos t u).le),
    ← Real.exp_nat_mul]
  congr 2
  ring

theorem ratioReflectedAmplitude_sq (t u : ℝ) :
    ratioReflectedAmplitude t u ^ 2 = ratioReflectedProbability t u := by
  rw [ratioReflectedProbability_eq]
  unfold ratioReflectedAmplitude
  rw [div_pow,
    Real.sq_sqrt (mul_nonneg (by norm_num) (weylSectorMass_pos t u).le),
    ← Real.exp_nat_mul]
  congr 2
  ring

theorem ratioForwardAmplitude_sq (t u : ℝ) :
    ratioForwardAmplitude t u ^ 2 = ratioForwardProbability t u := by
  rw [ratioForwardProbability_eq]
  unfold ratioForwardAmplitude
  rw [div_pow,
    Real.sq_sqrt (mul_nonneg (by norm_num) (weylSectorMass_pos t u).le),
    ← Real.exp_nat_mul]
  congr 2
  ring

theorem throatReflectedAmplitude_sq (t u : ℝ) :
    throatReflectedAmplitude t u ^ 2 = throatReflectedProbability t u := by
  rw [throatReflectedProbability_eq]
  unfold throatReflectedAmplitude
  rw [div_pow,
    Real.sq_sqrt (mul_nonneg (by norm_num) (weylSectorMass_pos t u).le),
    ← Real.exp_nat_mul]
  congr 2
  ring

/-- The nested involution tower is a unit four-spinor. -/
theorem fourWeylAmplitudes_normSquare (base t u : ℝ) :
    (base * throatForwardAmplitude t u) ^ 2 +
        (base * ratioReflectedAmplitude t u) ^ 2 +
        (base * ratioForwardAmplitude t u) ^ 2 +
        (base * throatReflectedAmplitude t u) ^ 2 =
      base ^ 2 := by
  repeat' rw [mul_pow]
  rw [throatForwardAmplitude_sq,
    ratioReflectedAmplitude_sq,
    ratioForwardAmplitude_sq,
    throatReflectedAmplitude_sq]
  nlinarith [fourWeylProbabilities_add t u]

/-- The hierarchy reproduces the exact unnormalized four-channel photon
spinor when the common magnitude is `sqrt(cosh t + cosh(u/2))`. -/
theorem fourWeylPhoton_density_factorization (jump t u : ℝ) :
    (jump / Real.sqrt 2 * Real.exp (t / 2)) ^ 2 +
        (jump / Real.sqrt 2 * Real.exp (-u / 4)) ^ 2 +
        (jump / Real.sqrt 2 * Real.exp (u / 4)) ^ 2 +
        (jump / Real.sqrt 2 * Real.exp (-t / 2)) ^ 2 =
      jump ^ 2 * weylSectorMass t u := by
  simpa only [weylSectorMass] using
    RHClose.GoldenWeylPhotonSpinor.normalized_fourChannel_midpoint_cosh
      jump t u

#print axioms throatShares_add
#print axioms sectorShares_add
#print axioms fcc_pythagorean_345
#print axioms weylSectorMass_pythagorean
#print axioms throatSectorShare_eq_fccFourLeg_iff
#print axioms throatSectorShare_eq_fccThreeLeg_iff
#print axioms sectorAmplitudes_normSquare
#print axioms fccRotation_maps_345_to_weylSectors
#print axioms fccWeylRotation_unit
#print axioms fccWeylRotation_preserves_norm
#print axioms rotateCompleteWave_weightedNorm
#print axioms ratioForwardProbability_eq
#print axioms ratioReflectedProbability_eq
#print axioms fourWeylProbabilities_add
#print axioms fourWeylAmplitudes_normSquare
#print axioms fourWeylPhoton_density_factorization

end

end RHClose.GoldenInvolutionTowerWeyl
