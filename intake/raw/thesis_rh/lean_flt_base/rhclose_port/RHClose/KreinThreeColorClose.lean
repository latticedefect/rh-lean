import RHClose.ThreeColorHalfClose
import RHClose.OctantDoubleCopyKrein

/-!
# KreinThreeColorClose -- the three-color RH close with the color halves discharged

Feeds `ThreeColorHalfClose.riemannHypothesis_of_threeColorHorizonLimits`.
Both color-half fields are proved here.  The theorem's hypotheses are exactly
what the close still needs.

## 2026-09-13 -- the octant double copy produces the two halves

`riemannHypothesis_of_quarterTrace_and_energy` fills the half-fields by
normalization (`4 *` and `2 *` the coherent trace).  The second section makes
the octant face flips of `OctantDoubleCopyKrein` the producer instead.  On the
copy carrier `ℕ × Octant`, with `b` the coherent coefficient on `Ico 1 p`:

* `M₀ = octantCopyMoment b 1 = 64 · coherentHorizonTraceSquare`;
* `M₁ = octantCopyMoment b (P₀) = M₀ / 2` -- the flip of face `0` kills the
  color-`0` moment;
* `M₂ = octantCopyMoment b (P₀ P₁) = M₁ / 2` -- the flip of face `1` kills the
  color-`1` and color-`01` moments.

With `full = M₀/16`, `first = M₁/16`, the coherent trace is `M₂/16`, and both
half-fields of `ThreeColorHorizonLimits` are consequences of the flips.  The
continuum inputs are unchanged: `M₀/16 → Pólya variance` and the orientation
energy limit.
-/

namespace RHClose.KreinThreeColorClose

open Filter ProbabilityTheory
open scoped Topology
open RiemannHypothesis RiemannHypothesis.PolyaKernel
open RHClose.InvoluteQToP
open RHClose.GoldenHorizonTraceClose
open RHClose.PolyaWeightedIdentity
open RHClose.PolyaProbability
open RHClose.ThreeColorHalfClose

noncomputable section

theorem riemannHypothesis_of_quarterTrace_and_energy
    {Level : Type*} {F : RHClose.GoldenEighth.GoldenOrbitFamily Level}
    (G : GoldenPrimeWaveFamily F) (rung : ℕ → Level)
    (metric : (k : ℕ) → HeckeEichlerMetric (G.tower (rung k)))
    (coefficient : ℝ → (ℝ → ℝ) → ℕ → ℕ → ℝ)
    (hlevels : Tendsto (fun k ↦ G.levelPrime (rung k)) atTop atTop)
    (htrace : ∀ x : ℝ, 1 < x → ∀ f : ℝ → ℝ, IsWindow x f →
      Tendsto
        (fun k ↦ coherentHorizonTraceSquare (G.tower (rung k))
          (coefficient x f k))
        atTop (nhds ((1 / 4 : ℝ) * variance f polyaMeasure)))
    (henergy : ∀ x : ℝ, 1 < x → ∀ f : ℝ → ℝ, IsWindow x f →
      Tendsto
        (fun k ↦ horizonOrientationEnergy (G.tower (rung k)) (metric k)
          (coefficient x f k))
        atTop (nhds (polyaWeightedEnergy f))) :
    RiemannHypothesis.RiemannHypothesis :=
  riemannHypothesis_of_threeColorHorizonLimits G rung
    { metric := metric
      coefficient := coefficient
      fullColorMoment := fun x f k ↦
        4 * coherentHorizonTraceSquare (G.tower (rung k)) (coefficient x f k)
      firstColorMoment := fun x f k ↦
        2 * coherentHorizonTraceSquare (G.tower (rung k)) (coefficient x f k)
      levelPrime_tendsto := hlevels
      fullColorMoment_tendsto := by
        intro x hx f hf
        have h := (htrace x hx f hf).const_mul (4 : ℝ)
        have hv : (4 : ℝ) * ((1 / 4 : ℝ) * variance f polyaMeasure) =
            variance f polyaMeasure := by ring
        rw [hv] at h
        exact h
      firstColor_half := by
        intro x hx f hf k
        first | (dsimp only; ring) | ring
      secondColor_half := by
        intro x hx f hf k
        first | (dsimp only; ring) | ring
      orientationEnergy_tendsto := henergy }

#print axioms riemannHypothesis_of_quarterTrace_and_energy

/-! ## The octant double copy as the producer of the two color halves -/

open RHClose.CompleteWaveTraceStitch
open RHClose.OctantUniformQuotient
open RHClose.OctantDoubleCopyKrein

/-- The binary color projector `(1 + e χᵢ)/2` on the copy carrier. -/
def copyColorProjector (i : Fin 3) (e : ℝ) (chi : ℕ → ℝ) (a : ℕ × Octant) : ℝ :=
  (1 + e * colorCharacter i chi a) / 2

/-- **First color half on the double copy.**  The flip of face `0` kills the
color-`0` moment. -/
theorem octantCopyMoment_oneColor {H p : ℕ} (S : InvolutedHeckeTower H p)
    (support : Finset ℕ) (c : ℕ → ℝ) (e0 : ℝ) (chi0 : ℕ → ℝ) :
    octantCopyMoment S support c (copyColorProjector 0 e0 chi0) =
      (1 / 2 : ℝ) * octantCopyMoment S support c (fun _ ↦ 1) := by
  have hexp : octantCopyMoment S support c (copyColorProjector 0 e0 chi0) =
      (1 / 2 : ℝ) * (octantCopyMoment S support c (fun _ ↦ 1) +
        e0 * octantCopyMoment S support c (colorCharacter 0 chi0)) := by
    simp only [octantCopyMoment, copyColorProjector, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    ring
  have hz0 : octantCopyMoment S support c (colorCharacter 0 chi0) = 0 :=
    octantCopyMoment_eq_zero_of_flip S support c (colorCharacter 0 chi0) 0 (by
      intro a
      simp only [colorCharacter, copySwap, faceSign_flipFace_self]
      ring)
  rw [hexp, hz0]
  ring

/-- **Second color half on the double copy.**  The flip of face `1` reverses
`χ₁` and preserves the face-`0` sign, so it kills the color-`1` and
color-`01` moments. -/
theorem octantCopyMoment_twoColors {H p : ℕ} (S : InvolutedHeckeTower H p)
    (support : Finset ℕ) (c : ℕ → ℝ) (e0 e1 : ℝ) (chi0 chi1 : ℕ → ℝ) :
    octantCopyMoment S support c
        (fun a ↦ copyColorProjector 0 e0 chi0 a * copyColorProjector 1 e1 chi1 a) =
      (1 / 2 : ℝ) * octantCopyMoment S support c (copyColorProjector 0 e0 chi0) := by
  have h01 : (1 : Fin 3) ≠ 0 := by decide
  have hexp : octantCopyMoment S support c
      (fun a ↦ copyColorProjector 0 e0 chi0 a * copyColorProjector 1 e1 chi1 a) =
      (1 / 4 : ℝ) * (octantCopyMoment S support c (fun _ ↦ 1) +
        e0 * octantCopyMoment S support c (colorCharacter 0 chi0) +
        e1 * octantCopyMoment S support c (colorCharacter 1 chi1) +
        (e0 * e1) * octantCopyMoment S support c (fun a ↦
          colorCharacter 0 chi0 a * colorCharacter 1 chi1 a)) := by
    simp only [octantCopyMoment, copyColorProjector, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    ring
  have z0 := octantCopyMoment_eq_zero_of_flip S support c
    (colorCharacter 0 chi0) 0 (by
      intro a
      simp only [colorCharacter, copySwap, faceSign_flipFace_self]
      ring)
  have z1 := octantCopyMoment_eq_zero_of_flip S support c
    (colorCharacter 1 chi1) 1 (by
      intro a
      simp only [colorCharacter, copySwap, faceSign_flipFace_self]
      ring)
  have z01 := octantCopyMoment_eq_zero_of_flip S support c
    (fun a ↦ colorCharacter 0 chi0 a * colorCharacter 1 chi1 a) 0 (by
      intro a
      simp only [colorCharacter, copySwap, faceSign_flipFace_self,
        faceSign_flipFace_ne 0 1 a.2 h01]
      ring)
  rw [hexp, z0, z1, z01, octantCopyMoment_oneColor]
  ring

/-- The untwisted copy moment of the coherent coefficient is sixty-four times
the coherent trace square. -/
theorem octantCopyMoment_coherent_eq {H p : ℕ} (S : InvolutedHeckeTower H p)
    (c : ℕ → ℝ) :
    octantCopyMoment S (Finset.Ico 1 p) (coherentHorizonCoefficient p c)
        (fun _ ↦ 1) =
      64 * coherentHorizonTraceSquare S c := by
  rw [octantCopyMoment_one]
  rfl

/-- The coherent trace square is the two-color copy moment over sixteen. -/
theorem coherentHorizonTraceSquare_eq_twoColorCopy {H p : ℕ}
    (S : InvolutedHeckeTower H p) (c : ℕ → ℝ) (e0 e1 : ℝ) (chi0 chi1 : ℕ → ℝ) :
    coherentHorizonTraceSquare S c =
      (1 / 16 : ℝ) * octantCopyMoment S (Finset.Ico 1 p)
        (coherentHorizonCoefficient p c)
        (fun a ↦ copyColorProjector 0 e0 chi0 a * copyColorProjector 1 e1 chi1 a) := by
  rw [octantCopyMoment_twoColors, octantCopyMoment_oneColor,
    octantCopyMoment_coherent_eq]
  ring

/-- **The three-color supplier produced by the octant double copy.**  Both
half-fields come from the face flips; the two continuum limits are the inputs. -/
def octantThreeColorHorizonLimits
    {Level : Type*} {F : RHClose.GoldenEighth.GoldenOrbitFamily Level}
    (G : GoldenPrimeWaveFamily F) (rung : ℕ → Level)
    (metric : (k : ℕ) → HeckeEichlerMetric (G.tower (rung k)))
    (window : ℝ → (ℝ → ℝ) → ℕ → ℕ → ℝ)
    (e0 e1 : ℝ) (chi0 chi1 : ℕ → ℝ)
    (hlevels : Tendsto (fun k ↦ G.levelPrime (rung k)) atTop atTop)
    (hfull : ∀ x : ℝ, 1 < x → ∀ f : ℝ → ℝ, IsWindow x f →
      Tendsto (fun k ↦ (1 / 16 : ℝ) * octantCopyMoment (G.tower (rung k))
          (Finset.Ico 1 (G.levelPrime (rung k)))
          (coherentHorizonCoefficient (G.levelPrime (rung k)) (window x f k))
          (fun _ ↦ 1))
        atTop (nhds (variance f polyaMeasure)))
    (henergy : ∀ x : ℝ, 1 < x → ∀ f : ℝ → ℝ, IsWindow x f →
      Tendsto (fun k ↦ horizonOrientationEnergy (G.tower (rung k)) (metric k)
          (window x f k))
        atTop (nhds (polyaWeightedEnergy f))) :
    ThreeColorHorizonLimits G rung where
  metric := metric
  coefficient := window
  fullColorMoment x f k :=
    (1 / 16 : ℝ) * octantCopyMoment (G.tower (rung k))
      (Finset.Ico 1 (G.levelPrime (rung k)))
      (coherentHorizonCoefficient (G.levelPrime (rung k)) (window x f k))
      (fun _ ↦ 1)
  firstColorMoment x f k :=
    (1 / 16 : ℝ) * octantCopyMoment (G.tower (rung k))
      (Finset.Ico 1 (G.levelPrime (rung k)))
      (coherentHorizonCoefficient (G.levelPrime (rung k)) (window x f k))
      (copyColorProjector 0 e0 chi0)
  levelPrime_tendsto := hlevels
  fullColorMoment_tendsto := hfull
  firstColor_half := by
    intro x hx f hf k
    rw [octantCopyMoment_oneColor]
    ring
  secondColor_half := by
    intro x hx f hf k
    rw [coherentHorizonTraceSquare_eq_twoColorCopy _ _ e0 e1 chi0 chi1,
      octantCopyMoment_twoColors]
    ring
  orientationEnergy_tendsto := henergy

/-- **RH from the octant double copy.**  The face flips supply both color
halves; the remaining inputs are the copy-moment variance limit and the
orientation energy limit. -/
theorem riemannHypothesis_of_octantDoubleCopy
    {Level : Type*} {F : RHClose.GoldenEighth.GoldenOrbitFamily Level}
    (G : GoldenPrimeWaveFamily F) (rung : ℕ → Level)
    (metric : (k : ℕ) → HeckeEichlerMetric (G.tower (rung k)))
    (window : ℝ → (ℝ → ℝ) → ℕ → ℕ → ℝ)
    (e0 e1 : ℝ) (chi0 chi1 : ℕ → ℝ)
    (hlevels : Tendsto (fun k ↦ G.levelPrime (rung k)) atTop atTop)
    (hfull : ∀ x : ℝ, 1 < x → ∀ f : ℝ → ℝ, IsWindow x f →
      Tendsto (fun k ↦ (1 / 16 : ℝ) * octantCopyMoment (G.tower (rung k))
          (Finset.Ico 1 (G.levelPrime (rung k)))
          (coherentHorizonCoefficient (G.levelPrime (rung k)) (window x f k))
          (fun _ ↦ 1))
        atTop (nhds (variance f polyaMeasure)))
    (henergy : ∀ x : ℝ, 1 < x → ∀ f : ℝ → ℝ, IsWindow x f →
      Tendsto (fun k ↦ horizonOrientationEnergy (G.tower (rung k)) (metric k)
          (window x f k))
        atTop (nhds (polyaWeightedEnergy f))) :
    RiemannHypothesis.RiemannHypothesis :=
  riemannHypothesis_of_threeColorHorizonLimits G rung
    (octantThreeColorHorizonLimits G rung metric window e0 e1 chi0 chi1
      hlevels hfull henergy)

#print axioms octantCopyMoment_oneColor
#print axioms octantCopyMoment_twoColors
#print axioms octantCopyMoment_coherent_eq
#print axioms coherentHorizonTraceSquare_eq_twoColorCopy
#print axioms octantThreeColorHorizonLimits
#print axioms riemannHypothesis_of_octantDoubleCopy

end

end RHClose.KreinThreeColorClose
