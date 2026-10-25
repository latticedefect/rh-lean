import RHClose.CanonicalHeckePacketTrace
import RHClose.OctantGoldenBridge

/-!
# ThreeColorHalfClose -- three color halvings give the golden eighth

The complete two-orientation calculation contains a genuine factor `1/2`:
the orientation energy dominates half of the coherent trace square.  That
does not force a global Pólya half-gap if the coherent trace at this stage is
already the result of the other two independent color quotients.

This file records the corrected normalization.  Three successive color
halvings give `1/8`, exactly the spherical-octant fraction and exactly the
golden orbit phase at `q = 2`.  It then gives an RH consumer whose finite
input exposes the two still-missing color-halving identities instead of
incorrectly identifying the intermediate coherent trace with the full Pólya
variance.

The scalar identities and the conditional consumer are exact Lean theorems.
The file does not construct the two finite color moments or prove their
halving identities; that operator-equivariant construction is the remaining
mathematical obligation on this route.  Deligne/Ramanujan locates local roots
on the critical circle, but by itself does not supply these two color
quotients.
-/

namespace RHClose.ThreeColorHalfClose

open Filter ProbabilityTheory
open scoped Topology
open RiemannHypothesis RiemannHypothesis.PolyaKernel
open RHClose.InvoluteQToP
open RHClose.GoldenHorizonTraceClose
open RHClose.CanonicalHeckePacketTrace
open RHClose.OctantGoldenBridge
open RHClose.PolyaWeightedIdentity
open RHClose.PolyaProbability
open RHClose.PolyaSpectralGap

noncomputable section

variable {H p : ℕ}

/-- Three independent half-normalizations multiply to the golden eighth. -/
theorem three_half_factors_eq_eighth :
    (1 / 2 : ℝ) * (1 / 2) * (1 / 2) = 1 / 8 := by
  norm_num

/-- The three-color normalization is exactly the already-proved spherical
octant fraction. -/
theorem three_half_factors_eq_sphericalOctant :
    (1 / 2 : ℝ) * (1 / 2) * (1 / 2) =
      sphericalExcess (Real.pi / 2) (Real.pi / 2) (Real.pi / 2) /
        (4 * Real.pi) := by
  rw [spherical_octant_fraction_eq_eighth]
  norm_num

/-- The same three-color normalization is exactly the golden `q = 2` orbit
phase. -/
theorem three_half_factors_eq_goldenPhase :
    (1 / 2 : ℝ) * (1 / 2) * (1 / 2) =
      RHClose.GoldenEighth.orbitTraceCosSq (-1) 2 := by
  rw [RHClose.GoldenEighth.orbitTraceCosSq_neg_one_two]
  norm_num

/-- Pure scalar form of the corrected chain.  The last inequality is the
existing forward/reflected parallelogram step; the first two equalities are
the two color quotients that must be realized on the Hecke carrier. -/
theorem eighth_le_of_three_color_halves
    {full first second energy : ℝ}
    (hfirst : first = (1 / 2 : ℝ) * full)
    (hsecond : second = (1 / 2 : ℝ) * first)
    (hthird : (1 / 2 : ℝ) * second ≤ energy) :
    (1 / 8 : ℝ) * full ≤ energy := by
  rw [hfirst] at hsecond
  rw [hsecond] at hthird
  calc
    (1 / 8 : ℝ) * full =
        (1 / 2 : ℝ) * ((1 / 2 : ℝ) * ((1 / 2 : ℝ) * full)) := by ring
    _ ≤ energy := hthird

/-- The corrected continuum supplier for the complete-wave route.

`fullColorMoment` is the pre-color second moment.  `firstColorMoment` is its
first uniform color quotient; the coherent Hecke trace is the second.  The
existing forward/reflected parallelogram inequality supplies the third half.
Thus the trace is required to converge to `variance / 4`, not to the full
variance. -/
structure ThreeColorHorizonLimits {Level : Type*}
    {F : RHClose.GoldenEighth.GoldenOrbitFamily Level}
    (G : GoldenPrimeWaveFamily F) (rung : ℕ → Level) where
  metric : (k : ℕ) → HeckeEichlerMetric (G.tower (rung k))
  coefficient : (x : ℝ) → (ℝ → ℝ) → (k : ℕ) → ℕ → ℝ
  fullColorMoment : (x : ℝ) → (ℝ → ℝ) → ℕ → ℝ
  firstColorMoment : (x : ℝ) → (ℝ → ℝ) → ℕ → ℝ
  levelPrime_tendsto : Tendsto (fun k ↦ G.levelPrime (rung k)) atTop atTop
  fullColorMoment_tendsto : ∀ x : ℝ, 1 < x → ∀ f : ℝ → ℝ,
    IsWindow x f →
      Tendsto (fullColorMoment x f) atTop
        (nhds (variance f polyaMeasure))
  firstColor_half : ∀ x : ℝ, 1 < x → ∀ f : ℝ → ℝ,
    IsWindow x f → ∀ k : ℕ,
      firstColorMoment x f k =
        (1 / 2 : ℝ) * fullColorMoment x f k
  secondColor_half : ∀ x : ℝ, 1 < x → ∀ f : ℝ → ℝ,
    IsWindow x f → ∀ k : ℕ,
      coherentHorizonTraceSquare (G.tower (rung k))
          (coefficient x f k) =
        (1 / 2 : ℝ) * firstColorMoment x f k
  orientationEnergy_tendsto : ∀ x : ℝ, 1 < x → ∀ f : ℝ → ℝ,
    IsWindow x f →
      Tendsto
        (fun k ↦ horizonOrientationEnergy (G.tower (rung k)) (metric k)
          (coefficient x f k))
        atTop (nhds (polyaWeightedEnergy f))

/-- The two explicit color halves make the intermediate coherent trace tend
to one quarter of Pólya variance. -/
theorem coherentTrace_tendsto_quarter_of_threeColorHorizonLimits
    {Level : Type*}
    {F : RHClose.GoldenEighth.GoldenOrbitFamily Level}
    (G : GoldenPrimeWaveFamily F) (rung : ℕ → Level)
    (L : ThreeColorHorizonLimits G rung)
    (x : ℝ) (hx : 1 < x) (f : ℝ → ℝ) (hf : IsWindow x f) :
    Tendsto
      (fun k ↦ coherentHorizonTraceSquare (G.tower (rung k))
        (L.coefficient x f k))
      atTop (nhds ((1 / 4 : ℝ) * variance f polyaMeasure)) := by
  have hfull := L.fullColorMoment_tendsto x hx f hf
  have hquarter : Tendsto
      (fun k ↦ (1 / 4 : ℝ) * L.fullColorMoment x f k)
      atTop (nhds ((1 / 4 : ℝ) * variance f polyaMeasure)) :=
    tendsto_const_nhds.mul hfull
  convert hquarter using 1
  funext k
  rw [L.secondColor_half x hx f hf k, L.firstColor_half x hx f hf k]
  ring

/-- **Three-color close to the sharp Pólya gap.**  The first two color
quotients contribute two factors `1/2`; the already-proved finite
forward/reflected parallelogram bound contributes the third. -/
theorem sharpGap_of_threeColorHorizonLimits
    {Level : Type*}
    {F : RHClose.GoldenEighth.GoldenOrbitFamily Level}
    (G : GoldenPrimeWaveFamily F) (rung : ℕ → Level)
    (L : ThreeColorHorizonLimits G rung) : SharpGap := by
  intro x hx f hf
  have hfinite : ∀ k : ℕ,
      (1 / 8 : ℝ) * L.fullColorMoment x f k ≤
        horizonOrientationEnergy (G.tower (rung k)) (L.metric k)
          (L.coefficient x f k) := by
    intro k
    exact eighth_le_of_three_color_halves
      (L.firstColor_half x hx f hf k)
      (L.secondColor_half x hx f hf k)
      (half_coherentHorizonTraceSquare_le_orientationEnergy
        (G.tower (rung k)) (L.metric k) (L.coefficient x f k))
  have hleft : Tendsto
      (fun k ↦ (1 / 8 : ℝ) * L.fullColorMoment x f k)
      atTop (nhds ((1 / 8 : ℝ) * variance f polyaMeasure)) :=
    tendsto_const_nhds.mul (L.fullColorMoment_tendsto x hx f hf)
  exact le_of_tendsto_of_tendsto hleft
    (L.orientationEnergy_tendsto x hx f hf) (Eventually.of_forall hfinite)

/-- The corrected three-color supplier feeds the existing exact Pólya/Weil
equivalence and therefore implies RH.  This is conditional on construction of
the supplier above. -/
theorem riemannHypothesis_of_threeColorHorizonLimits
    {Level : Type*}
    {F : RHClose.GoldenEighth.GoldenOrbitFamily Level}
    (G : GoldenPrimeWaveFamily F) (rung : ℕ → Level)
    (L : ThreeColorHorizonLimits G rung) :
    RiemannHypothesis.RiemannHypothesis :=
  sharpGap_iff_rh.mp (sharpGap_of_threeColorHorizonLimits G rung L)

/-! ## The arithmetic form: color halves need only hold asymptotically

Congruence sectors do not contain exactly half the primes at each finite
cutoff.  The prime number theorem in arithmetic progressions gives the halves
in the limit.  The following supplier is therefore strictly weaker than
`ThreeColorHorizonLimits`: its first two color laws are vanishing discrepancy
statements rather than pointwise equalities.
-/

structure AsymptoticThreeColorHorizonLimits {Level : Type*}
    {F : RHClose.GoldenEighth.GoldenOrbitFamily Level}
    (G : GoldenPrimeWaveFamily F) (rung : ℕ → Level) where
  metric : (k : ℕ) → HeckeEichlerMetric (G.tower (rung k))
  coefficient : (x : ℝ) → (ℝ → ℝ) → (k : ℕ) → ℕ → ℝ
  fullColorMoment : (x : ℝ) → (ℝ → ℝ) → ℕ → ℝ
  firstColorMoment : (x : ℝ) → (ℝ → ℝ) → ℕ → ℝ
  levelPrime_tendsto : Tendsto (fun k ↦ G.levelPrime (rung k)) atTop atTop
  fullColorMoment_tendsto : ∀ x : ℝ, 1 < x → ∀ f : ℝ → ℝ,
    IsWindow x f →
      Tendsto (fullColorMoment x f) atTop
        (nhds (variance f polyaMeasure))
  firstColor_error_tendsto : ∀ x : ℝ, 1 < x → ∀ f : ℝ → ℝ,
    IsWindow x f →
      Tendsto
        (fun k ↦ firstColorMoment x f k -
          (1 / 2 : ℝ) * fullColorMoment x f k)
        atTop (nhds 0)
  secondColor_error_tendsto : ∀ x : ℝ, 1 < x → ∀ f : ℝ → ℝ,
    IsWindow x f →
      Tendsto
        (fun k ↦
          coherentHorizonTraceSquare (G.tower (rung k))
              (coefficient x f k) -
            (1 / 2 : ℝ) * firstColorMoment x f k)
        atTop (nhds 0)
  orientationEnergy_tendsto : ∀ x : ℝ, 1 < x → ∀ f : ℝ → ℝ,
    IsWindow x f →
      Tendsto
        (fun k ↦ horizonOrientationEnergy (G.tower (rung k)) (metric k)
          (coefficient x f k))
        atTop (nhds (polyaWeightedEnergy f))

/-- The first arithmetic color discrepancy gives a half-variance limit. -/
theorem firstColor_tendsto_half_of_asymptoticThreeColor
    {Level : Type*} {F : RHClose.GoldenEighth.GoldenOrbitFamily Level}
    (G : GoldenPrimeWaveFamily F) (rung : ℕ → Level)
    (L : AsymptoticThreeColorHorizonLimits G rung)
    (x : ℝ) (hx : 1 < x) (f : ℝ → ℝ) (hf : IsWindow x f) :
    Tendsto (L.firstColorMoment x f) atTop
      (nhds ((1 / 2 : ℝ) * variance f polyaMeasure)) := by
  have hscaled : Tendsto
      (fun k ↦ (1 / 2 : ℝ) * L.fullColorMoment x f k) atTop
      (nhds ((1 / 2 : ℝ) * variance f polyaMeasure)) :=
    tendsto_const_nhds.mul (L.fullColorMoment_tendsto x hx f hf)
  have hsum := (L.firstColor_error_tendsto x hx f hf).add hscaled
  simpa only [sub_add_cancel, zero_add] using hsum

/-- Two asymptotic arithmetic color halvings make the coherent trace tend to
one quarter of full variance. -/
theorem coherentTrace_tendsto_quarter_of_asymptoticThreeColor
    {Level : Type*} {F : RHClose.GoldenEighth.GoldenOrbitFamily Level}
    (G : GoldenPrimeWaveFamily F) (rung : ℕ → Level)
    (L : AsymptoticThreeColorHorizonLimits G rung)
    (x : ℝ) (hx : 1 < x) (f : ℝ → ℝ) (hf : IsWindow x f) :
    Tendsto
      (fun k ↦ coherentHorizonTraceSquare (G.tower (rung k))
        (L.coefficient x f k))
      atTop (nhds ((1 / 4 : ℝ) * variance f polyaMeasure)) := by
  have hfirst := firstColor_tendsto_half_of_asymptoticThreeColor
    G rung L x hx f hf
  have hscaled : Tendsto
      (fun k ↦ (1 / 2 : ℝ) * L.firstColorMoment x f k) atTop
      (nhds ((1 / 2 : ℝ) *
        ((1 / 2 : ℝ) * variance f polyaMeasure))) :=
    tendsto_const_nhds.mul hfirst
  have hsum := (L.secondColor_error_tendsto x hx f hf).add hscaled
  have htrace : Tendsto
      (fun k ↦ coherentHorizonTraceSquare (G.tower (rung k))
        (L.coefficient x f k)) atTop
      (nhds ((1 / 2 : ℝ) *
        ((1 / 2 : ℝ) * variance f polyaMeasure))) := by
    simpa only [sub_add_cancel, zero_add] using hsum
  convert htrace using 1 <;> ring

/-- The asymptotic arithmetic-octant supplier proves the sharp Pólya gap. -/
theorem sharpGap_of_asymptoticThreeColorHorizonLimits
    {Level : Type*} {F : RHClose.GoldenEighth.GoldenOrbitFamily Level}
    (G : GoldenPrimeWaveFamily F) (rung : ℕ → Level)
    (L : AsymptoticThreeColorHorizonLimits G rung) : SharpGap := by
  intro x hx f hf
  have hfinite : ∀ k : ℕ,
      (1 / 2 : ℝ) * coherentHorizonTraceSquare (G.tower (rung k))
          (L.coefficient x f k) ≤
        horizonOrientationEnergy (G.tower (rung k)) (L.metric k)
          (L.coefficient x f k) := by
    intro k
    exact half_coherentHorizonTraceSquare_le_orientationEnergy
      (G.tower (rung k)) (L.metric k) (L.coefficient x f k)
  have hquarter := coherentTrace_tendsto_quarter_of_asymptoticThreeColor
    G rung L x hx f hf
  have hleft : Tendsto
      (fun k ↦ (1 / 2 : ℝ) *
        coherentHorizonTraceSquare (G.tower (rung k))
          (L.coefficient x f k))
      atTop (nhds ((1 / 8 : ℝ) * variance f polyaMeasure)) := by
    convert tendsto_const_nhds.mul hquarter using 1 <;> ring
  exact le_of_tendsto_of_tendsto hleft
    (L.orientationEnergy_tendsto x hx f hf) (Eventually.of_forall hfinite)

/-- The complete asymptotic mod-4/mod-3/mod-5 color supplier implies RH. -/
theorem riemannHypothesis_of_asymptoticThreeColorHorizonLimits
    {Level : Type*} {F : RHClose.GoldenEighth.GoldenOrbitFamily Level}
    (G : GoldenPrimeWaveFamily F) (rung : ℕ → Level)
    (L : AsymptoticThreeColorHorizonLimits G rung) :
    RiemannHypothesis.RiemannHypothesis :=
  sharpGap_iff_rh.mp
    (sharpGap_of_asymptoticThreeColorHorizonLimits G rung L)

#print axioms three_half_factors_eq_eighth
#print axioms three_half_factors_eq_sphericalOctant
#print axioms three_half_factors_eq_goldenPhase
#print axioms eighth_le_of_three_color_halves
#print axioms coherentTrace_tendsto_quarter_of_threeColorHorizonLimits
#print axioms sharpGap_of_threeColorHorizonLimits
#print axioms riemannHypothesis_of_threeColorHorizonLimits
#print axioms firstColor_tendsto_half_of_asymptoticThreeColor
#print axioms coherentTrace_tendsto_quarter_of_asymptoticThreeColor
#print axioms sharpGap_of_asymptoticThreeColorHorizonLimits
#print axioms riemannHypothesis_of_asymptoticThreeColorHorizonLimits

end

end RHClose.ThreeColorHalfClose
