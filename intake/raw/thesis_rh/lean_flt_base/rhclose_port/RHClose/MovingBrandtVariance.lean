import RHClose.BrandtVPhoton

/-!
# Moving good-prime Brandt energy approaches a centered class-set norm

This is the finite linear-algebra consequence of a **supplied** Ramanujan
quadratic bound on the cusp subspace.  The actual first-power V operator is
`packetV S M q 1`, in canonical Eichler coordinates; its photon is the
existing `packetPhoton M`.  At a good prime its normalized photon
eigenvalue is one.  On a mean-zero vector, the normalized Dirichlet form
differs from its squared norm by at most `2√q/(q+1)` times that norm.
After normalizing the stationary class-set mass to a probability measure,
this centered squared norm is the corresponding variance.

This file does not prove the all-level Ramanujan hypothesis for an abstract
`InvolutedHeckeTower`, construct a concrete tower, sample a Pólya window on
Brandt vertices, or identify class-set variance with Pólya variance.
-/

namespace RHClose.MovingBrandtVariance

open Matrix RHClose.InvoluteQToP RHClose.BrandtVPacketSynthesis
open RHClose.BrandtVPhoton RHClose.BrandtAllPrimePowerV

noncomputable section

variable {H p : ℕ} (S : InvolutedHeckeTower H p)
  (M : HeckeEichlerMetric S)

/-- The actual good-prime Brandt Markov operator in canonical Eichler
coordinates.  At `q < p`, its photon eigenvalue is one. -/
def goodPrimeMarkov (q : ℕ) : Matrix (Fin H) (Fin H) ℝ :=
  (1 / ((q : ℝ) + 1)) • packetV S M q 1

theorem goodPrimeMarkov_photon (q : ℕ) (hq : q.Prime) (hqp : q < p) :
    goodPrimeMarkov S M q *ᵥ packetPhoton M = packetPhoton M := by
  rw [goodPrimeMarkov, Matrix.smul_mulVec,
    packetV_photon_eigen S M hq (by omega : 1 ≤ 1) (by simpa using hqp)]
  simp only [vMassNorm, Nat.sub_self, pow_zero, pow_one, smul_smul]
  have hq0 : ((q : ℝ) + 1) ≠ 0 := by positivity
  have hscalar : (1 / ((q : ℝ) + 1)) * (1 + (q : ℝ)) = 1 := by
    rw [add_comm (1 : ℝ) (q : ℝ)]
    field_simp [hq0]
  rw [hscalar, one_smul]

/-- The normalized Dirichlet form on a class-set vector.  On the photon
line it vanishes; on a photon-orthogonal vector its comparison target is
the class-set squared norm. -/
def goodPrimeDirichlet (q : ℕ) (v : Fin H → ℝ) : ℝ :=
  v ⬝ᵥ (v - goodPrimeMarkov S M q *ᵥ v)

/-- **Uniform finite mixing estimate.**  The premise is exactly the missing
all-level cusp Ramanujan bound; no conclusion about Pólya windows is hidden
in it.  The mean-zero hypothesis places `v` in the cusp space. -/
theorem goodPrimeDirichlet_sub_cuspNormSq_abs_le
    (q : ℕ)
    (v : Fin H → ℝ)
    (hmean : packetPhoton M ⬝ᵥ v = 0)
    (hRamanujan : ∀ w : Fin H → ℝ,
      packetPhoton M ⬝ᵥ w = 0 →
      |w ⬝ᵥ (packetV S M q 1 *ᵥ w)| ≤
        2 * Real.sqrt (q : ℝ) * (w ⬝ᵥ w)) :
    |goodPrimeDirichlet S M q v - (v ⬝ᵥ v)| ≤
      (2 * Real.sqrt (q : ℝ) / ((q : ℝ) + 1)) * (v ⬝ᵥ v) := by
  have hqpos : (0 : ℝ) < (q : ℝ) + 1 := by positivity
  have hbound := hRamanujan v hmean
  have heq : goodPrimeDirichlet S M q v - (v ⬝ᵥ v) =
      -((1 / ((q : ℝ) + 1)) * (v ⬝ᵥ (packetV S M q 1 *ᵥ v))) := by
    simp only [goodPrimeDirichlet, goodPrimeMarkov,
      Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul]
    ring
  rw [heq, abs_neg, abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ (1 / ((q : ℝ) + 1)))]
  calc
    (1 / ((q : ℝ) + 1)) * |v ⬝ᵥ (packetV S M q 1 *ᵥ v)| ≤
        (1 / ((q : ℝ) + 1)) *
          (2 * Real.sqrt (q : ℝ) * (v ⬝ᵥ v)) :=
      mul_le_mul_of_nonneg_left hbound (by positivity)
    _ = (2 * Real.sqrt (q : ℝ) / ((q : ℝ) + 1)) * (v ⬝ᵥ v) := by ring

/-- For a good inner prime at least three, the normalized Ramanujan edge
already leaves a numerical gap of at least one eighth on the cusp space.
This scalar fact does not identify that space with Pólya windows. -/
theorem eighth_le_goodPrimeGap (q : ℕ) (hq : 3 ≤ q) :
    (1 / 8 : ℝ) ≤ 1 - 2 * Real.sqrt (q : ℝ) / ((q : ℝ) + 1) := by
  have hqR : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hsq : Real.sqrt (q : ℝ) ^ 2 = (q : ℝ) :=
    Real.sq_sqrt (by positivity)
  have hs0 : 0 ≤ Real.sqrt (q : ℝ) := Real.sqrt_nonneg _
  have hslow : (12 / 7 : ℝ) ≤ Real.sqrt (q : ℝ) := by
    by_contra h
    have hlt : Real.sqrt (q : ℝ) < (12 / 7 : ℝ) := lt_of_not_ge h
    have hprod : 0 <
        ((12 / 7 : ℝ) - Real.sqrt (q : ℝ)) *
          ((12 / 7 : ℝ) + Real.sqrt (q : ℝ)) :=
      mul_pos (sub_pos.mpr hlt) (by positivity)
    nlinarith
  have hquad : 0 ≤ 7 * Real.sqrt (q : ℝ) ^ 2 -
      16 * Real.sqrt (q : ℝ) + 7 := by
    let t : ℝ := Real.sqrt (q : ℝ) - 12 / 7
    have ht : 0 ≤ t := by dsimp [t]; linarith
    have ht2 : 0 ≤ t ^ 2 := sq_nonneg t
    dsimp [t] at ht ht2
    nlinarith
  have hnum : 16 * Real.sqrt (q : ℝ) ≤ 7 * ((q : ℝ) + 1) := by
    nlinarith [hquad, hsq]
  have hden : (0 : ℝ) < (q : ℝ) + 1 := by positivity
  have hratio : 2 * Real.sqrt (q : ℝ) / ((q : ℝ) + 1) ≤ (7 / 8 : ℝ) := by
    apply (div_le_iff₀ hden).2
    nlinarith [hnum]
  linarith

/-- The actual normalized first-power V operator pays the one-eighth cusp
gap from the explicit Ramanujan quadratic hypothesis.  The missing
window-to-class transfer is not part of this theorem. -/
theorem eighth_cuspNormSq_le_goodPrimeDirichlet
    (q : ℕ) (hq : 3 ≤ q) (v : Fin H → ℝ)
    (hmean : packetPhoton M ⬝ᵥ v = 0)
    (hRamanujan : ∀ w : Fin H → ℝ,
      packetPhoton M ⬝ᵥ w = 0 →
      |w ⬝ᵥ (packetV S M q 1 *ᵥ w)| ≤
        2 * Real.sqrt (q : ℝ) * (w ⬝ᵥ w)) :
    (1 / 8 : ℝ) * (v ⬝ᵥ v) ≤ goodPrimeDirichlet S M q v := by
  have hvv : 0 ≤ v ⬝ᵥ v := by
    simp only [dotProduct]
    exact Finset.sum_nonneg (fun i _ => mul_self_nonneg (v i))
  have herror := goodPrimeDirichlet_sub_cuspNormSq_abs_le S M q v hmean hRamanujan
  have hlower := (abs_le.mp herror).1
  have hgap := eighth_le_goodPrimeGap q hq
  nlinarith [mul_nonneg (sub_nonneg.mpr hgap) hvv]

end

end RHClose.MovingBrandtVariance

#print axioms RHClose.MovingBrandtVariance.goodPrimeMarkov_photon
#print axioms RHClose.MovingBrandtVariance.goodPrimeDirichlet_sub_cuspNormSq_abs_le
#print axioms RHClose.MovingBrandtVariance.eighth_le_goodPrimeGap
#print axioms RHClose.MovingBrandtVariance.eighth_cuspNormSq_le_goodPrimeDirichlet
