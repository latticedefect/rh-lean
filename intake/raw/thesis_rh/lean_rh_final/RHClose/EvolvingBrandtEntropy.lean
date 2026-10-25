/-
Copyright (c) 2026 the Brandt-FCC-Kerr framework authors.
Released under Apache 2.0 license.
-/
import RHClose.BrandtGraphEntropy

/-!
# Reverse relative entropy for evolving Brandt raw rates

This file couples the concrete Brandt entropy calculation to a time-dependent
family of edge multipliers.  If both orientations of an edge receive the same
nonnegative multiplier, the fixed reciprocal Eichler probability remains a
detailed-balance measure.  Consequently the reverse logarithmic barrier has the
same pointwise dissipation identity as in `RHClose.GraphRelativeEntropy`, even
though the rate matrix changes with time.

The evolving matrix here is a matrix of raw jump rates.  It is not row-normalized,
and no row sum is assumed to remain equal to three.  Its generator is represented
by `densityVelocity`, whose diagonal rate is implicitly minus the evolving
off-diagonal row rate.  The results make no claim about existence or convergence
of an Ollivier-Ricci flow, a UV/IR interpretation, or RH.
-/

namespace RHClose.EvolvingBrandtEntropy

open scoped BigOperators
open RHClose.BrandtGraphEntropy
noncomputable section

/-- The concrete Brandt raw rates after applying an edge multiplier `a`. -/
def evolvingBrandtB (a : Fin 15 → Fin 15 → ℝ) : Fin 15 → Fin 15 → ℝ :=
  fun i j => brandtB i j * a i j

/-- Nonnegative edge multipliers preserve nonnegativity of the raw rates. -/
theorem evolvingBrandtB_nonneg (a : Fin 15 → Fin 15 → ℝ)
    (ha : ∀ i j, 0 ≤ a i j) :
    ∀ i j, 0 ≤ evolvingBrandtB a i j := by
  intro i j
  exact mul_nonneg (brandtB_nonneg i j) (ha i j)

/--
Multiplying the two orientations of every edge by the same factor preserves the
fixed reciprocal-Eichler detailed-balance measure.
-/
theorem evolvingBrandt_detailed_balance (a : Fin 15 → Fin 15 → ℝ)
    (hsymm : ∀ i j, a i j = a j i) :
    ∀ i j, brandtPi i * evolvingBrandtB a i j =
      brandtPi j * evolvingBrandtB a j i := by
  intro i j
  unfold evolvingBrandtB
  calc
    brandtPi i * (brandtB i j * a i j) =
        (brandtPi i * brandtB i j) * a i j := by ring
    _ = (brandtPi j * brandtB j i) * a j i := by
      rw [brandt_detailed_balance i j, hsymm i j]
    _ = brandtPi j * (brandtB j i * a j i) := by ring

/-- The constant density is stationary for every multiplier family. -/
theorem evolvingBrandt_densityVelocity_one (a : Fin 15 → Fin 15 → ℝ) :
    RHClose.GraphRelativeEntropy.densityVelocity (evolvingBrandtB a) (fun _ => 1) = 0 := by
  funext i
  simp [RHClose.GraphRelativeEntropy.densityVelocity]

/-- Detailed balance makes the fixed-`brandtPi` weighted velocity vanish. -/
theorem evolvingBrandt_weightedMass_velocity (a : Fin 15 → Fin 15 → ℝ)
    (hsymm : ∀ i j, a i j = a j i) (f : Fin 15 → ℝ) :
    ∑ i, brandtPi i *
      RHClose.GraphRelativeEntropy.densityVelocity (evolvingBrandtB a) f i = 0 := by
  let S := ∑ i, ∑ j,
    (brandtPi i * evolvingBrandtB a i j) * (f j - f i)
  have hexpand :
      (∑ i, brandtPi i *
        RHClose.GraphRelativeEntropy.densityVelocity (evolvingBrandtB a) f i) = S := by
    dsimp only [S]
    apply Finset.sum_congr rfl
    intro i hi
    simp only [RHClose.GraphRelativeEntropy.densityVelocity, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    ring
  have hswap :
      S = ∑ i, ∑ j,
        (brandtPi j * evolvingBrandtB a j i) * (f i - f j) := by
    dsimp only [S]
    rw [Finset.sum_comm]
  have havg :
      S = (1 / 2 : ℝ) * ∑ i, ∑ j,
        ((brandtPi i * evolvingBrandtB a i j) * (f j - f i) +
         (brandtPi j * evolvingBrandtB a j i) * (f i - f j)) := by
    calc
      S = (1 / 2 : ℝ) *
          (S + ∑ i, ∑ j,
            (brandtPi j * evolvingBrandtB a j i) * (f i - f j)) := by
            rw [← hswap]
            ring
      _ = _ := by
        dsimp only [S]
        simp only [Finset.sum_add_distrib]
  rw [hexpand, havg]
  simp_rw [evolvingBrandt_detailed_balance a hsymm]
  apply mul_eq_zero_of_right
  apply Finset.sum_eq_zero
  intro i hi
  apply Finset.sum_eq_zero
  intro j hj
  ring

/--
A curve driven at time `t` by the evolving raw rates preserves fixed
reciprocal-Eichler mass to first order.  No derivative of `a` is needed.
-/
theorem hasDerivAt_evolvingBrandtWeightedMass
    (a : ℝ → Fin 15 → Fin 15 → ℝ) (f : Fin 15 → ℝ → ℝ) (t : ℝ)
    (hsymm : ∀ i j, a t i j = a t j i)
    (hderiv : ∀ i, HasDerivAt (f i)
      (RHClose.GraphRelativeEntropy.densityVelocity (evolvingBrandtB (a t))
        (fun k => f k t) i) t) :
    HasDerivAt (fun s => brandtWeightedMass (fun i => f i s)) 0 t := by
  have hterm (i : Fin 15) :
      HasDerivAt (fun s => brandtPi i * f i s)
        (brandtPi i *
          RHClose.GraphRelativeEntropy.densityVelocity (evolvingBrandtB (a t))
            (fun k => f k t) i) t :=
    (hderiv i).const_mul (brandtPi i)
  have hsum := HasDerivAt.sum (u := Finset.univ) (fun i hi => hterm i)
  change HasDerivAt (fun s => ∑ i, brandtPi i * f i s) 0 t
  convert hsum using 1
  exact (evolvingBrandt_weightedMass_velocity (a t) hsymm (fun i => f i t)).symm

/--
Exact reverse-logarithmic-barrier dissipation at one time for evolving raw
Brandt rates.  Only `a t` occurs, so no time derivative of the multiplier family
is assumed.
-/
theorem hasDerivAt_evolvingBrandtWeightedLogBarrier
    (a : ℝ → Fin 15 → Fin 15 → ℝ) (f : Fin 15 → ℝ → ℝ) (t : ℝ)
    (hsymm : ∀ i j, a t i j = a t j i)
    (hpos : ∀ i, 0 < f i t)
    (hderiv : ∀ i, HasDerivAt (f i)
      (RHClose.GraphRelativeEntropy.densityVelocity (evolvingBrandtB (a t))
        (fun k => f k t) i) t) :
    HasDerivAt (fun s => brandtWeightedLogBarrier (fun i => f i s))
      (-(1 / 2 : ℝ) * ∑ i, ∑ j,
        (brandtPi i * evolvingBrandtB (a t) i j) * (f i t - f j t) ^ 2 /
          (f i t * f j t)) t := by
  simpa only [brandtWeightedLogBarrier] using
    RHClose.GraphRelativeEntropy.hasDerivAt_weightedLogBarrier
      brandtPi (evolvingBrandtB (a t)) f t
      (evolvingBrandt_detailed_balance (a t) hsymm) hpos hderiv

/-- Derivative form of the exact evolving-rate dissipation identity. -/
theorem deriv_evolvingBrandtWeightedLogBarrier
    (a : ℝ → Fin 15 → Fin 15 → ℝ) (f : Fin 15 → ℝ → ℝ) (t : ℝ)
    (hsymm : ∀ i j, a t i j = a t j i)
    (hpos : ∀ i, 0 < f i t)
    (hderiv : ∀ i, HasDerivAt (f i)
      (RHClose.GraphRelativeEntropy.densityVelocity (evolvingBrandtB (a t))
        (fun k => f k t) i) t) :
    deriv (fun s => brandtWeightedLogBarrier (fun i => f i s)) t =
      -(1 / 2 : ℝ) * ∑ i, ∑ j,
        (brandtPi i * evolvingBrandtB (a t) i j) * (f i t - f j t) ^ 2 /
          (f i t * f j t) :=
  (hasDerivAt_evolvingBrandtWeightedLogBarrier a f t hsymm hpos hderiv).deriv

/--
Nonnegative symmetric multipliers make the reverse logarithmic barrier
nonincreasing at every time for which the raw-rate velocity equation holds.
-/
theorem deriv_evolvingBrandtWeightedLogBarrier_nonpos
    (a : ℝ → Fin 15 → Fin 15 → ℝ) (f : Fin 15 → ℝ → ℝ) (t : ℝ)
    (ha : ∀ i j, 0 ≤ a t i j)
    (hsymm : ∀ i j, a t i j = a t j i)
    (hpos : ∀ i, 0 < f i t)
    (hderiv : ∀ i, HasDerivAt (f i)
      (RHClose.GraphRelativeEntropy.densityVelocity (evolvingBrandtB (a t))
        (fun k => f k t) i) t) :
    deriv (fun s => brandtWeightedLogBarrier (fun i => f i s)) t ≤ 0 := by
  simpa only [brandtWeightedLogBarrier] using
    RHClose.GraphRelativeEntropy.deriv_weightedLogBarrier_nonpos
      brandtPi (evolvingBrandtB (a t)) f t (fun i => (brandtPi_pos i).le)
      (evolvingBrandtB_nonneg (a t) ha)
      (evolvingBrandt_detailed_balance (a t) hsymm) hpos hderiv

end

end RHClose.EvolvingBrandtEntropy
