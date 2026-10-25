import RHClose.HeckeEnergyGram
import Mathlib.Tactic.Ring

/-!
# Exact variance decomposition for the positive profile edge form

This file formalizes the finite matrix identity used by the golden-profile
test.  It separates the scalar photon carrier from an arbitrary remainder.
No asymptotic Hecke estimate is asserted here.
-/

namespace RHClose.ProfileEdgeVariance

noncomputable section

open Matrix
open Filter Asymptotics
open scoped BigOperators
open scoped Topology

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Componentwise multiplication of finite vectors. -/
def pointwiseMul (a b : n → ℝ) : n → ℝ := fun i => a i * b i

/-- The unnormalized covariance matrix for weights `rho`. -/
def covarianceNumerator (rho : n → ℝ) : Matrix n n ℝ :=
  (∑ i, rho i) • diagonal rho - Matrix.vecMulVec rho rho

/-- The scalar carrier with covariance quadratic form. -/
def scalarCarrierGram (c : ℝ) (rho : n → ℝ) : Matrix n n ℝ :=
  (c / ∑ i, rho i) • covarianceNumerator rho

theorem scalarCarrierGram_apply (c : ℝ) (rho : n → ℝ) (i j : n) :
    scalarCarrierGram c rho i j =
      (c / ∑ x, rho x) *
        ((∑ x, rho x) * (if i = j then rho i else 0) - rho i * rho j) := by
  simp only [scalarCarrierGram, covarianceNumerator, Matrix.smul_apply,
    Matrix.sub_apply, Matrix.diagonal_apply, Matrix.vecMulVec_apply, smul_eq_mul]

theorem scalarCarrierGram_mulVec (c : ℝ) (rho f : n → ℝ) (i : n) :
    (scalarCarrierGram c rho *ᵥ f) i =
      (c / ∑ x, rho x) *
        ((∑ x, rho x) * rho i * f i - rho i * ∑ x, rho x * f x) := by
  simp only [Matrix.mulVec, dotProduct, scalarCarrierGram_apply]
  simp_rw [mul_sub, sub_mul]
  rw [Finset.sum_sub_distrib]
  have hdiag :
      ∑ j, (c / ∑ x, rho x) * ((∑ x, rho x) * if i = j then rho i else 0) * f j =
        (c / ∑ x, rho x) * (∑ x, rho x) * rho i * f i := by
    classical
    rw [Finset.sum_eq_single i]
    · split
      · ring
      · contradiction
    · intro j _ hji
      simp [Ne.symm hji]
    · simp
  have houter :
      ∑ j, (c / ∑ x, rho x) * (rho i * rho j) * f j =
        ((c / ∑ x, rho x) * rho i) * ∑ j, rho j * f j := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [hdiag, houter]
  ring

theorem covarianceNumerator_apply (rho : n → ℝ) (i j : n) :
    covarianceNumerator rho i j =
      (∑ x, rho x) * (if i = j then rho i else 0) - rho i * rho j := by
  simp only [covarianceNumerator, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.diagonal_apply, Matrix.vecMulVec_apply, smul_eq_mul]

theorem covarianceNumerator_mulVec (rho f : n → ℝ) (i : n) :
    (covarianceNumerator rho *ᵥ f) i =
      (∑ x, rho x) * rho i * f i - rho i * ∑ x, rho x * f x := by
  simp only [Matrix.mulVec, dotProduct, covarianceNumerator_apply]
  simp_rw [sub_mul]
  rw [Finset.sum_sub_distrib]
  have hdiag :
      ∑ j, ((∑ x, rho x) * if i = j then rho i else 0) * f j =
        (∑ x, rho x) * rho i * f i := by
    classical
    rw [Finset.sum_eq_single i]
    · split
      · ring
      · contradiction
    · intro j _ hji
      simp [Ne.symm hji]
    · simp
  have houter :
      ∑ j, (rho i * rho j) * f j = rho i * ∑ j, rho j * f j := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [hdiag, houter]

/-- The covariance numerator has exactly the expected weighted quadratic form. -/
theorem covarianceNumerator_quadratic (rho f : n → ℝ) :
    f ⬝ᵥ covarianceNumerator rho *ᵥ f =
      (∑ i, rho i) * (∑ i, rho i * f i ^ 2) -
        (∑ i, rho i * f i) ^ 2 := by
  simp only [dotProduct, covarianceNumerator_mulVec]
  simp_rw [mul_sub]
  rw [Finset.sum_sub_distrib]
  have hdiag :
      ∑ i, f i * ((∑ x, rho x) * rho i * f i) =
        (∑ x, rho x) * ∑ i, rho i * f i ^ 2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have houter :
      ∑ i, f i * (rho i * ∑ x, rho x * f x) =
        (∑ i, rho i * f i) * ∑ x, rho x * f x := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hdiag, houter]
  ring

/-- Matrix of the positive-profile edge form attached to a carrier `K`. -/
def profileEdgeGram (K : Matrix n n ℝ) (phi : n → ℝ) : Matrix n n ℝ :=
  diagonal phi * K * diagonal phi -
    diagonal (fun i => phi i * (K *ᵥ phi) i)

theorem profileEdgeGram_apply (K : Matrix n n ℝ) (phi : n → ℝ) (i j : n) :
    profileEdgeGram K phi i j =
      phi i * K i j * phi j - if i = j then phi i * (K *ᵥ phi) i else 0 := by
  simp only [profileEdgeGram, Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal]
  by_cases hij : i = j
  · subst j
    simp
  · simp [hij]

/-- Constants remain in the kernel after the profile transform. -/
theorem profileEdgeGram_mulVec_one (K : Matrix n n ℝ) (phi : n → ℝ) :
    profileEdgeGram K phi *ᵥ (fun _ => (1 : ℝ)) = 0 := by
  ext i
  simp only [Matrix.mulVec, dotProduct, profileEdgeGram_apply, Pi.zero_apply, mul_one]
  rw [Finset.sum_sub_distrib]
  have hfirst :
      ∑ j, phi i * K i j * phi j = phi i * ∑ j, K i j * phi j := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hdiag :
      ∑ j, (if i = j then phi i * (∑ x, K i x * phi x) else 0) =
        phi i * (∑ x, K i x * phi x) := by
    simp
  rw [hfirst, hdiag]
  ring

/-- Matrix form of the ground-state/profile identity. -/
theorem profileEdgeGram_quadratic (K : Matrix n n ℝ) (phi f : n → ℝ) :
    f ⬝ᵥ profileEdgeGram K phi *ᵥ f =
      pointwiseMul phi f ⬝ᵥ K *ᵥ pointwiseMul phi f -
        pointwiseMul phi (fun i => f i ^ 2) ⬝ᵥ K *ᵥ phi := by
  simp only [dotProduct, Matrix.mulVec, profileEdgeGram_apply, pointwiseMul]
  simp_rw [sub_mul, Finset.sum_sub_distrib, mul_sub]
  rw [Finset.sum_sub_distrib]
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    have hfirst :
        ∑ j, phi i * K i j * phi j * f j =
          phi i * ∑ j, K i j * phi j * f j := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring
    rw [hfirst]
    ring
  · apply Finset.sum_congr rfl
    intro i _
    simp
    ring

theorem profileEdgeGram_add (K R : Matrix n n ℝ) (phi : n → ℝ) :
    profileEdgeGram (K + R) phi = profileEdgeGram K phi + profileEdgeGram R phi := by
  ext i j
  simp only [profileEdgeGram_apply, Matrix.add_apply, Matrix.add_mulVec, Pi.add_apply]
  by_cases hij : i = j
  · simp [hij]
    ring
  · simp [hij]
    ring

/-- A scalar photon carrier becomes covariance in the profile-induced weights. -/
theorem profileEdgeGram_scalarCarrier (c : ℝ) (rho phi : n → ℝ) :
    profileEdgeGram (scalarCarrierGram c rho) phi =
      (c / ∑ i, rho i) • covarianceNumerator (pointwiseMul rho phi) := by
  ext i j
  rw [profileEdgeGram_apply]
  simp only [scalarCarrierGram_apply, covarianceNumerator, Matrix.smul_apply,
    Matrix.sub_apply, Matrix.diagonal_apply, Matrix.vecMulVec_apply, pointwiseMul,
    smul_eq_mul]
  by_cases hij : i = j
  · subst j
    rw [scalarCarrierGram_mulVec]
    simp only [if_true]
    ring
  · simp only [hij, if_false]
    ring

/-- Exact finite decomposition: graph covariance plus the transformed remainder. -/
theorem profileEdgeGram_scalarCarrier_add_remainder
    (c : ℝ) (rho phi : n → ℝ) (R : Matrix n n ℝ) :
    profileEdgeGram (scalarCarrierGram c rho + R) phi =
      (c / ∑ i, rho i) • covarianceNumerator (pointwiseMul rho phi) +
        profileEdgeGram R phi := by
  rw [profileEdgeGram_add, profileEdgeGram_scalarCarrier]

/--
The abstract asymptotic step behind the coefficient-growth obstruction.
If the normalized cuspidal remainder is `O(P⁻¹ᐟ²)` and the total normalized
profile coefficient mass is `o(P¹ᐟ²)`, then the factor
`(1 + 2 * L P) * eps P` tends to zero.

This theorem does not prove either asymptotic hypothesis for the Hecke carrier
or for a proposed geometric profile.
-/
theorem profile_coefficient_growth_collapse
    (L eps : ℕ → ℝ)
    (hL : L =o[atTop] fun P : ℕ => Real.sqrt P)
    (heps : eps =O[atTop] fun P : ℕ => (Real.sqrt P)⁻¹) :
    Tendsto (fun P => (1 + 2 * L P) * eps P) atTop (nhds 0) := by
  have hsqrt : Tendsto (fun P : ℕ => Real.sqrt P) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hinv : Tendsto (fun P : ℕ => (Real.sqrt P)⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp hsqrt
  have heps0 : Tendsto eps atTop (nhds 0) := heps.trans_tendsto hinv
  have hprod := hL.mul_isBigO heps
  have hscale :
      (fun P : ℕ => Real.sqrt P * (Real.sqrt P)⁻¹) =ᶠ[atTop]
        (fun _ : ℕ => (1 : ℝ)) := by
    filter_upwards [eventually_ge_atTop 1] with P hP
    have hPpos : 0 < (P : ℝ) := by
      exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hP)
    exact mul_inv_cancel₀ (Real.sqrt_ne_zero'.2 hPpos)
  have hprod' :
      (fun P => L P * eps P) =o[atTop] (fun _ : ℕ => (1 : ℝ)) :=
    hprod.congr' EventuallyEq.rfl hscale
  have hprod0 : Tendsto (fun P => L P * eps P) atTop (nhds 0) :=
    (isLittleO_one_iff ℝ).mp hprod'
  have htwoprod : Tendsto (fun P => 2 * (L P * eps P)) atTop (nhds 0) := by
    simpa using (tendsto_const_nhds.mul hprod0 :
      Tendsto (fun P => (2 : ℝ) * (L P * eps P)) atTop (nhds (2 * 0)))
  have hsum :
      Tendsto (fun P => eps P + 2 * (L P * eps P)) atTop (nhds 0) := by
    simpa using heps0.add htwoprod
  simpa [add_mul, mul_assoc] using hsum

#print axioms covarianceNumerator_quadratic
#print axioms profileEdgeGram_quadratic
#print axioms profileEdgeGram_scalarCarrier
#print axioms profileEdgeGram_scalarCarrier_add_remainder
#print axioms profile_coefficient_growth_collapse

end

end RHClose.ProfileEdgeVariance
