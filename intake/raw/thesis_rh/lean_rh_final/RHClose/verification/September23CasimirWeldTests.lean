import RHClose.CasimirHinge
import RHClose.CasimirTransport
import RHClose.CasimirPlaces
import RHClose.HeckeLOperator
import RHClose.PolyaProbability

/-!
Tests of the 2026-09-22/23 Casimir welds (a receipt; not on the proof path).

T1  Non-vacuity of the Ward ↔ Ihara weld. `HeckeTower` has no inhabitant in the tree, so
    `CasimirPlaces.ward_prime_eq_ihara_photon` is also checked on the literal Brandt matrices at 167:
    the Ward eigenvalue at `p ∈ {2, 3, 5, 7, 11, 13}` is `iharaEig p 0`.
T2  Sharpness of the Casimir floor: a symmetric operator whose Casimir form has eigenvalue exactly `¼`,
    and one with `½`.
T3  The photon is not tempered: no real `θ` puts `λ = 3` on the `q = 2` Ramanujan circle.
T4  The constant function sits at the floor: `A†A 1 = ¼`.
T5  Two independent kernel routes give the same normalization of the Pólya density:
    `CasimirHinge.cosTransform_polyaDensity` at `z = 0` (through `ξ(0) = ξ(1) = ½` and the even split)
    and `PolyaProbability.integral_polyaDensity` both give total mass `1`.

Numbers for the same statements: `sage/381_casimir_weld_tests.sage` (34/34 rows at 40 digits).
-/

namespace RHClose.Verification.CasimirWeldTests

open Complex MeasureTheory
open RHClose.GraphCasimir RHClose.CasimirTransport RHClose.CasimirPlaces
open ClassicalRH.BrandtData ClassicalRH.HeckeComposition RHClose.HeckeLiterals167
open RHClose.HeckeLOperator Matrix

noncomputable section

/-! ## T1 — Ward is the Ihara photon on the actual 167 matrices -/

theorem ward_167_2_is_ihara (i : Fin 15) :
    (((B167 *ᵥ photon 15) i : ℤ) : ℝ) = iharaEig 2 0 * ((photon 15 i : ℤ) : ℝ) := by
  rw [ward_167_2, photon_eigenvalue (by norm_num)]
  simp [photon]
  norm_num

theorem ward_167_3_is_ihara (i : Fin 15) :
    (((B3 *ᵥ photon 15) i : ℤ) : ℝ) = iharaEig 3 0 * ((photon 15 i : ℤ) : ℝ) := by
  rw [ward_167_3, photon_eigenvalue (by norm_num)]
  simp [photon]
  norm_num

theorem ward_167_5_is_ihara (i : Fin 15) :
    (((B5 *ᵥ photon 15) i : ℤ) : ℝ) = iharaEig 5 0 * ((photon 15 i : ℤ) : ℝ) := by
  rw [ward_167_5, photon_eigenvalue (by norm_num)]
  simp [photon]
  norm_num

theorem ward_167_7_is_ihara (i : Fin 15) :
    (((B7 *ᵥ photon 15) i : ℤ) : ℝ) = iharaEig 7 0 * ((photon 15 i : ℤ) : ℝ) := by
  rw [ward_167_7, photon_eigenvalue (by norm_num)]
  simp [photon]
  norm_num

theorem ward_167_11_is_ihara (i : Fin 15) :
    (((B11 *ᵥ photon 15) i : ℤ) : ℝ) = iharaEig 11 0 * ((photon 15 i : ℤ) : ℝ) := by
  rw [ward_167_11, photon_eigenvalue (by norm_num)]
  simp [photon]
  norm_num

theorem ward_167_13_is_ihara (i : Fin 15) :
    (((B13 *ᵥ photon 15) i : ℤ) : ℝ) = iharaEig 13 0 * ((photon 15 i : ℤ) : ℝ) := by
  rw [ward_167_13, photon_eigenvalue (by norm_num)]
  simp [photon]
  norm_num

/-! ## T2 — the floor `¼` is attained, and exceeded -/

theorem isSymmetric_smul_id (r : ℝ) : ((r : ℂ) • LinearMap.id : ℂ →ₗ[ℂ] ℂ).IsSymmetric := by
  intro x y
  simp only [LinearMap.smul_apply, LinearMap.id_apply, inner_smul_left, inner_smul_right,
    Complex.conj_ofReal]

theorem hasEigenvalue_smul_id (r : ℝ) :
    Module.End.HasEigenvalue ((r : ℂ) • LinearMap.id : ℂ →ₗ[ℂ] ℂ) (r : ℂ) := by
  apply Module.End.hasEigenvalue_of_hasEigenvector (x := (1 : ℂ))
  refine ⟨?_, one_ne_zero⟩
  rw [Module.End.mem_eigenspace_iff]
  simp

/-- **The floor is attained**: `r = 0` gives the Casimir eigenvalue exactly `¼`. -/
theorem casimir_floor_attained :
    Module.End.HasEigenvalue (casimirOf ((0 : ℝ) • LinearMap.id : ℂ →ₗ[ℂ] ℂ)) (1 / 4) := by
  have h := hasEigenvalue_casimirOf (hasEigenvalue_smul_id 0)
  have hv : (((0 : ℝ) : ℂ) ^ 2 + 1) / 4 = 1 / 4 := by push_cast; ring
  rw [hv] at h
  simpa using h

/-- `r = 1` gives `½`, strictly above the floor, as `casimir_eigenvalue_ge_quarter` allows. -/
theorem casimir_floor_exceeded :
    Module.End.HasEigenvalue (casimirOf ((1 : ℝ) • LinearMap.id : ℂ →ₗ[ℂ] ℂ)) (1 / 2) ∧
      (1 / 4 : ℝ) ≤ (1 / 2 : ℂ).re := by
  have h := hasEigenvalue_casimirOf (hasEigenvalue_smul_id 1)
  have hv : (((1 : ℝ) : ℂ) ^ 2 + 1) / 4 = 1 / 2 := by push_cast; ring
  rw [hv] at h
  refine ⟨by simpa using h, ?_⟩
  have := (casimir_eigenvalue_ge_quarter (isSymmetric_smul_id 1) (by simpa using h)).2
  simpa using this

/-! ## T3 — the photon is not tempered -/

theorem photon_not_tempered_two :
    ¬ ∃ θ : ℝ, ((3 : ℝ) : ℂ) = iharaEigC 2 (1 / 2 + (θ : ℂ) * I) ∧
        (casimir (1 / 2 + (θ : ℂ) * I)).im = 0 ∧ 1 / 4 ≤ (casimir (1 / 2 + (θ : ℂ) * I)).re := by
  rw [← ramanujan_iff_casimir_floor (by norm_num) 3]
  intro h
  have hoff := (photon_off_circle (q := 2) (by norm_num) (by norm_num)).1
  rw [abs_of_pos (by norm_num : (0 : ℝ) < 3)] at h
  linarith

/-! ## T4 — the constant function sits at the floor -/

theorem creA_annA_const (w : ℝ) :
    RiemannHypothesis.Oscillator.creA (RiemannHypothesis.Oscillator.annA (fun _ => (1 : ℝ))) w = 1 / 4 := by
  have h := RHClose.CasimirHinge.creA_annA_cosh 0 w
  have hf : (fun v : ℝ => Real.cosh (0 * v)) = fun _ => (1 : ℝ) := by
    funext v; simp
  rw [hf] at h
  rw [h]
  simp

/-! ## T5 — the two normalizations of the Pólya density agree -/

theorem polyaDensity_even (u : ℝ) :
    RHClose.PolyaProbability.polyaDensity (-u) = RHClose.PolyaProbability.polyaDensity u := by
  unfold RHClose.PolyaProbability.polyaDensity
  rw [RiemannHypothesis.PolyaKernel.polya_even, show -u / 2 = -(u / 2) by ring, Real.cosh_neg]

theorem integral_polyaDensity_eq_two_halfLine :
    (∫ u, RHClose.PolyaProbability.polyaDensity u) =
      2 * ∫ u in Set.Ioi (0 : ℝ), RHClose.PolyaProbability.polyaDensity u := by
  have hint := RHClose.PolyaProbability.polyaDensity_integrable
  rw [← setIntegral_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ)),
    setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi hint.integrableOn
      hint.integrableOn]
  have h := integral_comp_neg_Ioi (0 : ℝ) RHClose.PolyaProbability.polyaDensity
  rw [neg_zero] at h
  rw [← h]
  simp only [polyaDensity_even]
  ring

/-- **The (7.4) route gives half-line mass `½`.** -/
theorem halfLine_mass_from_cosTransform :
    (∫ u in Set.Ioi (0 : ℝ), RHClose.PolyaProbability.polyaDensity u) = 1 / 2 := by
  have h := RHClose.CasimirHinge.cosTransform_polyaDensity 0
  simp only [zero_mul, Complex.cos_zero, mul_one] at h
  unfold RHClose.WaveDoor.waveAvg RiemannHypothesis.LeeYangBridge.Xi_line at h
  have e1 : (1 / 2 : ℂ) + (0 + ((1 / 2 : ℝ) : ℂ) * I) * I = 0 := by
    push_cast; ring_nf; rw [I_sq]; ring
  have e2 : (1 / 2 : ℂ) + (0 - ((1 / 2 : ℝ) : ℂ) * I) * I = 1 := by
    push_cast; ring_nf; rw [I_sq]; ring
  rw [e1, e2, RiemannHypothesis.Xi.xi_zero, RiemannHypothesis.Xi.xi_one, integral_complex_ofReal] at h
  have hre := congrArg Complex.re h
  norm_num at hre
  linarith

/-- **Both routes give total mass `1`.** -/
theorem polyaDensity_normalizations_agree :
    (∫ u, RHClose.PolyaProbability.polyaDensity u) = 1 ∧
      2 * (∫ u in Set.Ioi (0 : ℝ), RHClose.PolyaProbability.polyaDensity u) = 1 := by
  refine ⟨RHClose.PolyaProbability.integral_polyaDensity, ?_⟩
  rw [halfLine_mass_from_cosTransform]
  norm_num

end

end RHClose.Verification.CasimirWeldTests

#print axioms RHClose.Verification.CasimirWeldTests.ward_167_2_is_ihara
#print axioms RHClose.Verification.CasimirWeldTests.ward_167_13_is_ihara
#print axioms RHClose.Verification.CasimirWeldTests.casimir_floor_attained
#print axioms RHClose.Verification.CasimirWeldTests.casimir_floor_exceeded
#print axioms RHClose.Verification.CasimirWeldTests.photon_not_tempered_two
#print axioms RHClose.Verification.CasimirWeldTests.creA_annA_const
#print axioms RHClose.Verification.CasimirWeldTests.integral_polyaDensity_eq_two_halfLine
#print axioms RHClose.Verification.CasimirWeldTests.halfLine_mass_from_cosTransform
#print axioms RHClose.Verification.CasimirWeldTests.polyaDensity_normalizations_agree
