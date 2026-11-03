# Similar pairs between bulk areas (P2M:*, FLT:*)

The Prove2me/FLT algebraic-geometry bulk against itself: generic Mathlib-adjacent statements, listed for completeness.

1. score 0.858 (J 0.86, shared weight 22)
   - `WeierstrassCurve.Affine.addX_add_addX_negY_mul_sq'` (theorem) Vendor/FLT/Definitions/Def_TateCurve_XMultAlignment.lean:25
     `(W.toAffine.addX x₁ x₂ (W.toAffine.slope x₁ x₂ y₁ y₂) + W.toAffine.addX x₁ x₂ (W.toAffine.slope x₁ x₂ y₁ (W.toAffine.negY x₂ y₂))) * (x₁ - …`
   - `WeierstrassCurve.Affine.addX_add_addX_negY_mul_sq` (theorem) Vendor/FLT/Definitions/Def_WeierstrassCurve_AddFormula.lean:40
     `(W.addX x₁ x₂ (W.slope x₁ x₂ y₁ y₂) + W.addX x₁ x₂ (W.slope x₁ x₂ y₁ (W.negY x₂ y₂))) * (x₁ - x₂) ^ 2 = 2 * (x₁ * x₂) * (x₁ + x₂) + W.b₂ * …`
   - shared rare: addX, slope, negY, Equation
2. score 0.858 (J 0.86, shared weight 22)
   - `WeierstrassCurve.Affine.addX_add_addX_negY_mul_sq'` (theorem) Vendor/FLT/Definitions/Def_TateCurve_XMultAlignment.lean:25
     `(W.toAffine.addX x₁ x₂ (W.toAffine.slope x₁ x₂ y₁ y₂) + W.toAffine.addX x₁ x₂ (W.toAffine.slope x₁ x₂ y₁ (W.toAffine.negY x₂ y₂))) * (x₁ - …`
   - `WeierstrassCurve.Affine.addX_mul_addX_negY_mul_sq` (theorem) Vendor/FLT/Definitions/Def_WeierstrassCurve_AddFormula.lean:51
     `W.addX x₁ x₂ (W.slope x₁ x₂ y₁ y₂) * W.addX x₁ x₂ (W.slope x₁ x₂ y₁ (W.negY x₂ y₂)) * (x₁ - x₂) ^ 2 = (x₁ * x₂) ^ 2 - W.b₄ * (x₁ * x₂) - W.…`
   - shared rare: addX, slope, negY, Equation
3. score 0.858 (J 0.86, shared weight 22)
   - `WeierstrassCurve.Affine.addX_add_addX_negY_mul_sq'` (theorem) Vendor/FLT/Definitions/Def_TateCurve_XMultAlignment.lean:25
     `(W.toAffine.addX x₁ x₂ (W.toAffine.slope x₁ x₂ y₁ y₂) + W.toAffine.addX x₁ x₂ (W.toAffine.slope x₁ x₂ y₁ (W.toAffine.negY x₂ y₂))) * (x₁ - …`
   - `WeierstrassCurve.Affine.addX_mul_addX_negY_mul_sq'` (theorem) Vendor/FLT/Definitions/Def_WeierstrassCurve_DivPolyMulFormula.lean:1214
     `W.toAffine.addX x₁ x₂ (W.toAffine.slope x₁ x₂ y₁ y₂) * W.toAffine.addX x₁ x₂ (W.toAffine.slope x₁ x₂ y₁ (W.toAffine.negY x₂ y₂)) * (x₁ - x₂…`
   - shared rare: addX, slope, negY, Equation
4. score 0.856 (J 0.86, shared weight 40)
   - `kmf2_fiber_not_isStandardSmooth_dualNumber_of_standardSmooth_case` (theorem) Vendor/P2M/Definitions/Def_Mathlib_RingTheory_SmoothFieldFiberRegularStalksStandardSmoothReduction.lean:118
     `¬ Algebra.IsStandardSmooth ℚ (DualNumber ℚ)`
   - `isRegularLocalRing_localization_atPrime_of_isStandardSmooth` (theorem) Vendor/P2M/Theorems/Thm_isRegularLocalRing_localization_atPrime_of_isStandardSmooth.lean:12
     `IsRegularLocalRing (Localization.AtPrime q)`
   - shared rare: IsStandardSmooth, AtPrime, IsPrime, IsRegularLocalRing, Ideal
5. score 0.838 (J 0.84, shared weight 40)
   - `kmf2_fiber_input_of_standardSmooth_case` (theorem) Vendor/P2M/Definitions/Def_Mathlib_RingTheory_SmoothFieldFiberRegularStalksStandardSmoothReduction.lean:21
     `SmoothFieldFiberRegularStalksInput.{u}`
   - `isRegularLocalRing_localization_atPrime_of_isStandardSmooth` (theorem) Vendor/P2M/Theorems/Thm_isRegularLocalRing_localization_atPrime_of_isStandardSmooth.lean:12
     `IsRegularLocalRing (Localization.AtPrime q)`
   - shared rare: IsStandardSmooth, AtPrime, IsPrime, IsRegularLocalRing, Ideal
6. score 0.838 (J 0.84, shared weight 40)
   - `kmf2_fiber_standardSmooth_case_of_input` (theorem) Vendor/P2M/Definitions/Def_Mathlib_RingTheory_SmoothFieldFiberRegularStalksStandardSmoothReduction.lean:53
     `IsRegularLocalRing (Localization.AtPrime q)`
   - `isRegularLocalRing_localization_atPrime_of_isStandardSmooth` (theorem) Vendor/P2M/Theorems/Thm_isRegularLocalRing_localization_atPrime_of_isStandardSmooth.lean:12
     `IsRegularLocalRing (Localization.AtPrime q)`
   - shared rare: IsStandardSmooth, AtPrime, IsPrime, IsRegularLocalRing, Ideal
7. score 0.830 (J 0.83, shared weight 34)
   - `RHLinalg.hermForm_specMap` (theorem) Vendor/P2M/Theorems/Thm_RHLinalg_hermForm_specMap.lean:13
     `RCLike.re (star x ⬝ᵥ (specMap hA f *ᵥ x)) = ∑ i, f (hA.eigenvalues i) * ‖(star (hA.eigenvectorUnitary : Matrix n n 𝕜) *ᵥ x) i‖ ^ 2`
   - `Zeta23.MV.star_dotProduct_mulVec_eq` (theorem) Vendor/P2M/Theorems/Thm_Zeta23_MV_star_dotProduct_mulVec_eq.lean:31
     `star x ⬝ᵥ (A *ᵥ x) = ((∑ i, hA.eigenvalues i * ‖(star (hA.eigenvectorUnitary : Matrix ι ι ℂ) *ᵥ x) i‖ ^ 2 : ℝ) : ℂ)`
   - shared rare: eigenvectorUnitary, eigenvalues, IsHermitian, star
8. score 0.828 (J 0.83, shared weight 25)
   - `dualIsogenyExistence_bot` (theorem) Vendor/FLT/Definitions/Def_DualIsogenyAPI.lean:281
     `DualIsogenyExistence (⊥ : Subring (AddMonoid.End A))`
   - `gate_dualIsogenyExistence_of_charPoly_bot` (theorem) Vendor/FLT/Definitions/Def_DualIsogenyExistence.lean:177
     `DualIsogenyExistence (⊥ : Subring (AddMonoid.End A))`
   - shared rare: DualIsogenyExistence, Subring, ⊥, End
9. score 0.820 (J 0.82, shared weight 31)
   - `kmf2_polyasc_gate_input_clause_mvPolynomial` (theorem) Vendor/P2M/Definitions/Def_Mathlib_RingTheory_KmfloorsFiberPolynomialRegularAscent.lean:258
     `Algebra.Smooth k (MvPolynomial (Fin n) k) ∧ ∀ (P : Ideal (MvPolynomial (Fin n) k)) [P.IsPrime], IsRegularLocalRing (Localization.AtPrime P)`
   - `isRegularLocalRing_localization_atPrime_mvPolynomial` (theorem) Vendor/P2M/Theorems/Thm_isRegularLocalRing_localization_atPrime_mvPolynomial.lean:11
     `IsRegularLocalRing (Localization.AtPrime q)`
   - shared rare: AtPrime, IsPrime, MvPolynomial, IsRegularLocalRing, Ideal
10. score 0.819 (J 0.82, shared weight 29)
   - `ModularCurve.TateVeluRing.veluYR` (def) Vendor/FLT/Definitions/Def_ModularCurve_TateVeluRing.lean:91
     `(S : Finset (A × A)) (x y : A) : A`
   - `WeierstrassCurve.veluY` (def) Vendor/FLT/Definitions/Def_WeierstrassCurve_VeluPointMap.lean:51
     `(S : Finset (F × F)) (x y : F) : F`
   - shared rare: veluT, veluU, veluGx, veluGy
11. score 0.794 (J 0.79, shared weight 34)
   - `AlgebraicCurve.frobeniusPushforwardDegZero` (def) Vendor/FLT/Definitions/Def_AlgebraicCurve_FrobeniusEndoPic0.lean:179
     `(hφ : φ.toRingHom.IsIntegral) : Divisor.degZero (K := K) (F := F) →+ Divisor.degZero (K := K) (F := F)`
   - `AlgebraicCurve.Pic0.pushforwardAlongDegZero` (def) Vendor/FLT/Definitions/Def_Isogeny_ConditionalCurrency.lean:20
     `: Divisor.degZero (K := K) (F := F') →+ Divisor.degZero (K := K) (F := F)`
   - shared rare: pushforwardAlong_mem_degZero, domRestrict, pushforwardAlong, codRestrict, degZero
12. score 0.792 (J 0.79, shared weight 20)
   - `dualIsogenyExistence_bot` (theorem) Vendor/FLT/Definitions/Def_DualIsogenyAPI.lean:281
     `DualIsogenyExistence (⊥ : Subring (AddMonoid.End A))`
   - `charPoly_of_dualIsogenyExistence` (theorem) Vendor/FLT/Definitions/Def_DualIsogenyExistence.lean:106
     `∃ t n : ℤ, φ * φ = (t : AddMonoid.End A) * φ - (n : AddMonoid.End A) ∧ 0 ≤ n`
   - shared rare: DualIsogenyExistence, Subring, End
13. score 0.785 (J 0.79, shared weight 37)
   - `AlgebraicCurve.Place.exists_toValuationSubring_eq_comap_ringHom_of_isSeparable` (theorem) Vendor/FLT/Theorems/Thm_AlgebraicCurve_Place_exists_toValuationSubring_eq_comap_ringHom_of_isSeparable.lean:6
     `∃ v : AlgebraicCurve.Place K F, v.toValuationSubring = w.comap φ`
   - `AlgebraicCurve.Place.exists_toValuationSubring_eq_comap_ringHom` (theorem) Vendor/P2M/Theorems/Thm_AlgebraicCurve_Place_exists_toValuationSubring_eq_comap_ringHom.lean:9
     `∃ v : AlgebraicCurve.Place K F, v.toValuationSubring = w.comap φ`
   - shared rare: ValuationSubring, comap, adjoin, FiniteDimensional
14. score 0.782 (J 0.78, shared weight 21)
   - `AlgebraicCurve.Place.deg_eq_one_of_isAlgClosed_of_finite` (theorem) Vendor/FLT/Definitions/Def_AlgebraicCurve_IsCurveOver.lean:50
     `v.deg = 1`
   - `P2M.Dup.AlgebraicCurve.Place.deg_eq_one_of_isAlgClosed_of_finite` (theorem) Vendor/P2M/Theorems/Thm_P2M_Dup_AlgebraicCurve_Place_deg_eq_one_of_isAlgClosed_of_finite.lean:13
     `v.deg = 1`
   - shared rare: deg, ResidueField
15. score 0.775 (J 0.77, shared weight 38)
   - `SmoothFieldFiberRegularStalks.isRegularLocalRing_localization_atPrime_of_etale` (theorem) Vendor/P2M/Definitions/Def_Mathlib_RingTheory_SmoothAlgebraOverFieldRegularStalks.lean:55
     `IsRegularLocalRing (Localization.AtPrime p)`
   - `isRegularLocalRing_localization_atPrime_of_etale_of_comap` (theorem) Vendor/P2M/Theorems/Thm_isRegularLocalRing_localization_atPrime_of_etale_of_comap.lean:11
     `IsRegularLocalRing (Localization.AtPrime q)`
   - shared rare: Etale, AtPrime, IsPrime, IsRegularLocalRing, Ideal
16. score 0.774 (J 0.77, shared weight 20)
   - `AlgebraicCurve.IsFrobeniusEndo.restrictAlong_injective` (theorem) Vendor/FLT/Definitions/Def_AlgebraicCurve_FrobeniusEndoPic0.lean:35
     `Function.Injective (Place.restrictAlong φ hφ)`
   - `P2M.Dup.AlgebraicCurve.IsFrobeniusEndo.restrictAlong_injective` (theorem) Vendor/P2M/Theorems/Thm_P2M_Dup_AlgebraicCurve_IsFrobeniusEndo_restrictAlong_injective.lean:12
     `Function.Injective (AlgebraicCurve.Place.restrictAlong φ hφ)`
   - shared rare: IsFrobeniusEndo, restrictAlong, IsIntegral
17. score 0.770 (J 0.79, shared weight 18)
   - `WeierstrassCurve.Affine.addX_sub_addX_negY_mul_sq` (lemma) Vendor/FLT/Definitions/Def_TateCurve_TorsionParametrization.lean:23
     `(W.toAffine.addX x₁ x₂ (W.toAffine.slope x₁ x₂ y₁ y₂) - W.toAffine.addX x₁ x₂ (W.toAffine.slope x₁ x₂ y₁ (W.toAffine.negY x₂ y₂))) * (x₁ - …`
   - `WeierstrassCurve.Affine.addX_add_addX_negY_mul_sq` (theorem) Vendor/FLT/Definitions/Def_WeierstrassCurve_AddFormula.lean:40
     `(W.addX x₁ x₂ (W.slope x₁ x₂ y₁ y₂) + W.addX x₁ x₂ (W.slope x₁ x₂ y₁ (W.negY x₂ y₂))) * (x₁ - x₂) ^ 2 = 2 * (x₁ * x₂) * (x₁ + x₂) + W.b₂ * …`
   - shared rare: addX, slope, negY
18. score 0.770 (J 0.79, shared weight 18)
   - `WeierstrassCurve.Affine.addX_sub_addX_negY_mul_sq` (lemma) Vendor/FLT/Definitions/Def_TateCurve_TorsionParametrization.lean:23
     `(W.toAffine.addX x₁ x₂ (W.toAffine.slope x₁ x₂ y₁ y₂) - W.toAffine.addX x₁ x₂ (W.toAffine.slope x₁ x₂ y₁ (W.toAffine.negY x₂ y₂))) * (x₁ - …`
   - `WeierstrassCurve.Affine.addX_mul_addX_negY_mul_sq` (theorem) Vendor/FLT/Definitions/Def_WeierstrassCurve_AddFormula.lean:51
     `W.addX x₁ x₂ (W.slope x₁ x₂ y₁ y₂) * W.addX x₁ x₂ (W.slope x₁ x₂ y₁ (W.negY x₂ y₂)) * (x₁ - x₂) ^ 2 = (x₁ * x₂) ^ 2 - W.b₄ * (x₁ * x₂) - W.…`
   - shared rare: addX, slope, negY
19. score 0.770 (J 0.79, shared weight 18)
   - `WeierstrassCurve.Affine.addX_sub_addX_negY_mul_sq` (lemma) Vendor/FLT/Definitions/Def_TateCurve_TorsionParametrization.lean:23
     `(W.toAffine.addX x₁ x₂ (W.toAffine.slope x₁ x₂ y₁ y₂) - W.toAffine.addX x₁ x₂ (W.toAffine.slope x₁ x₂ y₁ (W.toAffine.negY x₂ y₂))) * (x₁ - …`
   - `WeierstrassCurve.Affine.addX_mul_addX_negY_mul_sq'` (theorem) Vendor/FLT/Definitions/Def_WeierstrassCurve_DivPolyMulFormula.lean:1214
     `W.toAffine.addX x₁ x₂ (W.toAffine.slope x₁ x₂ y₁ y₂) * W.toAffine.addX x₁ x₂ (W.toAffine.slope x₁ x₂ y₁ (W.toAffine.negY x₂ y₂)) * (x₁ - x₂…`
   - shared rare: addX, slope, negY
20. score 0.762 (J 0.77, shared weight 18)
   - `WeierstrassCurve.Affine.FunctionField.algHom_ext` (theorem) Vendor/FLT/Definitions/Def_EllipticCurve_FunctionFieldPullback.lean:372
     `φ = ψ`
   - `WeierstrassCurve.Affine.polyToFunctionField` (def) Vendor/FLT/Definitions/Def_WeierstrassCurve_FunctionFieldQuadratic.lean:17
     `(W : Affine F) : F[X] →+* W.FunctionField`
   - shared rare: CoordinateRing, FunctionField, comp
21. score 0.762 (J 0.76, shared weight 18)
   - `FLT.DivisorConvolution.BesgeCertificate.sum_split` (theorem) Vendor/FLT/Definitions/Def_NumberTheory_DivisorConvolution.lean:285
     `∑ x ∈ Sols N, F x = ∑ x ∈ (Sols N).filter (fun x => g x < h x), F x + ∑ x ∈ (Sols N).filter (fun x => h x = g x), F x + ∑ x ∈ (Sols N).filt…`
   - `TateCurve.sum_Sols_filter_add_eq_top` (theorem) Vendor/FLT/Definitions/Def_TateCurve_DefectLines.lean:1018
     `∑ x ∈ (Sols N).filter (fun x => x.1 + x.2.2.1 = N), f x = ∑ a ∈ Finset.Ico 1 N, f (a, 1, N - a, 1)`
   - shared rare: AddCommMonoid, Sols
22. score 0.754 (J 0.75, shared weight 64)
   - `ModularCurve.ModularPolynomialData.fibrePoly_j_eq_prod_veluQuotient_j` (theorem) Vendor/FLT/Theorems/Thm_ModularCurve_ModularPolynomialData_fibrePoly_j_eq_prod_veluQuotient_j.lean:20
     `fibrePoly data.Φ W.j = ∏ i, (X - C (@WeierstrassCurve.j K _ (W.veluQuotient (W.oddOrderSummingSet (Q i) (ℓ / 2))) ⟨isUnit_iff_ne_zero.mpr (…`
   - `WeierstrassCurve.exists_enum_cyclicKernels_veluQuotient_discriminant_ne_zero` (theorem) Vendor/FLT/Theorems/Thm_WeierstrassCurve_exists_enum_cyclicKernels_veluQuotient_discriminant_ne_zero.lean:13
     `W.toAffine.Point, (∀ i, addOrderOf (Q i) = ℓ) ∧ (Function.Injective fun i => AddSubgroup.zmultiples (Q i)) ∧ ∀ i, (W.veluQuotient (W.oddOrd…`
   - shared rare: oddOrderSummingSet, zmultiples, veluQuotient, addOrderOf
23. score 0.752 (J 0.75, shared weight 27)
   - `ModularCurve.TateVeluRing.veluYR` (def) Vendor/FLT/Definitions/Def_ModularCurve_TateVeluRing.lean:91
     `(S : Finset (A × A)) (x y : A) : A`
   - `WeierstrassCurve.veluYNum` (def) Vendor/FLT/Definitions/Def_WeierstrassCurve_VeluPointMap.lean:23
     `(x₀ y₀ x y : R) : R`
   - shared rare: veluT, veluU, veluGx, veluGy
24. score 0.740 (J 0.74, shared weight 23)
   - `FLT.DivisorConvolution.BesgeCertificate.sum_slice_diag` (theorem) Vendor/FLT/Definitions/Def_NumberTheory_DivisorConvolution.lean:394
     `∑ x ∈ (Sols N).filter (fun x => x.1 = x.2.2.1), F x = ∑ p ∈ N.divisorsAntidiagonal, ∑ b ∈ Finset.Ico 1 p.2, F (p.1, b, p.1, p.2 - b)`
   - `TateCurve.sum_Sols_filter_add_eq_top` (theorem) Vendor/FLT/Definitions/Def_TateCurve_DefectLines.lean:1018
     `∑ x ∈ (Sols N).filter (fun x => x.1 + x.2.2.1 = N), f x = ∑ a ∈ Finset.Ico 1 N, f (a, 1, N - a, 1)`
   - shared rare: AddCommMonoid, Ico, Sols
25. score 0.730 (J 0.73, shared weight 26)
   - `AlgebraicCurve.RationalFunctionField.eq_ofHeightOneSpectrum_or_eq_placeInfty` (theorem) Vendor/P2M/Definitions/Def_AlgebraicCurve_RatFuncPlaceClassification.lean:48
     `(∃ w : HeightOneSpectrum K[X], v = Place.ofHeightOneSpectrum w) ∨ v = placeInfty K`
   - `P2M.Dup.AlgebraicCurve.RationalFunctionField.placeInfty_ne_ofHeightOneSpectrum` (theorem) Vendor/P2M/Theorems/Thm_P2M_Dup_AlgebraicCurve_RationalFunctionField_placeInfty_ne_ofHeightOneSpectrum.lean:17
     `placeInfty K ≠ Place.ofHeightOneSpectrum w`
   - shared rare: placeInfty, ofHeightOneSpectrum, RatFunc, HeightOneSpectrum
26. score 0.720 (J 0.72, shared weight 26)
   - `AlgebraicCurve.hasPrincipalDivisors_of_finiteDimensional_ratFunc` (theorem) Vendor/FLT/Theorems/Thm_AlgebraicCurve_hasPrincipalDivisors_of_finiteDimensional_ratFunc.lean:10
     `HasPrincipalDivisors K F'`
   - `AlgebraicCurve.hasPrincipalDivisors_of_finiteDimensional_of_isSeparable` (theorem) Vendor/P2M/Theorems/Thm_AlgebraicCurve_hasPrincipalDivisors_of_finiteDimensional_of_isSeparable.lean:14
     `HasPrincipalDivisors K E`
   - shared rare: RatFunc, HasPrincipalDivisors, IsScalarTower, FiniteDimensional
27. score 0.719 (J 0.72, shared weight 25)
   - `kmf2_fiber_isRegularLocalRing_localization_atPrime_polynomial` (theorem) Vendor/P2M/Definitions/Def_Mathlib_RingTheory_SmoothFieldFiberRegularStalksStandardSmoothReduction.lean:82
     `IsRegularLocalRing (Localization.AtPrime p)`
   - `isRegularLocalRing_localization_atPrime_mvPolynomial` (theorem) Vendor/P2M/Theorems/Thm_isRegularLocalRing_localization_atPrime_mvPolynomial.lean:11
     `IsRegularLocalRing (Localization.AtPrime q)`
   - shared rare: AtPrime, IsPrime, IsRegularLocalRing, Ideal
28. score 0.713 (J 0.71, shared weight 51)
   - `ModularCurve.KatzLevelPForm` (structure) Vendor/FLT/Definitions/Def_ModularCurve_KatzLevelP.lean:164
     `(R : Type u) [CommRing R] (p : ℕ) (k : ℤ) : Type (u + 1)`
   - `KatzModularForm` (structure) Vendor/FLT/Definitions/Def_ModularForm_KatzLevelOne.lean:10
     `(R : Type u) [CommRing R] (k : ℤ) : Type (u + 1)`
   - shared rare: map_toFun, toFun_variableChange, VariableChange, toFun, IsUnit
29. score 0.712 (J 0.71, shared weight 26)
   - `AlgebraicCurve.RationalFunctionField.exists_forall_ne_ofHeightOneSpectrum` (theorem) Vendor/FLT/Theorems/Thm_AlgebraicCurve_RationalFunctionField_exists_forall_ne_ofHeightOneSpectrum.lean:7
     `∃ v : Place K (RatFunc K), ∀ w : IsDedekindDomain.HeightOneSpectrum (Polynomial K), v ≠ Place.ofHeightOneSpectrum w`
   - `AlgebraicCurve.RationalFunctionField.eq_placeInfty_iff_forall_ne_ofHeightOneSpectrum` (theorem) Vendor/P2M/Theorems/Thm_AlgebraicCurve_RationalFunctionField_eq_placeInfty_iff_forall_ne_ofHeightOneSpectrum.lean:16
     `v = placeInfty K ↔ ∀ w : IsDedekindDomain.HeightOneSpectrum (Polynomial K), v ≠ Place.ofHeightOneSpectrum w`
   - shared rare: ofHeightOneSpectrum, RatFunc, HeightOneSpectrum
30. score 0.712 (J 0.71, shared weight 26)
   - `AlgebraicCurve.RationalFunctionField.exists_forall_ne_ofHeightOneSpectrum` (theorem) Vendor/FLT/Theorems/Thm_AlgebraicCurve_RationalFunctionField_exists_forall_ne_ofHeightOneSpectrum.lean:7
     `∃ v : Place K (RatFunc K), ∀ w : IsDedekindDomain.HeightOneSpectrum (Polynomial K), v ≠ Place.ofHeightOneSpectrum w`
   - `P2M.Dup.AlgebraicCurve.RationalFunctionField.eq_ofHeightOneSpectrum_or_eq_placeInfty` (theorem) Vendor/P2M/Theorems/Thm_P2M_Dup_AlgebraicCurve_RationalFunctionField_eq_ofHeightOneSpectrum_or_eq_placeInfty.lean:17
     `(∃ w : IsDedekindDomain.HeightOneSpectrum (Polynomial K), v = Place.ofHeightOneSpectrum w) ∨ v = placeInfty K`
   - shared rare: ofHeightOneSpectrum, RatFunc, HeightOneSpectrum
31. score 0.706 (J 0.71, shared weight 28)
   - `FLT.DivisorConvolution.BesgeCertificate.sum_slice_diag` (theorem) Vendor/FLT/Definitions/Def_NumberTheory_DivisorConvolution.lean:394
     `∑ x ∈ (Sols N).filter (fun x => x.1 = x.2.2.1), F x = ∑ p ∈ N.divisorsAntidiagonal, ∑ b ∈ Finset.Ico 1 p.2, F (p.1, b, p.1, p.2 - b)`
   - `TateCurve.sum_Sols3_eq_sum_fiber` (theorem) Vendor/FLT/Definitions/Def_TateCurve_DefectLines.lean:1212
     `∑ y ∈ Sols3 N, φ y = ∑ i ∈ Finset.Ico 1 N, ∑ p ∈ i.divisorsAntidiagonal, ∑ x ∈ Sols (N - i), φ (p, x)`
   - shared rare: divisorsAntidiagonal, AddCommMonoid, Ico, Sols
32. score 0.702 (J 0.70, shared weight 21)
   - `AlgebraicCurve.Place.deg_ne_zero_of_finiteDimensional_adjoin` (theorem) Vendor/FLT/Theorems/Thm_AlgebraicCurve_Place_deg_ne_zero_of_finiteDimensional_adjoin.lean:7
     `v.deg ≠ 0`
   - `AlgebraicCurve.finiteDimensional_adjoin_of_transcendental` (theorem) Vendor/P2M/Theorems/Thm_AlgebraicCurve_finiteDimensional_adjoin_of_transcendental.lean:11
     `FiniteDimensional (IntermediateField.adjoin K ({t} : Set F)) F`
   - shared rare: Transcendental, adjoin, FiniteDimensional
33. score 0.701 (J 0.70, shared weight 18)
   - `WeierstrassCurve.Affine.CoordinateRing.XYIdeal_isMaximal` (theorem) Vendor/FLT/Definitions/Def_EllipticCurve_FunctionFieldPullback.lean:64
     `(XYIdeal W a (C b)).IsMaximal`
   - `P2M.Dup.WeierstrassCurve.Affine.CoordinateRing.XYIdeal_isMaximal` (theorem) Vendor/FLT/Theorems/Thm_WeierstrassCurve_Affine_CoordinateRing_XYIdeal_isMaximal.lean:8
     `(XYIdeal W a (C b)).IsMaximal`
   - shared rare: XYIdeal, IsMaximal, Equation
34. score 0.698 (J 0.70, shared weight 52)
   - `ModularCurve.ModularPolynomialData.isRoot_map_j_veluQuotient_j_of_addOrderOf_eq` (theorem) Vendor/FLT/Theorems/Thm_ModularCurve_ModularPolynomialData_isRoot_map_j_veluQuotient_j_of_addOrderOf_eq.lean:16
     `haveI : (W.veluQuotient (W.oddOrderSummingSet Q n)).IsElliptic`
   - `WeierstrassCurve.zmultiples_eq_of_veluQuotient_j_eq_of_transcendental` (theorem) Vendor/FLT/Theorems/Thm_WeierstrassCurve_zmultiples_eq_of_veluQuotient_j_eq_of_transcendental.lean:17
     `AddSubgroup.zmultiples Q = AddSubgroup.zmultiples Q'`
   - shared rare: HahnSeries, oddOrderSummingSet, AlgebraicClosure, haveI, veluQuotient, addOrderOf
35. score 0.697 (J 0.70, shared weight 22)
   - `AlgebraicCurve.isCurveOver_of_transcendental` (theorem) Vendor/P2M/Theorems/Thm_AlgebraicCurve_isCurveOver_of_transcendental.lean:14
     `IsCurveOver K F`
   - `KaehlerDifferential.D_ne_zero_of_transcendental` (theorem) Vendor/P2M/Theorems/Thm_KaehlerDifferential_D_ne_zero_of_transcendental.lean:12
     `KaehlerDifferential.D K F x ≠ 0`
   - shared rare: Transcendental, IsSeparable, adjoin
36. score 0.695 (J 0.69, shared weight 31)
   - `AlgebraicCurve.exists_closedPoint_range_stalk_eq` (theorem) Vendor/P2M/Theorems/Thm_AlgebraicCurve_exists_closedPoint_range_stalk_eq.lean:15
     `letI`
   - `AlgebraicGeometry.isIntegral_of_smoothOfRelativeDimension_one_of_geometricallyIntegral` (theorem) Vendor/P2M/Theorems/Thm_AlgebraicGeometry_isIntegral_of_smoothOfRelativeDimension_one_of_geometricallyIntegral.lean:14
     `IsIntegral C`
   - shared rare: IsProper, SmoothOfRelativeDimension, Scheme, Spec, IsIntegral
37. score 0.692 (J 0.69, shared weight 42)
   - `ZerosBound` (theorem) Vendor/P2M/Theorems/Thm_ZerosBound.lean:18
     `∑ ρ ∈ (finiteSetOfZeros_mono r_lt_one finiteZeros).toFinset, analyticOrderNatAt f ρ ≤ 1 / Real.log (R / r) * Real.log B`
   - `Zeta23.WeilEF.logDeriv_split` (theorem) Vendor/P2M/Theorems/Thm_Zeta23_WeilEF_logDeriv_split.lean:59
     `logDeriv f z = (∑ ρ ∈ (finiteSetOfZeros_mono hr1 hfin).toFinset, (analyticOrderNatAt f ρ : ℂ) / (z - ρ)) + logDeriv (Cf r f) z`
   - shared rare: finiteSetOfZeros_mono, SetOfZeros, toFinset, AnalyticOnNhd, closedBall
38. score 0.692 (J 0.81, shared weight 15)
   - `ModularCurve.Point.heq_nsmul` (theorem) Vendor/FLT/Definitions/Def_ModularCurve_ModuliPoint.lean:65
     `HEq (n • S) (n • T)`
   - `WeierstrassCurve.Affine.Point.zero_heq_zero` (theorem) Vendor/FLT/Definitions/Def_WeierstrassCurve_MapPoint.lean:84
     `HEq (0 : V'.Point) (0 : V.Point)`
   - shared rare: HEq, Affine
39. score 0.691 (J 0.69, shared weight 22)
   - `AlgebraicCurve.hasPrincipalDivisors_of_transcendental_of_isSeparable` (theorem) Vendor/P2M/Theorems/Thm_AlgebraicCurve_hasPrincipalDivisors_of_transcendental_of_isSeparable.lean:14
     `HasPrincipalDivisors K F`
   - `KaehlerDifferential.D_ne_zero_of_transcendental` (theorem) Vendor/P2M/Theorems/Thm_KaehlerDifferential_D_ne_zero_of_transcendental.lean:12
     `KaehlerDifferential.D K F x ≠ 0`
   - shared rare: Transcendental, IsSeparable, adjoin
40. score 0.687 (J 0.74, shared weight 17)
   - `AlgebraicCurve.IsFrobeniusEndo.ramificationIndexAlong_eq` (theorem) Vendor/FLT/Definitions/Def_AlgebraicCurve_FrobeniusEndoPic0.lean:54
     `Place.ramificationIndexAlong φ w = ℓ`
   - `P2M.Dup.AlgebraicCurve.IsFrobeniusEndo.ramificationIndexAlong_eq` (theorem) Vendor/P2M/Theorems/Thm_P2M_Dup_AlgebraicCurve_IsFrobeniusEndo_ramificationIndexAlong_eq.lean:12
     `AlgebraicCurve.Place.ramificationIndexAlong φ w = ℓ`
   - shared rare: ramificationIndexAlong, IsFrobeniusEndo
41. score 0.672 (J 0.67, shared weight 64)
   - `ModularCurve.ModularPolynomialData.fibrePoly_j_eq_prod_veluQuotient_j_of_transcendental_of_isAlgClosed` (theorem) Vendor/FLT/Theorems/Thm_ModularCurve_ModularPolynomialData_fibrePoly_j_eq_prod_veluQuotient_j_of_transcendental_of_isAlgClosed.lean:19
     `fibrePoly data.Φ W.j = ∏ i, (X - C (@WeierstrassCurve.j K _ (W.veluQuotient (W.oddOrderSummingSet (Q i) (ℓ / 2))) ⟨isUnit_iff_ne_zero.mpr (…`
   - `WeierstrassCurve.exists_enum_cyclicKernels_veluQuotient_discriminant_ne_zero` (theorem) Vendor/FLT/Theorems/Thm_WeierstrassCurve_exists_enum_cyclicKernels_veluQuotient_discriminant_ne_zero.lean:13
     `W.toAffine.Point, (∀ i, addOrderOf (Q i) = ℓ) ∧ (Function.Injective fun i => AddSubgroup.zmultiples (Q i)) ∧ ∀ i, (W.veluQuotient (W.oddOrd…`
   - shared rare: oddOrderSummingSet, zmultiples, veluQuotient, addOrderOf
42. score 0.672 (J 0.67, shared weight 26)
   - `AlgebraicCurve.Divisor.pushforwardNormFormula_of_isSeparable` (theorem) Vendor/FLT/Theorems/Thm_AlgebraicCurve_Divisor_pushforwardNormFormula_of_isSeparable.lean:9
     `Divisor.PushforwardNormFormula K F F'`
   - `AlgebraicCurve.hasPrincipalDivisors_of_finiteDimensional_of_isSeparable` (theorem) Vendor/P2M/Theorems/Thm_AlgebraicCurve_hasPrincipalDivisors_of_finiteDimensional_of_isSeparable.lean:14
     `HasPrincipalDivisors K E`
   - shared rare: IsSeparable, HasPrincipalDivisors, IsScalarTower, FiniteDimensional
43. score 0.670 (J 0.67, shared weight 32)
   - `AlgebraicCurve.Place.exists_toValuationSubring_eq_comap_ringHom_of_isSeparable` (theorem) Vendor/FLT/Theorems/Thm_AlgebraicCurve_Place_exists_toValuationSubring_eq_comap_ringHom_of_isSeparable.lean:6
     `∃ v : AlgebraicCurve.Place K F, v.toValuationSubring = w.comap φ`
   - `AlgebraicCurve.Place.exists_comap_eq_toValuationSubring` (theorem) Vendor/P2M/Theorems/Thm_AlgebraicCurve_Place_exists_comap_eq_toValuationSubring.lean:11
     `∃ w : Place K F', w.toValuationSubring.comap (algebraMap F F') = v.toValuationSubring`
   - shared rare: IsSeparable, comap, FiniteDimensional
44. score 0.668 (J 0.67, shared weight 22)
   - `ConnesRZFrontier.weilPositive_iff_mathlib_RH` (theorem) Vendor/P2M/Theorems/Thm_ConnesRZFrontier_weilPositive_iff_mathlib_RH.lean:8
     `(∀ g : ℝ → ℂ, ConnesRZ.IsTest g → 0 ≤ (ConnesRZ.weilDistribution (ConnesRZ.conv g (ConnesRZ.starInv g))).re) ↔ RiemannHypothesis`
   - `ConnesRZ.weil_positivity_implies_RH` (theorem) Vendor/P2M/Theorems/Thm_ConnesRZ_weil_positivity_implies_RH.lean:10
     `s.re = 1 / 2`
   - shared rare: weilDistribution, starInv, IsTest, conv
45. score 0.668 (J 0.67, shared weight 22)
   - `ConnesRZFrontier.weilPositive_iff_mathlib_RH` (theorem) Vendor/P2M/Theorems/Thm_ConnesRZFrontier_weilPositive_iff_mathlib_RH.lean:8
     `(∀ g : ℝ → ℂ, ConnesRZ.IsTest g → 0 ≤ (ConnesRZ.weilDistribution (ConnesRZ.conv g (ConnesRZ.starInv g))).re) ↔ RiemannHypothesis`
   - `ConnesRZ.weil_positivity_of_RH` (theorem) Vendor/P2M/Theorems/Thm_ConnesRZ_weil_positivity_of_RH.lean:10
     `0 ≤ (weilDistribution (conv g (starInv g))).re`
   - shared rare: weilDistribution, starInv, IsTest, conv
46. score 0.666 (J 0.67, shared weight 22)
   - `AlgebraicCurve.exists_separating_transcendental_of_perfectField` (theorem) Vendor/P2M/Theorems/Thm_AlgebraicCurve_exists_separating_transcendental_of_perfectField.lean:9
     `∃ t : F, Transcendental K t ∧ FiniteDimensional (IntermediateField.adjoin K ({t} : Set F)) F ∧ Algebra.IsSeparable (IntermediateField.adjoi…`
   - `KaehlerDifferential.D_ne_zero_of_transcendental` (theorem) Vendor/P2M/Theorems/Thm_KaehlerDifferential_D_ne_zero_of_transcendental.lean:12
     `KaehlerDifferential.D K F x ≠ 0`
   - shared rare: Transcendental, IsSeparable, adjoin
47. score 0.664 (J 0.66, shared weight 29)
   - `AddCommGroup.natCard_isAddCyclic_addSubgroup_eq_dedekindPsi_of_addEquiv_torsionBy` (theorem) Vendor/FLT/Theorems/Thm_AddCommGroup_natCard_isAddCyclic_addSubgroup_eq_dedekindPsi_of_addEquiv_torsionBy.lean:10
     `Nat.card {H : AddSubgroup A // IsAddCyclic H ∧ Nat.card H = n} = ModularCurve.dedekindPsi n`
   - `ZMod.natCard_isAddCyclic_addSubgroup_prod_eq_dedekindPsi` (theorem) Vendor/FLT/Theorems/Thm_ZMod_natCard_isAddCyclic_addSubgroup_prod_eq_dedekindPsi.lean:10
     `Nat.card {H : AddSubgroup (ZMod n × ZMod n) // IsAddCyclic H ∧ Nat.card H = n} = ModularCurve.dedekindPsi n`
   - shared rare: dedekindPsi, IsAddCyclic, AddSubgroup
48. score 0.655 (J 0.66, shared weight 31)
   - `RHLinalg.re_trace_mul_eq_eigenvalue_bilinear` (theorem) Vendor/P2M/Theorems/Thm_RHLinalg_re_trace_mul_eq_eigenvalue_bilinear.lean:15
     `RCLike.re (A * B).trace = ∑ k, ∑ l, hA.eigenvalues k * normSqMatrix (star (hA.eigenvectorUnitary : Matrix n n 𝕜) * (hB.eigenvectorUnitary :…`
   - `Zeta23.MV.star_dotProduct_mulVec_eq` (theorem) Vendor/P2M/Theorems/Thm_Zeta23_MV_star_dotProduct_mulVec_eq.lean:31
     `star x ⬝ᵥ (A *ᵥ x) = ((∑ i, hA.eigenvalues i * ‖(star (hA.eigenvectorUnitary : Matrix ι ι ℂ) *ᵥ x) i‖ ^ 2 : ℝ) : ℂ)`
   - shared rare: eigenvectorUnitary, eigenvalues, IsHermitian, star
49. score 0.653 (J 0.65, shared weight 21)
   - `ConnesGreen.weightedEnergy` (def) Vendor/P2M/Definitions/Def_ConnesGreen_canonical_model.lean:76
     `(t : ℝ) (ρ : CriticalZeros) : ℝ`
   - `WeilDefect.ConnesNative.actual_Green_column_energy_summable` (theorem) Vendor/P2M/Theorems/Thm_WeilDefect_ConnesNative_actual_Green_column_energy_summable.lean:6
     `Summable (fun ρ : ConnesRZFrontier.CriticalZeros => (ConnesRZ.zeroMult ρ.1 : ℝ) * WeilDefect.problemOneDirichletEnergy t (WeilDefect.Connes…`
   - shared rare: problemOneDirichletEnergy, actualGreenOrdinate, CriticalZeros
50. score 0.651 (J 0.65, shared weight 22)
   - `FLT.DivisorConvolution.BesgeCertificate.sum_swap₁` (theorem) Vendor/FLT/Definitions/Def_NumberTheory_DivisorConvolution.lean:253
     `∑ x ∈ (Sols N).filter p, F x = ∑ x ∈ (Sols N).filter (fun x => p (swap₁ x)), F (swap₁ x)`
   - `TateCurve.sum_Sols_swap₁` (theorem) Vendor/FLT/Definitions/Def_TateCurve_DefectLines.lean:888
     `∑ x ∈ Sols N, f x = ∑ x ∈ Sols N, f (swap₁ x)`
   - shared rare: swap₁, AddCommMonoid, Sols
51. score 0.649 (J 0.65, shared weight 26)
   - `AlgebraicGeometry.Scheme.TwoAffineOpenCover.specMap` (abbrev) Vendor/P2M/Definitions/Def_AlgebraicGeometry_TwoAffineOpenCover.lean:32
     `(R A : Type u) [CommRing R] [CommRing A] [Algebra R A] : Spec (.of A) ⟶ Spec (.of R)`
   - `FiniteFields.Dwork.specRationalPointAlgHomEquiv` (def) Vendor/P2M/Definitions/Def_FiniteFields_Dwork_Foundations.lean:323
     `(A : Type) [CommRing A] [Algebra k A] (K : Type) [Field K] [Algebra k K] : RationalPoint k (Spec (.of A)) (Spec.map (CommRingCat.ofHom (alg…`
   - shared rare: ofHom, Spec
52. score 0.638 (J 0.81, shared weight 14)
   - `IsDedekindDomain.HeightOneSpectrum.exists_adicValued_sub_lt_of_adicCompletionInteger` (theorem) Vendor/FLT/Definitions/Def_DedekindDomain_AdicValuation_InlineSpecific.lean:276
     `∃a, Valued.v ((algebraMap A K a) - (x : v.adicCompletion K)) < γ.val`
   - `AlgebraicCurve.kwHgfV352_exists_sub_mem_adicCompletionIntegers` (theorem) Vendor/P2M/Definitions/Def_AlgebraicCurve_PlaceCompletion.lean:481
     `∃ x : E, algebraMap E v.adicCompletion x - xh ∈ v.adicCompletionIntegers`
   - shared rare: adicCompletionIntegers, adicCompletion
53. score 0.638 (J 0.81, shared weight 14)
   - `IsDedekindDomain.HeightOneSpectrum.algebraMap_completionIntegers` (lemma) Vendor/FLT/Definitions/Def_DedekindDomain_AdicValuation_InlineSpecific.lean:305
     `(algebraMap A (v.adicCompletionIntegers K) x) = (algebraMap A (v.adicCompletion K) x)`
   - `AlgebraicCurve.kwHgfV352_exists_sub_mem_adicCompletionIntegers` (theorem) Vendor/P2M/Definitions/Def_AlgebraicCurve_PlaceCompletion.lean:481
     `∃ x : E, algebraMap E v.adicCompletion x - xh ∈ v.adicCompletionIntegers`
   - shared rare: adicCompletionIntegers, adicCompletion
54. score 0.629 (J 0.63, shared weight 91)
   - `CerednikDrinfeld.forall_exists_natCard_eq_image_setOf_comp_eq_star_smul_ofFiniteIdele_mul_of_mem_primeHeckeSet` (theorem) Vendor/FLT/Theorems/Thm_CerednikDrinfeld_forall_exists_natCard_eq_image_setOf_comp_eq_star_smul_ofFiniteIdele_mul_of_mem_primeHeckeSet.lean:21
     `∃ C : AddSubgroup (W'.baseChange κ).toAffine.Point, (C : Set (W'.baseChange κ).toAffine.Point).Finite ∧ Nat.card C = r ∧ θ₁ '' {e : ↥(Weier…`
   - `WeierstrassCurve.exists_quotient_dualPair_kernelIdealSet_comp_eq` (theorem) Vendor/FLT/Theorems/Thm_WeierstrassCurve_exists_quotient_dualPair_kernelIdealSet_comp_eq.lean:18
     `∃ (V : WeierstrassCurve κ) (_ : V.IsElliptic) (φ : (W.baseChange κ).toAffine.Point →+ (V.baseChange κ).toAffine.Point) (_ : φ ∈ Weierstrass…`
   - shared rare: kernelIdealSet, rationalEndSubring, IsAlgebraic, rationalHomSet, CharP, AddSubgroup, End, baseChange
55. score 0.623 (J 0.66, shared weight 17)
   - `ModularCurve.SpecialFibreRelation` (def) Vendor/FLT/Definitions/Def_HeckeGalois_EichlerShimura.lean:208
     `(ℓ : ℕ) (hℓ : ℓ.Prime) (F : J' →+ J') : Prop`
   - `ModularCurve.specialFibreRelation_of_decomp_of_verFrob_aux` (theorem) Vendor/FLT/Definitions/Def_ModularCurve_CharLSpecialFibrePic0ForallMBridge.lean:19
     `SpecialFibreRelation J' ℓ hℓ F`
   - shared rare: J', heckeGen
56. score 0.623 (J 0.62, shared weight 23)
   - `AlgebraicCurve.RationalFunctionField.exists_forall_ne_ofHeightOneSpectrum` (theorem) Vendor/FLT/Theorems/Thm_AlgebraicCurve_RationalFunctionField_exists_forall_ne_ofHeightOneSpectrum.lean:7
     `∃ v : Place K (RatFunc K), ∀ w : IsDedekindDomain.HeightOneSpectrum (Polynomial K), v ≠ Place.ofHeightOneSpectrum w`
   - `P2M.Dup.AlgebraicCurve.RationalFunctionField.placeInfty_ne_ofHeightOneSpectrum` (theorem) Vendor/P2M/Theorems/Thm_P2M_Dup_AlgebraicCurve_RationalFunctionField_placeInfty_ne_ofHeightOneSpectrum.lean:17
     `placeInfty K ≠ Place.ofHeightOneSpectrum w`
   - shared rare: ofHeightOneSpectrum, RatFunc, HeightOneSpectrum
57. score 0.619 (J 0.62, shared weight 24)
   - `ConnesGreen.arch_convolution_re_eq_gamma_density` (theorem) Vendor/P2M/Theorems/Thm_ConnesGreen_arch_convolution_re_eq_gamma_density.lean:9
     `(archTerm (conv g (starInv g))).re = (1 / (2 * Real.pi)) * ∫ r : ℝ, ‖mellinHat g (1 / 2 + I * r)‖ ^ 2 * ((Complex.digamma (1 / 4 + I * r / …`
   - `ConnesRZ.mellinHat_conv_starInv_critical` (theorem) Vendor/P2M/Theorems/Thm_ConnesRZ_mellinHat_conv_starInv_critical.lean:10
     `mellinHat (conv g (starInv g)) (1 / 2 + I * r) = ((‖mellinHat g (1 / 2 + I * r)‖ ^ 2 : ℝ) : ℂ)`
   - shared rare: starInv, mellinHat, IsTest, conv
58. score 0.616 (J 0.62, shared weight 26)
   - `AlgebraicCurve.RationalFunctionField.deg_eq_one_of_forall_ne_ofHeightOneSpectrum` (theorem) Vendor/FLT/Theorems/Thm_AlgebraicCurve_RationalFunctionField_deg_eq_one_of_forall_ne_ofHeightOneSpectrum.lean:8
     `v.deg = 1`
   - `P2M.Dup.AlgebraicCurve.RationalFunctionField.eq_ofHeightOneSpectrum_or_eq_placeInfty` (theorem) Vendor/P2M/Theorems/Thm_P2M_Dup_AlgebraicCurve_RationalFunctionField_eq_ofHeightOneSpectrum_or_eq_placeInfty.lean:17
     `(∃ w : IsDedekindDomain.HeightOneSpectrum (Polynomial K), v = Place.ofHeightOneSpectrum w) ∨ v = placeInfty K`
   - shared rare: ofHeightOneSpectrum, RatFunc, HeightOneSpectrum
59. score 0.608 (J 0.61, shared weight 88)
   - `CerednikDrinfeld.forall_exists_natCard_eq_image_setOf_comp_eq_star_smul_ofFiniteIdele_mul_of_mem_primeHeckeSet` (theorem) Vendor/FLT/Theorems/Thm_CerednikDrinfeld_forall_exists_natCard_eq_image_setOf_comp_eq_star_smul_ofFiniteIdele_mul_of_mem_primeHeckeSet.lean:21
     `∃ C : AddSubgroup (W'.baseChange κ).toAffine.Point, (C : Set (W'.baseChange κ).toAffine.Point).Finite ∧ Nat.card C = r ∧ θ₁ '' {e : ↥(Weier…`
   - `WeierstrassCurve.exists_mem_rationalHomSet_ker_eq_and_forall_comp_and_kernelIdealSet_eq` (theorem) Vendor/FLT/Theorems/Thm_WeierstrassCurve_exists_mem_rationalHomSet_ker_eq_and_forall_comp_and_kernelIdealSet_eq.lean:17
     `∃ (W : WeierstrassCurve κ) (_ : W.IsElliptic) (φ : (X₀.baseChange κ).toAffine.Point →+ (W.baseChange κ).toAffine.Point) (_ : φ ∈ Weierstras…`
   - shared rare: kernelIdealSet, rationalEndSubring, IsAlgebraic, rationalHomSet, CharP, AddSubgroup, End, baseChange
60. score 0.603 (J 0.60, shared weight 31)
   - `AlgebraicCurve.exists_place_range_stalk_eq` (theorem) Vendor/P2M/Theorems/Thm_AlgebraicCurve_exists_place_range_stalk_eq.lean:15
     `letI`
   - `AlgebraicGeometry.SmoothOfRelativeDimension.isDiscreteValuationRing_stalk_of_isClosed` (theorem) Vendor/P2M/Theorems/Thm_AlgebraicGeometry_SmoothOfRelativeDimension_isDiscreteValuationRing_stalk_of_isClosed.lean:13
     `IsDiscreteValuationRing (X.presheaf.stalk x)`
   - shared rare: IsClosed, SmoothOfRelativeDimension, Scheme, Spec, IsIntegral
