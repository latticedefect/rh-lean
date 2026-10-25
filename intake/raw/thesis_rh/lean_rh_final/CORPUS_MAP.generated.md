# CORPUS_MAP.generated.md — the public surface of SpherePacking/

*Machine-generated (regenerate: the script in the commit that made this).
Per file: line count, PUBLIC declarations (line: kind name), and the count
of module-hidden (bare/private) declarations — INVISIBLE to lean-lsp search;
raw grep is the instrument. Hand-annotated coverage lives in CORPUS_MAP.md.*

**Totals: 828 files · 3970 public declarations · ~2875 hidden declarations.**


## Basic/ — 8 files · 91 public · ~42 hidden

### Basic/SpherePacking.lean (403 ll · 26 public · ~0 hidden) [NON-MODULE: everything visible]
- 36: structure `SpherePacking`
- 43: structure `PeriodicSpherePacking`
- 55: theorem `SpherePacking.centers_dist'`
- 61: instance `PeriodicSpherePacking.instLatticeDiscrete`
- 65: instance `PeriodicSpherePacking.instIsZLattice`
- 69: instance `SpherePacking.instCentersDiscrete`
- 73: instance `PeriodicSpherePacking.addAction`
- 88: theorem `PeriodicSpherePacking.addAction_vadd`
- 102: def `SpherePacking.finiteDensity`
- 107: def `SpherePacking.density`
- 122: theorem `PeriodicSpherePacking.basis_Z_span`
- 127: theorem `PeriodicSpherePacking.mem_basis_Z_span`
- 132: theorem `PeriodicSpherePacking.basis_R_span`
- 146: def `SpherePacking.scale`
- 163: def `PeriodicSpherePacking.scale`
- 232: def `PeriodicSpherePackingConstant`
- 236: def `SpherePackingConstant`
- 244: lemma `finiteDensity_le_one`
- 249: lemma `density_le_one`
- 255: lemma `scale_finiteDensity`
- 269: lemma `scale_finiteDensity'`
- 275: lemma `scale_density`
- 281: theorem `constant_eq_constant_normalized`
- 363: theorem `SpherePacking.finite_centers_inter_ball`
- 377: theorem `SpherePacking.finiteDensity_ge`
- 390: theorem `SpherePacking.finiteDensity_le`

### Basic/Domains/RightHalfPlane.lean (22 ll · 2 public · ~0 hidden)
- 16: def `rightHalfPlane`
- 19: lemma `rightHalfPlane_isOpen`

### Basic/Domains/WedgeSet.lean (124 ll · 8 public · ~1 hidden)
- 35: def `wedgeSet`
- 43: lemma `isOpen_wedgeSet`
- 50: lemma `convex_wedgeSet`
- 81: lemma `wedgeSet_subset_upperHalfPlaneSet`
- 89: lemma `closure_wedgeSet_subset_abs_re_sub_one_le_im`
- 96: lemma `mem_upperHalfPlane_of_mem_closure_wedgeSet_ne_one`
- 112: lemma `lineMap_z₃line_mem_wedgeSet`
- 117: lemma `lineMap_z₄line_mem_wedgeSet`

### Basic/PeriodicPacking/Aux.lean (459 ll · 15 public · ~0 hidden) [NON-MODULE: everything visible]
- 88: lemma `finite_centers_inter_of_isBounded`
- 102: lemma `finite_centers_inter_fundamentalDomain`
- 125: lemma `disjoint_vadd_of_unique_covers`
- 185: def `PeriodicSpherePacking.addActionOrbitRelEquiv'`
- 203: def `PeriodicSpherePacking.addActionOrbitRelEquiv''`
- 255: instance `PeriodicSpherePacking.finiteOrbitRelQuotient`
- 283: def `PeriodicSpherePacking.numReps`
- 286: theorem `PeriodicSpherePacking.numReps_eq_one`
- 299: theorem `PeriodicSpherePacking.card_centers_inter_isFundamentalDomain`
- 309: theorem `PeriodicSpherePacking.encard_centers_inter_isFundamentalDomain`
- 339: instance `PeriodicSpherePacking.instFintypeNumReps'`
- 345: def `PeriodicSpherePacking.numReps'`
- 351: theorem `PeriodicSpherePacking.numReps_eq_numReps'`
- 399: theorem `PeriodicSpherePacking.aux_ge`
- 438: theorem `PeriodicSpherePacking.aux_le`

### Basic/PeriodicPacking/BoundaryControl.lean (1008 ll · 1 public · ~27 hidden)
- 978: theorem `periodic_constant_eq_constant`

### Basic/PeriodicPacking/DensityFormula.lean (199 ll · 6 public · ~3 hidden)
- 54: theorem `PeriodicSpherePacking.density_eq`
- 68: theorem `periodic_constant_eq_periodic_constant_normalized`
- 95: theorem `PeriodicSpherePacking.unique_covers_of_centers`
- 117: theorem `PeriodicSpherePacking.fundamental_domain_unique_covers`
- 142: def `PeriodicSpherePacking.basis_index_equiv`
- 180: theorem `PeriodicSpherePacking.density_of_centers_empty`

### Basic/PeriodicPacking/PeriodicConstant.lean (382 ll · 25 public · ~4 hidden)
- 27: lemma `abs_coord_le_norm`
- 55: lemma `dist_le_of_disjoint_ball_subsets`
- 71: def `periodizedCenters`
- 76: lemma `mem_periodizedCenters_iff`
- 84: lemma `periodizedCenters_lattice_action`
- 93: lemma `ball_vadd_subset_vadd`
- 110: def `periodize_to_periodicSpherePacking`
- 177: def `coordCube`
- 182: def `coordCubeInner`
- 186: def `cubeBasis`
- 192: def `cubeLattice`
- 196: lemma `fundamentalDomain_cubeBasis_eq_coordCube`
- 226: lemma `periodizedCenters_inter_eq_of_subset`
- 258: lemma `coordCube_unique_covers`
- 263: lemma `isBounded_coordCube`
- 267: lemma `measurableSet_coordCube`
- 272: lemma `coordCube_eq_preimage_ofLp`
- 279: lemma `volume_coordCube`
- 292: lemma `coordCubeInner_eq_preimage_ofLp`
- 299: lemma `volume_coordCubeInner`
- 313: lemma `coordCubeInner_subset_coordCube`
- 329: lemma `coordCube_unique_covers_vadd`
- 345: lemma `ball_subset_vadd_coordCube_of_mem_vadd_inner`
- 360: lemma `coordCube_subset_ball`
- 364: lemma `finite_lattice_in_ball`

### Basic/PeriodicPacking/Theorem22.lean (365 ll · 8 public · ~7 hidden)
- 134: theorem `PeriodicSpherePacking.aux2_ge'`
- 149: theorem `PeriodicSpherePacking.aux2_le'`
- 174: theorem `aux_big_le`
- 213: theorem `aux_big_ge`
- 279: theorem `volume_ball_ratio_tendsto_nhds_one`
- 313: theorem `volume_ball_ratio_tendsto_nhds_one'`
- 338: theorem `Filter.map_add_atTop_eq'`
- 351: theorem `volume_ball_ratio_tendsto_nhds_one''`


## CohnElkies/ — 16 files · 68 public · ~37 hidden

### CohnElkies/DualSubmoduleDiscrete.lean (53 ll · 0 public · ~0 hidden)

### CohnElkies/EqualityCaseCommute.lean (290 ll · 1 public · ~0 hidden)
- 33: lemma `tripleSum_re_eq_one_div_covol_mul_tsum_fourier_re_mul_norm_expSum_sq`

### CohnElkies/EqualityCaseVanishing.lean (768 ll · 3 public · ~7 hidden)
- 26: lemma `term_eq_zero_of_tsum_eq_zero_of_nonpos`
- 222: theorem `tight_forces_fourier_re_mul_norm_expSum_sq_eq_zero_of_ne_zero`
- 648: theorem `tight_forces_of_sub_re_eq_zero`

### CohnElkies/LPBound.lean (605 ll · 2 public · ~0 hidden) [NON-MODULE: everything visible]
- 480: theorem `LinearProgrammingBound'`
- 586: theorem `LinearProgrammingBound`

### CohnElkies/LPBoundAux.lean (98 ll · 1 public · ~0 hidden)
- 33: lemma `summable_norm_comp_add_zlattice`

### CohnElkies/LPBoundCalcLemmas.lean (78 ll · 4 public · ~0 hidden)
- 26: def `expSum`
- 38: lemma `norm_tsum_exp_inner_zero_sq_eq_numReps_sq`
- 50: lemma `one_div_mul_mul_eq_mul_mul_div`
- 58: lemma `tsum_ite_fourier_re_mul_norm_tsum_exp_sq_nonneg`

### CohnElkies/LPBoundReindex.lean (215 ll · 2 public · ~0 hidden)
- 34: def `centersInterProdEquiv`
- 83: lemma `tsum_centers_eq_tsum_centersInter_centersInter_lattice`

### CohnElkies/LPBoundSummability.lean (43 ll · 2 public · ~0 hidden)
- 34: theorem `summable_lattice_translate`
- 39: theorem `summable_lattice_translate_re`

### CohnElkies/LPBoundSwapSums.lean (178 ll · 1 public · ~0 hidden)
- 30: lemma `calc_steps_swap_sums`

### CohnElkies/LatticeSumBounds.lean (142 ll · 1 public · ~0 hidden)
- 29: lemma `lattice_sum_re_le_ite`

### CohnElkies/PoissonSummationGeneral.lean (379 ll · 2 public · ~20 hidden)
- 33: abbrev `dualLattice`
- 293: theorem `poissonSummation_lattice`

### CohnElkies/Prereqs.lean (172 ll · 5 public · ~0 hidden) [NON-MODULE: everything visible]
- 42: instance `instNonemptyFin`
- 56: theorem `PoissonSummation_Lattices`
- 71: theorem `fourierInversion`
- 111: theorem `Continuous.integral_zero_iff_zero_of_nonneg`
- 151: theorem `Complex.exp_neg_real_I_eq_conj`

### CohnElkies/PoissonSummationLattices/PoissonSummation.lean (352 ll · 19 public · ~0 hidden)
- 40: def `standardLattice`
- 47: instance `instDiscreteTopology`
- 54: instance `instIsZLattice`
- 84: def `intVec`
- 89: lemma `intVec_apply`
- 94: lemma `intVec_mem_standardLattice`
- 135: def `iocCube`
- 138: lemma `measurableSet_iocCube`
- 155: lemma `nullMeasurableSet_iocCube`
- 163: lemma `existsUnique_add_intVec_mem_iocCube`
- 190: lemma `exists_intVec_eq_of_mem_standardLattice`
- 211: lemma `dualSubmodule_standardLattice_eq`
- 250: def `coeFunE`
- 255: theorem `continuous_coeFunE`
- 260: theorem `isOpenQuotientMap_coeFunE`
- 267: theorem `coeFunE_add_intVec`
- 274: theorem `exists_intVec_eq_sub_of_coeFunE_eq`
- 290: theorem `isAddFundamentalDomain_iocCube`
- 315: theorem `integral_eq_integral_preimage_coeFunE`

### CohnElkies/PoissonSummationLattices/UnitAddTorus.lean (135 ll · 5 public · ~4 hidden)
- 22: def `coeFun`
- 27: theorem `continuous_coeFun`
- 40: theorem `isOpenQuotientMap_coeFun`
- 110: theorem `mFourier_apply_coeFun_ofLp`
- 120: theorem `integral_eq_integral_preimage_coeFun`

### CohnElkies/PoissonSummationSchwartz/Basic.lean (360 ll · 19 public · ~1 hidden)
- 23: def `equivIntVec`
- 55: instance `instMeasurableVAdd_standardLattice`
- 65: instance `instVAddInvariantMeasure_standardLattice`
- 71: def `translate`
- 79: lemma `finite_norm_le_lattice`
- 100: lemma `summable_norm_translate_restrict`
- 179: def `periodized`
- 183: lemma `periodized_apply`
- 195: def `coeFunEC`
- 200: lemma `isQuotientMap_coeFunEC`
- 205: lemma `periodized_factorsThrough`
- 220: def `descended`
- 227: lemma `descended_comp`
- 235: lemma `mFourier_neg_apply_coeFunE`
- 257: lemma `mFourier_apply_coeFunE_exp`
- 271: lemma `mFourier_neg_apply_coeFunE_add_standardLattice`
- 281: lemma `iocCube_subset_closedBall`
- 297: lemma `volume_iocCube_lt_top`
- 308: lemma `integrableOn_mFourier_mul_translate_iocCube`

### CohnElkies/PoissonSummationSchwartz/PoissonSummation.lean (367 ll · 1 public · ~5 hidden)
- 352: theorem `poissonSummation_standard`


## Contour/ — 16 files · 80 public · ~16 hidden

### Contour/GaussianIntegral.lean (52 ll · 2 public · ~0 hidden)
- 28: lemma `integral_const_mul_phase_gaussian_pi_mul_I_mul_even`
- 44: lemma `integral_rexp_neg_pi_mul_sq_norm_even`

### Contour/PermJ12Contour.lean (303 ll · 7 public · ~1 hidden)
- 27: structure `ClosedOneFormOn`
- 40: structure `PermJ12ContourH1Hyp`
- 62: structure `PermJ12ContourH2Hyp`
- 84: structure `PermJ12ContourH1Args`
- 92: structure `PermJ12ContourH2Args`
- 233: lemma `perm_J12_contour_h1`
- 270: lemma `perm_J12_contour_h2`

### Contour/PermJ12CurveIntegral.lean (67 ll · 4 public · ~1 hidden)
- 38: lemma `curveIntegral_segment_z₁`
- 45: lemma `curveIntegral_segment_z₂`
- 52: lemma `curveIntegral_segment_z₃`
- 59: lemma `curveIntegral_segment_z₄`

### Contour/PermJ12DiffContOnCl.lean (74 ll · 2 public · ~0 hidden)
- 36: lemma `diffContOnCl_wedgeSet_of`
- 59: lemma `fderivWithin_scalarOneForm_wedgeSet_symm_of`

### Contour/PermJ12Fourier.lean (107 ll · 3 public · ~0 hidden)
- 35: structure `PermJ12FourierHypotheses`
- 72: theorem `perm_J₁_J₂_of`
- 89: theorem `perm_J₃_J₄_of`

### Contour/PermJ12FourierCurveIntegral.lean (220 ll · 4 public · ~2 hidden)
- 118: theorem `fourier_J₁_eq_curveIntegral_of`
- 158: theorem `fourier_J₂_eq_curveIntegral_of`
- 202: lemma `integral_I_mul_muIoc01_z₁line`
- 210: lemma `integral_muIoc01_z₂line`

### Contour/PermJ12Tendsto.lean (290 ll · 3 public · ~7 hidden)
- 39: lemma `differentiableOn_mul_cexp_pi_I_mul_real`
- 54: structure `TendstoPsiOneHypotheses`
- 174: lemma `tendsto_Ψ₁'_one_within_closure_wedgeSet_of`

### Contour/PermJ5Kernel.lean (47 ll · 1 public · ~0 hidden)
- 25: lemma `permJ5_kernel_norm_eq_of`

### Contour/Segments.lean (177 ll · 27 public · ~0 hidden) [NON-MODULE: everything visible]
- 33: def `z₁line`
- 36: def `z₂line`
- 39: def `z₃line`
- 42: def `z₄line`
- 54: lemma `continuous_z₁line`
- 57: lemma `continuous_z₂line`
- 60: lemma `z₁line_im`
- 64: lemma `z₃line_im`
- 69: lemma `z₁line_im_pos_Ioc`
- 74: lemma `lineMap_z₁line`
- 78: lemma `dir_z₁line`
- 81: lemma `lineMap_z₂line`
- 85: lemma `dir_z₂line`
- 87: lemma `lineMap_z₃line`
- 91: lemma `dir_z₃line`
- 94: lemma `lineMap_z₄line`
- 99: lemma `dir_z₄line`
- 103: lemma `z₁'_eq_z₁line`
- 106: lemma `z₂'_eq_z₂line`
- 109: lemma `z₃'_eq_z₃line`
- 112: lemma `z₄'_eq_z₄line`
- 117: lemma `lineMap_z₁_eq_z₁'`
- 121: lemma `lineMap_z₂_eq_z₂'`
- 125: lemma `lineMap_z₃_eq_z₃'`
- 129: lemma `lineMap_z₄_eq_z₄'`
- 167: lemma `segment_z₁_ne_zero`
- 171: lemma `segment_z₂_ne_zero`

### Contour/MobiusInv/Basic.lean (63 ll · 7 public · ~0 hidden)
- 27: def `mobiusInv`
- 30: lemma `mobiusInv_sub_one`
- 35: lemma `mobiusInv_im`
- 39: lemma `mobiusInv_im_pos`
- 43: lemma `deriv_mobiusInv`
- 48: lemma `hasFDerivAt_mobiusInv_real`
- 53: lemma `hasDerivAt_mobiusInv_comp_lineMap`

### Contour/MobiusInv/ContourChange.lean (205 ll · 10 public · ~0 hidden)
- 36: lemma `segment_map'_extend_eq`
- 44: lemma `deriv_segment_map'_extend_eq`
- 58: lemma `curveIntegral_segment_eq_neg_curveIntegral_segment_map'_of`
- 107: class `SegmentHyp`
- 112: lemma `lineMap_im_pos_z₁`
- 118: lemma `lineMap_im_pos_z₂`
- 124: instance `segmentHyp_z₁`
- 130: instance `segmentHyp_z₂`
- 139: lemma `curveIntegral_segment_neg_inv`
- 174: lemma `curveIntegral_segment_pos_inv`

### Contour/MobiusInv/LineMap.lean (54 ll · 1 public · ~0 hidden)
- 29: lemma `contDiffOn_lineMap_mobiusInv_lineMap`

### Contour/MobiusInv/PermJ12PsiFourier.lean (39 ll · 1 public · ~0 hidden)
- 21: lemma `permJ12_Ψ₁_fourier_eq_neg_deriv_mul`

### Contour/MobiusInv/Segments.lean (65 ll · 4 public · ~1 hidden)
- 34: lemma `continuousOn_mobiusInv_segment_z₁`
- 40: lemma `continuousOn_mobiusInv_segment_z₂`
- 48: abbrev `mobiusInv_segment_z₁`
- 56: abbrev `mobiusInv_segment_z₂`

### Contour/MobiusInv/WedgeSet.lean (72 ll · 2 public · ~1 hidden)
- 32: lemma `mobiusInv_lineMap_z₁_mem_wedgeSet`
- 51: lemma `mobiusInv_lineMap_z₂_mem_wedgeSet`

### Contour/MobiusInv/WedgeSetContour.lean (198 ll · 2 public · ~3 hidden)
- 127: lemma `perm_J12_contour_mobiusInv_wedgeSet`
- 163: lemma `perm_I12_contour_mobiusInv_wedgeSet`


## Dim24/ — 572 files · 2548 public · ~1917 hidden

### Dim24/MainTheorem.lean (42 ll · 2 public · ~0 hidden)
- 25: theorem `SpherePackingConstant_eq_leech_density`
- 35: theorem `MainTheorem`

### Dim24/Packing.lean (86 ll · 6 public · ~0 hidden)
- 31: def `LeechPacking`
- 44: lemma `LeechPacking_separation`
- 47: lemma `LeechPacking_lattice`
- 50: lemma `LeechPacking_numReps`
- 54: theorem `LeechPacking_density`
- 79: theorem `LeechPacking_density_le_SpherePackingConstant`

### Dim24/Inequalities/BLeadingTerms.lean (138 ll · 3 public · ~0 hidden)
- 31: theorem `Bleading_trunc_pos`
- 100: theorem `Bleading_tail_bound`
- 119: theorem `B_leadingterms_bound`

### Dim24/Inequalities/Defs.lean (51 ll · 3 public · ~0 hidden)
- 31: def `iOverT`
- 35: lemma `S_smul_it`
- 47: def `BKernel`

### Dim24/Inequalities/AppendixA/AbsBoundQ.lean (40 ll · 2 public · ~0 hidden)
- 29: def `absBoundQ`
- 34: lemma `absBoundQ_cast`

### Dim24/Inequalities/AppendixA/BLeadingCoeffs.lean (415 ll · 86 public · ~0 hidden)
- 21: def `N`
- 24: def `QN`
- 31: def `coeffQ`
- 35: def `addQ`
- 39: def `negQ`
- 43: def `subQ`
- 47: def `smulQ`
- 51: def `mulQ`
- 57: def `powQ`
- 66: def `coeffE2Q`
- 70: def `coeffE4Q`
- 74: def `coeffE6Q`
- 78: def `E2Q`
- 80: def `E4Q`
- 82: def `E6Q`
- 85: def `E2SqQ`
- 87: def `E4SqQ`
- 89: def `E4CubeQ`
- 91: def `E4FourthQ`
- 93: def `E6SqQ`
- 103: def `phi2CoreQ`
- 107: def `phinumQ`
- 115: def `phi1CoreQ`
- 125: def `DeltaQ`
- 129: def `DeltaSqQ`
- 140: def `coeffZ`
- 144: def `addZ`
- 148: def `negZ`
- 152: def `smulZ`
- 156: def `mulZ`
- 162: def `powZ`
- 167: def `shift1Z`
- 174: def `theta01Coeff`
- 179: def `theta10Coeff`
- 183: def `theta01Z`
- 187: def `theta10Z`
- 191: def `H₄Z`
- 195: def `H₂Z`
- 199: def `psiInumZ`
- 207: def `thetaCutoff`
- 210: def `psiInumCoeffs`
- 218: def `piLower10Q`
- 220: def `piUpper10Q`
- 223: def `invPiLower10Q`
- 225: def `invPiUpper10Q`
- 228: def `cQ`
- 235: def `choosePi`
- 239: def `chooseInvPi`
- 243: def `mkRcoeffs`
- 254: def `piDiv`
- 256: def `invPiDiv`
- 258: def `phi2Scale`
- 260: def `phi1Scale`
- 262: def `leadTScale`
- 264: def `leadInvPiScale`
- 267: def `isEven`
- 269: def `qIdx`
- 271: def `deltaIdx`
- 274: def `Acoeff`
- 278: def `Bcoeff`
- 284: def `Ccoeff`
- 291: def `ycoeff`
- 298: def `piForA`
- 300: def `invPiForC`
- 303: def `Akeep`
- 307: def `Ashift`
- 311: def `Bkeep`
- 315: def `Bshift`
- 319: def `Ckeep`
- 326: def `Bleading_trunc_coeffs_expected`
- 343: def `choosePiNum`
- 346: def `chooseInvPiNum`
- 350: def `piForANum`
- 352: def `invPiForCNum`
- 355: def `AkeepNum`
- 359: def `AshiftNum`
- 363: def `BkeepNum`
- 366: def `BshiftNum`
- 369: def `CkeepNum`
- 372: def `Bleading_trunc_coeffs_expected_num`
- 392: lemma `AkeepNum_eq_Akeep`
- 395: lemma `AshiftNum_eq_Ashift`
- 398: lemma `BkeepNum_eq_Bkeep`
- 401: lemma `BshiftNum_eq_Bshift`
- 404: lemma `CkeepNum_eq_Ckeep`
- 407: lemma `Bleading_trunc_coeffs_expected_num_eq`

### Dim24/Inequalities/AppendixA/BLeadingDeltaBounds.lean (84 ll · 3 public · ~0 hidden)
- 30: lemma `Delta_it_re_pos`
- 34: lemma `Delta_it_re_le_one`
- 79: lemma `Delta_it_re_sq_le_one`

### Dim24/Inequalities/AppendixA/BLeadingKernelRewrite.lean (66 ll · 1 public · ~3 hidden)
- 58: theorem `BKernel_eq`

### Dim24/Inequalities/AppendixA/BLeadingTailReduction.lean (68 ll · 3 public · ~2 hidden)
- 22: def `BleadingLeadingTerm`
- 28: def `BleadingNum`
- 48: theorem `Bleading_lowerBound_of_num`

### Dim24/Inequalities/AppendixA/BLeadingTruncBounds.lean (152 ll · 3 public · ~6 hidden)
- 31: def `Bleading_trunc_c0Q`
- 47: lemma `Bleading_trunc_eval₂_lowerBound`
- 147: lemma `Bleading_trunc_one_div_25_lt_c0`

### Dim24/Inequalities/AppendixA/CoeffBoundConstants.lean (64 ll · 8 public · ~0 hidden) [NON-MODULE: everything visible]
- 28: def `Cvarphi`
- 31: def `Cphi2Core`
- 34: def `Cphi1Core`
- 37: lemma `Cphi2Core_eq`
- 43: lemma `Cphi1Core_eq`
- 48: lemma `Cphi1Core_le_Cvarphi`
- 52: lemma `Cphi2Core_le_Cvarphi`
- 60: def `Cpsi`

### Dim24/Inequalities/AppendixA/Constants.lean (42 ll · 5 public · ~0 hidden)
- 21: def `eps`
- 25: def `q`
- 28: lemma `q_pos`
- 32: lemma `q_nonneg`
- 35: lemma `q_eq_r_sq`

### Dim24/Inequalities/AppendixA/EisensteinSeriesBounds.lean (192 ll · 10 public · ~0 hidden) [NON-MODULE: everything visible]
- 41: def `coeffE2`
- 45: def `coeffE4`
- 49: def `coeffE6`
- 57: lemma `E₂_eq_qseries`
- 67: lemma `E₄_eq_qseries`
- 84: lemma `E₆_eq_qseries`
- 110: lemma `abs_coeffE2_le`
- 121: lemma `abs_coeffE4_le`
- 132: lemma `abs_coeffE6_le`
- 149: lemma `abs_conv_le`

### Dim24/Inequalities/AppendixA/ExpBounds.lean (87 ll · 3 public · ~6 hidden)
- 38: lemma `exp_lower_bound_range`
- 71: lemma `exp_neg_two_pi_lt_one_div_535`
- 77: lemma `q_le_one_div_535_of_one_le`

### Dim24/Inequalities/AppendixA/GeometricTailBounds.lean (180 ll · 8 public · ~0 hidden) [NON-MODULE: everything visible]
- 31: def `powGeomTerm`
- 36: def `powGeomRatio`
- 40: lemma `powGeomRatio_nonneg`
- 45: lemma `powGeomRatio_mono_left`
- 51: lemma `powGeomTerm_nonneg`
- 108: lemma `powGeomTerm_add_le`
- 133: theorem `tsum_powGeomTerm_tail_le`
- 154: theorem `tsum_powGeomTerm_tail_le_two_mul`

### Dim24/Inequalities/AppendixA/Ineq2TruncLeOneCoeffsRigor.lean (125 ll · 1 public · ~0 hidden)
- 21: def `ineq2_trunc_leOne_coeffs_rigorous`

### Dim24/Inequalities/AppendixA/PolyOfCoeffsLemmas.lean (164 ll · 9 public · ~0 hidden) [NON-MODULE: everything visible]
- 32: lemma `polyOfCoeffs_coeff_getD`
- 43: lemma `polyOfCoeffs_zero_cons`
- 54: def `absBound`
- 64: lemma `absBound_nonneg`
- 71: lemma `eval₂_polyOfCoeffs_cons`
- 77: lemma `eval₂_polyOfCoeffs_eq_sum_range_getD`
- 87: lemma `abs_eval₂_polyOfCoeffs_le_absBound`
- 111: lemma `eval₂_polyOfCoeffs_ge_sub_absBound`
- 144: lemma `eval₂_polyOfCoeffs_nonpos_of_forall_coeff_nonpos`

### Dim24/Inequalities/AppendixA/PsiInumCoeffsTable.lean (46 ll · 1 public · ~0 hidden)
- 17: def `psiInumCoeffs_table`

### Dim24/Inequalities/AppendixA/QSeries.lean (69 ll · 6 public · ~0 hidden)
- 26: def `qterm`
- 31: def `qseries`
- 36: def `conv`
- 40: lemma `qterm_mul`
- 47: lemma `qterm_it`
- 62: lemma `norm_qterm_it`

### Dim24/Inequalities/AppendixA/QSeriesMul.lean (58 ll · 1 public · ~0 hidden)
- 23: lemma `qseries_mul_cast`

### Dim24/Inequalities/AppendixA/QSeriesSummable.lean (84 ll · 3 public · ~0 hidden)
- 23: lemma `q_le_exp_neg_two_pi`
- 27: lemma `exp_neg_two_pi_lt_one`
- 34: lemma `summable_norm_qseries_of_coeffBound`

### Dim24/Inequalities/AppendixA/QSeriesTailBounds.lean (96 ll · 4 public · ~0 hidden)
- 27: lemma `q_le_one_div_535`
- 31: lemma `powGeomRatio_one_div_535_20_50_le_half`
- 36: lemma `powGeomRatio_q_le_half_of_q_le_one_div_535`
- 43: theorem `powGeomTail_bound_eps`

### Dim24/Inequalities/AppendixA/RBounds.lean (107 ll · 5 public · ~3 hidden)
- 29: def `r`
- 32: lemma `r_pos`
- 36: lemma `r_nonneg`
- 68: lemma `t_mul_r_le_one_div_23`
- 99: lemma `r_le_one_div_23`

### Dim24/Inequalities/AppendixA/RSeriesTailBounds.lean (110 ll · 3 public · ~1 hidden)
- 27: lemma `powGeomRatio_one_div_23_20_100_le_half`
- 32: lemma `powGeomRatio_r_le_half_of_r_le_one_div_23`
- 47: theorem `psi_majorant_tail_bound`

### Dim24/Inequalities/AppendixA/BLeadingNumLowerBound/BleadingNumDecomp.lean (380 ll · 8 public · ~11 hidden)
- 43: lemma `t_pos_of_one_le`
- 64: def `coeffDeltaSqShift`
- 67: def `leadingScale`
- 76: def `BleadingNumRemainder`
- 93: lemma `summable_coeffVarphiNum`
- 102: lemma `summable_coeffPhi1Core`
- 111: lemma `summable_coeffPhi2Core`
- 370: lemma `BleadingNum_sub_exact_trunc_eq_remainder`

### Dim24/Inequalities/AppendixA/BLeadingNumLowerBound/CoeffBounds.lean (368 ll · 4 public · ~7 hidden)
- 67: lemma `abs_coeffVarphiNum_le`
- 297: lemma `Bleading_trunc_eval₂_eq_sum_range`
- 314: lemma `t_sq_mul_q_pow_le`
- 346: lemma `t_mul_q_pow_le`

### Dim24/Inequalities/AppendixA/BLeadingNumLowerBound/CoeffMatchingComputations.lean (585 ll · 2 public · ~7 hidden)
- 102: lemma `Bleading_trunc_eval₂_le_exact_trunc`
- 577: lemma `re_ge_sub_of_norm_sub_le`

### Dim24/Inequalities/AppendixA/BLeadingNumLowerBound/CoeffMatchingLemmas.lean (563 ll · 14 public · ~27 hidden)
- 409: lemma `coeffQ_phi2CoreQ_eq`
- 420: lemma `coeffQ_phi1CoreQ_eq`
- 444: lemma `coeffQ_DeltaSqQ_eq`
- 455: lemma `coeffQ_phinumQ_eq`
- 506: lemma `coeffQ_mulQ_zero`
- 512: lemma `coeffQ_mulQ_one`
- 520: lemma `coeffQ_powQ_zero`
- 530: lemma `coeffQ_addQ_zero`
- 536: lemma `coeffQ_smulQ_zero`
- 541: lemma `coeffQ_negQ_zero`
- 546: lemma `coeffQ_subQ_zero`
- 552: lemma `coeffQ_E2Q_zero`
- 556: lemma `coeffQ_E4Q_zero`
- 560: lemma `coeffQ_E6Q_zero`

### Dim24/Inequalities/AppendixA/BLeadingNumLowerBound/CoeffQTableRewrites.lean (74 ll · 0 public · ~1 hidden)

### Dim24/Inequalities/AppendixA/BLeadingNumLowerBound/CoeffZModel.lean (262 ll · 19 public · ~17 hidden)
- 36: def `mulFunZ`
- 40: lemma `coeffZV_mulZV_truncZV`
- 75: def `coeffE2Z`
- 77: def `coeffE4Z`
- 79: def `coeffE6Z`
- 104: def `coeffE2SqZ`
- 106: def `coeffE4SqZ`
- 108: def `coeffE4CubeZ`
- 110: def `coeffE4FourthZ`
- 112: def `coeffE6SqZ`
- 144: def `coeffPhi2CoreZ`
- 148: def `coeffPhi1CoreZ`
- 152: def `coeffVarphiNumZ`
- 159: lemma `coeffPhi2Core_eq_cast`
- 178: lemma `coeffPhi1Core_eq_cast`
- 183: lemma `coeffVarphiNum_eq_cast`
- 218: def `coeffDeltaHatZ`
- 222: def `coeffDeltaHatSqZ`
- 230: lemma `coeffDeltaSq_eq_cast`

### Dim24/Inequalities/AppendixA/BLeadingNumLowerBound/ConstBounds.lean (133 ll · 6 public · ~4 hidden)
- 31: lemma `const_varphi_div10`
- 47: lemma `const_phi1_div10`
- 63: lemma `const_phi2_div10`
- 79: lemma `const_psi_div10`
- 96: lemma `const_delta_t_div20`
- 113: lemma `const_delta_c_div20`

### Dim24/Inequalities/AppendixA/BLeadingNumLowerBound/ConvolutionAlgebra.lean (105 ll · 6 public · ~4 hidden)
- 46: lemma `conv_comm`
- 55: lemma `conv_assoc`
- 83: lemma `coeffQ_ofFn_lt`
- 91: lemma `coeffQ_ofFn`
- 96: lemma `coeffQ_ofFn_zero`
- 101: lemma `coeffQ_ofFn_one`

### Dim24/Inequalities/AppendixA/BLeadingNumLowerBound/DeltaCoeffBounds.lean (97 ll · 5 public · ~0 hidden)
- 20: def `Cdelta`
- 24: def `CdeltaSq`
- 27: lemma `abs_coeffDelta_le`
- 70: lemma `abs_coeffDeltaSq_le`
- 78: lemma `abs_coeffDeltaSq_shift_le`

### Dim24/Inequalities/AppendixA/BLeadingNumLowerBound/DeltaHatSqTable.lean (133 ll · 2 public · ~0 hidden) [NON-MODULE: everything visible]
- 34: def `deltaHatSqCoeffsZ_table`
- 128: lemma `coeffDeltaSq_eq_table`

### Dim24/Inequalities/AppendixA/BLeadingNumLowerBound/EvenReindex.lean (63 ll · 2 public · ~0 hidden)
- 23: lemma `range_filter_mod_two_eq_zero`
- 47: lemma `sum_range_even_ite`

### Dim24/Inequalities/AppendixA/BLeadingNumLowerBound/FinalLowerBound.lean (112 ll · 1 public · ~4 hidden)
- 45: lemma `exp_two_pi_mul_Delta_sq_eq_qseries_shift`

### Dim24/Inequalities/AppendixA/BLeadingNumLowerBound/HeadEqualsExactTrunc.lean (459 ll · 7 public · ~4 hidden)
- 39: def `aA`
- 42: def `aB`
- 45: def `aC`
- 48: def `aΔ`
- 51: def `aψ`
- 85: def `headS`
- 99: lemma `headS_eq_exact_trunc`

### Dim24/Inequalities/AppendixA/BLeadingNumLowerBound/LowerBound.lean (62 ll · 1 public · ~0 hidden)
- 28: theorem `BleadingNum_lower_bound`

### Dim24/Inequalities/AppendixA/BLeadingNumLowerBound/Numerators.lean (163 ll · 9 public · ~0 hidden)
- 55: lemma `Delta_eq_eisenstein`
- 67: def `varphi_num`
- 77: def `phi1_num`
- 86: def `phi2_num`
- 90: def `psiI_num`
- 94: lemma `varphi₁_eq_I_mul_phi1_num_div_Delta_sq`
- 103: lemma `varphi₂_eq_phi2_num_div_Delta_sq`
- 108: lemma `ψI_eq_psiI_num_div_Delta_sq`
- 116: lemma `BleadingNum_eq_num_expr`

### Dim24/Inequalities/AppendixA/BLeadingNumLowerBound/Phi1CoreTable.lean (141 ll · 2 public · ~16 hidden)
- 28: def `phi1CoreCoeffsZ_table`
- 136: lemma `coeffPhi1Core_eq_table`

### Dim24/Inequalities/AppendixA/BLeadingNumLowerBound/Phi2CoreTable.lean (101 ll · 2 public · ~13 hidden)
- 24: def `phi2CoreCoeffsZ_table`
- 96: lemma `coeffPhi2Core_eq_table`

### Dim24/Inequalities/AppendixA/BLeadingNumLowerBound/PhiCoeffBounds.lean (150 ll · 2 public · ~9 hidden)
- 139: lemma `abs_coeffPhi1Core_le_Cvarphi`
- 145: lemma `abs_coeffPhi2Core_le_Cvarphi`

### Dim24/Inequalities/AppendixA/BLeadingNumLowerBound/PiBoundsAndTruncCompare.lean (141 ll · 14 public · ~10 hidden)
- 38: def `piLowerQ`
- 40: def `piUpperQ`
- 51: lemma `piLower10Q_lt_pi`
- 55: lemma `pi_lt_piUpper10Q`
- 59: def `invPiLowerQ`
- 61: def `invPiUpperQ`
- 74: lemma `invPiLower10Q_le_inv_pi`
- 79: lemma `inv_pi_le_invPiUpper10Q`
- 95: lemma `Bleading_trunc_coeffs_length`
- 100: def `Bleading_exact_coeff`
- 106: def `Bleading_exact_trunc`
- 110: def `Bleading_trunc_coeff_formula`
- 118: lemma `Bleading_trunc_coeffs_getD_of_lt`
- 124: lemma `Bleading_trunc_eval₂_eq_sum_range_formula`

### Dim24/Inequalities/AppendixA/BLeadingNumLowerBound/PowerBounds.lean (165 ll · 7 public · ~5 hidden)
- 39: lemma `q_pow_50_eq_r_pow_100`
- 46: lemma `t_sq_mul_rpow100_le`
- 64: lemma `t_mul_rpow100_le`
- 81: lemma `rpow100_le_oneDiv23Pow88_rpow12`
- 97: lemma `norm_missingDeltaTerm_le`
- 116: lemma `rpow98_le_twoPow29_oneDiv23Pow88_rpow12`
- 136: lemma `t_mul_rpow98_le_twoPow29_oneDiv23Pow88_rpow12`

### Dim24/Inequalities/AppendixA/BLeadingNumLowerBound/PsiCoeffMatch.lean (588 ll · 1 public · ~15 hidden)
- 264: lemma `psiCoeffFun_eq_psiInumCoeffs_getD`

### Dim24/Inequalities/AppendixA/BLeadingNumLowerBound/PsiTable.lean (28 ll · 0 public · ~1 hidden)

### Dim24/Inequalities/AppendixA/BLeadingNumLowerBound/QSeriesHelpers.lean (318 ll · 27 public · ~3 hidden)
- 28: lemma `E₄_sq_eq_qseries_conv`
- 39: lemma `qseries_add_of_summable`
- 58: def `coeffE2Sq`
- 60: def `coeffE4Sq`
- 62: def `coeffE4Cube`
- 64: def `coeffE4Fourth`
- 66: def `coeffE6Sq`
- 70: def `coeffVarphiNum`
- 92: lemma `abs_coeffE2Sq_le`
- 98: lemma `abs_coeffE4Sq_le`
- 104: lemma `abs_coeffE6Sq_le`
- 110: lemma `abs_coeffE4Cube_le`
- 123: lemma `summable_norm_qseries_coeffE2`
- 130: lemma `summable_norm_qseries_coeffE4`
- 137: lemma `summable_norm_qseries_coeffE6`
- 144: lemma `summable_norm_qseries_coeffE2Sq`
- 151: lemma `summable_norm_qseries_coeffE4Sq`
- 160: lemma `summable_norm_qseries_coeffE4Cube`
- 170: lemma `summable_norm_qseries_coeffE4Fourth`
- 185: lemma `summable_norm_qseries_coeffE6Sq`
- 192: lemma `abs_conv_coeffE6Sq_coeffE4_le`
- 200: lemma `abs_conv_coeffE6_coeffE4Sq_le`
- 210: lemma `abs_conv_coeffE6_coeffE4Sq_coeffE2_le`
- 219: lemma `abs_lincomb_E4Cube_E6Sq_le`
- 250: lemma `qseries_mul_qrat`
- 257: lemma `qseries_add_cast`
- 267: lemma `qseries_add4_cast`

### Dim24/Inequalities/AppendixA/BLeadingNumLowerBound/RemainderBound.lean (789 ll · 2 public · ~8 hidden)
- 440: lemma `BleadingNumRemainder_norm_le`
- 780: lemma `norm_BleadingNum_sub_exact_trunc_le`

### Dim24/Inequalities/AppendixA/BLeadingNumLowerBound/SeriesSplit.lean (58 ll · 6 public · ~1 hidden)
- 29: def `qhead`
- 33: def `qtail`
- 37: def `rhead`
- 41: def `rtail`
- 45: lemma `qseries_eq_qhead_add_qtail`
- 52: lemma `rseries_eq_rhead_add_rtail`

### Dim24/Inequalities/AppendixA/BLeadingNumLowerBound/ShiftSums.lean (123 ll · 2 public · ~0 hidden)
- 22: lemma `sum_shift2_eq`
- 81: lemma `sum_shift1_eq`

### Dim24/Inequalities/AppendixA/BLeadingNumLowerBound/TailBounds.lean (228 ll · 11 public · ~8 hidden)
- 89: lemma `qtail_varphi_le_Cvarphi_rpow100`
- 96: lemma `qtail_phi1_le_Cvarphi_rpow100`
- 103: lemma `qtail_phi2_le_Cvarphi_rpow100`
- 112: lemma `qtail_deltaShift_le_Cdelta_rpow100`
- 146: lemma `rtail_psi_le_rpow100`
- 179: lemma `const_varphi_scaled_lt`
- 186: lemma `const_phi1_scaled_lt`
- 193: lemma `const_phi2_scaled_lt`
- 200: lemma `const_psi_scaled_lt`
- 207: lemma `const_delta_t_scaled_lt`
- 218: lemma `const_delta_c_scaled_lt`

### Dim24/Inequalities/AppendixA/BLeadingNumLowerBound/ThetaRSeriesSpecialize.lean (357 ll · 6 public · ~3 hidden)
- 49: lemma `summable_theta4_term_it`
- 66: lemma `Theta4_it_eq_rseries_theta01CoeffFun`
- 215: lemma `Theta2_term_negSucc`
- 232: lemma `summable_theta2_term_it`
- 246: lemma `Theta2_it_eq_rseries_theta10CoeffFun`
- 337: lemma `psiI_num_eq_H`

### Dim24/Inequalities/AppendixA/BLeadingNumLowerBound/TruncCoeffCertificate.lean (135 ll · 1 public · ~1 hidden)
- 107: lemma `Bleading_trunc_coeffs_getD_eq_formula`

### Dim24/Inequalities/AppendixA/BLeadingNumLowerBound/VarphiQSeries.lean (346 ll · 1 public · ~0 hidden)
- 24: lemma `varphi_num_it_eq_qseries`

### Dim24/Inequalities/AppendixA/BLeadingNumLowerBound/VarphiTable.lean (299 ll · 2 public · ~0 hidden) [NON-MODULE: everything visible]
- 275: def `varphiNumCoeffsZ_table`
- 293: lemma `coeffVarphiNum_eq_table`

### Dim24/Inequalities/AppendixA/BLeadingNumLowerBound/ZVArith.lean (88 ll · 14 public · ~1 hidden)
- 17: def `coeffZV`
- 21: def `truncZV`
- 25: def `addZV`
- 29: def `smulZV`
- 33: def `negZV`
- 37: def `subZV`
- 41: def `mulZV`
- 49: lemma `coeffZV_ofFn_lt`
- 55: lemma `coeffZV_truncZV`
- 60: lemma `coeffZV_addZV`
- 65: lemma `coeffZV_smulZV`
- 70: lemma `coeffZV_negZV`
- 75: lemma `coeffZV_subZV`
- 83: lemma `coeffZV_mulZV`

### Dim24/Inequalities/AppendixA/BLeadingNumLowerBound/PhiDeltaQSeries/Basic.lean (168 ll · 7 public · ~3 hidden)
- 32: def `coeffPhi2Core`
- 36: def `coeffPhi1Core`
- 51: lemma `summable_norm_qseries_coeffPhi2Core`
- 59: lemma `summable_norm_qseries_conv_coeffE2_coeffPhi2Core`
- 78: lemma `summable_norm_qseries_coeffPhi1Core`
- 129: lemma `E₆_sq_it_eq_qseries`
- 144: lemma `E₄_cube_it_eq_qseries`

### Dim24/Inequalities/AppendixA/BLeadingNumLowerBound/PhiDeltaQSeries/Identities.lean (358 ll · 5 public · ~4 hidden)
- 28: def `coeffDelta`
- 32: def `coeffDeltaSq`
- 159: lemma `Delta_sq_it_eq_qseries`
- 231: lemma `phi2_num_it_eq_qseries`
- 347: lemma `phi1_num_it_eq_qseries`

### Dim24/Inequalities/AppendixA/BLeadingNumLowerBound/PsiCoeffFunAndTail/Basic.lean (169 ll · 5 public · ~5 hidden)
- 25: def `shift1Fun`
- 30: lemma `rseries_shift1Fun_eq_mul`
- 96: lemma `powConvZ_one`
- 110: lemma `abs_powConvZ_le`
- 141: lemma `rseries_powConvZ_eq_pow`

### Dim24/Inequalities/AppendixA/BLeadingNumLowerBound/PsiCoeffFunAndTail/PsiCoeffFun.lean (521 ll · 3 public · ~4 hidden)
- 22: def `psiCoeffFun`
- 106: lemma `psiI_num_it_eq_rseries_psiCoeffFun`
- 393: lemma `abs_psiCoeffFun_le`

### Dim24/Inequalities/AppendixA/BLeadingNumLowerBound/PsiRSeriesSetup/Basic.lean (278 ll · 10 public · ~1 hidden)
- 22: lemma `rseries_add_of_summable`
- 31: lemma `rseries_smul_int_of_summable`
- 38: def `convZ`
- 42: lemma `abs_convZ_le`
- 114: lemma `rseries_mul_cast`
- 157: def `oneCoeffFun`
- 162: def `powConvZ`
- 173: lemma `summable_powGeomTerm_r`
- 219: lemma `summable_norm_rseries_of_coeffBound`
- 234: lemma `norm_rseries_tail_le_of_coeffBound`

### Dim24/Inequalities/AppendixA/BLeadingNumLowerBound/PsiRSeriesSetup/Defs.lean (28 ll · 2 public · ~0 hidden)
- 20: def `rC`
- 23: def `rseries`

### Dim24/Inequalities/AppendixA/BLeadingNumLowerBound/PsiRSeriesSetup/SparseCoeffs.lean (259 ll · 14 public · ~4 hidden)
- 28: lemma `tsum_int_eq_tsum_nat_add_tsum_negSucc`
- 56: def `square`
- 64: def `triangular`
- 73: def `theta01CoeffFun`
- 80: def `theta10CoeffFun`
- 84: lemma `theta01CoeffFun_sq`
- 111: lemma `theta01CoeffFun_eq_zero_of_not_square`
- 121: lemma `theta10CoeffFun_tri`
- 139: lemma `theta10CoeffFun_eq_zero_of_not_triangular`
- 149: lemma `tsum_eq_tsum_comp_of_eq_zero_off_range`
- 170: lemma `abs_theta01CoeffFun_le_two`
- 179: lemma `abs_theta10CoeffFun_le_two`
- 208: lemma `rseries_theta01_eq_tsum_squares`
- 235: lemma `rseries_theta10_eq_tsum_triangular`

### Dim24/Inequalities/AppendixA/BLeadingNumLowerBound/QSeriesTailAndCoeffBounds/TailBound.lean (113 ll · 2 public · ~0 hidden)
- 21: lemma `summable_powGeomTerm_q`
- 52: lemma `norm_qseries_tail_le_of_coeffBound`

### Dim24/Inequalities/AppendixA/Polynomials/Basic.lean (56 ll · 6 public · ~0 hidden)
- 25: def `polyOfCoeffs`
- 31: def `varphi_trunc_geOne`
- 36: def `varphi_trunc_leOne`
- 41: def `ineq2_trunc_geOne`
- 46: def `ineq2_trunc_leOne`
- 51: def `Bleading_trunc`

### Dim24/Inequalities/AppendixA/Polynomials/CoeffsBleading.lean (125 ll · 1 public · ~0 hidden)
- 19: def `Bleading_trunc_coeffs`

### Dim24/Inequalities/AppendixA/Polynomials/CoeffsIneq2.lean (130 ll · 2 public · ~0 hidden)
- 19: def `ineq2_trunc_geOne_coeffs`
- 124: def `ineq2_trunc_leOne_coeffs`

### Dim24/Inequalities/AppendixA/Polynomials/CoeffsVarphi.lean (180 ll · 2 public · ~0 hidden)
- 18: def `varphi_trunc_geOne_coeffs`
- 74: def `varphi_trunc_leOne_coeffs`

### Dim24/Inequalities/AppendixA/Polynomials/CoeffsVarphiInt.lean (81 ll · 2 public · ~0 hidden)
- 22: abbrev `varphi_trunc_geOne_coeffsZV`
- 75: theorem `varphi_trunc_geOne_coeffs_eq_map`

### Dim24/Inequalities/AppendixA/VarphiLeOneNumLowerBound/CoeffModel.lean (436 ll · 22 public · ~24 hidden)
- 55: def `Acoeff`
- 63: lemma `Acoeff_nonneg_fin`
- 83: def `Bcoeff`
- 87: def `Ccoeff`
- 91: def `invPiForB`
- 94: def `invPiSqForC`
- 97: def `Akeep`
- 100: def `Ashift`
- 104: def `Bkeep`
- 107: def `Bshift`
- 111: def `Ckeep`
- 114: def `invPiForBNum`
- 117: def `invPiSqForCNum`
- 120: def `AkeepNum`
- 123: def `AshiftNum`
- 127: def `BkeepNum`
- 131: def `BshiftNum`
- 135: def `CkeepNum`
- 185: def `truncCoeffFormula`
- 193: def `truncCoeffFormulaNum`
- 201: def `truncCoeffsExpected`
- 397: lemma `trunc_eval₂_eq_sum_range_formula`

### Dim24/Inequalities/AppendixA/VarphiLeOneNumLowerBound/HeadIdentification.lean (189 ll · 8 public · ~1 hidden)
- 28: def `aA`
- 31: def `aB`
- 34: def `aC`
- 45: lemma `qhead_coeffVarphiNum_eq`
- 55: lemma `qhead_coeffPhi1Core_eq`
- 65: lemma `qhead_coeffPhi2Core_eq`
- 80: def `headS`
- 89: lemma `headS_eq_exactTrunc`

### Dim24/Inequalities/AppendixA/VarphiLeOneNumLowerBound/ExactTruncTail/AuxIneqs.lean (205 ll · 2 public · ~0 hidden)
- 28: lemma `Bpart_sum_le`
- 147: lemma `Ckeep_sum_le`

### Dim24/Inequalities/AppendixA/VarphiLeOneNumLowerBound/ExactTruncTail/ExactTruncation.lean (341 ll · 3 public · ~0 hidden)
- 33: def `exactCoeff`
- 39: def `exactTrunc`
- 43: lemma `trunc_eval₂_le_exactTrunc`

### Dim24/Inequalities/AppendixA/VarphiLeOneNumLowerBound/TailBound/NormRemainder.lean (324 ll · 1 public · ~1 hidden)
- 33: lemma `norm_remainder_le`

### Dim24/Inequalities/AppendixA/VarphiLeOneNumLowerBound/TailBound/PowComparisons.lean (103 ll · 3 public · ~0 hidden)
- 31: lemma `pow100_le_one_div_23_pow88_mul_pow12`
- 43: lemma `t_mul_pow100_le_one_div_23_pow88_mul_pow12`
- 68: lemma `t_sq_mul_pow100_le_one_div_23_pow88_mul_pow12`

### Dim24/Inequalities/AppendixA/VarphiLeOneNumLowerBound/TailBound/TailEstimate.lean (171 ll · 2 public · ~0 hidden)
- 24: theorem `exactTrunc_sub_eps_le_num_re`
- 156: theorem `varphiNum_lower_bound_leOne`

### Dim24/Inequalities/Certificate/ZVArith.lean (117 ll · 13 public · ~0 hidden) [NON-MODULE: everything visible]
- 31: def `NVarphi`
- 35: def `coeffZV`
- 40: def `truncZV`
- 45: def `addZV`
- 50: def `smulZV`
- 55: def `mulZV`
- 62: def `mulFunZV`
- 74: lemma `coeffZV_ofFn_lt`
- 79: lemma `coeffZV_trunc`
- 84: lemma `coeffZV_addZV`
- 90: lemma `coeffZV_smulZV`
- 95: lemma `coeffZV_mulZV`
- 104: lemma `coeffZV_mulZV_trunc`

### Dim24/Inequalities/Ineq2/GeOneCoeffs.lean (296 ll · 9 public · ~19 hidden)
- 34: def `N`
- 100: def `psiSnumCoeffs_table`
- 152: def `psiSnumCoeffs`
- 156: def `piUpper10Q`
- 159: def `cPiLower10Q`
- 163: def `ineq2_trunc_geOne_coeffs_expected`
- 171: lemma `ineq2_trunc_geOne_coeffs_expected_length`
- 176: lemma `ineq2_trunc_geOne_coeffs_expected_getD`
- 277: theorem `ineq2_trunc_geOne_coeffs_eq_expected`

### Dim24/Inequalities/Ineq2/GeOnePsiSnumOps.lean (81 ll · 10 public · ~0 hidden)
- 25: def `coeffList`
- 29: def `mulZ`
- 35: def `addZ`
- 39: def `negZ`
- 43: def `smulZ`
- 47: def `powZ`
- 52: def `shift1Z`
- 59: def `theta01CoeffTrunc`
- 64: def `theta10CoeffTrunc`
- 69: def `psiSnumCoeffs_calc`

### Dim24/Inequalities/Ineq2/Statement.lean (29 ll · 1 public · ~0 hidden)
- 23: theorem `ineq2_imagAxis`

### Dim24/Inequalities/Ineq2/GeOne/Monotonicity.lean (147 ll · 4 public · ~3 hidden)
- 35: def `cPiLower10`
- 38: lemma `cPiLower10_le_cPi`
- 42: lemma `cPiLower10_pos`
- 109: lemma `ineq2_num_it_re_ge_cPiLower10`

### Dim24/Inequalities/Ineq2/GeOne/NumTruncBound.lean (154 ll · 1 public · ~2 hidden)
- 142: theorem `ineq2_imagAxis_ge_one`

### Dim24/Inequalities/Ineq2/GeOne/TruncEvalRewrite.lean (350 ll · 2 public · ~6 hidden)
- 210: lemma `ineq2_trunc_geOne_eval_eq_varphi_sub_cPiLower10_mul_psiSnum_trunc`
- 263: lemma `psiS_num_trunc_geOne_norm_sub_le`

### Dim24/Inequalities/Ineq2/GeOne/TruncRewrite.lean (67 ll · 3 public · ~2 hidden)
- 37: lemma `cPiLower10Q_cast`
- 42: def `psiSnum_trunc_eval`
- 53: lemma `psiSnum_trunc_eval_eq_sum_coeffFun`

### Dim24/Inequalities/Ineq2/GeOne/VarphiRealPart.lean (57 ll · 1 public · ~2 hidden)
- 41: lemma `varphi_num_trunc_geOne_re_lower`

### Dim24/Inequalities/Ineq2/GeOne/AppendixA/Trunc.lean (76 ll · 4 public · ~0 hidden)
- 51: def `ineq2_trunc_geOne`
- 60: def `ineq2_trunc_geOne_c0Q`
- 66: lemma `ineq2_trunc_geOne_c0Q_pos`
- 72: lemma `one_div_25_lt_ineq2_trunc_geOne_c0Q`

### Dim24/Inequalities/Ineq2/GeOne/AppendixA/TruncPos.lean (162 ll · 1 public · ~0 hidden)
- 49: theorem `ineq2_trunc_geOne_pos`

### Dim24/Inequalities/Ineq2/GeOne/DenomReduction/LowerBound.lean (57 ll · 1 public · ~0 hidden)
- 29: theorem `ineq2_lowerBound_of_num`

### Dim24/Inequalities/Ineq2/GeOne/DenomReduction/Numerators.lean (121 ll · 6 public · ~0 hidden)
- 38: def `varphi_num`
- 44: def `psiS_num`
- 48: lemma `psiS_eq_psiS_num_div_Delta_sq`
- 60: lemma `varphi_num_it_im`
- 76: lemma `psiS_num_it_im`
- 93: lemma `ineq2_num_it_re_eq`

### Dim24/Inequalities/Ineq2/GeOne/Ineq2PsiSnum/RSeries.lean (92 ll · 3 public · ~0 hidden)
- 35: def `rseries`
- 39: def `convZ`
- 46: lemma `rseries_mul_cast`

### Dim24/Inequalities/Ineq2/GeOne/Ineq2PsiSnum/RSeriesOps.lean (454 ll · 1 public · ~10 hidden)
- 219: lemma `psiS_num_it_eq_rseries_psiSnumCoeffFun`

### Dim24/Inequalities/Ineq2/GeOne/Ineq2PsiSnum/SummabilityReindex.lean (198 ll · 4 public · ~2 hidden)
- 53: lemma `abs_theta01CoeffFun_le`
- 59: lemma `abs_theta10CoeffFun_le`
- 70: lemma `summable_norm_rseries_of_coeffBound`
- 115: lemma `summable_rseries_of_coeffBound`

### Dim24/Inequalities/Ineq2/GeOne/Ineq2PsiSnum/PsiSnumCoeffs/Bounds.lean (309 ll · 18 public · ~0 hidden)
- 33: def `shift1Fun`
- 38: def `addFun`
- 41: def `negFun`
- 44: def `smulFun`
- 47: def `mulFun`
- 50: def `oneFun`
- 53: def `powFun`
- 58: def `H4CoeffFun`
- 65: def `H2CoeffFun`
- 68: def `psiSnumCoeffFun`
- 77: lemma `abs_theta01CoeffFun_le_two`
- 81: lemma `abs_theta10CoeffFun_le_two`
- 88: lemma `abs_mulFun_le`
- 98: lemma `abs_powFun_le`
- 159: lemma `abs_shift1Fun_le`
- 181: lemma `abs_H4CoeffFun_le`
- 194: lemma `abs_H2CoeffFun_le`
- 216: lemma `abs_psiSnumCoeffFun_le`

### Dim24/Inequalities/Ineq2/GeOne/Ineq2PsiSnum/PsiSnumCoeffs/Cert.lean (435 ll · 1 public · ~11 hidden)
- 260: lemma `psiSnumCoeffs_calc_getD_eq`

### Dim24/Inequalities/Ineq2/GeOne/Ineq2Varphi/CertAssemble.lean (137 ll · 1 public · ~1 hidden)
- 89: lemma `varphi_trunc_geOne_eval_eq_sum`

### Dim24/Inequalities/Ineq2/GeOne/Ineq2Varphi/CertData.lean (242 ll · 3 public · ~0 hidden)
- 30: def `coeffVarphiNumListZV`
- 42: lemma `coeffZV_coeffVarphiNumList_eq`
- 237: lemma `coeffVarphiNumListZV_eq_expected`

### Dim24/Inequalities/Ineq2/GeOne/Ineq2Varphi/CertPrelude.lean (207 ll · 21 public · ~13 hidden)
- 58: def `coeffE2ZV`
- 60: def `coeffE4ZV`
- 62: def `coeffE6ZV`
- 84: def `coeffE2SqZV`
- 86: def `coeffE4SqZV`
- 88: def `coeffE4CubeZV`
- 90: def `coeffE4FourthZV`
- 92: def `coeffE6SqZV`
- 95: def `coeffLinZV`
- 99: def `coeffLin`
- 106: def `coeffVarphiNumZV`
- 144: lemma `coeffVarphiNum_eq_cast`
- 186: def `coeffE2ListZV`
- 188: def `coeffE4ListZV`
- 190: def `coeffE6ListZV`
- 192: def `coeffE2SqListZV`
- 194: def `coeffE4SqListZV`
- 196: def `coeffE4CubeListZV`
- 198: def `coeffE4FourthListZV`
- 200: def `coeffE6SqListZV`
- 203: def `coeffLinListZV`

### Dim24/Inequalities/Ineq2/GeOne/Ineq2Varphi/TailBound.lean (204 ll · 1 public · ~0 hidden)
- 68: lemma `varphi_num_trunc_geOne_norm_sub_le`

### Dim24/Inequalities/Ineq2/GeOne/TailNumerics/ConstantsPi.lean (83 ll · 8 public · ~0 hidden)
- 35: def `piLower10`
- 37: def `piUpper10`
- 40: lemma `piLower10_eq`
- 44: lemma `piUpper10_eq`
- 48: lemma `piLower10_lt_pi`
- 54: lemma `pi_lt_piUpper10`
- 60: lemma `cPi_le_44`
- 72: lemma `cPiLower_le`

### Dim24/Inequalities/Ineq2/GeOne/TailNumerics/GeomRatio.lean (100 ll · 6 public · ~1 hidden)
- 45: lemma `powGeomRatio_q_le_half_of_q_le_one_div_535`
- 51: lemma `powGeomRatio_r_le_half_of_r_le_one_div_23`
- 61: lemma `powGeomRatio_r_le_half_of_r_le_one_div_23_27`
- 71: lemma `const_varphi_tail_lt_half_eps`
- 81: lemma `const_psi_tail_lt_half_eps`
- 92: lemma `const_psi27_tail_lt_half_eps`

### Dim24/Inequalities/Ineq2/GeOne/TailNumerics/Majorant.lean (282 ll · 5 public · ~0 hidden)
- 41: lemma `varphi_majorant_tail_bound`
- 107: lemma `psi_majorant_tail_bound`
- 172: lemma `psi_majorant_tail_bound_cPi`
- 196: lemma `psi_majorant_tail_bound27`
- 259: lemma `psi_majorant_tail_bound_cPi27`

### Dim24/Inequalities/Ineq2/GeOnePsiSnumCert/SumRange.lean (229 ll · 12 public · ~6 hidden)
- 29: def `sumRangeZ`
- 53: def `sumRangeZ_fast`
- 111: def `theta01CoeffTrunc_fast`
- 116: def `theta10CoeffTrunc_fast`
- 131: def `mulZ_fast`
- 181: def `powZ_fast`
- 191: def `theta01Z_fast`
- 195: def `theta10Z_fast`
- 199: def `H4Z_fast`
- 204: def `H2Z_fast`
- 209: def `psiSnumCoeffs_calc_fast`
- 219: lemma `psiSnumCoeffs_calc_fast_eq_slow`

### Dim24/Inequalities/Ineq2/GeOnePsiSnumCert/VerifyH4H2.lean (270 ll · 1 public · ~14 hidden)
- 261: theorem `psiSnumCoeffs_calc_eq_cert`

### Dim24/Inequalities/Ineq2/GeOnePsiSnumCert/VerifyThetaH4.lean (313 ll · 9 public · ~8 hidden)
- 32: def `oneZ`
- 37: lemma `get_eq_getD`
- 43: lemma `theta01Z_fast_eq_table`
- 48: lemma `theta10Z_fast_eq_table`
- 122: lemma `powZ_fast_theta01_4`
- 233: lemma `powZ_fast_theta10_4`
- 274: lemma `shift1_theta10_pow4`
- 279: lemma `mul_H4_pow2`
- 298: lemma `mul_H4_one`

### Dim24/Inequalities/Ineq2/GeOnePsiSnumTables/H4Pow2Table.lean (163 ll · 6 public · ~0 hidden)
- 15: def `H4Z_pow2_table`
- 31: def `H2Z_pow5_table`
- 49: def `H2Z_pow6_table`
- 67: def `H2Z_pow7_table`
- 86: def `termA_table`
- 125: def `termB_table`

### Dim24/Inequalities/Ineq2/GeOnePsiSnumTables/ThetaTables.lean (404 ll · 12 public · ~0 hidden)
- 17: def `theta01Z_table`
- 42: def `theta10Z_table`
- 67: def `theta01Z_pow2_table`
- 97: def `theta01Z_pow3_table`
- 127: def `H4Z_table`
- 152: def `theta10Z_pow2_table`
- 182: def `theta10Z_pow3_table`
- 212: def `theta10Z_pow4_table`
- 242: def `H2Z_table`
- 267: def `H2Z_pow2_table`
- 306: def `H2Z_pow3_table`
- 352: def `H2Z_pow4_table`

### Dim24/Inequalities/Ineq2/LeOne/Positivity.lean (114 ll · 1 public · ~0 hidden)
- 27: theorem `ineq2_imagAxis_le_one`

### Dim24/Inequalities/Ineq2/LeOne/Trunc.lean (417 ll · 3 public · ~11 hidden)
- 363: theorem `ineq2_exact_trunc_sub_eps_le_num_re`
- 383: theorem `ineq2_exact_trunc_sub_eps_pos`
- 396: theorem `ineq2_tail_bound_leOne`

### Dim24/Inequalities/Ineq2/LeOne/TruncAux/CoeffModel.lean (102 ll · 8 public · ~13 hidden)
- 32: def `N`
- 35: def `phinumCoeffQ`
- 39: def `phi1CoreCoeffQ`
- 43: def `phi2CoreCoeffQ`
- 47: def `psiInumCoeffQ`
- 52: def `A0`
- 56: def `B0`
- 61: def `C0`

### Dim24/Inequalities/Ineq2/LeOne/TruncAux/Denom.lean (112 ll · 5 public · ~0 hidden)
- 32: def `ineq2_transformed_neg`
- 40: def `ineq2_num`
- 47: lemma `ineq2_transformed_neg_eq_num_div_Delta_sq`
- 63: lemma `ineq2_transformed_neg_re_eq`
- 90: theorem `ineq2_lowerBound_of_num`

### Dim24/Inequalities/Ineq2/LeOne/TruncAux/ExactTrunc.lean (47 ll · 2 public · ~0 hidden)
- 37: def `ineq2_exact_coeff`
- 44: def `ineq2_exact_trunc`

### Dim24/Inequalities/Ineq2/LeOne/TruncAux/PariCoeffs.lean (139 ll · 1 public · ~0 hidden)
- 33: def `ineq2_trunc_leOne_coeffs_pari`

### Dim24/Inequalities/Ineq2/LeOne/TruncAux/ExactTruncPosRigorous/Common.lean (282 ll · 20 public · ~5 hidden)
- 53: def `t0`
- 56: def `t0Q`
- 59: lemma `t0Q_cast`
- 63: def `rUpper`
- 66: def `rUpperQ`
- 69: def `invPiLowerQ`
- 72: def `invPiUpperQ`
- 75: def `invPiLower`
- 78: def `invPiUpper`
- 81: def `invPiSqLowerQ`
- 84: def `invPiSqUpperQ`
- 87: def `invPiSqLower`
- 90: def `invPiSqUpper`
- 94: def `CinvBoundQ`
- 111: lemma `invPiLower_le_inv_pi`
- 118: lemma `inv_pi_le_invPiUpper`
- 126: lemma `invPiSqLower_le_inv_pi_sq`
- 140: lemma `inv_pi_sq_le_invPiSqUpper`
- 168: lemma `r_lt_one_div_28_of_t0_le`
- 256: lemma `r_ge_one_div_30_of_le_t0`

### Dim24/Inequalities/Ineq2/LeOne/TruncAux/ExactTruncPosRigorous/LargeDefs.lean (170 ll · 12 public · ~0 hidden)
- 37: def `cQ`
- 40: def `coeffLarge`
- 46: def `coeffsLarge`
- 49: def `polyLarge`
- 98: lemma `A0_nonpos_of_lt`
- 105: lemma `B0_nonneg_of_lt`
- 114: lemma `coeffLarge_eq_zero_0`
- 117: lemma `coeffLarge_eq_zero_1`
- 120: lemma `coeffLarge_eq_zero_3`
- 123: lemma `coeffLarge_pos_two`
- 130: lemma `coeffLarge_pair_dom`
- 137: lemma `sum_range_two_mul`

### Dim24/Inequalities/Ineq2/LeOne/TruncAux/ExactTruncPosRigorous/LargeEvalLe.lean (277 ll · 1 public · ~1 hidden)
- 259: lemma `exact_trunc_sub_eps_pos_of_t0_le`

### Dim24/Inequalities/Ineq2/LeOne/TruncAux/ExactTruncPosRigorous/LargeEvalPos.lean (186 ll · 1 public · ~0 hidden)
- 32: lemma `polyLarge_eval_pos`

### Dim24/Inequalities/Ineq2/LeOne/TruncAux/ExactTruncPosRigorous/SmallDefs.lean (256 ll · 4 public · ~10 hidden)
- 33: def `coeffSmall`
- 39: def `coeffsSmall`
- 219: lemma `coeffsSmall_getD_eq_coeffSmall`
- 254: def `polySmall`

### Dim24/Inequalities/Ineq2/LeOne/TruncAux/ExactTruncPosRigorous/SmallEvalLe.lean (276 ll · 1 public · ~2 hidden)
- 239: lemma `exact_trunc_sub_eps_pos_of_le_t0`

### Dim24/Inequalities/Ineq2/LeOne/TruncAux/ExactTruncPosRigorous/SmallIntervalLB.lean (288 ll · 10 public · ~3 hidden)
- 39: def `absSumQ`
- 71: def `powQ`
- 75: def `headLB`
- 81: def `headLBRec`
- 98: def `intervalLB`
- 103: def `intervalLBWeak`
- 107: def `intervalLBWeakRec`
- 111: lemma `intervalLBWeakRec_eq_intervalLBWeak`
- 116: lemma `intervalLBWeak_le_intervalLB`
- 138: lemma `eval₂_polyOfCoeffs_ge_intervalLB`

### Dim24/Inequalities/Ineq2/LeOne/TruncAux/NumTailBound/Defs.lean (142 ll · 3 public · ~0 hidden)
- 45: def `ineq2_num_head`
- 56: def `ineq2_num_tail`
- 67: lemma `ineq2_num_eq_head_add_tail`

### Dim24/Inequalities/Ineq2/LeOne/TruncAux/NumTailBound/Head.lean (218 ll · 1 public · ~6 hidden)
- 213: lemma `ineq2_num_head_re_eq_exact_trunc`

### Dim24/Inequalities/Ineq2/LeOne/TruncAux/NumTailBound/TailConstants.lean (128 ll · 6 public · ~0 hidden)
- 32: lemma `invPiUpper10Q_nonneg`
- 37: lemma `Cvarphi_nonneg`
- 41: lemma `const_varphi_le_eps_div_4`
- 60: lemma `const_phi1_le_eps_div_4`
- 83: lemma `const_phi2_le_eps_div_4`
- 106: lemma `const_psi_le_eps_div_4`

### Dim24/Inequalities/Ineq2/LeOne/TruncAux/NumTailBound/TailNormBound.lean (67 ll · 1 public · ~0 hidden)
- 34: lemma `ineq2_num_tail_norm_le`

### Dim24/Inequalities/Ineq2/LeOne/TruncAux/NumTailBound/TailTermBounds.lean (369 ll · 4 public · ~0 hidden)
- 33: lemma `varphi_term_norm_le`
- 91: lemma `phi1_term_norm_le`
- 185: lemma `phi2_term_norm_le`
- 283: lemma `psi_term_norm_le`

### Dim24/Inequalities/Ineq2/LeOne/TruncAux/NumTailBound/TailTriangle.lean (61 ll · 1 public · ~0 hidden)
- 32: lemma `ineq2_num_tail_norm_le_sum_terms`

### Dim24/Inequalities/VarphiNeg/Statement.lean (26 ll · 1 public · ~0 hidden)
- 20: theorem `varphi_imagAxis_neg`

### Dim24/Inequalities/VarphiNeg/GeOne/AppendixABridge.lean (63 ll · 3 public · ~9 hidden)
- 25: lemma `appendixA_varphi_num_eq`
- 29: lemma `appendixA_q_eq`
- 55: lemma `appendixA_coeffVarphiNum_eq`

### Dim24/Inequalities/VarphiNeg/GeOne/Defs.lean (117 ll · 14 public · ~0 hidden)
- 49: def `varphi_num`
- 55: lemma `varphi_num_eq_varphi_mul_Delta_sq`
- 68: def `coeffE2`
- 71: def `coeffE4`
- 74: def `coeffE6`
- 78: def `conv`
- 82: def `coeffE2Sq`
- 85: def `coeffE4Sq`
- 88: def `coeffE4Cube`
- 91: def `coeffE4Fourth`
- 94: def `coeffE6Sq`
- 98: def `coeffLin`
- 102: lemma `coeffLin_eq_lincomb`
- 109: def `coeffVarphiNum`

### Dim24/Inequalities/VarphiNeg/GeOne/Negativity.lean (201 ll · 1 public · ~2 hidden)
- 197: theorem `varphi_imagAxis_neg_ge_one`

### Dim24/Inequalities/VarphiNeg/GeOne/TailBound/Geometric.lean (108 ll · 1 public · ~0 hidden)
- 33: lemma `powGeomTail_bound_eps_scaled`

### Dim24/Inequalities/VarphiNeg/GeOne/TailBound/TailBound.lean (181 ll · 1 public · ~0 hidden)
- 30: theorem `varphi_tail_bound_geOne`

### Dim24/Inequalities/VarphiNeg/LeOne/Negativity.lean (86 ll · 3 public · ~0 hidden)
- 26: theorem `varphi_tail_bound_leOne`
- 34: theorem `varphi_trunc_leOne_pos`
- 39: theorem `varphi_imagAxis_neg_le_one`

### Dim24/Inequalities/VarphiNeg/LeOne/Transform.lean (80 ll · 1 public · ~0 hidden)
- 27: theorem `tPow10_varphi_iOverT`

### Dim24/Inequalities/VarphiNeg/LeOne/Trunc/DeltaBounds.lean (87 ll · 2 public · ~0 hidden)
- 30: lemma `Delta_it_re_le_q`
- 80: lemma `Delta_it_re_sq_le_q_sq`

### Dim24/Inequalities/VarphiNeg/LeOne/Trunc/ExactTruncTailBound.lean (56 ll · 1 public · ~0 hidden)
- 34: theorem `exactTrunc_sub_eps_le_transformed_re`

### Dim24/Inequalities/VarphiNeg/LeOne/Trunc/TransformedRe.lean (129 ll · 2 public · ~2 hidden)
- 30: def `transformed_num`
- 102: lemma `transformed_re_lowerBound_of_num`

### Dim24/Inequalities/VarphiNeg/LeOne/Trunc/ExactTruncPosRigorous/Positivity.lean (202 ll · 1 public · ~1 hidden)
- 65: theorem `varphi_exact_trunc_sub_eps_pos`

### Dim24/Inequalities/VarphiNeg/LeOne/Trunc/ExactTruncPosRigorous/Prelude.lean (300 ll · 22 public · ~0 hidden)
- 49: def `uLoQ`
- 52: def `uHiQ`
- 55: def `uLoSqQ`
- 58: def `uHiSqQ`
- 61: def `uLo`
- 64: def `uHi`
- 67: def `uLoSq`
- 70: def `uHiSq`
- 73: lemma `uLo_le_inv_pi`
- 77: lemma `inv_pi_le_uHi`
- 81: lemma `exp_seven_gt_1000`
- 100: lemma `exp_neg_seven_lt_one_div_1000`
- 107: lemma `exp_neg_four_pi_lt_one_div_535_sq`
- 127: lemma `mul_exp_neg_le_exp_neg_one`
- 132: lemma `exactCoeff_odd`
- 141: def `bBoundQ`
- 144: def `cBoundSqQ`
- 147: def `coeff1_lbQ`
- 151: def `deriv_lbQ`
- 155: lemma `coeff1_lbQ_nonneg_fin`
- 173: lemma `deriv_lbQ_nonneg_fin`
- 192: lemma `exactCoeff_nonneg_even_ge6`

### Dim24/Inequalities/VarphiNeg/LeOne/Trunc/ExactTruncPosRigorous/Term2LowerBound.lean (166 ll · 1 public · ~0 hidden)
- 26: lemma `term2_lower_bound`

### Dim24/Inequalities/VarphiNeg/LeOne/Trunc/ExactTruncPosRigorous/Term4LowerBound.lean (213 ll · 1 public · ~0 hidden)
- 28: lemma `term4_lower_bound`

### Dim24/LeechLattice/Basis.lean (216 ll · 3 public · ~17 hidden)
- 83: def `Leech_ℤBasis`
- 195: theorem `leech_fundamentalDomain_volume`
- 206: theorem `leech_covolume`

### Dim24/LeechLattice/Defs.lean (78 ll · 4 public · ~0 hidden)
- 38: def `leechGeneratorMatrixInt`
- 67: def `leechGeneratorRowsUnscaled`
- 71: def `leechGeneratorRows`
- 75: def `LeechLattice`

### Dim24/LeechLattice/Instances.lean (202 ll · 3 public · ~12 hidden)
- 155: def `leechRBasis`
- 171: instance `instDiscreteLeechLattice`
- 188: instance `instIsZLatticeLeechLattice`

### Dim24/LeechLattice/Norm.lean (1271 ll · 2 public · ~0 hidden) [NON-MODULE: everything visible]
- 229: theorem `leech_norm_sq_eq_two_mul`
- 1244: theorem `leech_norm_lower_bound`

### Dim24/MagicFunction/MkRadial.lean (40 ll · 1 public · ~0 hidden)
- 24: def `mkRadial`

### Dim24/MagicFunction/PureImagCommon.lean (109 ll · 12 public · ~0 hidden)
- 33: lemma `z₃'_eq_neg_conj_z₁'`
- 37: lemma `z₄'_eq_neg_conj_z₂'`
- 41: lemma `z₅'_eq_neg_conj`
- 45: lemma `z₆'_eq_neg_conj`
- 49: lemma `conj_intervalIntegral`
- 55: def `negConjH`
- 61: lemma `negConjH_coe`
- 64: lemma `conj_two`
- 74: lemma `conj_eq_of_im_eq_zero`
- 78: lemma `conj_cexp`
- 82: lemma `conj_tprod_nat`
- 90: lemma `conj_Δ`

### Dim24/MagicFunction/Radial.lean (54 ll · 3 public · ~0 hidden)
- 31: def `axisVec`
- 39: lemma `norm_axisVec_sq`
- 45: def `radialProfile`

### Dim24/MagicFunction/SpecialValuesExpU.lean (130 ll · 14 public · ~0 hidden)
- 31: def `expU`
- 35: lemma `continuous_expU`
- 40: lemma `differentiableAt_expU`
- 45: lemma `norm_expU_le_one`
- 60: lemma `expU_add`
- 64: lemma `expU_add_one_mul`
- 69: lemma `expU_add_one`
- 74: lemma `expU_add_one_mul_inv`
- 80: lemma `expU_two_mul_nat_one`
- 84: lemma `hasDerivAt_expU_one`
- 91: lemma `hasDerivAt_expU_one_inv`
- 99: lemma `hasDerivAt_factor_even`
- 109: lemma `expU_z₁'_eq_z₅'`
- 119: lemma `expU_z₃'_eq_z₅'`

### Dim24/MagicFunction/A/Defs.lean (36 ll · 1 public · ~0 hidden)
- 31: def `a`

### Dim24/MagicFunction/A/LaplaceZeros.lean (135 ll · 1 public · ~0 hidden) [NON-MODULE: everything visible]
- 45: lemma `I₁'_add_I₃'_add_I₅'_eq_imag_axis`

### Dim24/MagicFunction/A/PureImag.lean (593 ll · 1 public · ~16 hidden)
- 574: theorem `a_mapsTo_pureImag`

### Dim24/MagicFunction/A/VarphiBounds.lean (1183 ll · 2 public · ~39 hidden)
- 1104: theorem `varphi_isBigO_exp_neg_two_pi`
- 1166: lemma `tendsto_varphi_atImInfty`

### Dim24/MagicFunction/A/DefsAux/Prelude.lean (170 ll · 22 public · ~0 hidden)
- 47: def `varphi'`
- 58: lemma `measurable_varphi'`
- 87: def `Φ₁'`
- 91: def `Φ₂'`
- 94: def `Φ₃'`
- 98: def `Φ₄'`
- 101: def `Φ₅'`
- 105: def `Φ₆'`
- 119: def `Φ₁`
- 122: def `Φ₂`
- 125: def `Φ₃`
- 128: def `Φ₄`
- 131: def `Φ₅`
- 134: def `Φ₆`
- 143: def `I₁'`
- 146: def `I₂'`
- 149: def `I₃'`
- 152: def `I₄'`
- 155: def `I₅'`
- 158: def `I₆'`
- 161: def `a'`
- 166: def `aProfile`

### Dim24/MagicFunction/A/DefsAux/VarphiExpBounds.lean (120 ll · 3 public · ~0 hidden)
- 31: lemma `continuous_varphi`
- 35: lemma `continuousOn_varphi_resToImagAxis_Ici_one`
- 41: lemma `exists_bound_norm_varphi_resToImagAxis_exp_Ici_one`

### Dim24/MagicFunction/A/DefsAux/Schwartz/Function.lean (124 ll · 1 public · ~0 hidden)
- 39: def `aAux`

### Dim24/MagicFunction/A/DefsAux/Schwartz/I1Decay.lean (250 ll · 1 public · ~1 hidden)
- 49: theorem `decay_I₁'`

### Dim24/MagicFunction/A/DefsAux/Schwartz/I1Prelude.lean (144 ll · 8 public · ~0 hidden)
- 42: def `coeff`
- 45: def `h`
- 49: def `g`
- 52: def `gN`
- 55: lemma `I₁'_eq_integral`
- 60: lemma `coeff_norm_le`
- 66: lemma `varphi'_neg_one_div_z₁'_add_one_eq`
- 86: lemma `exists_bound_norm_h`

### Dim24/MagicFunction/A/DefsAux/Schwartz/I1Smoothness.lean (147 ll · 3 public · ~10 hidden)
- 113: def `I`
- 124: lemma `iteratedDeriv_I₁'_eq_integral_gN`
- 134: theorem `contDiff_I₁'`

### Dim24/MagicFunction/A/DefsAux/Schwartz/I2Smooth.lean (151 ll · 2 public · ~7 hidden)
- 109: theorem `contDiff_I₂'`
- 124: theorem `decay_I₂'`

### Dim24/MagicFunction/A/DefsAux/Schwartz/I3Smooth.lean (250 ll · 2 public · ~2 hidden)
- 123: theorem `contDiff_I₃'`
- 139: theorem `decay_I₃'`

### Dim24/MagicFunction/A/DefsAux/Schwartz/I4Smooth.lean (153 ll · 2 public · ~7 hidden)
- 111: theorem `contDiff_I₄'`
- 126: theorem `decay_I₄'`

### Dim24/MagicFunction/A/DefsAux/Schwartz/I5Smooth.lean (252 ll · 2 public · ~2 hidden)
- 115: theorem `contDiff_I₅'`
- 143: theorem `decay_I₅'`

### Dim24/MagicFunction/A/DefsAux/Schwartz/I6ContDiffDecay.lean (290 ll · 2 public · ~1 hidden)
- 95: theorem `contDiffOn_I₆'_Ioi_neg1`
- 100: theorem `decay_I₆'`

### Dim24/MagicFunction/A/DefsAux/Schwartz/I6Differentiation.lean (171 ll · 6 public · ~3 hidden)
- 42: lemma `g_continuousOn`
- 65: lemma `gN_integrable`
- 126: def `F`
- 129: def `G`
- 132: lemma `hasDerivAt_F`
- 161: lemma `iteratedDeriv_G_eq`

### Dim24/MagicFunction/A/DefsAux/Schwartz/I6Preamble.lean (68 ll · 7 public · ~0 hidden)
- 39: def `s`
- 42: lemma `isOpen_s`
- 45: def `coeff`
- 48: def `g`
- 52: def `gN`
- 56: lemma `coeff_norm`
- 60: lemma `g_norm_bound`

### Dim24/MagicFunction/A/Eigen/Eigenfunction.lean (38 ll · 1 public · ~0 hidden)
- 23: theorem `eig_a`

### Dim24/MagicFunction/A/Eigen/GaussianFourier.lean (42 ll · 2 public · ~0 hidden)
- 26: lemma `fourierTransformCLE_symm_eq_of_even`
- 35: lemma `zpow_neg_twelve_mul_pow_twelve`

### Dim24/MagicFunction/A/Eigen/PermI12ContourDeformation.lean (91 ll · 2 public · ~1 hidden)
- 55: theorem `perm_I₁_I₂`
- 76: theorem `perm_I₃_I₄`

### Dim24/MagicFunction/A/Eigen/PermI12CurveIntegrals.lean (115 ll · 5 public · ~0 hidden)
- 32: lemma `I₁'_eq_curveIntegral_segment`
- 50: lemma `I₂'_eq_curveIntegral_segment`
- 68: lemma `I₃'_eq_curveIntegral_segment`
- 86: lemma `I₄'_eq_curveIntegral_segment`
- 104: lemma `I₃'_add_I₄'_eq_curveIntegral_segments`

### Dim24/MagicFunction/A/Eigen/PermI12FourierCurveIntegrals.lean (188 ll · 2 public · ~0 hidden)
- 38: lemma `fourier_I₁_eq_curveIntegral`
- 113: lemma `fourier_I₂_eq_curveIntegral`

### Dim24/MagicFunction/A/Eigen/PermI12FourierKernels.lean (117 ll · 4 public · ~0 hidden)
- 42: def `permI1Kernel`
- 47: def `permI2Kernel`
- 52: lemma `integral_permI1Kernel_x`
- 84: lemma `integral_permI2Kernel_x`

### Dim24/MagicFunction/A/Eigen/PermI12Integrability.lean (158 ll · 4 public · ~7 hidden)
- 41: lemma `integrable_phase_mul_gaussian`
- 92: lemma `ae_integrable_permI1Kernel_slice`
- 99: lemma `ae_integrable_permI2Kernel_slice`
- 136: lemma `integrable_integral_norm_permI1Kernel`

### Dim24/MagicFunction/A/Eigen/PermI12Measurability.lean (282 ll · 6 public · ~2 hidden)
- 51: lemma `neg_one_div_z₁line_add_one_eq`
- 56: lemma `varphi'_neg_one_div_z₁line_add_one_eq`
- 89: lemma `neg_one_div_z₂line_add_one_im_pos`
- 106: lemma `continuousOn_varphi'_neg_one_div_z₂line_add_one`
- 141: lemma `permI1Kernel_measurable`
- 212: lemma `permI2Kernel_measurable`

### Dim24/MagicFunction/A/Eigen/PermI12Prelude.lean (158 ll · 4 public · ~1 hidden)
- 54: def `Φ₁'`
- 58: def `Φ₃'`
- 64: def `Φ₁_fourier`
- 69: lemma `Φ₁_fourier_eq_deriv_mul`

### Dim24/MagicFunction/A/Eigen/PermI12ProductIntegrability.lean (173 ll · 2 public · ~4 hidden)
- 43: lemma `integrable_permI1Kernel`
- 163: lemma `integrable_permI2Kernel`

### Dim24/MagicFunction/A/Eigen/PermI12Regularity.lean (319 ll · 2 public · ~4 hidden)
- 298: lemma `diffContOnCl_ω_wedgeSet`
- 303: lemma `fderivWithin_ω_wedgeSet_symm`

### Dim24/MagicFunction/A/Eigen/PermI56ChangeOfVariables.lean (168 ll · 2 public · ~8 hidden)
- 44: def `g`
- 160: theorem `complete_change_of_variables`

### Dim24/MagicFunction/A/Eigen/PermI56FourierPermutation.lean (283 ll · 2 public · ~0 hidden)
- 35: theorem `perm_I₅`
- 268: theorem `perm_I₆`

### Dim24/MagicFunction/A/Eigen/PermI56KernelSetup.lean (410 ll · 8 public · ~8 hidden)
- 44: def `permI5Kernel`
- 54: def `μvol`
- 57: lemma `μvol_def`
- 64: def `μvol24`
- 67: lemma `μvol24_def`
- 76: def `μIciOne`
- 80: lemma `μIciOne_def`
- 381: lemma `integrable_permI5Kernel`

### Dim24/MagicFunction/A/Eigen/Prelude.lean (122 ll · 7 public · ~0 hidden)
- 43: def `I₁`
- 50: def `I₂`
- 57: def `I₃`
- 64: def `I₄`
- 71: def `I₅`
- 78: def `I₆`
- 113: lemma `a_eq_sum_integrals`

### Dim24/MagicFunction/A/LaplaceZerosTail/HolomorphyHelpers.lean (432 ll · 14 public · ~16 hidden)
- 104: lemma `differentiableAt_Φ₂'`
- 124: lemma `differentiableAt_Φ₄'`
- 156: lemma `I₂'_eq_intervalIntegral_bottom`
- 184: lemma `I₄'_eq_intervalIntegral_bottom`
- 215: lemma `eq_sub_of_add_sub_eq_zero`
- 228: lemma `Φ₂'_shift_left`
- 237: lemma `Φ₄'_shift_right`
- 255: lemma `varphi_S_mul_pow`
- 329: lemma `Φ₂'_term_eq`
- 347: lemma `Φ₅'_term_eq`
- 361: lemma `Φ₄'_term_eq`
- 381: lemma `Φ₆'_term_eq`
- 389: lemma `Φ₂'_sub_two_mul_Φ₅'_add_Φ₄'_eq_two_mul_Φ₆'_uhp`
- 417: lemma `Φ₂'_sub_two_mul_Φ₅'_add_Φ₄'_eq_two_mul_Φ₆'`

### Dim24/MagicFunction/A/LaplaceZerosTail/TailBounds.lean (519 ll · 2 public · ~7 hidden)
- 53: lemma `exists_bound_norm_Δ_inv_mul_exp_two_pi`
- 403: lemma `exists_bound_norm_pow_ten_varphi_S`

### Dim24/MagicFunction/A/LaplaceZerosTail/TailDeform.lean (1163 ll · 3 public · ~34 hidden)
- 39: lemma `norm_cexp_pi_I_mul_u_mul`
- 956: lemma `integrable_imag_axis_Φ₅'`
- 988: theorem `I₂'_add_I₄'_add_I₆'_eq_imag_axis`

### Dim24/MagicFunction/A/SpecialValues/Aux01.lean (330 ll · 12 public · ~0 hidden)
- 39: def `zI`
- 45: lemma `zI_im_pos`
- 48: lemma `zI_mem_upperHalfPlane_set`
- 52: def `F`
- 56: lemma `expU_sub_one`
- 63: lemma `I₂'_as_F`
- 120: lemma `I₄'_as_F`
- 181: lemma `aProfile_even_reduction`
- 193: def `f0`
- 197: lemma `f0_add_one_sub`
- 221: lemma `norm_expU_mul_I`
- 242: lemma `differentiableOn_varphiOfComplex`

### Dim24/MagicFunction/A/SpecialValues/Aux02.lean (753 ll · 1 public · ~0 hidden)
- 35: lemma `f0_strip_cancel_I6`

### Dim24/MagicFunction/A/SpecialValues/Aux04.lean (236 ll · 2 public · ~3 hidden)
- 58: lemma `differentiableOn_varphi₁OfComplex`
- 163: lemma `strip_identity_varphi₁_mul_expU`

### Dim24/MagicFunction/A/SpecialValues/Prelude.lean (198 ll · 9 public · ~0 hidden) [NON-MODULE: everything visible]
- 41: def `aRadial`
- 44: lemma `aRadial_eq_aProfile`
- 62: lemma `I₁'_I₃'_I₅'_sum_of_even`
- 133: def `varphi₁'`
- 136: def `varphi₂'`
- 157: lemma `varphi_periodic`
- 162: lemma `varphi₁_periodic`
- 167: lemma `varphi₂_periodic`
- 172: lemma `varphi_S_transform_mul_pow10`

### Dim24/MagicFunction/A/SpecialValues/Radial.lean (120 ll · 5 public · ~0 hidden)
- 35: theorem `aRadial_zero`
- 42: theorem `aRadial_sqrtTwo`
- 50: theorem `aRadial_hasDerivAt_sqrtTwo`
- 84: theorem `aRadial_two`
- 90: theorem `aRadial_hasDerivAt_two`

### Dim24/MagicFunction/A/SpecialValues/Varphi1A.lean (690 ll · 13 public · ~3 hidden)
- 51: def `q`
- 54: lemma `q_ne_zero`
- 58: lemma `Delta_div_q_eq_boundedfactor`
- 65: lemma `tendsto_Delta_div_q`
- 70: lemma `tendsto_q_div_Delta`
- 95: lemma `sigma_five_le_pow_six`
- 99: lemma `summable_coeff_B_over_q`
- 251: lemma `E₂_mul_E₆_sub_E₄_sq`
- 275: lemma `tendsto_B_div_q`
- 371: lemma `varphi₁_rewrite`
- 399: lemma `tendsto_varphi₁_mul_q`
- 469: lemma `cexp_mul_succ_div_q`
- 552: lemma `tendsto_E₆_sub_one_div_q`

### Dim24/MagicFunction/A/SpecialValues/Varphi1B.lean (599 ll · 9 public · ~3 hidden)
- 34: lemma `tendsto_E₄_sub_one_div_q`
- 241: lemma `norm_q`
- 256: lemma `tendsto_q_atImInfty`
- 364: lemma `tendsto_Delta_div_q_sub_one_div_q`
- 433: lemma `tendsto_q_div_Delta_sub_one_div_q`
- 469: lemma `tendsto_q_div_Delta_sq_sub_one_div_q`
- 497: lemma `tendsto_E₂_mul_q_div_Delta_sub_one_div_q`
- 528: lemma `summable_coeff_B_over_q_shift`
- 538: lemma `B_div_q_eq_series`

### Dim24/MagicFunction/A/SpecialValues/Varphi1C.lean (260 ll · 2 public · ~4 hidden)
- 157: lemma `tendsto_varphi₁_sub_const_div_q`
- 251: lemma `tendsto_varphi₁_mul_q_sq`

### Dim24/MagicFunction/A/SpecialValues/Varphi2.lean (251 ll · 2 public · ~3 hidden)
- 111: lemma `tendsto_varphi₂_mul_q_sq`
- 159: lemma `tendsto_varphi₂_mul_q_sq_sub_const_div_q`

### Dim24/MagicFunction/A/SpecialValues/Aux03/Integrability.lean (375 ll · 3 public · ~18 hidden)
- 174: lemma `continuous_Δ`
- 181: lemma `continuous_varphi₁`
- 269: lemma `aProfile_even_eq_periodIntegral_varphi₁`

### Dim24/MagicFunction/A/SpecialValues/Aux03/Transforms.lean (157 ll · 1 public · ~5 hidden)
- 104: lemma `F_sub_F_sub_one`

### Dim24/MagicFunction/A/SpecialValues/EvenAProfile/AtFour.lean (185 ll · 1 public · ~1 hidden)
- 150: lemma `integral_varphi₁'_mul_expU_four_height_one`

### Dim24/MagicFunction/A/SpecialValues/EvenAProfile/Basic.lean (464 ll · 3 public · ~5 hidden)
- 32: lemma `intervalIntegrable_varphi₁'_mul_expU`
- 306: lemma `integral_varphi₁'_height_one`
- 431: lemma `integral_varphi₁'_mul_expU_two_height_one`

### Dim24/MagicFunction/A/SpecialValues/Final/DerivDefs.lean (771 ll · 25 public · ~14 hidden)
- 44: def `Vseg`
- 48: def `Vtail`
- 52: def `W`
- 55: def `coeffExp`
- 71: def `c864`
- 74: def `q`
- 79: lemma `q_imag_axis`
- 91: def `varphi₂Residual`
- 152: lemma `aProfile_eq_factorization_of_lt`
- 178: lemma `sin_eq_mul_sinc`
- 186: lemma `coeffExp_eq_two_mul_cos_sub_two`
- 264: lemma `tendsto_coeffExp_div_sq_nhdsGT_four`
- 461: def `tailSing`
- 464: lemma `tendsto_mul_tailSing_nhdsGT_four`
- 486: def `tailRemIntegrand`
- 496: def `tailRem`
- 500: lemma `exists_bound_norm_of_continuous`
- 513: lemma `continuous_q`
- 519: lemma `continuous_qH`
- 523: lemma `continuous_varphi₂`
- 555: lemma `continuous_varphi₂Residual`
- 583: lemma `tailRemIntegrand_eq_of_pos`
- 592: lemma `tailRemIntegrand_eq_sub_sing`
- 620: lemma `integrable_tailRemIntegrand`
- 667: lemma `Vtail_eq_tailRem_add_tailSing`

### Dim24/MagicFunction/A/SpecialValues/Final/DerivFour.lean (674 ll · 1 public · ~15 hidden)
- 658: theorem `aProfile_hasDerivAt_four`

### Dim24/MagicFunction/A/SpecialValues/Final/DerivTwoAtTwo.lean (335 ll · 1 public · ~1 hidden)
- 68: theorem `aProfile_hasDerivAt_two`

### Dim24/MagicFunction/A/SpecialValues/Final/Values.lean (117 ll · 4 public · ~0 hidden)
- 27: theorem `aProfile_zero`
- 46: theorem `aProfile_two`
- 70: theorem `aProfile_four`
- 98: lemma `differentiableAt_aProfile_of_lt`

### Dim24/MagicFunction/A/SpecialValues/Final/DerivTwoLaurent/AvaluesBridge.lean (178 ll · 3 public · ~2 hidden)
- 48: theorem `fProfile_eq_neg_pTilde_sub_coeffConstTerm_sub_remainderIntegral_of_lt`
- 57: theorem `fProfile_eq_neg_pTilde_sub_coeffConstTerm_sub_remainderIntegral_nhdsGT_two`
- 100: theorem `exists_laurent_aProfile_two_bridge`

### Dim24/MagicFunction/A/SpecialValues/Final/DerivTwoLaurent/AvaluesConvergentRange.lean (729 ll · 2 public · ~3 hidden)
- 305: theorem `aProfile_eq_neg_I_mul_coeffExp_mul_integral_pow_ten_varphi`
- 326: theorem `integral_pow_ten_varphi_eq_pTildeIntegral_add_avaluesRemainderIntegral`

### Dim24/MagicFunction/A/SpecialValues/Final/DerivTwoLaurent/AvaluesEqAvaluesImpl.lean (978 ll · 2 public · ~29 hidden)
- 130: theorem `fProfile_eq_neg_pTilde_sub_coeffConstTerm_sub_remainderIntegral_of_mem_Ioo_four_six`
- 965: theorem `fProfile_eq_neg_pTilde_sub_coeffConstTerm_sub_remainderIntegral_nhdsGT_two_impl`

### Dim24/MagicFunction/A/SpecialValues/Final/DerivTwoLaurent/AvaluesRemIntDom.lean (397 ll · 3 public · ~3 hidden)
- 52: theorem `exists_integrable_bound_Ici_one`
- 183: theorem `exists_integrable_bound_Ioc_zero_one`
- 308: theorem `exists_integrable_bound_Ioi_zero`

### Dim24/MagicFunction/A/SpecialValues/Final/DerivTwoLaurent/AvaluesRemainderIntegral.lean (367 ll · 1 public · ~0 hidden)
- 39: theorem `pTildeIntegral_eq_pTildeProfile_of_lt`

### Dim24/MagicFunction/A/SpecialValues/Final/DerivTwoLaurent/AvaluesRemainderIntegralDCT.lean (171 ll · 5 public · ~2 hidden)
- 31: lemma `continuous_iOverT_pos`
- 50: def `avaluesRemainderIntegrand`
- 54: theorem `avaluesRemainderIntegral_eq_integral_integrand`
- 63: theorem `aestronglyMeasurable_avaluesRemainderIntegrand`
- 137: theorem `continuousAt_avaluesRemainderIntegral_two_dct`

### Dim24/MagicFunction/A/SpecialValues/Final/DerivTwoLaurent/AvaluesRemainderIntegralDefs.lean (60 ll · 4 public · ~0 hidden)
- 34: def `pPaper`
- 42: def `pTildeIntegral`
- 48: def `avaluesRemainderIntegrandFull`
- 54: def `avaluesRemainderIntegral`

### Dim24/MagicFunction/A/SpecialValues/Final/DerivTwoLaurent/AvaluesRemainderLargeBound.lean (908 ll · 1 public · ~7 hidden)
- 756: theorem `exists_bound_remainder_large_proof`

### Dim24/MagicFunction/A/SpecialValues/Final/DerivTwoLaurent/Basic.lean (44 ll · 3 public · ~0 hidden)
- 31: def `l`
- 34: def `B`
- 37: lemma `B_eq_l_div_pi`

### Dim24/MagicFunction/A/SpecialValues/Final/DerivTwoLaurent/CCancel.lean (144 ll · 2 public · ~1 hidden)
- 42: def `coeffConstTerm`
- 120: theorem `exists_laurent_neg_pTilde_sub_coeffConstTerm_two`

### Dim24/MagicFunction/A/SpecialValues/Final/DerivTwoLaurent/CancelD.lean (110 ll · 5 public · ~0 hidden)
- 31: def `sincCorrLimit`
- 35: def `sincCorrCore`
- 39: def `sincCorr`
- 43: lemma `sincCorr_of_ne_two`
- 47: theorem `continuousAt_sincCorr_two`

### Dim24/MagicFunction/A/SpecialValues/Final/DerivTwoLaurent/CoeffExp.lean (75 ll · 1 public · ~0 hidden)
- 24: lemma `coeffExp_eq_neg_pi_sq_mul_sq_mul_sinc_sq_two`

### Dim24/MagicFunction/A/SpecialValues/Final/DerivTwoLaurent/Defs.lean (47 ll · 3 public · ~0 hidden)
- 31: def `constA2_av`
- 34: def `fProfile`
- 41: def `remTwo`

### Dim24/MagicFunction/A/SpecialValues/Final/DerivTwoLaurent/LaplaceIntegrals.lean (89 ll · 4 public · ~0 hidden)
- 22: lemma `integral_exp_neg_mul_Ioi`
- 29: lemma `integral_mul_exp_neg_mul_Ioi`
- 43: lemma `integral_exp_neg_mul_Ioi_complex`
- 65: lemma `integral_mul_exp_neg_mul_Ioi_complex`

### Dim24/MagicFunction/A/SpecialValues/Final/DerivTwoLaurent/Ptilde.lean (84 ll · 2 public · ~0 hidden)
- 27: def `pTildeProfile`
- 36: theorem `pTildeProfile_eq_principalPart_two`

### Dim24/MagicFunction/A/SpecialValues/Final/DerivTwoLaurent/SincAux.lean (70 ll · 3 public · ~5 hidden)
- 27: def `sincArg`
- 30: def `sincSq`
- 53: def `sincSqC`

### Dim24/MagicFunction/A/SpecialValues/Final/DerivTwoLaurent/SincExp.lean (283 ll · 2 public · ~4 hidden)
- 127: def `invSq`
- 244: theorem `tendsto_inv_sinc_sq_sub_one_div_sq_scaled`

### Dim24/MagicFunction/A/SpecialValues/Final/DerivTwoLaurent/SingularIntegral.lean (163 ll · 1 public · ~6 hidden)
- 147: theorem `exists_laurent_aProfile_two`

### Dim24/MagicFunction/A/SpecialValues/Final/DerivTwoLaurent/Varphi2ConstCoeff.lean (515 ll · 4 public · ~2 hidden)
- 51: lemma `tendsto_E₄_coeff_two`
- 166: lemma `tendsto_E₆_coeff_two`
- 277: lemma `tendsto_E₄_coeff_three`
- 393: lemma `tendsto_E₆_coeff_three`

### Dim24/MagicFunction/A/SpecialValues/Final/DerivTwoLaurent/Varphi2ConstTerm.lean (277 ll · 1 public · ~20 hidden)
- 119: lemma `tendsto_Delta_div_q_sub_one_div_q_coeff_two`

### Dim24/MagicFunction/A/SpecialValues/Final/DerivTwoLaurent/Varphi2ConstValue.lean (376 ll · 1 public · ~16 hidden)
- 299: lemma `tendsto_varphi₂_sub_c864_div_q_sq_sub_l_div_q`

### Dim24/MagicFunction/A/Zeros/ContourIdentities.lean (88 ll · 2 public · ~0 hidden)
- 43: lemma `coeff_two_mul_nat`
- 52: lemma `aProfile_two_mul_nat_of_two_lt`

### Dim24/MagicFunction/A/Zeros/DoubleZeros.lean (398 ll · 2 public · ~5 hidden)
- 352: theorem `a_zero_of_norm_sq_eq_two_mul`
- 370: theorem `aRadial_hasDerivAt_zero_of_two_lt`

### Dim24/MagicFunction/B/PureImag.lean (308 ll · 1 public · ~15 hidden)
- 292: theorem `b_mapsTo_pureImag`

### Dim24/MagicFunction/B/Zeros.lean (851 ll · 4 public · ~7 hidden)
- 80: lemma `bProfile_two_mul_nat`
- 724: lemma `bProfile_hasDerivAt_zero_two_mul_nat_of_two_lt`
- 811: theorem `b_zero_of_norm_sq_eq_two_mul`
- 823: theorem `bRadial_hasDerivAt_zero_of_two_lt`

### Dim24/MagicFunction/B/Defs/Eigenfunction.lean (114 ll · 1 public · ~0 hidden)
- 33: def `b`

### Dim24/MagicFunction/B/Defs/J1Smooth.lean (135 ll · 6 public · ~2 hidden)
- 53: lemma `ψT'_z₁'_eq`
- 114: def `coeff`
- 117: def `g`
- 121: def `gN`
- 124: lemma `J₁'_eq_integral`
- 128: lemma `coeff_norm_le`

### Dim24/MagicFunction/B/Defs/J1SmoothDecay.lean (205 ll · 1 public · ~1 hidden)
- 45: theorem `decay_J₁'`

### Dim24/MagicFunction/B/Defs/J1SmoothIntegrals.lean (134 ll · 3 public · ~9 hidden)
- 99: def `I`
- 112: lemma `iteratedDeriv_J₁'_eq_integral_gN`
- 122: theorem `contDiff_J₁'`

### Dim24/MagicFunction/B/Defs/J2Smooth.lean (94 ll · 2 public · ~7 hidden)
- 60: theorem `contDiff_J₂'`
- 75: theorem `decay_J₂'`

### Dim24/MagicFunction/B/Defs/J3Smooth.lean (186 ll · 3 public · ~2 hidden)
- 38: lemma `ψT'_z₃'_eq_ψI'_z₅'`
- 134: theorem `contDiff_J₃'`
- 151: theorem `decay_J₃'`

### Dim24/MagicFunction/B/Defs/J4Smooth.lean (95 ll · 2 public · ~7 hidden)
- 61: theorem `contDiff_J₄'`
- 76: theorem `decay_J₄'`

### Dim24/MagicFunction/B/Defs/J5Smooth.lean (204 ll · 10 public · ~2 hidden)
- 41: def `coeff`
- 44: def `g`
- 48: def `gN`
- 51: lemma `coeff_norm_le`
- 58: lemma `continuousOn_ψI'_z₅'`
- 80: lemma `continuous_coeff`
- 102: lemma `gN_measurable`
- 113: lemma `ψI'_z₅'_eq`
- 143: lemma `exists_bound_norm_ψI'_z₅'`
- 183: lemma `gN_integrable`

### Dim24/MagicFunction/B/Defs/J5SmoothIntegrals.lean (248 ll · 2 public · ~4 hidden)
- 74: theorem `contDiff_J₅'`
- 90: theorem `decay_J₅'`

### Dim24/MagicFunction/B/Defs/J6Derivatives.lean (203 ll · 12 public · ~4 hidden)
- 41: def `s`
- 44: lemma `isOpen_s`
- 48: def `coeff`
- 51: def `g`
- 55: def `gN`
- 90: lemma `gN_measurable`
- 109: lemma `coeff_norm`
- 116: lemma `g_norm_bound`
- 151: def `F`
- 157: lemma `hasDerivAt_F`
- 185: def `G`
- 188: lemma `deriv_G`

### Dim24/MagicFunction/B/Defs/J6Smooth.lean (247 ll · 2 public · ~1 hidden)
- 73: theorem `contDiffOn_J₆'_Ioi_neg1`
- 96: theorem `decay_J₆'`

### Dim24/MagicFunction/B/Defs/PsiExtensions.lean (491 ll · 20 public · ~6 hidden)
- 53: def `ψI'`
- 58: def `ψS'`
- 63: def `ψT'`
- 105: lemma `differentiableOn_ψT'_upper`
- 113: lemma `ψT'_eq_ψI'_add_one`
- 158: def `J₁'`
- 166: def `J₂'`
- 174: def `J₃'`
- 182: def `J₄'`
- 190: def `J₅'`
- 198: def `J₆'`
- 203: def `b'`
- 208: def `bProfile`
- 338: theorem `exists_bound_norm_H₂_resToImagAxis_exp_Ici_one`
- 412: lemma `Delta_eq_H₂_H₃_H₄_apply`
- 417: theorem `ψS_apply_eq_factor`
- 430: lemma `continuous_ψS`
- 467: lemma `continuous_ψS'_add_I`
- 474: lemma `continuous_ψI'_add_I`
- 481: lemma `continuous_ψT'_add_I`

### Dim24/MagicFunction/B/Defs/PsiSDecay.lean (323 ll · 2 public · ~4 hidden)
- 267: theorem `exists_bound_norm_ψS_resToImagAxis_exp_Ici_one`
- 305: theorem `exists_bound_norm_ψS_resToImagAxis_Ici_one`

### Dim24/MagicFunction/B/Defs/PsiSPrelims.lean (178 ll · 4 public · ~0 hidden)
- 33: lemma `htendsto_ψS'`
- 53: lemma `ψS'_add_one`
- 75: lemma `integrableOn_ψS'_vertical_left`
- 153: lemma `integrableOn_ψS'_vertical_right`

### Dim24/MagicFunction/B/Defs/PsiSRectAnalytic.lean (117 ll · 3 public · ~0 hidden)
- 29: lemma `differentiableOn_ψS_ofComplex`
- 84: lemma `differentiableAt_ψS'_of_im_pos`
- 99: lemma `continuousOn_ψS'_rect`

### Dim24/MagicFunction/B/Defs/PsiSRectIdentity.lean (205 ll · 1 public · ~0 hidden)
- 30: lemma `ψS_rect_integral_eq_one_add_expU_one_mul_vertical`

### Dim24/MagicFunction/B/Defs/PsiSlash.lean (77 ll · 3 public · ~1 hidden)
- 29: theorem `ψS_slash_S`
- 39: theorem `ψS_slash_ST`
- 55: theorem `ψT_slash_T`

### Dim24/MagicFunction/B/Eigen/PermJ12ContourIdentity.lean (109 ll · 3 public · ~0 hidden)
- 42: lemma `perm_J12_contour`
- 65: theorem `perm_J₁_J₂`
- 90: theorem `perm_J₃_J₄`

### Dim24/MagicFunction/B/Eigen/PermJ12CurveIntegrals.lean (389 ll · 16 public · ~1 hidden)
- 51: lemma `J₁'_eq_curveIntegral_segment`
- 59: lemma `J₂'_eq_curveIntegral_segment`
- 67: lemma `J₃'_eq_curveIntegral_segment`
- 75: lemma `J₄'_eq_curveIntegral_segment`
- 83: lemma `J₁'_add_J₂'_eq_curveIntegral_segments`
- 92: lemma `J₃'_add_J₄'_eq_curveIntegral_segments`
- 117: lemma `ψT'_z₁line_eq`
- 172: lemma `J₁'_eq_integral_z₁line`
- 186: lemma `J₂'_eq_integral_z₂line`
- 199: def `permJ1Kernel`
- 206: lemma `phase_mul_J₁'_eq_integral_permJ1Kernel`
- 240: lemma `norm_permJ1Kernel`
- 272: lemma `integral_rexp_neg_pi_mul_sq_norm`
- 278: lemma `integral_norm_permJ1Kernel`
- 298: lemma `integrable_permJ1Kernel_slice`
- 351: lemma `integral_permJ1Kernel_x`

### Dim24/MagicFunction/B/Eigen/PermJ12DiffContOnCl.lean (57 ll · 3 public · ~0 hidden)
- 32: lemma `diffContOnCl_Ψ₁'_wedgeSet`
- 42: lemma `diffContOnCl_ω_wedgeSet`
- 47: lemma `fderivWithin_ω_wedgeSet_symm`

### Dim24/MagicFunction/B/Eigen/PermJ12FourierJ1.lean (142 ll · 1 public · ~2 hidden)
- 127: lemma `fourier_J₁_eq_curveIntegral`

### Dim24/MagicFunction/B/Eigen/PermJ12FourierJ2.lean (285 ll · 1 public · ~11 hidden)
- 270: lemma `fourier_J₂_eq_curveIntegral`

### Dim24/MagicFunction/B/Eigen/PermJ12Measurability.lean (81 ll · 3 public · ~0 hidden)
- 33: lemma `continuousOn_ψT'_z₁line`
- 44: lemma `ae_integrable_permJ1Kernel_slice`
- 52: lemma `integrable_integral_norm_permJ1Kernel`

### Dim24/MagicFunction/B/Eigen/PermJ12Regularity.lean (131 ll · 2 public · ~1 hidden)
- 30: lemma `differentiableOn_Ψ₁'_upper`
- 56: lemma `tendsto_Ψ₁'_one_within_closure_wedgeSet`

### Dim24/MagicFunction/B/Eigen/PermJ5.lean (265 ll · 1 public · ~3 hidden)
- 251: theorem `eig_b`

### Dim24/MagicFunction/B/Eigen/PermJ5ChangeOfVariables.lean (187 ll · 2 public · ~4 hidden)
- 56: def `g`
- 174: theorem `Complete_Change_of_Variables`

### Dim24/MagicFunction/B/Eigen/PermJ5Integrability.lean (207 ll · 1 public · ~3 hidden)
- 94: lemma `integrable_kernel`

### Dim24/MagicFunction/B/Eigen/PermJ5KernelSetup.lean (156 ll · 4 public · ~1 hidden)
- 39: def `kernel`
- 54: lemma `continuousOn_J₅_g`
- 114: lemma `aestronglyMeasurable_kernel`
- 148: lemma `integrable_gaussian_rexp`

### Dim24/MagicFunction/B/Eigen/Prelude.lean (212 ll · 17 public · ~0 hidden)
- 57: def `J₁`
- 63: def `J₂`
- 69: def `J₃`
- 75: def `J₄`
- 81: def `J₅`
- 87: def `J₆`
- 96: lemma `J₁_apply`
- 100: lemma `J₂_apply`
- 104: lemma `J₃_apply`
- 108: lemma `J₄_apply`
- 112: lemma `J₅_apply`
- 116: lemma `J₆_apply`
- 120: lemma `b_eq_sum_integrals`
- 142: def `Ψ₁'`
- 146: def `Ψ₁_fourier`
- 150: lemma `ψT'_mobiusInv_eq_div`
- 196: lemma `Ψ₁_fourier_eq_neg_deriv_mul`

### Dim24/MagicFunction/B/SpecialValues/Basic.lean (343 ll · 8 public · ~8 hidden)
- 44: def `bRadial`
- 52: lemma `b_apply`
- 57: lemma `bRadial_eq`
- 94: lemma `z₁'_add_one_eq_z₅'`
- 99: lemma `ψT'_z₁'_eq_ψI'_z₅'`
- 139: lemma `ψT'_z₂'_eq_ψI'_add_one`
- 146: lemma `J₂'_J₄_as_ψS_horizontal`
- 323: lemma `bProfile_zero`

### Dim24/MagicFunction/B/SpecialValues/Final.lean (113 ll · 5 public · ~2 hidden)
- 43: theorem `bRadial_zero`
- 49: theorem `bRadial_sqrtTwo`
- 57: theorem `bRadial_hasDerivAt_sqrtTwo`
- 81: theorem `bRadial_two`
- 88: theorem `bRadial_hasDerivAt_two`

### Dim24/MagicFunction/B/SpecialValues/Derivatives/BProfileDeriv.lean (249 ll · 3 public · ~2 hidden)
- 36: lemma `J₄'_eq_neg_topEdge`
- 134: lemma `bProfile_hasDerivAt_four`
- 191: lemma `bProfile_hasDerivAt_two`

### Dim24/MagicFunction/B/SpecialValues/Derivatives/BfunFour.lean (134 ll · 1 public · ~0 hidden)
- 36: lemma `Bfun_four`

### Dim24/MagicFunction/B/SpecialValues/Derivatives/BfunTwo.lean (340 ll · 1 public · ~0 hidden)
- 35: lemma `Bfun_two`

### Dim24/MagicFunction/B/SpecialValues/Derivatives/CuspAtInfinity.lean (144 ll · 1 public · ~0 hidden)
- 35: lemma `tendsto_ψI_mul_cexp_four_pi_mul_I`

### Dim24/MagicFunction/B/SpecialValues/Derivatives/QHalfTheta4.lean (291 ll · 5 public · ~2 hidden)
- 39: def `qHalf`
- 43: lemma `qHalf_ne_zero`
- 58: lemma `tendsto_qHalf_atImInfty`
- 69: lemma `summable_pow_natAbs`
- 92: lemma `tendsto_Θ₄_sub_trunc_div_qHalf_sq`

### Dim24/MagicFunction/B/SpecialValues/Derivatives/Rectangle.lean (213 ll · 2 public · ~0 hidden)
- 35: lemma `ψI'_sub_ψI'_add_one_eq_ψS'`
- 51: lemma `ψI_rect_integral_eq_top_sub_vertical`

### Dim24/MagicFunction/B/SpecialValues/Derivatives/Theta2Trunc.lean (425 ll · 6 public · ~13 hidden)
- 41: def `qQuarter`
- 45: lemma `qQuarter_ne_zero`
- 49: def `qFull`
- 371: lemma `qFull_eq_qHalf_sq`
- 380: lemma `tendsto_Θ₂_sub_trunc_div_qQuarter_mul_q`
- 399: lemma `qQuarter_pow_four`

### Dim24/MagicFunction/B/SpecialValues/Derivatives/CuspCoefficient/H2.lean (99 ll · 3 public · ~0 hidden)
- 35: lemma `tendsto_H₂_div_qHalf`
- 65: lemma `tendsto_H₂_sub_sixteen_mul_qHalf_div_qHalf_sq`
- 83: lemma `tendsto_H₂_sq_div_qHalf_sq`

### Dim24/MagicFunction/B/SpecialValues/Derivatives/CuspCoefficient/H4.lean (278 ll · 2 public · ~1 hidden)
- 34: lemma `tendsto_H₄_pow6_sub_one_div_qHalf`
- 81: lemma `tendsto_H₄_pow7_sub_one_add_fiftysix_mul_qHalf_div_qHalf_sq`

### Dim24/MagicFunction/B/SpecialValues/Derivatives/CuspCoefficient/PsiI.lean (211 ll · 1 public · ~0 hidden)
- 37: lemma `tendsto_ψI_mul_cexp_four_pi_mul_I_sub_two_div_qHalf_sq`

### Dim24/MagicFunction/B/SpecialValues/Derivatives/DeltaQHalf/Base.lean (389 ll · 1 public · ~0 hidden)
- 35: lemma `tendsto_Delta_div_qHalf_sq_sub_one_div_qHalf_sq`

### Dim24/MagicFunction/B/SpecialValues/Derivatives/DeltaQHalf/InvSq.lean (106 ll · 1 public · ~0 hidden)
- 33: lemma `tendsto_Delta_div_qHalf_sq_inv_sq_sub_one_div_qHalf_sq`

### Dim24/MagicFunction/B/SpecialValues/Derivatives/H2H4/H2.lean (306 ll · 2 public · ~4 hidden)
- 34: lemma `tendsto_qHalf_sq_atImInfty`
- 226: lemma `tendsto_H₂_div_qHalf_sub_const_div_qHalf_sq`

### Dim24/MagicFunction/B/SpecialValues/Derivatives/H2H4/H4.lean (210 ll · 2 public · ~0 hidden)
- 34: lemma `tendsto_H₄_sub_trunc_div_qHalf_sq`
- 160: lemma `tendsto_H₄_sub_one_div_qHalf`

### Dim24/MagicFunction/B/SpecialValues/Derivatives/TopEdge/Base.lean (125 ll · 6 public · ~1 hidden)
- 44: lemma `ψI'_eq_of_im_pos`
- 50: def `Bfun`
- 56: def `TopEdge`
- 61: lemma `TopEdge_sub_bottom_eq_vertical`
- 72: lemma `tendsto_vertical_intervalIntegral`
- 87: lemma `HS_eq_twoI_V`

### Dim24/MagicFunction/B/SpecialValues/Derivatives/TopEdge/J6.lean (226 ll · 2 public · ~0 hidden)
- 35: lemma `J₆'_eq_vertical_Ioi`
- 95: lemma `J₂'_J₄_as_ψS_horizontal_of`

### Dim24/MagicFunction/B/SpecialValues/Derivatives/TopEdge/Limits.lean (142 ll · 1 public · ~0 hidden)
- 34: lemma `tendsto_TopEdge`

### Dim24/MagicFunction/B/SpecialValues/EvenU/BProfileZeros.lean (449 ll · 4 public · ~0 hidden)
- 39: lemma `J₂'_J₄'_J₆'_factor`
- 419: lemma `bProfile_eq_zero_of`
- 430: lemma `bProfile_two`
- 437: lemma `bProfile_four`

### Dim24/MagicFunction/B/SpecialValues/EvenU/J135Factor.lean (255 ll · 3 public · ~2 hidden)
- 54: lemma `J₁'_J₃'_J₅'_factor`
- 172: lemma `J₁'_J₃'_J₅'_hasDerivAt_zero_of`
- 223: lemma `bProfile_hasDerivAt_of_expU_eq_one`

### Dim24/MagicFunction/B/SpecialValues/EvenU/SumIdentities.lean (211 ll · 5 public · ~0 hidden)
- 39: lemma `J₁'_J₃'_J₅'_zero_sum_of`
- 48: lemma `integrableOn_ψS'_mul_expU_vertical_left`
- 74: lemma `integrableOn_ψS'_mul_expU_vertical_right`
- 105: lemma `integral_boundary_open_rect_ψS'_mul_expU_eq_zero`
- 159: lemma `J₂'_J₄'_J₆'_zero_sum_of`

### Dim24/MagicFunction/F/BKernelAsymptotics.lean (156 ll · 1 public · ~4 hidden)
- 119: lemma `tendsto_q1_coeff`

### Dim24/MagicFunction/F/Constants.lean (158 ll · 2 public · ~0 hidden)
- 27: theorem `scaledF_ratio_toNNReal`
- 112: theorem `twoPow24_mul_volume_ball_half`

### Dim24/MagicFunction/F/Defs.lean (42 ll · 2 public · ~0 hidden)
- 29: def `f`
- 37: def `scaledF`

### Dim24/MagicFunction/F/Fourier.lean (38 ll · 1 public · ~0 hidden)
- 29: theorem `fourier_f`

### Dim24/MagicFunction/F/RealValued.lean (70 ll · 2 public · ~0 hidden)
- 25: theorem `f_real`
- 47: theorem `f_real_fourier`

### Dim24/MagicFunction/F/Scaled.lean (93 ll · 3 public · ~0 hidden)
- 30: theorem `scaledF_ne_zero`
- 40: theorem `scaledF_cohnElkies₁`
- 54: theorem `scaledF_cohnElkies₂`

### Dim24/MagicFunction/F/SpecialValues.lean (295 ll · 12 public · ~0 hidden)
- 46: def `fRadial`
- 51: def `fhatRadial`
- 54: theorem `fRadial_zero`
- 58: theorem `fhatRadial_zero`
- 62: theorem `fRadial_sqrtTwo`
- 77: theorem `fRadial_hasDerivAt_sqrtTwo`
- 126: theorem `fRadial_two`
- 136: theorem `fRadial_hasDerivAt_two`
- 174: theorem `fhatRadial_sqrtTwo`
- 189: theorem `fhatRadial_hasDerivAt_sqrtTwo`
- 241: theorem `fhatRadial_two`
- 252: theorem `fhatRadial_hasDerivAt_two`

### Dim24/MagicFunction/F/UpperBound.lean (78 ll · 1 public · ~0 hidden)
- 29: theorem `SpherePackingConstant_le_leech_density`

### Dim24/MagicFunction/F/Zero.lean (62 ll · 2 public · ~2 hidden)
- 37: theorem `f_zero`
- 46: theorem `fourier_f_zero`

### Dim24/MagicFunction/F/Laplace/Apply.lean (44 ll · 3 public · ~0 hidden)
- 28: lemma `a_apply`
- 32: lemma `b_apply`
- 36: lemma `f_apply`

### Dim24/MagicFunction/F/Laplace/KernelTools.lean (56 ll · 4 public · ~0 hidden)
- 30: lemma `norm_kernelExp`
- 35: lemma `abs_re_sub_le_norm`
- 39: lemma `re_ge_of_mem_ball`
- 48: lemma `integrableOn_pow_mul_exp_neg_mul_Ioi_one`

### Dim24/MagicFunction/F/Laplace/Kernels.lean (53 ll · 4 public · ~0 hidden)
- 27: def `AKernel`
- 33: def `AKernel0`
- 38: def `BKernel0`
- 45: def `BleadingCorrection`

### Dim24/MagicFunction/F/Laplace/TopologyDomains.lean (263 ll · 6 public · ~0 hidden)
- 36: def `domainTwo`
- 39: lemma `domainTwo_isOpen`
- 44: def `domainPosNeTwo`
- 47: lemma `domainTwo_isPreconnected`
- 71: lemma `domainPosNeTwo_isPreconnected`
- 225: lemma `frequently_eq_near_five`

### Dim24/MagicFunction/F/Laplace/A/Basic.lean (137 ll · 3 public · ~1 hidden)
- 54: lemma `exp_pi_I_mul_mul_I_eq_real_exp`
- 61: lemma `exp_pi_mul_I_add_exp_neg_pi_mul_I_sub_two`
- 129: lemma `Φ₅'_imag_axis_eq_laplace`

### Dim24/MagicFunction/F/Laplace/B/Basic.lean (140 ll · 2 public · ~2 hidden)
- 42: lemma `ψT'_add_one_eq_ψI'`
- 60: lemma `J₁'_add_J₃'_add_J₅'_eq_imag_axis`

### Dim24/MagicFunction/F/Laplace/B/LeadingCorrection.lean (256 ll · 3 public · ~2 hidden)
- 30: def `BleadBase`
- 34: def `Blead`
- 137: lemma `integral_Ioi_one_Blead_mul_exp_neg_pi`

### Dim24/MagicFunction/F/Laplace/B/SubLeadingBounds/BKernelSubLeadingBound.lean (290 ll · 1 public · ~0 hidden)
- 26: theorem `norm_BKernel_sub_leading_le_poly`

### Dim24/MagicFunction/F/Laplace/B/SubLeadingBounds/DeltaDivQLowerBound.lean (137 ll · 2 public · ~2 hidden)
- 38: def `q`
- 57: lemma `exists_lower_bound_norm_resToImagAxis_Ici_one`

### Dim24/MagicFunction/F/Laplace/B/SubLeadingBounds/ExactTruncBound.lean (426 ll · 1 public · ~1 hidden)
- 164: lemma `abs_Bleading_exact_trunc_le`

### Dim24/MagicFunction/F/Laplace/B/SubLeadingContinuation/Agreement.lean (341 ll · 1 public · ~4 hidden)
- 313: lemma `eqOn_domainPosNeTwo_fhatProfileC_rhsBSubLeading`

### Dim24/MagicFunction/F/Laplace/B/SubLeadingContinuation/Analyticity.lean (407 ll · 3 public · ~5 hidden)
- 377: lemma `analyticOnNhd_rhsBSubLeading`
- 387: lemma `integral_Ioi_one_BleadingTermC_mul_exp_neg_pi_complex`
- 400: lemma `exp_neg_pi_mul_outer`

### Dim24/MagicFunction/F/Laplace/B/SubLeadingContinuation/TailIntegrand.lean (442 ll · 10 public · ~1 hidden)
- 70: def `rhsBSubLeading`
- 80: lemma `norm_BKernel0_sub_leading_le_poly`
- 100: def `polyBound`
- 110: def `tailIntegrand`
- 114: def `tailIntegrandDeriv`
- 119: lemma `hasDerivAt_tailIntegrand`
- 135: lemma `aestronglyMeasurable_tailIntegrand_Ioi_one`
- 222: lemma `aestronglyMeasurable_tailIntegrandDeriv_Ioi_one`
- 312: lemma `integrable_polyBound_mul_exp_Ioi_one`
- 377: lemma `integrable_polyBoundDeriv_mul_exp_Ioi_one`

### Dim24/MagicFunction/F/Laplace/Equality/B.lean (194 ll · 2 public · ~0 hidden)
- 63: lemma `integral_BKernel0_mul_exp_eq`
- 136: theorem `f_eq_laplace_A`

### Dim24/MagicFunction/F/Laplace/Equality/A/AKernelIntegralIdentity.lean (136 ll · 1 public · ~0 hidden)
- 53: lemma `integral_AKernel0_mul_exp_eq`

### Dim24/MagicFunction/F/Laplace/Equality/A/Defs.lean (225 ll · 3 public · ~2 hidden)
- 58: def `gV`
- 81: lemma `integrableOn_gV_Ioi_one`
- 113: lemma `integrableOn_gV_Ioc`

### Dim24/MagicFunction/F/Laplace/Equality/A/GPsiIntegrability.lean (112 ll · 2 public · ~0 hidden)
- 52: lemma `integrableOn_gψ_Ioi_one`
- 98: lemma `integrableOn_gψ_Ioi_zero`

### Dim24/MagicFunction/F/Laplace/Equality/A/GVIntegralDecomposition.lean (451 ll · 6 public · ~1 hidden)
- 63: lemma `Ioi_eq_Ioc_union_Ioi_one`
- 81: lemma `integral_gV_Ioi_eq_interval_add_Ioi_one`
- 103: def `gψ`
- 107: lemma `integrableOn_gψ_Ioc`
- 218: lemma `integrableOn_ψS'_imag_mul_exp`
- 257: lemma `integrableOn_ψT'_imag_mul_exp`

### Dim24/MagicFunction/F/Laplace/Fourier/B.lean (159 ll · 6 public · ~2 hidden)
- 59: theorem `fourier_f_eq_laplace_B`
- 92: def `BleadingTermR`
- 111: lemma `integral_Ioi_one_BleadingTermC_mul_exp_neg_pi`
- 130: def `BleadingCorrectionC`
- 136: lemma `BleadingCorrectionC_ofReal`
- 143: def `laplaceBKernelSubLeading`

### Dim24/MagicFunction/F/Laplace/Fourier/BSubLeading.lean (127 ll · 2 public · ~0 hidden)
- 53: lemma `rhsBSubLeading_ofReal`
- 68: theorem `fourier_f_eq_laplace_B_subtract_leading`

### Dim24/MagicFunction/F/Laplace/Fourier/Basic.lean (120 ll · 3 public · ~0 hidden)
- 62: def `fhatProfile`
- 67: lemma `fourier_f_apply`
- 73: lemma `fhatProfile_eq_laplace_B_of_four`

### Dim24/MagicFunction/F/Laplace/Fourier/Continuation/BKernelBounds.lean (188 ll · 1 public · ~2 hidden)
- 105: lemma `norm_BKernel0_le`

### Dim24/MagicFunction/F/Laplace/Fourier/Continuation/Continuation.lean (114 ll · 2 public · ~3 hidden)
- 55: lemma `analyticOnNhd_laplaceBKernelC_domainTwo`
- 95: lemma `eqOn_domainTwo_fhatProfileC_rhsB`

### Dim24/MagicFunction/F/Laplace/Fourier/Continuation/Differentiable.lean (402 ll · 2 public · ~1 hidden)
- 30: lemma `hasDerivAt_laplaceSplit`
- 393: lemma `differentiableOn_laplaceBKernelC_domainTwo`

### Dim24/MagicFunction/F/Laplace/Fourier/Continuation/IntegrandSetup.lean (442 ll · 16 public · ~7 hidden)
- 63: def `kernelIntegrand`
- 67: def `kernelIntegrandDeriv`
- 74: def `D`
- 136: lemma `hasDerivAt_kernelIntegrand`
- 153: lemma `integrableOn_BKernel0_Ioc_zero_one`
- 201: lemma `norm_exp_neg_pi_mul_le_one`
- 218: lemma `integrableOn_kernelIntegrand_Ioc`
- 298: def `Cφ`
- 302: lemma `hCφ`
- 312: def `Cφ1q`
- 323: lemma `hCφ1q`
- 371: def `CDq`
- 380: lemma `hCDq`
- 390: lemma `norm_q_it`
- 396: lemma `norm_varphi_it_le`
- 402: lemma `norm_varphi₁_it_le`

### Dim24/MagicFunction/F/Laplace/Fourier/Continuation/LaplaceSplit.lean (255 ll · 5 public · ~0 hidden)
- 36: lemma `integrableOn_kernelIntegrand_Ioi_one`
- 214: lemma `kernelIntegrand_hasDerivAt`
- 219: lemma `laplaceBKernelC_eq_Ioc_add_Ioi_one`
- 242: def `laplaceSplit`
- 246: lemma `laplaceBKernelC_eq_laplaceSplit`

### Dim24/MagicFunction/F/Laplace/Fourier/Continuation/Prelude.lean (156 ll · 11 public · ~0 hidden)
- 63: def `sinSqC`
- 67: def `fhatProfileC`
- 72: def `laplaceBKernelC`
- 76: def `rhsB`
- 83: lemma `domainTwo_subset_rightHalfPlane`
- 90: lemma `fhatProfileC_ofReal`
- 96: lemma `sinSqC_ofReal`
- 111: lemma `laplaceBKernelC_ofReal`
- 116: lemma `rhsB_ofReal`
- 123: lemma `rhsB_agrees_of_four`
- 134: lemma `analyticOnNhd_fhatProfileC`

### Dim24/MagicFunction/F/Laplace/Profiles/AProfile.lean (150 ll · 2 public · ~0 hidden)
- 55: def `varphiKernel0`
- 59: theorem `aProfile_eq_laplace_varphi`

### Dim24/MagicFunction/F/Laplace/Profiles/BProfile/Bounds.lean (243 ll · 4 public · ~0 hidden)
- 33: lemma `norm_expU_real`
- 42: lemma `exists_ψI_bound_exp`
- 115: lemma `exists_ψT_bound_exp`
- 127: lemma `integrableOn_ψT'_vertical_left_mul_expU`

### Dim24/MagicFunction/F/Laplace/Profiles/BProfile/IntegralLemmas.lean (197 ll · 2 public · ~0 hidden)
- 33: lemma `integral_Ioi_psiI'_expU_eq_interval_add_Ioi_one`
- 183: lemma `integral_Ioi_psiI'_expU_eq_real_exp`

### Dim24/MagicFunction/F/Laplace/Profiles/BProfile/LaplaceFormula.lean (303 ll · 1 public · ~0 hidden)
- 33: theorem `bProfile_eq_laplace_psiI`

### Dim24/MagicFunction/F/Laplace/Profiles/BProfile/RectangleIdentity.lean (98 ll · 3 public · ~1 hidden)
- 62: lemma `ψT'_eq`
- 67: lemma `ψI'_eq_ψS'_add_ψT'`
- 78: lemma `ψS_rect_integral_eq_one_add_expU_one_mul_vertical`

### Dim24/MagicFunction/F/Laplace/Profiles/BProfile/TailDifference.lean (291 ll · 1 public · ~0 hidden)
- 33: lemma `ψT_rect_integral_eq_I_mul_tail_diff`

### Dim24/MagicFunction/F/ProfileComplex/A1.lean (560 ll · 35 public · ~4 hidden)
- 49: def `expU`
- 219: lemma `differentiableAt_intervalIntegral_mul_expU_of_eq`
- 232: lemma `differentiableAt_intervalIntegral_mul_expU_of_eq_of_measurable`
- 257: def `Φ₁'`
- 263: def `Φ₂'`
- 269: def `Φ₃'`
- 275: def `Φ₄'`
- 281: def `Φ₅'`
- 288: def `Φ₆'`
- 292: def `Φ₁`
- 294: def `Φ₂`
- 296: def `Φ₃`
- 298: def `Φ₄`
- 300: def `Φ₅`
- 302: def `Φ₆`
- 307: def `I₁'`
- 311: def `I₂'`
- 315: def `I₃'`
- 319: def `I₄'`
- 323: def `I₅'`
- 327: def `I₆'`
- 331: def `aPrimeC`
- 336: lemma `aPrimeC_ofReal`
- 390: def `J₁'`
- 397: def `J₂'`
- 404: def `J₃'`
- 411: def `J₄'`
- 418: def `J₅'`
- 425: def `J₆'`
- 431: def `bPrimeC`
- 436: lemma `bPrimeC_ofReal`
- 446: lemma `mem_Ioc_of_mem_Ι`
- 451: lemma `mem_Icc_of_mem_Ι`
- 460: lemma `norm_z₁'_le`
- 527: lemma `differentiableAt_I₁'`

### Dim24/MagicFunction/F/ProfileComplex/A2.lean (468 ll · 8 public · ~3 hidden)
- 31: lemma `norm_z₂'_le`
- 35: lemma `norm_z₃'_le`
- 53: lemma `norm_z₄'_le`
- 57: lemma `norm_z₅'_le`
- 220: lemma `differentiableAt_I₂'`
- 302: lemma `differentiableAt_I₃'`
- 330: lemma `differentiableAt_I₄'`
- 435: lemma `differentiableAt_I₅'`

### Dim24/MagicFunction/F/ProfileComplex/A3.lean (539 ll · 10 public · ~13 hidden)
- 27: lemma `integrable_bound_exp`
- 40: lemma `integrable_bound_mul_exp`
- 54: lemma `expU_z₆'_eq`
- 89: lemma `norm_exp_neg_pi_mul_le_of_mem_ball`
- 124: lemma `hasDerivAt_const_mul_exp_neg_pi_mul`
- 142: lemma `hasDerivAt_integral_of_dominated_ball`
- 238: def `Cφ`
- 243: lemma `hCφ`
- 255: def `μ`
- 530: lemma `analyticOnNhd_aPrimeC`

### Dim24/MagicFunction/F/ProfileComplex/B.lean (705 ll · 2 public · ~32 hidden)
- 409: def `μ`
- 697: lemma `analyticOnNhd_bPrimeC`

### Dim24/MagicFunction/F/Sign/Aux.lean (188 ll · 3 public · ~0 hidden)
- 47: lemma `AKernel_re_nonpos`
- 108: lemma `ψI_it_eq_neg_t10_mul_ψS_iOverT`
- 150: lemma `BKernel_re_nonneg`

### Dim24/MagicFunction/F/Sign/SignConditions.lean (382 ll · 2 public · ~4 hidden)
- 28: theorem `f_cohnElkies₁`
- 278: theorem `f_cohnElkies₂`

### Dim24/ModularForms/Varphi.lean (288 ll · 8 public · ~0 hidden) [NON-MODULE: everything visible]
- 46: def `varphi`
- 53: def `varphi₁`
- 59: def `varphi₂`
- 70: lemma `varphi_periodic`
- 74: lemma `varphi₁_periodic`
- 78: lemma `varphi₂_periodic`
- 82: theorem `varphi_S_transform`
- 168: theorem `varphi_holo'`

### Dim24/ModularForms/Psi/Defs.lean (45 ll · 4 public · ~0 hidden)
- 24: def `it`
- 30: def `ψI`
- 37: def `ψS`
- 41: def `ψT`

### Dim24/ModularForms/Psi/ImagAxis.lean (158 ll · 5 public · ~1 hidden)
- 21: lemma `resToImagAxis_eq_it`
- 32: lemma `it_im`
- 39: lemma `ψI_imagAxis_re_nonneg`
- 86: theorem `ψI_imagAxis_real`
- 107: theorem `ψS_imagAxis_nonpos`

### Dim24/ModularForms/Psi/Relations.lean (346 ll · 11 public · ~1 hidden)
- 23: lemma `mdifferentiable_Δ`
- 27: lemma `ψI_eq_H`
- 43: lemma `differentiableOn_ψI_ofComplex`
- 95: lemma `ψS_apply`
- 142: lemma `continuous_ψI`
- 162: lemma `continuous_ψT`
- 175: lemma `ψI_periodic_two`
- 206: theorem `ψS_add_ψT_eq_ψI`
- 223: lemma `ψS_add_one`
- 243: theorem `ψT_S_action`
- 279: lemma `tendsto_ψS_atImInfty`

### Dim24/Uniqueness/Defs.lean (56 ll · 3 public · ~0 hidden)
- 35: def `PeriodicSpherePacking.Isometric`
- 43: def `IsometricToScaledLeech`
- 53: def `HasLeechDistanceSpectrum`

### Dim24/Uniqueness/LatticeInvariants.lean (82 ll · 9 public · ~0 hidden)
- 30: def `EvenNormSq`
- 34: def `Integral`
- 38: def `Rootless`
- 42: def `Unimodular`
- 46: lemma `integral_of_evenNormSq`
- 63: lemma `leech_evenNormSq`
- 67: lemma `leech_integral`
- 71: lemma `leech_rootless`
- 79: lemma `leech_unimodular`

### Dim24/Uniqueness/Scale.lean (34 ll · 1 public · ~0 hidden)
- 28: theorem `PeriodicSpherePacking.exists_scale_separation_eq_two`

### Dim24/Uniqueness/BS81/Defs.lean (101 ll · 4 public · ~0 hidden)
- 33: def `omega`
- 52: structure `IsSphericalCode`
- 68: def `distCount`
- 83: structure `EqCase24`

### Dim24/Uniqueness/BS81/EqCase24Facts.lean (68 ll · 1 public · ~2 hidden)
- 57: lemma `neg_mem_of_eqCase24`

### Dim24/Uniqueness/BS81/EqCase24Integral.lean (49 ll · 1 public · ~0 hidden)
- 19: theorem `inner_twoCodeVectors_int`

### Dim24/Uniqueness/BS81/EqCase24Support.lean (185 ll · 1 public · ~4 hidden)
- 26: def `distSet`

### Dim24/Uniqueness/BS81/FromKissing.lean (67 ll · 2 public · ~0 hidden)
- 33: theorem `normalizeKissing_isSphericalCode24`
- 56: theorem `ncard_normalizeKissing_eq`

### Dim24/Uniqueness/BS81/KissingUniqueness.lean (80 ll · 1 public · ~0 hidden)
- 29: theorem `kissing_configuration_unique_24_bs81`

### Dim24/Uniqueness/BS81/LatticeL.lean (62 ll · 5 public · ~2 hidden)
- 27: def `twoCodeVectors`
- 31: def `latticeL`
- 35: def `latticeShell4`
- 48: lemma `smul_mem_latticeL`
- 53: lemma `smul_mem_latticeShell4_of_norm_one`

### Dim24/Uniqueness/BS81/LatticeLIntegral.lean (72 ll · 1 public · ~1 hidden)
- 64: theorem `inner_latticeL_int`

### Dim24/Uniqueness/BS81/LatticeLShell4.lean (46 ll · 3 public · ~0 hidden)
- 21: lemma `twoCodeVectors_finite`
- 26: lemma `twoCodeVectors_subset_latticeShell4_of_code`
- 34: lemma `ncard_twoCodeVectors_eq`

### Dim24/Uniqueness/BS81/CodingTheory/Biplane23632.lean (71 ll · 6 public · ~0 hidden)
- 27: abbrev `Point`
- 29: abbrev `Block`
- 32: def `canonicalBlocks`
- 45: def `pairCount`
- 49: def `Is23632`
- 55: lemma `canonical_is23632`

### Dim24/Uniqueness/BS81/CodingTheory/BiplaneBasic.lean (132 ll · 6 public · ~3 hidden)
- 33: abbrev `Point`
- 35: abbrev `Block`
- 38: structure `Structure`
- 49: def `r`
- 53: def `lam`
- 75: lemma `sum_r_eq_55`

### Dim24/Uniqueness/BS81/CodingTheory/BiplaneParams.lean (418 ll · 2 public · ~7 hidden)
- 199: theorem `r_eq_five`
- 233: theorem `lam_eq_two`

### Dim24/Uniqueness/BS81/CodingTheory/Defs.lean (53 ll · 6 public · ~0 hidden)
- 24: abbrev `BinWord`
- 27: def `weight`
- 31: def `hammingDist`
- 39: abbrev `Code`
- 42: def `IsLinearCode`
- 48: def `minDist`

### Dim24/Uniqueness/BS81/CodingTheory/DerivedS3622.lean (95 ll · 2 public · ~0 hidden)
- 22: def `derivedBlocks`
- 28: def `derivedSteinerSystem`

### Dim24/Uniqueness/BS81/CodingTheory/Design23632Forced.lean (400 ll · 4 public · ~1 hidden)
- 23: def `blocksThroughPair`
- 34: lemma `blocksThroughPair_card`
- 41: lemma `shape_of_mem_pair`
- 91: theorem `forced_of_initial_blocks`

### Dim24/Uniqueness/BS81/CodingTheory/Design23632Unique.lean (1104 ll · 6 public · ~11 hidden)
- 32: def `BlockMap`
- 37: def `mapDesign`
- 53: lemma `mapDesign_trans`
- 70: lemma `pairCount_mapDesign`
- 101: lemma `Is23632.map`
- 517: theorem `unique_up_to_relabel`

### Dim24/Uniqueness/BS81/CodingTheory/Design23632VertexFamilies.lean (107 ll · 14 public · ~5 hidden)
- 36: abbrev `BlockIdx`
- 40: def `blk`
- 53: def `interCard`
- 57: def `unionPoints`
- 61: def `allPairsInterOne`
- 67: def `nodupB`
- 72: def `isVertexFamilyIdxB`
- 79: def `vertexFamilies`
- 83: def `famA`
- 85: def `famB`
- 87: def `famC`
- 89: def `famD`
- 91: def `famE`
- 100: lemma `vertexFamilies_eq`

### Dim24/Uniqueness/BS81/CodingTheory/DotBilin.lean (88 ll · 6 public · ~1 hidden)
- 28: lemma `dot_comm`
- 32: lemma `dot_smul_right`
- 37: lemma `dot_smul_left`
- 42: def `dotBilinForm`
- 63: lemma `dotBilinForm_isSymm`
- 77: lemma `dotBilinForm_nondegenerate`

### Dim24/Uniqueness/BS81/CodingTheory/DotSupportLite.lean (55 ll · 2 public · ~2 hidden)
- 40: theorem `dot_eq_card_support_inter`
- 46: theorem `dot_eq_zero_iff_even_card_support_inter`

### Dim24/Uniqueness/BS81/CodingTheory/GolayBounds.lean (22 ll · 2 public · ~0 hidden)
- 13: lemma `zmod2_eq_zero_or_eq_one`
- 19: lemma `zmod2_eq_one_of_ne_zero`

### Dim24/Uniqueness/BS81/CodingTheory/GolayConcrete.lean (661 ll · 12 public · ~71 hidden)
- 32: abbrev `Msg`
- 35: abbrev `Word`
- 45: def `squareSet`
- 49: def `biplaneIncidence`
- 64: def `X`
- 76: def `parity`
- 80: def `encode`
- 123: def `extendedBinaryGolayConcrete`
- 127: lemma `extendedBinaryGolayConcrete_eq_range_encode`
- 132: lemma `extendedBinaryGolayConcrete_linear`
- 139: lemma `extendedBinaryGolayConcrete_card`
- 652: theorem `isExtendedBinaryGolayCode_extendedBinaryGolayConcrete`

### Dim24/Uniqueness/BS81/CodingTheory/GolayDefs.lean (605 ll · 34 public · ~8 hidden)
- 42: structure `IsExtendedBinaryGolayCode`
- 50: lemma `IsExtendedBinaryGolayCode.minDist_ge`
- 61: def `startsWith11`
- 67: def `puncture22`
- 71: def `support`
- 81: lemma `card_powersetCard5_support_eq_56`
- 89: lemma `card_powersetCard5_univ_fin24_eq_759_mul_56`
- 96: lemma `sum_card_powersetCard5_support_eq_mul_56`
- 105: def `weight8Words`
- 109: def `octadsFromCode`
- 116: def `blockFromWord`
- 120: def `blocksFromGolay`
- 140: lemma `binWord_add_eq_zero_iff_eq`
- 173: lemma `mem_support`
- 179: lemma `eq_zero_of_not_mem_support`
- 189: lemma `not_mem_support`
- 196: lemma `word_apply_eq_ite_mem_support`
- 203: lemma `weight_eq_card_support`
- 209: lemma `support_add_eq_symmDiff`
- 219: lemma `weight_add_le`
- 232: lemma `hammingDist_eq_card_support_symmDiff`
- 280: lemma `hammingDist_ge_of_minDist_ge`
- 291: theorem `weight8_codewords_le_759_of_minDist_ge`
- 356: theorem `weight8_codewords_le_759`
- 371: theorem `steiner_S_5_8_24_of_weight8_count`
- 521: def `permuteWord`
- 531: def `permuteCode`
- 535: lemma `support_permuteWord`
- 544: lemma `weight_permuteWord`
- 551: lemma `hammingDist_permuteWord`
- 559: lemma `isLinearCode_permuteCode`
- 570: lemma `permuteWord_injective`
- 586: lemma `mem_permuteCode_iff`
- 593: lemma `permuteCode_trans`

### Dim24/Uniqueness/BS81/CodingTheory/LinearCode.lean (40 ll · 1 public · ~0 hidden)
- 19: def `submodule`

### Dim24/Uniqueness/BS81/CodingTheory/Orthogonality.lean (45 ll · 4 public · ~0 hidden)
- 18: def `dot`
- 30: lemma `dot_add_left`
- 35: lemma `dot_add_right`
- 40: def `IsSelfOrthogonal`

### Dim24/Uniqueness/BS81/CodingTheory/SteinerDefs.lean (34 ll · 2 public · ~0 hidden)
- 19: structure `SteinerSystem`
- 27: def `IsomorphicSteinerSystem`

### Dim24/Uniqueness/BS81/CodingTheory/SteinerDerived.lean (95 ll · 4 public · ~3 hidden)
- 26: def `drop2`
- 35: lemma `emb22_ne_zero`
- 41: lemma `emb22_ne_one`
- 82: lemma `card_drop2_of_card_eq_eight`

### Dim24/Uniqueness/BS81/CodingTheory/SteinerLambda.lean (120 ll · 2 public · ~0 hidden)
- 27: def `blocksContaining`
- 37: lemma `card_blocksContaining_mul_choose`

### Dim24/Uniqueness/BS81/CodingTheory/SteinerParams.lean (175 ll · 6 public · ~0 hidden)
- 28: lemma `card_powersetCard_filter_superset`
- 126: def `blocksFinset`
- 135: lemma `card_blocksFinset_eq_ncard_blocks`
- 141: def `mSubsets`
- 155: def `mSubsetsContaining`
- 165: lemma `card_mSubsetsContaining_of_card`

### Dim24/Uniqueness/BS81/CodingTheory/WittParams.lean (77 ll · 5 public · ~0 hidden)
- 20: lemma `card_blocksContaining_four`
- 31: lemma `card_blocksContaining_three`
- 40: lemma `card_blocksContaining_two`
- 49: lemma `card_blocksContaining_one`
- 58: lemma `card_blocks`

### Dim24/Uniqueness/BS81/CodingTheory/GolayUniqueness/CodeFromOctadsAux.lean (111 ll · 6 public · ~0 hidden)
- 31: def `wordOfFinset`
- 47: lemma `word_eq_wordOfFinset_support`
- 57: lemma `card_symmDiff_add_two_mul_card_inter`
- 79: lemma `map_map_equiv_symm`
- 87: lemma `map_map_equiv_symm'`
- 94: lemma `octadsFromCode_permuteCode`

### Dim24/Uniqueness/BS81/CodingTheory/GolayUniqueness/Uniqueness.lean (120 ll · 4 public · ~0 hidden)
- 33: theorem `steiner_S_5_8_24_from_isExtendedBinaryGolayCode`
- 53: theorem `exists_perm24_of_isomorphic_octads_step`
- 77: theorem `permuteCode_eq_of_octads_eq_step`
- 100: theorem `extendedBinaryGolay_unique`

### Dim24/Uniqueness/BS81/CodingTheory/GolayUniqueness/Weight8Count.lean (65 ll · 1 public · ~0 hidden)
- 20: theorem `weight8Words_card_eq_759_of_isExtendedBinaryGolayCode_step`

### Dim24/Uniqueness/BS81/CodingTheory/GolayUniqueness/Weight8CountAux.lean (547 ll · 1 public · ~23 hidden)
- 385: theorem `exists_weight8Word_of_mem_powersetCard5`

### Dim24/Uniqueness/BS81/CodingTheory/GolayUniqueness/CodeFromOctads/Determine.lean (68 ll · 1 public · ~1 hidden)
- 34: lemma `permuteCode_eq_of_octads_eq_of_generated_by_octads`

### Dim24/Uniqueness/BS81/CodingTheory/GolayUniqueness/CodeFromOctads/OctadInterNumbers.lean (335 ll · 7 public · ~2 hidden)
- 29: lemma `choose4_of_le4`
- 35: lemma `choose3_of_le4`
- 42: lemma `choose2_of_le4`
- 57: lemma `sum_ite_eq_mul_card_filter`
- 120: lemma `sum_choose4_intersections_erase_eq_280`
- 155: lemma `sum_choose3_intersections_erase_eq_1120`
- 225: lemma `exists_inter_card_eq_two_of_mem`

### Dim24/Uniqueness/BS81/CodingTheory/GolayUniqueness/CodeFromOctads/OctadInterPairs.lean (100 ll · 1 public · ~1 hidden)
- 41: lemma `sum_choose_intersections_erase_eq_2128`

### Dim24/Uniqueness/BS81/CodingTheory/GolayUniqueness/CodeFromOctads/OctadInterSums.lean (81 ll · 1 public · ~1 hidden)
- 47: lemma `sum_intersections_erase_eq_2016`

### Dim24/Uniqueness/BS81/CodingTheory/GolayUniqueness/CodeFromOctads/OctadIntersections.lean (59 ll · 1 public · ~1 hidden)
- 18: lemma `inter_card_le_four_of_ne`

### Dim24/Uniqueness/BS81/CodingTheory/GolayUniqueness/CodeFromOctads/OctadsEq.lean (73 ll · 2 public · ~1 hidden)
- 33: lemma `octadWordSet_image_eq_of_octads_eq`
- 61: lemma `octadSubmodule_map_eq_of_octads_eq`

### Dim24/Uniqueness/BS81/CodingTheory/GolayUniqueness/CodeFromOctads/Span.lean (76 ll · 6 public · ~0 hidden)
- 31: def `octadWordSet`
- 35: def `octadSubmodule`
- 39: lemma `wordOfFinset_mem_code_of_mem_octads`
- 49: lemma `octadSubmodule_le_codeSubmodule`
- 57: def `permuteLinearEquiv`
- 66: lemma `permuteWord_wordOfFinset`

### Dim24/Uniqueness/BS81/CodingTheory/GolayUniqueness/CodeFromOctads/WordFinset.lean (58 ll · 3 public · ~0 hidden)
- 22: def `wordSupportEquiv`
- 41: lemma `wordOfFinset_add`
- 48: lemma `card_symmDiff_eq_card_add_card_sub_two_mul_card_inter`

### Dim24/Uniqueness/BS81/CodingTheory/SteinerS3622/PermuteFix01.lean (120 ll · 2 public · ~8 hidden)
- 29: def `extendFix01`
- 83: lemma `blocksFromGolay_permuteCode_extendFix01`

### Dim24/Uniqueness/BS81/CodingTheory/SteinerS3622/Classify/PermuteInvariants.lean (72 ll · 4 public · ~0 hidden)
- 26: lemma `ncard_permuteCode`
- 33: lemma `distSet_permuteCode`
- 50: lemma `minDist_permuteCode`
- 58: theorem `isExtendedBinaryGolayCode_permuteCode`

### Dim24/Uniqueness/BS81/CodingTheory/WittDesignUniqueTheory/BiplaneIso.lean (78 ll · 7 public · ~0 hidden)
- 15: def `mapBlocks`
- 36: def `IsIso`
- 40: lemma `mapBlocks_trans`
- 46: lemma `mapBlocks_refl`
- 52: lemma `IsIso.refl`
- 56: lemma `IsIso.symm`
- 69: lemma `IsIso.trans`

### Dim24/Uniqueness/BS81/CodingTheory/WittDesignUniqueTheory/DesignUniqueness.lean (45 ll · 2 public · ~0 hidden)
- 23: theorem `steiner_S_5_8_24_unique_of_sharpCodes`
- 38: theorem `steiner_S_5_8_24_unique_classical`

### Dim24/Uniqueness/BS81/CodingTheory/WittDesignUniqueTheory/DodecadExists.lean (81 ll · 2 public · ~0 hidden)
- 28: theorem `exists_octad_pair_inter_card_eq_two_of_sharp`
- 47: theorem `exists_weight12_word_of_sharp`

### Dim24/Uniqueness/BS81/CodingTheory/WittDesignUniqueTheory/EvenBasisSpan.lean (182 ll · 8 public · ~0 hidden)
- 28: def `idxSupport`
- 32: lemma `mem_idxSupport_iff`
- 37: lemma `evenBasisFamily_apply`
- 45: lemma `sum_evenBasisFamily_apply_t0`
- 51: lemma `evenBasisFamily_apply_t`
- 58: lemma `sum_evenBasisFamily_apply_t`
- 69: lemma `t0_mem_support_iff_odd_filter_card`
- 106: theorem `mem_span_evenBasisFamily_of_support_subset_of_even`

### Dim24/Uniqueness/BS81/CodingTheory/WittDesignUniqueTheory/PunctureEven.lean (617 ll · 13 public · ~15 hidden)
- 29: def `eraseCoords`
- 33: def `eraseCode`
- 37: def `IsZeroOn`
- 41: def `evenWeightCode`
- 49: def `eraseLinear`
- 73: lemma `eraseCoords_add`
- 86: lemma `support_eraseCoords`
- 98: lemma `eraseCoords_eq_zero_iff_support_subset`
- 124: lemma `eraseCoords_support_eq_zero`
- 179: lemma `weight_ge_minDist_of_mem`
- 210: lemma `weight_add_le_four_of_support_subset`
- 483: theorem `eraseCode_subset_evenWeightCode_of_sharp`
- 496: theorem `eraseCode_eq_evenWeightCode_of_sharp`

### Dim24/Uniqueness/BS81/CodingTheory/WittDesignUniqueTheory/ReconstructedCanonBiplane.lean (86 ll · 17 public · ~0 hidden)
- 25: def `B0`
- 27: def `B01`
- 29: def `B02`
- 31: def `B03`
- 33: def `B04`
- 35: def `B12`
- 37: def `B13`
- 39: def `B14`
- 41: def `B23`
- 43: def `B24`
- 45: def `B34`
- 48: def `canonBlocks`
- 52: lemma `canonBlocks_card`
- 55: lemma `block_card`
- 61: lemma `inter_card`
- 71: def `canonicalStructure`
- 80: lemma `canonBlocks_eq_blocks`

### Dim24/Uniqueness/BS81/CodingTheory/WittDesignUniqueTheory/SharpGolayUniqueFromBiplane.lean (152 ll · 3 public · ~0 hidden)
- 40: theorem `biplane_unique`
- 55: theorem `biplane_unique'`
- 63: theorem `sharpGolay_unique_of_biplane`

### Dim24/Uniqueness/BS81/CodingTheory/WittDesignUniqueTheory/SharpInput.lean (64 ll · 4 public · ~0 hidden)
- 25: def `IsDoublyEven`
- 29: structure `IsSharpBS81GolayInput`
- 40: lemma `IsSharpBS81GolayInput.minDist_ge`
- 55: theorem `steiner_S_5_8_24_of_sharp`

### Dim24/Uniqueness/BS81/CodingTheory/WittDesignUniqueTheory/BiplaneFromSharp/Blocks.lean (418 ll · 5 public · ~7 hidden)
- 40: def `K`
- 44: def `B`
- 61: lemma `mem_B_iff`
- 139: theorem `K_card_eq_six_of_sharp`
- 256: theorem `K_inter_card_eq_three_of_sharp`

### Dim24/Uniqueness/BS81/CodingTheory/WittDesignUniqueTheory/BiplaneFromSharp/EvenBasis.lean (57 ll · 3 public · ~0 hidden)
- 27: def `evenBasisWord`
- 31: def `evenBasisFamily`
- 35: theorem `evenBasisWord_mem_evenWeightCode`

### Dim24/Uniqueness/BS81/CodingTheory/WittDesignUniqueTheory/BiplaneFromSharp/ExistsStructure.lean (29 ll · 1 public · ~0 hidden)
- 21: theorem `exists_biplaneStructure_of_sharp`

### Dim24/Uniqueness/BS81/CodingTheory/WittDesignUniqueTheory/BiplaneFromSharp/Lifts.lean (86 ll · 1 public · ~0 hidden)
- 31: theorem `exists_pinned_lifts_of_sharp`

### Dim24/Uniqueness/BS81/CodingTheory/WittDesignUniqueTheory/BiplaneUniqueness/ChooseB0.lean (60 ll · 2 public · ~7 hidden)
- 26: def `chooseBlock`
- 30: lemma `chooseBlock_mem`

### Dim24/Uniqueness/BS81/CodingTheory/WittDesignUniqueTheory/BiplaneUniqueness/Extract.lean (82 ll · 8 public · ~1 hidden)
- 25: def `U0`
- 29: lemma `mem_U0_iff`
- 39: lemma `U0_card`
- 46: def `outside`
- 50: lemma `mem_outside_iff`
- 56: lemma `outside_card_eq_three`
- 71: lemma `outside_subset_U0`
- 76: def `tripleSystem`

### Dim24/Uniqueness/BS81/CodingTheory/WittDesignUniqueTheory/BiplaneUniqueness/PairIdx.lean (76 ll · 3 public · ~0 hidden)
- 25: lemma `exists_unique_other_block_through_pair`
- 54: def `otherBlockThroughPair`
- 60: lemma `otherBlockThroughPair_spec`

### Dim24/Uniqueness/BS81/CodingTheory/WittDesignUniqueTheory/BiplaneUniqueness/Relabel.lean (274 ll · 9 public · ~9 hidden)
- 28: abbrev `U0`
- 32: abbrev `UPoint`
- 36: def `outsideU`
- 45: def `tripleSystemU`
- 50: def `tripleSystem6`
- 60: lemma `not_mem_B0`
- 90: lemma `mem_outsideU_iff_mem_block`
- 208: theorem `tripleSystem6_is23632`
- 260: theorem `exists_relabel_to_canonicalBlocks`

### Dim24/Uniqueness/BS81/CodingTheory/WittDesignUniqueTheory/ClassicalWitt/BlockInter.lean (258 ll · 7 public · ~0 hidden)
- 28: def `blocksOther`
- 32: lemma `inter_card_le_four_of_mem_other`
- 42: lemma `sum_choose4_eq_card_filter`
- 61: lemma `n4_eq_280`
- 76: lemma `n3_eq_0`
- 113: lemma `n1_eq_0`
- 217: theorem `even_inter_card_of_ne`

### Dim24/Uniqueness/BS81/CodingTheory/WittDesignUniqueTheory/ClassicalWitt/CodeFromDes.lean (60 ll · 6 public · ~0 hidden)
- 27: def `blockWordSet`
- 31: def `blockSubmodule`
- 36: def `codeFromBlocks`
- 40: lemma `isLinearCode_codeFromBlocks`
- 48: def `codeFromSteinerSystem`
- 52: lemma `isLinearCode_codeFromSteinerSystem`

### Dim24/Uniqueness/BS81/CodingTheory/WittDesignUniqueTheory/ClassicalWitt/DesignCodeCard.lean (509 ll · 4 public · ~10 hidden)
- 46: lemma `wordOfFinset_mem_blockSubmodule_of_mem_blocks`
- 73: lemma `dot_eq_zero_of_mem_blockSubmodule`
- 147: lemma `exists_block_inter_card_eq_three`
- 450: theorem `codeFromSteinerSystem_ncard_eq_two_pow_12`

### Dim24/Uniqueness/BS81/CodingTheory/WittDesignUniqueTheory/ClassicalWitt/SharpInput.lean (379 ll · 14 public · ~0 hidden)
- 39: def `designCode`
- 42: lemma `designCode_linear`
- 52: lemma `blocks_subset_octadsFromCode_designCode`
- 64: lemma `ncard_blocks_eq_759`
- 78: lemma `designCode_card_eq`
- 83: lemma `designCode_selfOrth`
- 93: lemma `designCode_doublyEven`
- 163: lemma `exists_nonzero_mem_designCode_weight_eq_8`
- 184: lemma `no_weight4_mem_designCode`
- 211: lemma `weight_ge_8_of_mem_designCode_of_ne_zero`
- 243: lemma `designCode_minDist_eq`
- 294: lemma `designCode_weight8_card`
- 328: lemma `octadsFromCode_designCode_eq_blocks`
- 365: theorem `isSharpBS81GolayInput_designCode`

### Dim24/Uniqueness/BS81/CodingTheory/WittDesignUniqueTheory/ClassicalWitt/Uniqueness.lean (66 ll · 1 public · ~0 hidden)
- 32: theorem `steiner_S_5_8_24_unique_classical_via_designCode`

### Dim24/Uniqueness/BS81/CodingTheory/WittDesignUniqueTheory/SharpGolayAux/Extraction.lean (488 ll · 26 public · ~2 hidden)
- 37: structure `Extraction`
- 90: lemma `mem_T_iff_not_mem_support`
- 101: lemma `mem_U_iff`
- 108: lemma `p_mem_support`
- 114: lemma `eU_mem_U`
- 119: lemma `fT_mem_T`
- 125: lemma `eU_ne_p`
- 133: def `idx`
- 137: lemma `orderEmbOfFin_idx`
- 145: lemma `idx_orderEmbOfFin_of_mem`
- 153: def `idxT`
- 157: lemma `idxT_congr`
- 162: lemma `fT_idxT`
- 170: lemma `idxT_fT`
- 179: lemma `idxT_fT_of_mem`
- 185: def `idxU`
- 189: lemma `idxU_congr`
- 194: lemma `eU_idxU`
- 202: lemma `idxU_eU`
- 211: lemma `idxU_eU_of_mem`
- 217: lemma `support_eq_insert_p_U`
- 226: lemma `mem_B_iff_not_mem_support_v`
- 235: lemma `eU_mem_support_v_iff_not_mem_block`
- 242: lemma `v_apply_eq_evenBasisFamily_of_mem_T`
- 250: lemma `evenBasisFamily_apply_fT`
- 268: def `extract`

### Dim24/Uniqueness/BS81/CodingTheory/WittDesignUniqueTheory/SharpGolayAux/Generators.lean (223 ll · 13 public · ~0 hidden)
- 38: def `π`
- 45: def `ρ`
- 50: def `σ`
- 58: lemma `mem_block_transport`
- 66: lemma `eU_mem_support_v_transport`
- 83: lemma `map_U`
- 96: lemma `map_U_eq`
- 116: lemma `map_support_u_eq`
- 142: lemma `permuteWord_u`
- 156: lemma `permuteWord_v_fT`
- 181: lemma `permuteWord_v_p`
- 188: lemma `permuteWord_v_eU`
- 198: lemma `permuteWord_v`

### Dim24/Uniqueness/BS81/CodingTheory/WittDesignUniqueTheory/SharpGolayAux/Span.lean (199 ll · 5 public · ~0 hidden)
- 29: lemma `eraseCoords_eq_zero_of_mem_of_p0`
- 57: lemma `insert_t0_image_t_eq_T`
- 81: lemma `mem_map_eraseLinear_span_v`
- 96: lemma `mem_span_v_of_mem_of_p0`
- 162: lemma `mem_span_u_v_of_mem`

### Dim24/Uniqueness/BS81/CodingTheory/WittDesignUniqueTheory/SharpGolayAux/Transport.lean (346 ll · 14 public · ~0 hidden)
- 42: abbrev `Block`
- 45: lemma `mapBlocks_symm_comp`
- 55: lemma `mapBlocks_comp_symm`
- 60: lemma `block_mem_blocks`
- 66: lemma `exists_block_index`
- 78: lemma `exists_block_index_symm`
- 90: def `blockIndexFun`
- 97: lemma `blockIndexFun_spec`
- 106: def `blockIndexInvFun`
- 113: lemma `blockIndexInvFun_spec`
- 122: def `blockIndexEquiv`
- 155: lemma `blockIndexEquiv_spec`
- 177: def `permFin12`
- 208: def `coordPerm`

### Dim24/Uniqueness/BS81/CodingTheory/WittDesignUniqueTheory/Step4/Aux.lean (160 ll · 21 public · ~5 hidden)
- 30: def `famA'`
- 32: def `famB'`
- 34: def `famC'`
- 36: def `famD'`
- 38: def `famE'`
- 41: def `listOfFam`
- 45: lemma `mem_listOfFam_iff`
- 67: lemma `listOfFam_sublist`
- 72: lemma `listOfFam_toFinset`
- 78: lemma `listOfFam_nodup`
- 83: lemma `listOfFam_length`
- 133: lemma `famA'_inter_famB'`
- 135: lemma `famA'_inter_famC'`
- 137: lemma `famA'_inter_famD'`
- 139: lemma `famA'_inter_famE'`
- 142: lemma `famB'_inter_famC'`
- 144: lemma `famB'_inter_famD'`
- 146: lemma `famB'_inter_famE'`
- 149: lemma `famC'_inter_famD'`
- 151: lemma `famC'_inter_famE'`
- 154: lemma `famD'_inter_famE'`

### Dim24/Uniqueness/BS81/CodingTheory/WittDesignUniqueTheory/Step4/Step4Iso.lean (773 ll · 2 public · ~33 hidden)
- 63: lemma `tripleSystem6_e1_eq_canonical`
- 665: theorem `reconstruct_iso_to_canonical_of_tripleSystem6_eq_canonicalBlocks`

### Dim24/Uniqueness/BS81/CodingTheory/WittDesignUniqueTheory/Step4/Step4VertexFamilies.lean (277 ll · 22 public · ~0 hidden)
- 32: abbrev `e₁`
- 39: lemma `tripleSystem6_mapDesign`
- 59: lemma `tripleSystem6_eq_canonical`
- 70: abbrev `blocksThroughB0`
- 74: abbrev `tripleOfBlock`
- 80: lemma `mem_tripleOfBlock_iff`
- 90: abbrev `famBlocks`
- 96: abbrev `famIdx`
- 103: lemma `blocksThroughB0_eq_erase_filter`
- 109: lemma `blocksThroughB0_card`
- 123: abbrev `valEmb`
- 127: lemma `outsideU_map_val`
- 134: lemma `mem_outsideU_iff_mem_block`
- 140: lemma `outsideU_inj`
- 165: lemma `tripleOfBlock_injOn`
- 180: lemma `famBlocks_card`
- 196: lemma `tripleOfBlock_mem_tripleSystem6`
- 208: lemma `famBlocks_subset_tripleSystem6`
- 218: lemma `blk_injective`
- 222: lemma `canonicalBlocks_eq_image_blk`
- 228: lemma `famIdx_image_blk`
- 254: lemma `famIdx_card`

### Dim24/Uniqueness/BS81/CodingTheory/WittDesignUniqueTheory/Step4/VFsClassify.lean (247 ll · 6 public · ~1 hidden)
- 28: lemma `pairwise_of_nodup_of_forall_mem`
- 54: lemma `tripleOfBlock_inter_card_one`
- 117: lemma `blk_inter_card_one_of_mem_famIdx`
- 141: lemma `famIdx_sup_blk_eq_univ`
- 195: lemma `famIdx_isVertexFamilyIdxB₄`
- 232: lemma `classify_famIdx`

### Dim24/Uniqueness/BS81/CodingTheory/WittDesignUniqueTheory/Step4/VertexFamilyClassify.lean (91 ll · 7 public · ~0 hidden)
- 22: def `allPairsInterOneB`
- 28: def `PairwiseInterOne`
- 32: lemma `allPairsInterOneB_eq_true_iff`
- 42: def `isVertexFamilyIdxB₄`
- 49: def `vertexFamilies₄`
- 53: lemma `vertexFamilies₄_eq`
- 56: lemma `classify_vertexFamilyIdxB₄_toFinset`

### Dim24/Uniqueness/BS81/LP/Delsarte.lean (364 ll · 3 public · ~0 hidden)
- 46: def `IsDelsarteDual24`
- 53: theorem `delsarte_bound_sphere24_real`
- 176: lemma `sharp_bound_forces_inner_in_rootSet`

### Dim24/Uniqueness/BS81/LP/F24.lean (87 ll · 3 public · ~0 hidden)
- 33: def `f24`
- 53: lemma `f24_eval_one`
- 59: lemma `f24_eval_nonpos_of_mem_Icc`

### Dim24/Uniqueness/BS81/LP/Thm13Certificate.lean (70 ll · 4 public · ~1 hidden)
- 32: def `a0_24`
- 38: lemma `a0_24_pos`
- 44: lemma `f24_eval_one_div_a0_24`
- 57: theorem `isDelsarteDual24_f24`

### Dim24/Uniqueness/BS81/LP/Gegenbauer24/Defs.lean (168 ll · 8 public · ~0 hidden)
- 36: def `gegenbauer`
- 47: def `gegenbauer24Param`
- 50: def `Gegenbauer24`
- 59: lemma `gegenbauer24_eval_one_succ`
- 135: def `gegenbauerVal`
- 147: lemma `gegenbauer_eval_eq_gegenbauerVal`
- 157: def `Gegenbauer24Val`
- 162: lemma `Gegenbauer24_eval_eq`

### Dim24/Uniqueness/BS81/LP/Gegenbauer24/DualCertificate.lean (146 ll · 2 public · ~3 hidden)
- 33: def `gegenbauerExpansion`
- 101: lemma `isDelsarteDual24_of_gegenbauerExpansion`

### Dim24/Uniqueness/BS81/LP/Gegenbauer24/F24Coefficients.lean (726 ll · 6 public · ~162 hidden)
- 44: def `f24GegenbauerCoeffNat`
- 59: def `f24GegenbauerCoeff`
- 70: lemma `f24GegenbauerCoeffNat_nonneg`
- 123: lemma `f24GegenbauerCoeff_nonneg`
- 129: lemma `f24GegenbauerCoeff_zero`
- 658: lemma `f24_eq_sum_coeff_mul_gegenbauer24`

### Dim24/Uniqueness/BS81/LP/Gegenbauer24/Kernel.lean (79 ll · 2 public · ~1 hidden)
- 36: def `zonalKernel24`
- 40: def `IsPSDKernel24`

### Dim24/Uniqueness/BS81/LP/Gegenbauer24/KernelPSD.lean (70 ll · 1 public · ~0 hidden)
- 29: lemma `zonalKernel24_psd`

### Dim24/Uniqueness/BS81/LP/Gegenbauer24/NormalizedRecurrence.lean (210 ll · 1 public · ~6 hidden)
- 78: lemma `Gegenbauer24_eval_recurrence_succ`

### Dim24/Uniqueness/BS81/LP/Gegenbauer24/ZonalKernelPSD.lean (467 ll · 13 public · ~10 hidden)
- 59: def `lin`
- 63: lemma `isHomogeneous_lin`
- 71: def `Z`
- 75: lemma `isHomogeneous_Z`
- 79: def `ZPk`
- 238: def `evalPoly`
- 242: def `evalPk`
- 391: def `ZscaledPk`
- 426: def `Φ`
- 430: lemma `inner_Φ_eq_eval`
- 439: def `harmKernel24`
- 443: lemma `sum_sum_harmKernel24_eq_inner_sum_Φ`
- 460: lemma `sum_sum_harmKernel24_nonneg`

### Dim24/Uniqueness/BS81/LP/Gegenbauer24/AdditionTheorem/HarmPolyRecurrence24.lean (58 ll · 2 public · ~1 hidden)
- 29: theorem `harmKernel24_eq_gegenbauer_eval`
- 46: theorem `zonalKernel24_eq_inv_harmKernelScalar24_mul_harmKernel24`

### Dim24/Uniqueness/BS81/LP/Gegenbauer24/AdditionTheorem/ZonalPolynomial24.lean (154 ll · 5 public · ~2 hidden)
- 42: def `harmPoly24`
- 46: def `harmKernelScalar24`
- 68: lemma `harmKernelScalar24_ne_zero`
- 82: theorem `harmKernel24_eq_harmPoly24_eval`
- 147: lemma `harmKernelScalar24_pos`

### Dim24/Uniqueness/BS81/LP/Gegenbauer24/AdditionTheoremFixed/GegenbauerBridge24.lean (841 ll · 3 public · ~22 hidden)
- 99: def `scale24`
- 103: lemma `scale24_ne_zero`
- 832: theorem `harmPoly24Raw_eval_eq_inv_scale_mul_gegenbauer_eval`

### Dim24/Uniqueness/BS81/LP/Gegenbauer24/AdditionTheoremFixed/HarmonicProjection24.lean (86 ll · 9 public · ~1 hidden)
- 35: def `yPoint`
- 38: def `t`
- 41: def `r2`
- 57: def `A`
- 61: def `B`
- 65: def `aCoeff`
- 72: lemma `aCoeff_zero`
- 75: lemma `aCoeff_succ`
- 80: def `harmApprox`

### Dim24/Uniqueness/BS81/LP/Gegenbauer24/AdditionTheoremFixed/HarmonicProjection24Harm.lean (223 ll · 3 public · ~4 hidden)
- 52: lemma `isHomogeneous_harmApprox`
- 87: def `harmApproxPk`
- 108: lemma `laplacian_harmApprox_eq_zero`

### Dim24/Uniqueness/BS81/LP/Gegenbauer24/AdditionTheoremFixed/HarmonicProjection24Proj.lean (279 ll · 3 public · ~9 hidden)
- 41: lemma `harmApproxPk_mem_Harm`
- 48: def `harmApproxHarm`
- 227: lemma `Φ_eq_harmApproxHarm`

### Dim24/Uniqueness/BS81/LP/Gegenbauer24/AdditionTheoremFixed/ZonalPolynomial24.lean (94 ll · 2 public · ~0 hidden)
- 37: def `harmPoly24Raw`
- 55: theorem `harmKernel24_eq_harmPoly24Raw_eval`

### Dim24/Uniqueness/BS81/LP/Gegenbauer24/PSD/Adjoint.lean (112 ll · 3 public · ~0 hidden)
- 37: lemma `coeff_pderiv`
- 88: def `mulXPk`
- 100: def `pderivPk`

### Dim24/Uniqueness/BS81/LP/Gegenbauer24/PSD/AdjointOpsFixed.lean (263 ll · 1 public · ~8 hidden)
- 141: lemma `inner_mulXPk_eq_inner_pderivPk`

### Dim24/Uniqueness/BS81/LP/Gegenbauer24/PSD/FiniteDimensional.lean (49 ll · 1 public · ~0 hidden)
- 25: instance `finiteDimensional_Pk`

### Dim24/Uniqueness/BS81/LP/Gegenbauer24/PSD/Fischer.lean (235 ll · 18 public · ~3 hidden)
- 32: abbrev `Var`
- 35: abbrev `Poly`
- 43: def `expSet`
- 46: lemma `expSet_finite`
- 55: def `expFinset`
- 67: def `multiFactorial`
- 85: abbrev `Pk`
- 93: lemma `coeff_eq_zero_of_degree_ne`
- 104: def `inner`
- 109: lemma `inner_symm`
- 113: lemma `inner_add_left`
- 119: lemma `inner_smul_left`
- 128: lemma `inner_self_nonneg`
- 142: lemma `inner_self_eq_zero_iff`
- 204: instance `instInnerCore`
- 220: instance `instSeminormedAddCommGroup`
- 224: instance `instNormedSpace`
- 228: instance `instInnerProductSpace`

### Dim24/Uniqueness/BS81/LP/Gegenbauer24/PSD/FischerDecompositionFixed.lean (118 ll · 2 public · ~1 hidden)
- 60: lemma `Harm_orthogonal_eq_range_mulR2Pk`
- 101: lemma `isCompl_Harm_range_mulR2Pk`

### Dim24/Uniqueness/BS81/LP/Gegenbauer24/PSD/Harmonic.lean (80 ll · 6 public · ~0 hidden)
- 27: abbrev `Pk`
- 31: def `laplacian`
- 36: lemma `laplacian_apply`
- 42: lemma `isHomogeneous_laplacian`
- 56: def `laplacianPk`
- 69: abbrev `Harm`

### Dim24/Uniqueness/BS81/LP/Gegenbauer24/PSD/LaplacianLinPow.lean (84 ll · 2 public · ~2 hidden)
- 47: def `sumSq`
- 56: lemma `laplacian_lin_pow`

### Dim24/Uniqueness/BS81/LP/Gegenbauer24/PSD/LaplacianR2PowLinPow.lean (156 ll · 1 public · ~6 hidden)
- 73: lemma `laplacian_r2_pow_mul_lin_pow`

### Dim24/Uniqueness/BS81/LP/Gegenbauer24/PSD/LinOps.lean (179 ll · 4 public · ~7 hidden)
- 28: abbrev `Point`
- 34: def `lin`
- 38: lemma `lin_apply`
- 43: lemma `isHomogeneous_lin`

### Dim24/Uniqueness/BS81/LP/Gegenbauer24/PSD/R2AdjointFixed.lean (106 ll · 2 public · ~3 hidden)
- 36: def `mulR2Pk`
- 54: lemma `inner_mulR2Pk_eq_inner_laplacianPk`

### Dim24/Uniqueness/BS81/LP/Gegenbauer24/PSD/R2Laplacian.lean (168 ll · 2 public · ~4 hidden)
- 26: def `r2`
- 123: lemma `laplacian_r2_mul`

### Dim24/Uniqueness/BS81/Thm13/LPBound.lean (57 ll · 1 public · ~0 hidden)
- 32: theorem `thm13_card_le_196560`

### Dim24/Uniqueness/BS81/Thm14/Package.lean (38 ll · 1 public · ~0 hidden)
- 30: structure `EqCase24Pkg`

### Dim24/Uniqueness/BS81/Thm14/Slack.lean (198 ll · 1 public · ~3 hidden)
- 80: theorem `isGegenbauerDesign24_of_sharp_expansion`

### Dim24/Uniqueness/BS81/Thm14/AdditionTheorem/AvgLemmas24.lean (97 ll · 8 public · ~0 hidden)
- 24: lemma `finsetAvg_zero`
- 29: lemma `finsetAvg_add`
- 35: lemma `finsetAvg_smul`
- 45: lemma `finsetAvg_finset_sum`
- 55: lemma `finsetAvg_finset_sum₂`
- 68: lemma `sum_eq_card_mul_finsetAvg`
- 79: lemma `sum_eq_zero_of_finsetAvg_eq_zero`
- 92: lemma `sphereAvg24_zero`

### Dim24/Uniqueness/BS81/Thm14/AdditionTheorem/BS81ToHarmonic24.lean (75 ll · 1 public · ~3 hidden)
- 48: theorem `isHarmonicDesign24_of_isBS81SphericalDesign24`

### Dim24/Uniqueness/BS81/Thm14/AdditionTheorem/DesignEquivBridge24.lean (116 ll · 2 public · ~2 hidden)
- 93: theorem `isBS81SphericalDesign24_of_isGegenbauerDesign24`
- 102: theorem `isGegenbauerDesign24_of_isBS81SphericalDesign24`

### Dim24/Uniqueness/BS81/Thm14/AdditionTheorem/DoubleSumsToHarmonics24.lean (254 ll · 5 public · ~4 hidden)
- 48: def `evalPoly24`
- 52: def `evalPk24`
- 127: def `IsHarmonicDesign24`
- 143: theorem `isHarmonicDesign24_of_isGegenbauerDesign24`
- 199: theorem `isGegenbauerDesign24_of_isHarmonicDesign24`

### Dim24/Uniqueness/BS81/Thm14/AdditionTheorem/EvalLemmas24.lean (80 ll · 3 public · ~2 hidden)
- 24: lemma `mvPolyEval24_eq_evalPk24_of_memPk`
- 41: lemma `finsetAvg_evalPk24_add`
- 57: lemma `sphereAvg24_evalPk24_add`

### Dim24/Uniqueness/BS81/Thm14/AdditionTheorem/HarmPolyRecurrence24.lean (150 ll · 1 public · ~6 hidden)
- 141: theorem `harmKernel24_eq_gegenbauer_eval`

### Dim24/Uniqueness/BS81/Thm14/AdditionTheorem/IntegrableEvalPk24.lean (66 ll · 1 public · ~0 hidden)
- 29: lemma `integrable_evalPk24`

### Dim24/Uniqueness/BS81/Thm14/AdditionTheorem/Bridge/HarmonicMeanZero24Gauss.lean (846 ll · 1 public · ~21 hidden)
- 825: theorem `sphereAvg24_harmonic_degree_pos_eq_zero_gauss`

### Dim24/Uniqueness/BS81/Thm14/AdditionTheorem/FischerReduction24/Basic.lean (211 ll · 2 public · ~5 hidden)
- 72: theorem `finsetAvg_eval_mulR2Pk_eq_finsetAvg_eval_step`
- 137: theorem `finsetAvg_eq_sphereAvg_of_isHarmonicDesign24_Pk`

### Dim24/Uniqueness/BS81/Thm14/AdditionTheorem/FischerReduction24/Deg0Const.lean (55 ll · 1 public · ~0 hidden)
- 26: theorem `finsetAvg_eq_sphereAvg_of_degree_zero_step`

### Dim24/Uniqueness/BS81/Thm14/AdditionTheorem/FischerReduction24/Deg1Harm.lean (57 ll · 1 public · ~0 hidden)
- 27: theorem `mem_Harm_of_degree_one_step`

### Dim24/Uniqueness/BS81/Thm14/AdditionTheorem/FischerReduction24/MulR2Pointwise.lean (70 ll · 1 public · ~0 hidden)
- 27: theorem `evalPk24_mulR2Pk_of_norm_eq_one_step`

### Dim24/Uniqueness/BS81/Thm14/AdditionTheorem/FischerReduction24/MulR2SphereAvg.lean (45 ll · 1 public · ~0 hidden)
- 25: theorem `sphereAvg24_eval_mulR2Pk_eq_sphereAvg24_eval_step`

### Dim24/Uniqueness/BS81/Thm14/AdditionTheorem/MeanZeroHarmonics24/AtZero.lean (53 ll · 1 public · ~0 hidden)
- 27: theorem `evalPk24_at_zero_eq_zero_of_degree_pos_step`

### Dim24/Uniqueness/BS81/Thm14/AdditionTheorem/MeanZeroHarmonics24/Basic.lean (67 ll · 1 public · ~0 hidden)
- 48: theorem `sphereAvg24_harmonic_degree_pos_eq_zero`

### Dim24/Uniqueness/BS81/Thm14/AdditionTheorem/MeanZeroHarmonics24/MeanValue.lean (74 ll · 1 public · ~0 hidden)
- 30: theorem `sphereAvg24_eq_evalPk24_at_zero_of_harmonic_step`

### Dim24/Uniqueness/BS81/Thm14/CommonNeighbors44/Aux.lean (835 ll · 9 public · ~5 hidden)
- 39: lemma `finsetAvg_inner_pow_mul_inner_pow_eq_sphereAvg`
- 57: lemma `finsetAvg_indPolyTerm_eq_sphereAvg`
- 94: theorem `finsetAvg_indPoly_mul_indPoly_eq_sphereAvg_of_pkg`
- 110: lemma `finsetAvg_inner_pow_eq_sphereAvg`
- 131: lemma `sphereAvg24_inner_pow_mul_inner_pow_eq_zero_of_odd_left`
- 178: lemma `sphereAvg24_inner_pow_mul_inner_pow_eq_zero_of_odd_right`
- 411: theorem `finsetAvg_inner_pow_six_eq`
- 619: theorem `finsetAvg_inner_pow_four_eq`
- 819: theorem `finsetAvg_inner_pow_eight_eq`

### Dim24/Uniqueness/BS81/Thm14/CommonNeighbors44/AvgEquality.lean (44 ll · 1 public · ~0 hidden)
- 33: theorem `finsetAvg_indPoly_mul_indPoly_eq_sphereAvg`

### Dim24/Uniqueness/BS81/Thm14/CommonNeighbors44/Basic.lean (81 ll · 1 public · ~0 hidden)
- 33: theorem `commonNeighbors44`

### Dim24/Uniqueness/BS81/Thm14/CommonNeighbors44/IndPoly.lean (292 ll · 23 public · ~0 hidden)
- 40: def `indPoly`
- 45: lemma `indPoly_half`
- 51: lemma `indPoly_neg_one`
- 56: lemma `indPoly_neg_half`
- 62: lemma `indPoly_neg_quarter`
- 68: lemma `indPoly_zero`
- 73: lemma `indPoly_quarter`
- 77: lemma `indPoly_expand`
- 92: def `indPolyIdx`
- 96: def `indPolyCoeff`
- 106: lemma `indPoly_eq_sum`
- 116: def `indPolyMon`
- 120: def `indPolyTerm`
- 124: lemma `indPoly_mul_indPoly_eq_doubleSum`
- 150: lemma `finsetAvg_indPoly_mul_indPoly_eq_doubleSum`
- 173: lemma `integrable_indPolyMon`
- 180: lemma `integrable_indPolyTerm`
- 192: lemma `sphereAvg24_doubleSum_indPolyTerm_eq`
- 206: lemma `sphereAvg24_indPoly_mul_indPoly_eq_doubleSum`
- 220: lemma `finsetAvg_indPoly_mul_indPoly_eq_sphereAvg_of_termwise`
- 252: lemma `sphereAvg24_indPolyTerm_eq_smul`
- 262: lemma `doubleSum_sphereAvg_indPolyTerm_eq`
- 272: lemma `sphereAvg24_indPoly_mul_indPoly_eq_doubleSum_indPolyMon`

### Dim24/Uniqueness/BS81/Thm14/CommonNeighbors44/SumEqualsCount.lean (156 ll · 3 public · ~0 hidden)
- 43: theorem `indPoly_eq_one_of_inner_eq_half`
- 49: theorem `indPoly_eq_zero_of_inner_eq_support`
- 62: theorem `sum_indPoly_mul_indPoly_eq_commonNeighbors_card`

### Dim24/Uniqueness/BS81/Thm14/CommonNeighbors44/Moments/Core.lean (1197 ll · 3 public · ~20 hidden)
- 1103: theorem `sphereAvg24_inner_sq_mul_inner_sq_eq`
- 1134: theorem `sphereAvg24_inner_pow_four_mul_inner_sq_eq`
- 1163: theorem `sphereAvg24_inner_pow_four_mul_inner_pow_four_eq`

### Dim24/Uniqueness/BS81/Thm14/CommonNeighbors44/Moments/IndPoly.lean (87 ll · 1 public · ~0 hidden)
- 29: theorem `sphereAvg24_indPoly_mul_indPoly_eq`

### Dim24/Uniqueness/BS81/Thm14/Design/Defs.lean (109 ll · 8 public · ~0 hidden)
- 38: abbrev `S23`
- 52: def `gegenbauerDoubleSum24`
- 56: def `IsGegenbauerDesign24`
- 75: def `sphereMeasure24`
- 79: def `mvPolyEval24`
- 85: def `finsetAvg`
- 91: def `sphereAvg24`
- 100: def `IsBS81SphericalDesign24`

### Dim24/Uniqueness/BS81/Thm14/Design/DesignEquiv.lean (124 ll · 5 public · ~0 hidden)
- 28: theorem `finsetAvg_def`
- 47: theorem `bs81_moment_coord_pow_two`
- 67: theorem `bs81_moment_coord_pow_four`
- 87: theorem `bs81_sum_coord_pow_two_eq_8190`
- 105: theorem `bs81_sum_coord_pow_four_eq_945`

### Dim24/Uniqueness/BS81/Thm14/Design/FromSharpness.lean (402 ll · 4 public · ~7 hidden)
- 62: theorem `gegenbauerDoubleSum24_nonneg`
- 288: lemma `design10_of_optimal`
- 313: lemma `support_of_optimal`
- 334: theorem `design11_of_optimal`

### Dim24/Uniqueness/BS81/Thm14/Design/InnerMvPoly24.lean (76 ll · 6 public · ~1 hidden)
- 26: def `innerMvPoly24`
- 36: lemma `innerMvPoly24_pow_isHomogeneous`
- 41: lemma `mvPolyEval24_innerMvPoly24`
- 48: lemma `mvPolyEval24_innerMvPoly24_pow`
- 56: lemma `mvPolyEval24_innerMvPoly24_pow_mul_pow`
- 68: lemma `innerMvPoly24_pow_mul_pow_isHomogeneous`

### Dim24/Uniqueness/BS81/Thm14/Design/MvPolyEval24Deriv.lean (196 ll · 4 public · ~5 hidden)
- 38: def `e24`
- 46: def `fderivEvalPoly24`
- 147: theorem `hasFDerivAt_evalPoly24`
- 172: theorem `fderiv_evalPoly24_apply_e24`

### Dim24/Uniqueness/BS81/Thm14/Design/SphereAvg24Lemmas.lean (146 ll · 6 public · ~1 hidden)
- 40: lemma `integrable_coord_pow_mul_coord_pow`
- 65: lemma `integrable_inner_pow_mul_inner_pow`
- 102: lemma `sphereAvg24_congr`
- 108: lemma `sphereAvg24_neg`
- 114: lemma `sphereAvg24_finset_sum`
- 127: lemma `sphereAvg24_finset_sum₂`

### Dim24/Uniqueness/BS81/Thm14/Design/SphereAvgFourthMoment24Final.lean (576 ll · 2 public · ~2 hidden)
- 98: theorem `exists_linearIsometryEquiv_map_unit_to_basis0`
- 135: theorem `sphereAvg24_coord_pow_four`

### Dim24/Uniqueness/BS81/Thm14/Design/SphereAvgInnerMoments24Final.lean (99 ll · 2 public · ~1 hidden)
- 54: theorem `sphereAvg24_inner_pow_two_of_norm_one`
- 76: theorem `sphereAvg24_inner_pow_four_of_norm_one`

### Dim24/Uniqueness/BS81/Thm14/Design/SphereAvgMoments.lean (371 ll · 7 public · ~6 hidden)
- 171: theorem `sphereAvg24_comp_linearIsometryEquiv`
- 200: lemma `sphereMeasure24_univ_lt_top`
- 258: lemma `sphereAvg24_add`
- 271: lemma `sphereAvg24_smul`
- 282: lemma `sphereAvg24_const`
- 291: lemma `sum_sq_eq_norm_sq`
- 297: theorem `sphereAvg24_coord_sq`

### Dim24/Uniqueness/BS81/Thm14/Design/Design11/OddDegree.lean (117 ll · 3 public · ~6 hidden)
- 21: def `IsAntipodalFinset`
- 53: lemma `Gegenbauer24_eval_neg`
- 109: theorem `gegenbauerDoubleSum24_eq_zero_of_antipodal_of_odd`

### Dim24/Uniqueness/BS81/Thm14/DistanceDistribution/Defs.lean (60 ll · 2 public · ~1 hidden)
- 34: def `bs81Support24`
- 38: lemma `mem_bs81Support24_iff`

### Dim24/Uniqueness/BS81/Thm14/DistanceDistribution/DeriveEq11FromMomentsFinal.lean (536 ll · 1 public · ~11 hidden)
- 214: theorem `dist_eq11_of_design10_and_support`

### Dim24/Uniqueness/BS81/Thm14/DistanceDistribution/FromSharpness.lean (60 ll · 2 public · ~0 hidden)
- 28: theorem `dist_eq11_of_optimal`
- 49: theorem `thm14_eqCase24Pkg_of_optimal`

### Dim24/Uniqueness/BS81/Thm15/Uniqueness.lean (219 ll · 5 public · ~0 hidden)
- 52: def `leechUnitCode`
- 81: theorem `lemma18_joint44_count`
- 95: theorem `lemma19_contains_D3`
- 123: theorem `lemma20_contains_Dn_all`
- 144: theorem `thm15_isometry_to_leechUnitCode`

### Dim24/Uniqueness/BS81/Thm15/Dn/Basic.lean (303 ll · 3 public · ~0 hidden)
- 32: theorem `mem_minVecDn_iff`
- 45: theorem `norm_sq_minVecDn_eq_four`
- 72: theorem `ncard_minVecDn_eq`

### Dim24/Uniqueness/BS81/Thm15/Dn/Lemma18Count.lean (378 ll · 3 public · ~0 hidden)
- 30: def `g1`
- 39: def `g2`
- 46: theorem `ncard_minVecDn_inner_g1_g2_eq_two`

### Dim24/Uniqueness/BS81/Thm15/Dn/MinVec.lean (55 ll · 4 public · ~1 hidden)
- 29: def `eStd`
- 33: def `Sign`
- 39: def `minVecDn`
- 50: def `latticeDn`

### Dim24/Uniqueness/BS81/Thm15/Lemma16/Counts.lean (350 ll · 6 public · ~6 hidden)
- 36: def `fiber`
- 40: def `alpha`
- 44: def `beta`
- 48: def `gamma`
- 248: theorem `sum_inner_sq_eq_beta_gamma`
- 300: theorem `sum_inner_pow_four_eq_beta_gamma`

### Dim24/Uniqueness/BS81/Thm15/Lemma16/HalfInteger.lean (94 ll · 2 public · ~0 hidden)
- 38: theorem `inner_twoU_v_halfInteger`
- 54: theorem `inner_mem_values_of_norm_sq_two`

### Dim24/Uniqueness/BS81/Thm15/Lemma16/MinNorm.lean (143 ll · 3 public · ~0 hidden)
- 33: theorem `no_norm_sq_two_vector_in_latticeL`
- 58: theorem `norm_sq_eq_two_mul_int`
- 116: theorem `minNorm_sq_ge_four`

### Dim24/Uniqueness/BS81/Thm15/Lemma16/MomentIdentities.lean (139 ll · 2 public · ~9 hidden)
- 116: theorem `sum_inner_sq_eq_8190`
- 127: theorem `sum_inner_pow_four_eq_945`

### Dim24/Uniqueness/BS81/Thm15/Lemma16/Solve.lean (74 ll · 3 public · ~0 hidden)
- 35: theorem `beta_gamma_eqs_of_norm_sq_two`
- 59: theorem `gamma_eq_neg_210_of_eqs`
- 67: theorem `contradiction_of_gamma_nat`

### Dim24/Uniqueness/BS81/Thm15/Lemma16/SphereAvgMoments24/Inner.lean (86 ll · 2 public · ~2 hidden)
- 65: theorem `sphereAvg24_inner_pow_two`
- 74: theorem `sphereAvg24_inner_pow_four`

### Dim24/Uniqueness/BS81/Thm15/Lemma17/Bound.lean (196 ll · 3 public · ~3 hidden)
- 35: def `normalizeShell4`
- 117: theorem `normalizeShell4_isSphericalCode`
- 178: theorem `ncard_latticeShell4_le_196560`

### Dim24/Uniqueness/BS81/Thm15/Lemma17/InnerProducts.lean (121 ll · 5 public · ~0 hidden)
- 33: lemma `norm_eq_two_of_norm_sq_eq_four`
- 41: theorem `inner_mem_int_of_shell4`
- 55: theorem `inner_ne_three_of_distinct_shell4`
- 73: theorem `inner_ne_neg_three_of_distinct_shell4`
- 87: theorem `inner_mem_set_of_shell4`

### Dim24/Uniqueness/BS81/Thm15/Lemma17/Shell4.lean (64 ll · 1 public · ~0 hidden)
- 34: theorem `shell4_eq_twoCodeVectors`

### Dim24/Uniqueness/BS81/Thm15/Lemma18/Count44.lean (97 ll · 1 public · ~0 hidden)
- 32: theorem `commonNeighbors44_in_shell4`

### Dim24/Uniqueness/BS81/Thm15/Lemma19/ContainsD3.lean (98 ll · 1 public · ~1 hidden)
- 77: theorem `lattice_contains_D3`

### Dim24/Uniqueness/BS81/Thm15/Lemma20/Base.lean (515 ll · 2 public · ~2 hidden)
- 34: lemma `inner_eq_one_of_eq_sub`
- 136: def `containsD3_of_eqCase`

### Dim24/Uniqueness/BS81/Thm15/Lemma20/ContainsDn.lean (56 ll · 1 public · ~0 hidden)
- 26: def `containsDn_all`

### Dim24/Uniqueness/BS81/Thm15/Lemma20/Defs.lean (42 ll · 2 public · ~0 hidden)
- 27: structure `ContainsDn`
- 36: lemma `latticeShell4_neg_mem`

### Dim24/Uniqueness/BS81/Thm15/Lemma20/Step.lean (704 ll · 1 public · ~4 hidden)
- 404: def `containsDn_succ_of_containsDn`

### Dim24/Uniqueness/BS81/Thm15/Lemma20/StepMinVec.lean (146 ll · 1 public · ~0 hidden)
- 29: theorem `minVec_mem_snoc_of_hw_eq`

### Dim24/Uniqueness/BS81/Thm15/Lemma21/CodeCardBound.lean (291 ll · 1 public · ~8 hidden)
- 215: theorem `ncard_code_le_two_pow12_of_minDist_ge`

### Dim24/Uniqueness/BS81/Thm15/Lemma21/CodeFromLattice.lean (178 ll · 2 public · ~5 hidden)
- 103: def `codeFromLattice`
- 167: theorem `codeFromLattice_linear`

### Dim24/Uniqueness/BS81/Thm15/Lemma21/CodeMinDist.lean (76 ll · 2 public · ~1 hidden)
- 33: theorem `minDist_le_weight_of_nonzero_mem`
- 47: theorem `le_minDist_of_linear_of_weight_ge`

### Dim24/Uniqueness/BS81/Thm15/Lemma21/Coordinates.lean (63 ll · 3 public · ~1 hidden)
- 30: def `coord`
- 43: theorem `coord_eq_of_orthonormal`
- 53: theorem `norm_sq_eq_sum_coord_sq`

### Dim24/Uniqueness/BS81/Thm15/Lemma21/IntegerCoords.lean (290 ll · 10 public · ~3 hidden)
- 39: def `scaledCoord`
- 46: def `jOf`
- 50: lemma `i_ne_jOf`
- 63: lemma `sqrt8_eq_two_mul_sqrt2`
- 78: lemma `inner_sqrt2_add_sub_eq_sqrt8`
- 91: lemma `scaledCoord_eq_inner_sqrt2_add_sub`
- 99: lemma `scaledCoord_eq_int_add_of_inner_sqrt2_add_sub`
- 109: lemma `even_z_add_z_of_scaledCoord_eq_int`
- 217: theorem `exists_integer_coords_of_shell4`
- 259: theorem `sum_sq_integer_coords_eq_32`

### Dim24/Uniqueness/BS81/Thm15/Lemma21/LeechIsometry.lean (129 ll · 6 public · ~0 hidden)
- 53: structure `CodeFromLattice`
- 62: theorem `exists_codeFromLattice`
- 79: theorem `exists_linearIsometry_lattice_to_leech_of_shell4`
- 102: theorem `latticeL_isometric_leech_steps`
- 112: theorem `latticeL_isometric_leech`
- 120: theorem `latticeShell4_eq_leech_min_vectors`

### Dim24/Uniqueness/BS81/Thm15/Lemma21/LeechKissingSpan.lean (75 ll · 3 public · ~0 hidden)
- 35: lemma `leechKissingVectors_eq_minShell`
- 52: lemma `ncard_leechKissingVectors`
- 63: lemma `spanZ_leechKissingVectors_eq_leechLattice`

### Dim24/Uniqueness/BS81/Thm15/Lemma21/Patterns.lean (459 ll · 11 public · ~0 hidden)
- 34: def `isPattern1`
- 38: def `isPattern2`
- 42: def `isPattern3`
- 46: lemma `even_of_isPattern1`
- 54: lemma `exists_specialIdx_of_isPattern3`
- 70: lemma `notEven_of_isPattern3`
- 81: lemma `even_sub_of_isPattern3`
- 89: lemma `eq_of_pm1_of_four_dvd_sub`
- 98: lemma `eq_of_pm3_of_four_dvd_sub`
- 108: def `innerConstraint`
- 117: theorem `pattern_classification_of_constraints`

### Dim24/Uniqueness/BS81/Thm15/Lemma21/ScaledCoord.lean (60 ll · 4 public · ~0 hidden)
- 26: lemma `sqrt8_ne_zero`
- 31: lemma `coord_eq_scaledCoord_div_sqrt8`
- 37: lemma `scaledCoord_sub`
- 42: lemma `eq_of_scaledCoord_eq`

### Dim24/Uniqueness/BS81/Thm15/Lemma21/Shell4Constraints.lean (114 ll · 1 public · ~1 hidden)
- 92: theorem `shell4_patterns`

### Dim24/Uniqueness/BS81/Thm15/Lemma21/ShellToLeechLattice.lean (86 ll · 2 public · ~0 hidden)
- 33: theorem `spanZ_latticeShell4_eq_latticeL`
- 47: theorem `latticeL_image_eq_leechLattice_of_shell4_image_eq_leechKissingVectors`

### Dim24/Uniqueness/BS81/Thm15/Lemma21/CodeBounds/Basic.lean (426 ll · 3 public · ~8 hidden)
- 102: theorem `exists_lattice_vector_scaledCoord_eq_four_mul`
- 372: lemma `norm_sq_eq_sum_scaledCoord_sq_div8`
- 399: lemma `exists_idx_one_of_ne_zero`

### Dim24/Uniqueness/BS81/Thm15/Lemma21/CodeBounds/ReducedWitness.lean (290 ll · 1 public · ~2 hidden)
- 50: theorem `exists_reduced_witness`

### Dim24/Uniqueness/BS81/Thm15/Lemma21/CodeBounds/WeightLowerBound.lean (119 ll · 1 public · ~0 hidden)
- 33: theorem `weight_ge_eight_of_mem_codeFromLattice`

### Dim24/Uniqueness/BS81/Thm15/Lemma21/Isometry/CodeIsGolayCountFinal.lean (1246 ll · 7 public · ~25 hidden)
- 95: lemma `ncard_shell4_eq_196560`
- 191: lemma `shell4_subset_TypeI_union_TypeII_union_TypeIII`
- 269: lemma `ncard_TypeI_le_1104`
- 637: lemma `ncard_TypeII_le`
- 987: lemma `ncard_TypeIII_le`
- 1031: theorem `forcing_parameters_codeFromLattice`
- 1188: theorem `exists_typeIII_basepoint`

### Dim24/Uniqueness/BS81/Thm15/Lemma21/Isometry/GolayOctadGeneration.lean (100 ll · 1 public · ~3 hidden)
- 81: theorem `codeSubmodule_eq_octadSubmodule_of_isExtendedBinaryGolayCode`

### Dim24/Uniqueness/BS81/Thm15/Lemma21/Isometry/Types.lean (62 ll · 3 public · ~0 hidden)
- 41: def `TypeI`
- 47: def `TypeII`
- 53: def `TypeIII`

### Dim24/Uniqueness/BS81/Thm15/Lemma21/Shell4/Aux.lean (141 ll · 3 public · ~1 hidden)
- 36: theorem `isExtendedBinaryGolayCode_codeFromLattice`
- 80: theorem `exists_perm24_equiv_leechParityCode_of_isExtendedBinaryGolayCode`
- 102: theorem `exists_linearIsometry_shell4_to_leech_of_code_equiv`

### Dim24/Uniqueness/BS81/Thm15/Lemma21/Shell4/BasepointInjection.lean (204 ll · 6 public · ~0 hidden)
- 52: def `specialIdx`
- 57: lemma `specialIdx_spec`
- 65: lemma `eq_of_isPattern3_of_specialIdx_eq_of_halfWord_sub_eq`
- 123: def `injMap`
- 137: lemma `injMap_mapsTo`
- 157: lemma `injMap_injOn`

### Dim24/Uniqueness/BS81/Thm15/Lemma21/Shell4/BasepointTightness.lean (144 ll · 1 public · ~0 hidden)
- 45: theorem `injMap_surjOn_of_sharp_count`

### Dim24/Uniqueness/BS81/Thm15/Lemma21/Shell4/Basic.lean (67 ll · 1 public · ~0 hidden)
- 37: theorem `exists_linearIsometry_shell4_to_leech`

### Dim24/Uniqueness/BS81/Thm15/Lemma21/Shell4/Bridge.lean (840 ll · 6 public · ~15 hidden)
- 64: def `leechShell4`
- 150: def `OddBasepointRowLast`
- 552: theorem `ncard_leechShell4`
- 558: theorem `ncard_latticeShell4_eq_196560`
- 589: def `shell4Isometry`
- 602: theorem `image_shell4_subset_leechShell4_of_code_equiv`

### Dim24/Uniqueness/BS81/Thm15/Lemma21/Shell4/CodeFromLatticeDiff.lean (57 ll · 1 public · ~0 hidden)
- 33: theorem `halfWord_sub_mem_codeFromLattice`

### Dim24/Uniqueness/BS81/Thm15/Lemma21/Shell4/DnFrameGauge.lean (222 ll · 3 public · ~4 hidden)
- 49: def `sign`
- 78: def `signFlip`
- 142: theorem `codeFromLattice_eq_codeFromLattice_signFlip`

### Dim24/Uniqueness/BS81/Thm15/Lemma21/Shell4/GaugeFix.lean (178 ll · 1 public · ~0 hidden)
- 61: theorem `exists_perm24_equiv_leechParityCode_and_basepoint`

### Dim24/Uniqueness/BS81/Thm15/Lemma21/Shell4/LeechConstructionA.lean (185 ll · 16 public · ~3 hidden)
- 59: def `halfWord`
- 63: def `rowInt`
- 67: abbrev `last`
- 69: abbrev `row0`
- 72: lemma `row0_apply`
- 77: lemma `row_last_apply`
- 82: lemma `odd_rowInt_last`
- 98: lemma `four_dvd_sub_of_halves_cast_eq`
- 117: def `fourMul`
- 127: def `vecOfScaledStd`
- 131: lemma `vecOfScaledStd_add`
- 138: lemma `vecOfScaledStd_zsmul`
- 145: lemma `mem_LeechLattice_vecOfScaledStd_row0`
- 151: lemma `mem_LeechLattice_vecOfScaledStd_zDiff`
- 171: def `liftRowCoeff`
- 179: def `liftRowInt`

### Dim24/Uniqueness/BS81/Thm15/Lemma21/Shell4/LeechConstructionAFourD24.lean (190 ll · 1 public · ~1 hidden)
- 135: theorem `mem_LeechLattice_vecOfScaledStd_of_fourMul_of_sum_dvd8`

### Dim24/Uniqueness/BS81/Thm15/Lemma21/Shell4/LeechConstructionALiftParity.lean (148 ll · 1 public · ~8 hidden)
- 87: theorem `exists_even_leechVec_of_mem_leechParityCode`

### Dim24/Uniqueness/BS81/Thm15/Lemma21/Shell4/LeechConstructionAMain.lean (69 ll · 1 public · ~0 hidden)
- 37: theorem `mem_LeechLattice_vecOfScaledStd_of_even_of_halfWord_mem`

### Dim24/Uniqueness/BS81/Thm15/Lemma21/Shell4/LeechD24.lean (420 ll · 4 public · ~29 hidden)
- 42: def `vecOfInt`
- 48: def `vecOfScaledStd`
- 79: def `zDiff`
- 364: theorem `mem_LeechLattice_vecOfScaledStd_zDiff`

### Dim24/Uniqueness/BS81/Thm15/Lemma21/Shell4/LeechMembershipDefs.lean (99 ll · 5 public · ~0 hidden)
- 51: def `vecOfScaledStd`
- 55: lemma `vecOfScaledStd_eq_leechD24_vecOfScaledStd`
- 60: lemma `vecOfScaledStd_add`
- 67: lemma `vecOfScaledStd_leechGeneratorRows`
- 75: theorem `scaledCoord_std_vecOfScaledStd`

### Dim24/Uniqueness/BS81/Thm15/Lemma21/Shell4/LeechMembershipTypeI.lean (89 ll · 1 public · ~0 hidden)
- 31: theorem `mem_leechLattice_of_typeI`

### Dim24/Uniqueness/BS81/Thm15/Lemma21/Shell4/LeechMembershipTypeII.lean (55 ll · 1 public · ~1 hidden)
- 38: theorem `mem_leechLattice_of_typeII`

### Dim24/Uniqueness/BS81/Thm15/Lemma21/Shell4/LeechMembershipTypeIII.lean (98 ll · 1 public · ~2 hidden)
- 57: theorem `mem_leechLattice_of_typeIII`

### Dim24/Uniqueness/BS81/Thm15/Lemma21/Shell4/LeechParityCode.lean (281 ll · 7 public · ~8 hidden)
- 62: def `leechGolayPerm`
- 82: def `leechParityVec`
- 89: def `leechParityBasisIdx`
- 104: def `leechParityBasisVec`
- 108: def `leechParitySubmodule`
- 112: def `leechParityCode`
- 267: theorem `leechParityCode_eq_leechGolayCode`

### Dim24/Uniqueness/DistanceSpectrum/Reduction.lean (100 ll · 6 public · ~0 hidden)
- 31: theorem `optimality_normalized_forces_f_of_sub_eq_zero`
- 45: theorem `PeriodicSpherePacking.separation_le_norm_sub`
- 51: theorem `PeriodicSpherePacking.two_le_norm_sub_of_separation_eq_two`
- 61: theorem `norm_sq_eq_two_mul_of_f_eq_zero_of_two_le_norm`
- 76: theorem `optimal_periodic_has_leech_distance_spectrum_normalized`
- 89: theorem `optimal_periodic_has_leech_distance_spectrum`

### Dim24/Uniqueness/Input/EqualityCase.lean (304 ll · 2 public · ~1 hidden)
- 47: theorem `optimality_sep_one_forces_scaledF_slack_vanishing`
- 245: theorem `optimality_normalized_forces_f_of_sub_re_eq_zero`

### Dim24/Uniqueness/Input/Roots.lean (876 ll · 2 public · ~16 hidden)
- 795: theorem `f_eq_f_axisVec_norm`
- 800: theorem `norm_sq_eq_two_mul_of_f_axisVec_eq_zero_of_two_le`

### Dim24/Uniqueness/Rigidity/DensityProps.lean (91 ll · 3 public · ~0 hidden)
- 27: lemma `covolume_toNNReal_eq_numReps_of_density_eq_leech_normalized`
- 73: lemma `covolume_toNNReal_eq_numReps_nnreal_of_density_eq_leech_normalized`
- 80: lemma `covolume_eq_numReps_real_of_density_eq_leech_normalized`

### Dim24/Uniqueness/Rigidity/DualProps.lean (124 ll · 4 public · ~0 hidden)
- 30: lemma `HasLeechDistanceSpectrum.lattice_le_dual_of_nonempty`
- 43: lemma `HasLeechDistanceSpectrum.lattice_le_dual`
- 53: lemma `HasLeechDistanceSpectrum.center_sub_mem_dual_of_nonempty`
- 113: lemma `HasLeechDistanceSpectrum.center_sub_mem_dual`

### Dim24/Uniqueness/Rigidity/Lemmas.lean (121 ll · 6 public · ~0 hidden)
- 30: lemma `leechPacking_density_ne_zero`
- 38: lemma `nonempty_centers_of_density_eq_leech`
- 49: lemma `HasLeechDistanceSpectrum.two_le_norm_sub`
- 59: lemma `HasLeechDistanceSpectrum.norm_sq_eq_two_mul_of_lattice`
- 73: lemma `HasLeechDistanceSpectrum.norm_sq_eq_two_mul_of_lattice'`
- 87: lemma `HasLeechDistanceSpectrum.inner_lattice_eq_int`

### Dim24/Uniqueness/Rigidity/Classify/CenterInner.lean (59 ll · 1 public · ~0 hidden)
- 27: lemma `HasLeechDistanceSpectrum.inner_centerDiff_eq_int`

### Dim24/Uniqueness/Rigidity/Classify/Cosets.lean (156 ll · 6 public · ~0 hidden)
- 31: lemma `HasLeechDistanceSpectrum.center_sub_mem_dual₂`
- 49: def `centerDiffDual`
- 56: def `centerCoset`
- 62: lemma `centerCoset_vadd_eq`
- 84: def `orbitCoset`
- 101: theorem `orbitCoset_injective`

### Dim24/Uniqueness/Rigidity/Classify/Discriminant.lean (60 ll · 5 public · ~0 hidden)
- 34: abbrev `DualLattice`
- 39: def `latticeInDual`
- 43: abbrev `DiscriminantGroup`
- 48: lemma `mem_latticeInDual_iff`
- 53: lemma `mk_eq_mk_iff_sub_mem`

### Dim24/Uniqueness/Rigidity/Classify/DiscriminantNondegenerate.lean (106 ll · 2 public · ~0 hidden)
- 28: lemma `dualLattice_dualLattice_eq`
- 53: theorem `discPair_eq_zero_forall_iff`

### Dim24/Uniqueness/Rigidity/Classify/DiscriminantPairing.lean (196 ll · 4 public · ~2 hidden)
- 40: def `dualLatticePair`
- 74: lemma `dualLatticePair_apply`
- 82: def `discPair`
- 155: lemma `discPair_mk_mk`

### Dim24/Uniqueness/Rigidity/Classify/DualCovolume.lean (221 ll · 2 public · ~4 hidden)
- 195: theorem `relIndex_eq_card_discriminantGroup`
- 201: theorem `card_discriminantGroup_eq_covolume_sq`

### Dim24/Uniqueness/Rigidity/Classify/DualLatticeFinite.lean (150 ll · 4 public · ~0 hidden)
- 33: lemma `bilinFormOfRealInner_nondegenerate`
- 42: theorem `discreteTopology_dualLattice`
- 82: theorem `isZLattice_dualLattice`
- 117: theorem `finite_discriminantGroup_of_le_dual`

### Dim24/Uniqueness/Rigidity/Classify/IsotropicBound.lean (214 ll · 3 public · ~13 hidden)
- 58: instance `instFiniteSubgroup`
- 64: instance `instFintypeSubgroup`
- 176: theorem `card_isotropic_sq_le`

### Dim24/Uniqueness/Rigidity/Classify/CE/ContactSet.lean (186 ll · 2 public · ~3 hidden)
- 38: theorem `contactSet_eq_norm2_vectors_of_centers_eq_translate`
- 177: theorem `contactSet_isKissingConfiguration_of_separation_eq_two`

### Dim24/Uniqueness/Rigidity/Classify/CE/Defs.lean (66 ll · 4 public · ~0 hidden)
- 38: def `leechKissingVectors`
- 43: def `contactSet`
- 51: def `dualLatticeSet`
- 60: def `IsKissingConfiguration`

### Dim24/Uniqueness/Rigidity/Classify/CE/EqualityCase.lean (111 ll · 6 public · ~0 hidden)
- 43: def `CEPairwiseVanishing`
- 56: def `CEFourierVanishing`
- 67: def `CEEqualityCaseNormalized`
- 71: theorem `cePairwiseVanishing_of_optimality_normalized`
- 79: theorem `ceFourierVanishing_of_optimality_normalized`
- 102: theorem `ceEqualityCaseNormalized_of_optimality_normalized`

### Dim24/Uniqueness/Rigidity/Classify/CE/GlobalRigidity.lean (330 ll · 1 public · ~1 hidden)
- 258: theorem `isometric_leechPacking_of_CE`

### Dim24/Uniqueness/Rigidity/Classify/CE/LocalRigidity.lean (237 ll · 2 public · ~1 hidden)
- 46: theorem `centers_eq_translate_of_fullRankLattice_of_CE`
- 222: theorem `contactSet_is_leech_kissing_of_CE`

### Dim24/Uniqueness/Rigidity/Classify/CE/Rigidity.lean (129 ll · 2 public · ~1 hidden)
- 31: theorem `leech_rigidity_normalized`
- 114: theorem `leech_unique_optimal_periodic`

### Dim24/Uniqueness/Rigidity/Classify/CE/Kissing/Normalize.lean (92 ll · 3 public · ~0 hidden)
- 36: def `normalizeKissing`
- 45: lemma `norm_normalize_eq_one_of_norm_eq_two`
- 55: lemma `inner_normalize_le_half_of_norm_eq_two_of_norm_sub_ge_two`

### Dim24/Uniqueness/Rigidity/Classify/EvenUnimodular/Discrete.lean (57 ll · 2 public · ~0 hidden)
- 25: theorem `discreteTopology_of_two_le_norm`
- 51: instance `instDiscreteTopology_of_even_rootless`

### Dim24/Uniqueness/Rigidity/Classify/EvenUnimodular/FiniteShells.lean (68 ll · 4 public · ~0 hidden)
- 26: theorem `finite_closedBall_inter`
- 34: theorem `finite_shell_norm_le`
- 42: theorem `finite_subtype_norm_le`
- 62: theorem `finite_subtype_norm_lt`

### Dim24/Uniqueness/Rigidity/Classify/EvenUnimodular/FundamentalDomain.lean (29 ll · 1 public · ~0 hidden)
- 21: theorem `hasAddFundamentalDomain_of_unimodular`

### Dim24/Uniqueness/Rigidity/Classify/EvenUnimodular/MinNorm.lean (40 ll · 1 public · ~0 hidden)
- 21: lemma `two_le_norm_of_evenNormSq_rootless`

### Dim24/Uniqueness/Rigidity/Classify/EvenUnimodular/ThetaAnalytic.lean (181 ll · 5 public · ~1 hidden)
- 39: def `thetaTerm`
- 44: def `thetaSeries`
- 79: lemma `norm_thetaTerm`
- 90: theorem `summable_thetaTerm`
- 148: theorem `thetaSeries_add_one_of_even`

### Dim24/Uniqueness/Rigidity/Classify/EvenUnimodular/ThetaSeries.lean (100 ll · 5 public · ~1 hidden)
- 34: def `thetaShell`
- 48: theorem `finite_thetaShell`
- 59: def `thetaCoeff`
- 64: theorem `thetaCoeff_zero`
- 79: theorem `thetaCoeff_one_eq_zero_of_rootless`

### Dim24/Uniqueness/Rigidity/Classify/EvenUnimodular/ThetaTransform.lean (320 ll · 1 public · ~7 hidden)
- 189: theorem `thetaSeries_transform_S`

### Dim24/Uniqueness/Rigidity/Classify/Niemeier/DualSelf.lean (63 ll · 2 public · ~0 hidden)
- 26: theorem `le_dualLattice_of_integral`
- 38: theorem `dualLattice_eq_of_integral_unimodular`

### Dim24/Uniqueness/Rigidity/Classify/Niemeier/IsZLatticeOfUnimodular.lean (77 ll · 5 public · ~0 hidden)
- 41: abbrev `spanR`
- 45: lemma `subset_spanR`
- 52: lemma `countable_of_discrete`
- 60: lemma `orthogonal_ne_bot_of_spanR_ne_top`
- 66: lemma `volume_univ_orthogonal_eq_top`

### Dim24/Uniqueness/Rigidity/Classify/Niemeier/LatticeInSpan.lean (104 ll · 3 public · ~0 hidden)
- 32: def `latticeInSpanR`
- 42: instance `instDiscreteTopology_latticeInSpanR`
- 62: instance `instIsZLattice_latticeInSpanR`

### Dim24/Uniqueness/Rigidity/Classify/Niemeier/Setup.lean (50 ll · 4 public · ~0 hidden)
- 23: structure `EvenUnimodularRootlessLattice`
- 38: instance `instDiscreteTopology`
- 42: theorem `hasAddFundamentalDomain`
- 47: theorem `integral`

### Dim24/Uniqueness/Rigidity/Classify/Niemeier/ThetaUpperHalfPlane.lean (73 ll · 4 public · ~0 hidden)
- 35: theorem `thetaSeries_transform_S_of_even_unimodular`
- 49: def `thetaSeriesUHP`
- 53: theorem `thetaSeriesUHP_vadd_one`
- 62: theorem `thetaSeriesUHP_mk_inv_neg`

### Dim24/Uniqueness/Rigidity/Classify/Niemeier/FullRank/InfiniteVolume.lean (282 ll · 1 public · ~11 hidden)
- 260: theorem `volume_eq_top_of_isAddFundamentalDomain_of_spanR_ne_top`

### Dim24/Uniqueness/Rigidity/Classify/Niemeier/FullRank/OrthogonalDecomp.lean (62 ll · 5 public · ~0 hidden)
- 34: abbrev `W`
- 36: abbrev `K`
- 39: lemma `mem_W_of_mem_L`
- 45: lemma `isCompl_W_K`
- 51: def `decomp`

### Dim24/Uniqueness/Rigidity/Classify/Niemeier/FullRank/UnimodularIsZLattice.lean (66 ll · 2 public · ~0 hidden)
- 33: theorem `spanR_eq_top_of_unimodular_work`
- 58: theorem `isZLattice_of_unimodular_work`

### Dim24/Uniqueness/Rigidity/Classify/Niemeier/RootlessCase/ExtremalCoeffTwo.lean (135 ll · 2 public · ~9 hidden)
- 56: lemma `E4_sq_q_exp_one`
- 103: lemma `extremal_weight12_q_exp_two`

### Dim24/Uniqueness/Rigidity/Classify/Niemeier/RootlessCase/LeechMinShellSpan.lean (296 ll · 2 public · ~9 hidden)
- 110: lemma `leechGeneratorRows_mem_minShell_of_ne_zero`
- 250: theorem `spanZ_minShell_eq_leechLattice`

### Dim24/Uniqueness/Rigidity/Classify/Niemeier/RootlessCase/MinShell.lean (272 ll · 5 public · ~11 hidden)
- 40: lemma `add_eq_zero_of_normSq_eq_four_of_inner_eq_neg_four`
- 55: theorem `thetaCoeff_two_eq_196560_of_even_unimodular_rootless`
- 72: def `minShell`
- 87: theorem `minShell_ncard_eq_196560_of_even_unimodular_rootless`
- 121: theorem `norm_eq_two_of_mem_minShell`

### Dim24/Uniqueness/Rigidity/Classify/Niemeier/RootlessCase/QExpansionCoeffTwo.lean (224 ll · 1 public · ~2 hidden)
- 59: lemma `qExpansion_coeff_two_thetaSeries_eq_thetaCoeff`

### Dim24/Uniqueness/Rigidity/Classify/Niemeier/RootlessCase/ThetaEquality.lean (566 ll · 23 public · ~0 hidden)
- 48: lemma `one_mem_strictPeriods_Gamma1`
- 53: lemma `zero_lt_one_real`
- 56: lemma `im_add_I_pos`
- 59: lemma `norm_qParam_add_I`
- 65: lemma `norm_thetaTerm_add_I`
- 70: lemma `continuous_qParam_add_I`
- 76: lemma `qParam_ne_zero_add_I`
- 82: lemma `continuous_thetaTerm_add_I`
- 88: abbrev `qParamPowInvMulThetaTerm`
- 114: lemma `qParamPowInvMulThetaTerm_apply`
- 122: lemma `qParamPowInvMulThetaTerm_fun_eq_exp`
- 168: lemma `summable_norm_restrict_qParamPowInvMulThetaTerm`
- 211: lemma `intervalIntegral_tsum_intervalIntegral_qParamPowInvMulThetaTerm_eq`
- 221: lemma `intervalIntegral_cexp_two_pi_mul_I_int`
- 245: lemma `intervalIntegral_cexp_two_pi_mul_I_int_eq_zero_of_ne_zero`
- 251: lemma `exp_mul_add_I_split`
- 258: lemma `intervalIntegral_cexp_two_pi_mul_I_int_mul_add_I_eq_zero_of_ne_zero`
- 278: lemma `qExpansion_coeff_zero_thetaSeries`
- 359: lemma `qExpansion_coeff_one_thetaSeries_of_rootless`
- 461: lemma `qExpansion_coeff_one_smul_Delta`
- 470: lemma `c_eq_zero_of_smul_Delta_eq_of_qExpansion_coeff_one_eq_zero`
- 482: lemma `modularForm_eq_zero_of_qExpansion_coeff_zero_eq_zero_of_qExpansion_coeff_one_eq_zero`
- 510: theorem `thetaSeriesUHP_eq_leech_of_even_unimodular_rootless`

### Dim24/Uniqueness/Rigidity/Classify/Niemeier/RootlessCase/ThetaExtremal.lean (181 ll · 1 public · ~7 hidden)
- 94: theorem `qExpansion_coeff_two_thetaSeries_of_even_unimodular_rootless`

### Dim24/Uniqueness/Rigidity/Classify/Niemeier/RootlessCase/ThetaMF.lean (229 ll · 1 public · ~6 hidden)
- 152: theorem `thetaSeries_is_modularForm_weight12`

### Dim24/Uniqueness/Rigidity/Classify/Overlattice/Basic.lean (209 ll · 10 public · ~0 hidden)
- 43: def `preimageSubmodule`
- 49: lemma `latticeInDual_le_preimageSubmodule`
- 57: lemma `map_mkQ_preimageSubmodule`
- 73: def `centersSubgroup`
- 80: def `orbitToCentersSubgroup`
- 87: theorem `orbitToCentersSubgroup_injective`
- 97: def `centersOverlattice`
- 104: theorem `vadd_centersOverlattice_subset_centers_of_surjective`
- 158: lemma `lattice_le_centersOverlattice_of_lattice_le_dual`
- 175: lemma `centers_subset_vadd_centersOverlattice`

### Dim24/Uniqueness/Rigidity/Classify/Overlattice/CentersIsotropic.lean (92 ll · 2 public · ~0 hidden)
- 27: theorem `orbitCoset_discPair_eq_zero`
- 46: theorem `discPair_eq_zero_of_mem_centersSubgroup`

### Dim24/Uniqueness/Rigidity/Classify/Overlattice/IndexCovolume.lean (250 ll · 2 public · ~1 hidden)
- 29: lemma `isZLattice_of_le_of_isZLattice`
- 86: theorem `covolume_eq_one_of_covolume_eq_numReps_and_subgroup_card`


## Dim8/ — 112 files · 507 public · ~414 hidden

### Dim8/MainTheorem.lean (30 ll · 1 public · ~1 hidden)
- 27: theorem `MainTheorem`

### Dim8/ScaledMagic.lean (87 ll · 6 public · ~0 hidden)
- 35: lemma `sqrt2_ne_zero`
- 39: def `scaledMagic`
- 45: theorem `scaledMagic_zero`
- 49: theorem `fourier_scaledMagic_zero`
- 77: theorem `fourier_scaledMagic_zero_fun`
- 81: theorem `scaledMagic_ratio`

### Dim8/UpperBound.lean (76 ll · 1 public · ~3 hidden)
- 61: theorem `SpherePackingConstant_le_E8Packing_density`

### Dim8/E8/Basic.lean (462 ll · 17 public · ~0 hidden) [NON-MODULE: everything visible]
- 56: def `LinearMap.intCast`
- 62: def `Submodule.evenLatticeInt`
- 75: def `Submodule.evenLattice`
- 79: lemma `Submodule.coe_evenLattice`
- 97: lemma `Submodule.mem_evenLattice`
- 104: def `Submodule.E8`
- 236: def `E8Matrix`
- 247: lemma `E8Matrix_row_mem_E8`
- 273: theorem `E8Matrix_unimodular`
- 286: lemma `linearIndependent_E8Matrix`
- 290: lemma `span_E8Matrix_eq_top`
- 294: def `E8Basis`
- 299: lemma `E8Basis_apply`
- 304: lemma `of_basis_eq_matrix`
- 309: theorem `range_E8Matrix_row_subset`
- 407: theorem `span_E8Matrix`
- 447: theorem `E8_integral_self`

### Dim8/E8/Packing.lean (203 ll · 7 public · ~0 hidden) [NON-MODULE: everything visible]
- 27: lemma `E8_norm_eq_sqrt_even`
- 45: def `E8Lattice`
- 49: instance `instDiscreteE8Lattice`
- 86: instance `instIsZLatticeE8Lattice`
- 110: def `E8Packing`
- 156: lemma `E8Basis_volume`
- 179: theorem `E8Packing_density`

### Dim8/MagicFunction/a/Basic.lean (384 ll · 47 public · ~0 hidden) [NON-MODULE: everything visible]
- 43: def `Φ₁'`
- 49: def `Φ₂'`
- 54: def `Φ₃'`
- 60: def `Φ₄'`
- 65: def `Φ₅'`
- 71: def `Φ₆'`
- 81: def `Φ₁`
- 84: def `Φ₂`
- 87: def `Φ₃`
- 90: def `Φ₄`
- 93: def `Φ₅`
- 96: def `Φ₆`
- 103: lemma `Φ₁_def`
- 107: lemma `Φ₂_def`
- 111: lemma `Φ₃_def`
- 115: lemma `Φ₄_def`
- 119: lemma `Φ₅_def`
- 123: lemma `Φ₆_def`
- 136: def `I₁'`
- 141: def `I₂'`
- 146: def `I₃'`
- 151: def `I₄'`
- 156: def `I₅'`
- 161: def `I₆'`
- 166: def `a'`
- 174: def `I₁`
- 177: def `I₂`
- 180: def `I₃`
- 183: def `I₄`
- 186: def `I₅`
- 189: def `I₆`
- 192: def `a`
- 201: lemma `a_eq`
- 204: lemma `I₁_eq`
- 207: lemma `I₂_eq`
- 210: lemma `I₃_eq`
- 213: lemma `I₄_eq`
- 216: lemma `I₅_eq`
- 219: lemma `I₆_eq`
- 222: lemma `I₁'_eq`
- 249: lemma `I₁'_eq_Ioc`
- 256: lemma `I₂'_eq`
- 279: lemma `I₃'_eq`
- 306: lemma `I₄'_eq`
- 327: lemma `I₅'_eq`
- 349: lemma `I₅'_eq_Ioc`
- 355: lemma `I₆'_eq`

### Dim8/MagicFunction/a/SpecialValues.lean (1049 ll · 3 public · ~0 hidden) [NON-MODULE: everything visible]
- 82: theorem `φ₀_finite_difference`
- 305: lemma `φ₀''_add_one`
- 1042: theorem `a_zero`

### Dim8/MagicFunction/a/Eigenfunction/FourierPermutations.lean (69 ll · 1 public · ~3 hidden)
- 61: theorem `eig_a`

### Dim8/MagicFunction/a/Eigenfunction/PermI12ContourAux.lean (83 ll · 2 public · ~1 hidden)
- 56: lemma `diffContOnCl_ω_wedgeSet`
- 63: lemma `fderivWithin_ω_wedgeSet_symm`

### Dim8/MagicFunction/a/Eigenfunction/PermI12ContourMain.lean (55 ll · 1 public · ~0 hidden)
- 33: lemma `perm_I12_contour`

### Dim8/MagicFunction/a/Eigenfunction/PermI12Fourier.lean (310 ll · 4 public · ~0 hidden)
- 43: def `permI1Kernel`
- 51: def `permI2Kernel`
- 59: lemma `permI1Kernel_measurable`
- 177: lemma `permI2Kernel_measurable`

### Dim8/MagicFunction/a/Eigenfunction/PermI12FourierAux.lean (93 ll · 2 public · ~0 hidden)
- 39: lemma `integral_permI1Kernel_x`
- 66: lemma `integral_permI2Kernel_x`

### Dim8/MagicFunction/a/Eigenfunction/PermI12FourierIntegrableI1.lean (272 ll · 3 public · ~5 hidden)
- 48: lemma `integral_rexp_neg_pi_mul_sq_norm`
- 111: lemma `ae_integrable_permI2Kernel_slice`
- 260: lemma `integrable_perm_I₁_kernel`

### Dim8/MagicFunction/a/Eigenfunction/PermI12FourierIntegrableI2.lean (221 ll · 1 public · ~2 hidden)
- 210: lemma `integrable_perm_I₂_kernel`

### Dim8/MagicFunction/a/Eigenfunction/PermI12FourierMain.lean (209 ll · 2 public · ~0 hidden)
- 42: lemma `fourier_I₁_eq_curveIntegral`
- 129: lemma `fourier_I₂_eq_curveIntegral`

### Dim8/MagicFunction/a/Eigenfunction/PermI12Prelude.lean (269 ll · 7 public · ~11 hidden)
- 54: lemma `radial_inversion`
- 129: lemma `I₁'_eq_curveIntegral_segment`
- 149: lemma `I₂'_eq_curveIntegral_segment`
- 199: lemma `I₃'_add_I₄'_eq_curveIntegral_segments`
- 208: lemma `neg_one_div_im_pos`
- 219: def `Φ₁_fourier`
- 254: lemma `Φ₁_fourier_eq_deriv_mobiusInv_mul_Φ₃'`

### Dim8/MagicFunction/a/Eigenfunction/PermI12WedgeDomain.lean (191 ll · 1 public · ~0 hidden)
- 33: lemma `tendsto_Φ₃'_one_within_closure_wedgeSet`

### Dim8/MagicFunction/a/Eigenfunction/PermI5Integrability.lean (292 ll · 3 public · ~4 hidden)
- 39: lemma `zpow_neg_four_mul_pow_four`
- 264: lemma `integrable_perm_I₅_kernel`
- 279: lemma `integral_phase_gaussian`

### Dim8/MagicFunction/a/Eigenfunction/PermI5Kernel.lean (159 ll · 10 public · ~0 hidden) [NON-MODULE: everything visible]
- 57: lemma `continuousOn_I₅_g`
- 86: def `permI5Phase`
- 90: def `permI5Kernel`
- 96: lemma `aestronglyMeasurable_perm_I₅_kernel`
- 128: lemma `I₅_apply`
- 133: lemma `I₆_apply`
- 138: lemma `I₁_apply`
- 143: lemma `I₂_apply`
- 148: lemma `I₃_apply`
- 153: lemma `I₄_apply`

### Dim8/MagicFunction/a/Eigenfunction/PermI5Main.lean (255 ll · 1 public · ~0 hidden)
- 34: theorem `perm_I₅`

### Dim8/MagicFunction/a/Integrability/ComplexIntegrands.lean (220 ll · 15 public · ~0 hidden) [NON-MODULE: everything visible]
- 87: theorem `φ₀''_holo`
- 98: theorem `φ₂''_holo`
- 116: theorem `Φ₁'_holo`
- 132: theorem `Φ₁'_contDiffOn_ℂ`
- 141: theorem `Φ₃'_holo`
- 157: theorem `Φ₃'_contDiffOn_ℂ`
- 166: theorem `Φ₅'_holo`
- 181: theorem `Φ₅'_contDiffOn_ℂ`
- 186: theorem `Φ₆'_holo`
- 191: theorem `Φ₆'_contDiffOn_ℂ`
- 202: theorem `Φ₁'_contDiffOn`
- 208: theorem `Φ₃'_contDiffOn`
- 211: theorem `Φ₄'_contDiffOn`
- 214: theorem `Φ₅'_contDiffOn`
- 217: theorem `Φ₆'_contDiffOn`

### Dim8/MagicFunction/a/Integrability/RealIntegrands.lean (148 ll · 12 public · ~0 hidden) [NON-MODULE: everything visible]
- 41: theorem `z₁'_contDiffOn`
- 49: theorem `z₂'_contDiffOn`
- 61: theorem `z₃'_contDiffOn`
- 69: theorem `z₄'_contDiffOn`
- 79: theorem `z₅'_contDiffOn`
- 86: theorem `z₆'_contDiffOn`
- 106: theorem `Φ₁_contDiffOn`
- 110: theorem `Φ₂_contDiffOn`
- 118: theorem `Φ₃_contDiffOn`
- 127: theorem `Φ₄_contDiffOn`
- 135: theorem `Φ₅_contDiffOn`
- 143: theorem `Φ₆_contDiffOn`

### Dim8/MagicFunction/a/IntegralEstimates/BoundingAux.lean (315 ll · 11 public · ~0 hidden)
- 38: lemma `norm_pow_mul_mul_le`
- 48: lemma `norm_setIntegral_Ioo01_le_of_norm_le_const`
- 60: lemma `iteratedDeriv_bound_of_iteratedDeriv_eq_integral_pow_mul`
- 94: lemma `integrable_pow_mul_of_ae_mem_Ioo01`
- 121: lemma `integrable_pow_mul_of_volume_restrict_Ioo01`
- 142: lemma `rexp_neg_pi_mul_le_rexp_pi_mul_rexp_neg_pi_mul_of_mem_ball`
- 155: lemma `ae_forall_mem_ball_norm_pow_mul_mul_le`
- 185: lemma `hasDerivAt_integral_gN_of_dominated_ball_one`
- 207: lemma `hasDerivAt_integral_pow_mul_of_uniform_bound_ball_one`
- 248: lemma `hasDerivAt_setIntegral_pow_mul_of_uniform_bound_ball_one`
- 271: lemma `iteratedDeriv_eq_setIntegral_pow_mul_of_uniform_bound_ball_one`

### Dim8/MagicFunction/a/IntegralEstimates/BoundingAuxIci.lean (41 ll · 1 public · ~0 hidden)
- 25: lemma `bound_integrableOn_Ici`

### Dim8/MagicFunction/a/IntegralEstimates/I1.lean (178 ll · 2 public · ~0 hidden) [NON-MODULE: everything visible]
- 51: def `g`
- 104: theorem `Complete_Change_of_Variables`

### Dim8/MagicFunction/a/IntegralEstimates/I2.lean (253 ll · 11 public · ~0 hidden) [NON-MODULE: everything visible]
- 48: def `g`
- 56: lemma `I₂'_eq_integral_g_Ioo`
- 90: lemma `im_parametrisation_lower`
- 105: lemma `g_norm_bound_uniform`
- 135: def `coeff`
- 139: lemma `continuous_coeff`
- 144: lemma `coeff_eq_sum`
- 149: def `gN`
- 153: lemma `coeff_norm_le`
- 178: lemma `exp_r_mul_coeff`
- 244: theorem `decay'`

### Dim8/MagicFunction/a/IntegralEstimates/I3.lean (107 ll · 4 public · ~0 hidden) [NON-MODULE: everything visible]
- 46: def `g`
- 57: lemma `inv_integrand_eq_integrand`
- 79: lemma `I₃'_bounding_aux_1`
- 98: lemma `Bound_integrableOn`

### Dim8/MagicFunction/a/IntegralEstimates/I4.lean (236 ll · 11 public · ~0 hidden) [NON-MODULE: everything visible]
- 48: def `g`
- 56: lemma `I₄'_eq_integral_g_Ioo`
- 87: lemma `im_parametrisation_lower`
- 97: lemma `g_norm_bound_uniform`
- 127: def `coeff`
- 131: lemma `continuous_coeff`
- 136: lemma `coeff_eq_sum`
- 141: def `gN`
- 145: lemma `coeff_norm_le`
- 174: lemma `exp_r_mul_coeff`
- 227: theorem `decay'`

### Dim8/MagicFunction/a/IntegralEstimates/I5.lean (79 ll · 2 public · ~0 hidden) [NON-MODULE: everything visible]
- 48: def `g`
- 68: theorem `Complete_Change_of_Variables`

### Dim8/MagicFunction/a/IntegralEstimates/I6.lean (407 ll · 4 public · ~0 hidden) [NON-MODULE: everything visible]
- 49: def `g`
- 54: lemma `I₆'_eq_integral_g_Ioo`
- 144: lemma `g_norm_bound_uniform`
- 396: theorem `decay'`

### Dim8/MagicFunction/a/IntegralEstimates/PowExpBounds.lean (88 ll · 3 public · ~0 hidden)
- 26: lemma `pow_mul_exp_neg_pi_bounded`
- 58: lemma `decay_of_bounding_uniform_norm`
- 78: lemma `decay_of_bounding_uniform_norm_iteratedDeriv`

### Dim8/MagicFunction/a/Schwartz/Basic.lean (582 ll · 22 public · ~0 hidden) [NON-MODULE: everything visible]
- 371: def `I₁'`
- 389: def `I₂'`
- 407: def `I₃'`
- 425: def `I₄'`
- 443: def `I₅'`
- 461: def `I₆'`
- 473: def `I₁`
- 477: def `I₂`
- 481: def `I₃`
- 485: def `I₄`
- 489: def `I₅`
- 493: def `I₆`
- 498: lemma `I₁'_apply_of_nonneg`
- 504: lemma `I₂'_apply_of_nonneg`
- 510: lemma `I₃'_apply_of_nonneg`
- 516: lemma `I₄'_apply_of_nonneg`
- 522: lemma `I₅'_apply_of_nonneg`
- 528: lemma `I₆'_apply_of_nonneg`
- 540: def `a'`
- 549: def `a`
- 553: theorem `a_eq_sum_integrals_RadialFunctions`
- 571: theorem `a_eq_sum_integrals_SchwartzIntegrals`

### Dim8/MagicFunction/a/Schwartz/DecayI1.lean (494 ll · 6 public · ~23 hidden)
- 48: def `Cφ`
- 52: lemma `Cφ_pos`
- 58: lemma `norm_φ₀''_le`
- 158: lemma `φ₀''_I_mul_continuousOn`
- 184: lemma `zpow_neg_four_continuousOn`
- 455: theorem `decay'`

### Dim8/MagicFunction/a/Schwartz/SmoothI1.lean (151 ll · 1 public · ~11 hidden)
- 144: theorem `I₁'_contDiff`

### Dim8/MagicFunction/a/Schwartz/SmoothI2.lean (134 ll · 1 public · ~12 hidden)
- 127: theorem `I₂'_contDiff`

### Dim8/MagicFunction/a/Schwartz/SmoothI4.lean (137 ll · 1 public · ~12 hidden)
- 130: theorem `I₄'_contDiff`

### Dim8/MagicFunction/a/Schwartz/SmoothI6.lean (288 ll · 1 public · ~13 hidden)
- 278: theorem `cutoffC_mul_I₆'_contDiff`

### Dim8/MagicFunction/b/Basic.lean (129 ll · 15 public · ~0 hidden) [NON-MODULE: everything visible]
- 38: def `J₁'`
- 47: def `J₂'`
- 56: def `J₃'`
- 65: def `J₄'`
- 74: def `J₅'`
- 83: def `J₆'`
- 92: def `b'`
- 100: def `J₁`
- 103: def `J₂`
- 106: def `J₃`
- 109: def `J₄`
- 112: def `J₅`
- 115: def `J₆`
- 118: def `b`
- 123: lemma `b_eq`

### Dim8/MagicFunction/b/Psi.lean (319 ll · 22 public · ~0 hidden) [NON-MODULE: everything visible]
- 43: def `h`
- 46: def `ψI`
- 49: def `ψT`
- 52: def `ψS`
- 57: def `ψI'`
- 62: def `ψS'`
- 67: def `ψT'`
- 89: lemma `slashS'`
- 113: lemma `slashST'`
- 127: lemma `ψI_eq`
- 162: lemma `ψT_eq`
- 181: lemma `ψS_eq'`
- 217: lemma `ψS_eq`
- 223: lemma `ψI_eq_add_ψT_ψS`
- 233: lemma `ψT_slash_T`
- 245: lemma `ψS_slash_S`
- 252: lemma `ψS_slash_ST`
- 258: lemma `ψS_slash_T`
- 270: lemma `ψT_slash_S`
- 302: lemma `ψI_slash_TS`
- 307: lemma `ψS_slash_STS`
- 313: lemma `ψS_slash_TSTS`

### Dim8/MagicFunction/b/PsiBounds.lean (178 ll · 6 public · ~1 hidden)
- 27: lemma `ψS_apply_eq_factor`
- 53: lemma `continuous_ψS`
- 64: lemma `continuous_ψT`
- 75: lemma `continuous_ψI`
- 96: theorem `tendsto_ψS_atImInfty`
- 148: lemma `exists_bound_norm_ψS_resToImagAxis_Ici_one`

### Dim8/MagicFunction/b/PsiParamRelations.lean (86 ll · 2 public · ~5 hidden)
- 54: lemma `ψT'_z₁'_eq_ψI'_z₅'`
- 72: lemma `ψT'_z₃'_eq_ψI'_z₅'`

### Dim8/MagicFunction/b/SpecialValues.lean (477 ll · 1 public · ~0 hidden) [NON-MODULE: everything visible]
- 474: theorem `b_zero`

### Dim8/MagicFunction/b/Eigenfunction/FourierPermutations.lean (96 ll · 1 public · ~2 hidden)
- 86: theorem `eig_b`

### Dim8/MagicFunction/b/Eigenfunction/GaussianFourier.lean (57 ll · 1 public · ~0 hidden)
- 27: lemma `J₆'_eq`

### Dim8/MagicFunction/b/Eigenfunction/PermJ12ContourDeformation.lean (66 ll · 1 public · ~0 hidden)
- 45: lemma `perm_J12_contour`

### Dim8/MagicFunction/b/Eigenfunction/PermJ12CurveIntegrals.lean (142 ll · 8 public · ~2 hidden)
- 63: lemma `J₃'_add_J₄'_eq_curveIntegral_segments`
- 76: lemma `integral_rexp_neg_pi_mul_sq_norm`
- 81: lemma `J₁'_eq_Ioc`
- 92: lemma `ψT'_z₁line_eq`
- 99: lemma `continuousOn_ψT'_z₁line`
- 110: lemma `J₂'_eq_Ioc`
- 119: lemma `continuous_ψT'_z₂line`
- 126: lemma `exists_bound_norm_ψT'_z₂'`

### Dim8/MagicFunction/b/Eigenfunction/PermJ12Defs.lean (116 ll · 4 public · ~0 hidden)
- 52: def `Ψ₁'`
- 57: def `Ψ₁_fourier`
- 61: lemma `ψT'_mobiusInv_eq_div`
- 106: lemma `Ψ₁_fourier_eq_neg_deriv_mul`

### Dim8/MagicFunction/b/Eigenfunction/PermJ12DiffContOnCl.lean (53 ll · 3 public · ~0 hidden)
- 28: lemma `diffContOnCl_Ψ₁'_wedgeSet`
- 36: lemma `diffContOnCl_ω_wedgeSet`
- 41: lemma `fderivWithin_ω_wedgeSet_symm`

### Dim8/MagicFunction/b/Eigenfunction/PermJ12FourierJ1.lean (173 ll · 1 public · ~3 hidden)
- 153: lemma `fourier_J₁_eq_curveIntegral`

### Dim8/MagicFunction/b/Eigenfunction/PermJ12FourierJ1Kernel.lean (192 ll · 5 public · ~3 hidden)
- 48: lemma `J₁'_eq_integral_z₁line`
- 63: def `permJ1Kernel`
- 71: lemma `phase_mul_J₁'_eq_integral_permJ1Kernel`
- 157: lemma `ae_integrable_permJ1Kernel_slice`
- 165: lemma `integrable_integral_norm_permJ1Kernel`

### Dim8/MagicFunction/b/Eigenfunction/PermJ12FourierJ2.lean (291 ll · 1 public · ~8 hidden)
- 271: lemma `fourier_J₂_eq_curveIntegral`

### Dim8/MagicFunction/b/Eigenfunction/PermJ12Regularity.lean (183 ll · 4 public · ~0 hidden)
- 49: lemma `differentiableOn_ψT_ofComplex`
- 96: lemma `differentiableOn_ψT'_upper`
- 103: lemma `differentiableOn_Ψ₁'_upper`
- 112: lemma `tendsto_Ψ₁'_one_within_closure_wedgeSet`

### Dim8/MagicFunction/b/Eigenfunction/PermJ5.lean (245 ll · 2 public · ~0 hidden)
- 31: theorem `perm_J₅`
- 228: theorem `perm_J₆`

### Dim8/MagicFunction/b/Eigenfunction/PermJ5Integrability.lean (287 ll · 3 public · ~4 hidden)
- 102: def `kernel`
- 126: lemma `zpow_neg_four_mul_pow_four`
- 168: lemma `integrable_kernel`

### Dim8/MagicFunction/b/Eigenfunction/Prelude.lean (180 ll · 8 public · ~0 hidden) [NON-MODULE: everything visible]
- 48: lemma `J₅_apply`
- 53: lemma `J₆_apply`
- 58: lemma `J₁_apply`
- 63: lemma `J₂_apply`
- 68: lemma `J₃_apply`
- 73: lemma `J₄_apply`
- 87: def `g`
- 170: theorem `Complete_Change_of_Variables`

### Dim8/MagicFunction/b/Schwartz/Basic.lean (270 ll · 22 public · ~0 hidden) [NON-MODULE: everything visible]
- 115: def `J₁'`
- 123: def `J₂'`
- 131: def `J₃'`
- 139: def `J₄'`
- 147: def `J₅'`
- 155: def `J₆'`
- 167: def `J₁`
- 171: def `J₂`
- 175: def `J₃`
- 179: def `J₄`
- 183: def `J₅`
- 187: def `J₆`
- 192: lemma `J₁'_apply_of_nonneg`
- 198: lemma `J₂'_apply_of_nonneg`
- 204: lemma `J₃'_apply_of_nonneg`
- 210: lemma `J₄'_apply_of_nonneg`
- 216: lemma `J₅'_apply_of_nonneg`
- 222: lemma `J₆'_apply_of_nonneg`
- 232: def `b'`
- 241: def `b`
- 245: theorem `b_eq_sum_integrals_RadialFunctions`
- 259: theorem `b_eq_sum_integrals_SchwartzIntegrals`

### Dim8/MagicFunction/b/Schwartz/BoundsAux.lean (73 ll · 3 public · ~0 hidden)
- 20: lemma `norm_cexp_ofReal_mul_coeff_of_coeff_re`
- 26: lemma `norm_integral_le_integral_bound_mul_const`
- 41: lemma `norm_gN_le_bound_mul_exp`

### Dim8/MagicFunction/b/Schwartz/SmoothJ1.lean (264 ll · 3 public · ~13 hidden)
- 75: lemma `ψT'_z₁'_eq`
- 165: theorem `contDiff_J₁'`
- 179: theorem `decay_J₁'`

### Dim8/MagicFunction/b/Schwartz/SmoothJ2.lean (59 ll · 2 public · ~0 hidden)
- 31: theorem `contDiff_J₂'`
- 45: theorem `decay_J₂'`

### Dim8/MagicFunction/b/Schwartz/SmoothJ24Common.lean (75 ll · 3 public · ~4 hidden)
- 23: def `coeff`
- 44: theorem `contDiff_of_eq_I0_mul`
- 59: theorem `decay_of_eq_I0_of_coeff_re_mul`

### Dim8/MagicFunction/b/Schwartz/SmoothJ3.lean (151 ll · 3 public · ~2 hidden)
- 41: lemma `ψT'_z₃'_eq_ψI'_z₅'`
- 103: theorem `contDiff_J₃'`
- 120: theorem `decay_J₃'`

### Dim8/MagicFunction/b/Schwartz/SmoothJ4.lean (65 ll · 2 public · ~0 hidden)
- 37: theorem `contDiff_J₄'`
- 51: theorem `decay_J₄'`

### Dim8/MagicFunction/b/Schwartz/SmoothJ5.lean (309 ll · 3 public · ~14 hidden)
- 96: lemma `ψI'_z₅'_eq`
- 181: theorem `contDiff_J₅'`
- 196: theorem `decay_J₅'`

### Dim8/MagicFunction/b/Schwartz/PsiExpBounds/Basic.lean (159 ll · 1 public · ~2 hidden)
- 99: lemma `exists_bound_norm_H₂_resToImagAxis_exp_Ici_one`

### Dim8/MagicFunction/b/Schwartz/PsiExpBounds/PsiSDecay.lean (348 ll · 1 public · ~0 hidden)
- 25: theorem `exists_bound_norm_ψS_resToImagAxis_exp_Ici_one`

### Dim8/MagicFunction/b/Schwartz/SmoothJ6/Bounds.lean (312 ll · 2 public · ~17 hidden)
- 154: theorem `contDiffOn_J₆'_Ioi_neg1`
- 180: theorem `decay_J₆'`

### Dim8/MagicFunction/g/Basic.lean (51 ll · 4 public · ~0 hidden) [NON-MODULE: everything visible]
- 31: def `g`
- 34: theorem `g_zero`
- 39: theorem `fourier_g_zero`
- 47: theorem `g_zero_eq_fourier_g_zero`

### Dim8/MagicFunction/g/CohnElkies/Defs.lean (63 ll · 4 public · ~0 hidden)
- 34: def `gRadial`
- 38: theorem `g_apply_eq_gRadial_norm_sq`
- 47: def `A`
- 57: def `B`

### Dim8/MagicFunction/g/CohnElkies/DeltaBounds.lean (43 ll · 1 public · ~0 hidden)
- 24: lemma `exists_inv_Delta_bound_exp`

### Dim8/MagicFunction/g/CohnElkies/ImagAxisReal.lean (80 ll · 3 public · ~4 hidden)
- 47: lemma `φ₀''_imag_axis_im`
- 53: lemma `φ₀''_imag_axis_div_im`
- 76: lemma `ψI'_imag_axis_im`

### Dim8/MagicFunction/g/CohnElkies/IneqA.lean (35 ll · 1 public · ~0 hidden)
- 23: theorem `A_neg`

### Dim8/MagicFunction/g/CohnElkies/IneqB.lean (35 ll · 1 public · ~0 hidden)
- 23: theorem `B_pos`

### Dim8/MagicFunction/g/CohnElkies/IneqCommon.lean (238 ll · 7 public · ~1 hidden)
- 32: abbrev `c`
- 35: lemma `ψS_eq_neg_half_mul_G_div_Delta`
- 45: lemma `phi0''_re_I_div`
- 74: lemma `ψS_resToImagAxis_re`
- 94: lemma `ψI'_re_mul_I`
- 127: lemma `A_eq_neg_mul_FG_div_Delta`
- 182: lemma `B_eq_neg_mul_FG_div_Delta`

### Dim8/MagicFunction/g/CohnElkies/IntegralA.lean (196 ll · 1 public · ~1 hidden)
- 31: theorem `gRadial_eq_integral_A`

### Dim8/MagicFunction/g/CohnElkies/IntegralB.lean (846 ll · 1 public · ~7 hidden)
- 602: theorem `fourier_g_eq_integral_B`

### Dim8/MagicFunction/g/CohnElkies/IntegralPieces.lean (59 ll · 2 public · ~0 hidden)
- 30: lemma `two_sub_exp_pi_mul_I_sub_exp_neg_pi_mul_I`
- 46: lemma `two_sub_two_cos_eq_four_sin_sq`

### Dim8/MagicFunction/g/CohnElkies/IntegralReductions.lean (75 ll · 2 public · ~2 hidden)
- 59: lemma `a'_eq_realIntegrals_a'`
- 70: lemma `b'_eq_realIntegrals_b'`

### Dim8/MagicFunction/g/CohnElkies/LaplaceLemmas.lean (74 ll · 3 public · ~3 hidden)
- 42: lemma `integral_exp_neg_pi_mul_Ioi`
- 47: lemma `integral_mul_exp_neg_pi_mul_Ioi`
- 53: lemma `integral_exp_two_pi_mul_exp_neg_pi_mul_Ioi`

### Dim8/MagicFunction/g/CohnElkies/PureImaginary.lean (344 ll · 2 public · ~5 hidden)
- 321: theorem `a_pureImag`
- 333: theorem `b_pureImag`

### Dim8/MagicFunction/g/CohnElkies/RealValued.lean (54 ll · 2 public · ~1 hidden)
- 34: theorem `g_real`
- 42: theorem `g_real_fourier`

### Dim8/MagicFunction/g/CohnElkies/ScaledMagic.lean (114 ll · 4 public · ~3 hidden)
- 38: theorem `scaledMagic_real'`
- 63: theorem `scaledMagic_real_fourier'`
- 79: theorem `scaledMagic_cohnElkies₁'`
- 98: theorem `scaledMagic_cohnElkies₂'`

### Dim8/MagicFunction/g/CohnElkies/SignConditions.lean (133 ll · 2 public · ~3 hidden)
- 86: theorem `g_nonpos_of_norm_sq_ge_two`
- 90: theorem `fourier_g_nonneg`

### Dim8/MagicFunction/g/CohnElkies/TheoremG1.lean (40 ll · 2 public · ~0 hidden)
- 28: theorem `g_cohnElkies₁`
- 37: theorem `g_cohnElkies₂`

### Dim8/MagicFunction/g/CohnElkies/AnotherIntegral/Common.lean (131 ll · 1 public · ~0 hidden)
- 29: lemma `differentiableAt_intervalIntegral_mul_exp`

### Dim8/MagicFunction/g/CohnElkies/AnotherIntegral/ContinuationCommon.lean (47 ll · 1 public · ~0 hidden)
- 27: lemma `frequently_eq_near_three`

### Dim8/MagicFunction/g/CohnElkies/AnotherIntegral/A/APrimeExtension.lean (936 ll · 3 public · ~75 hidden)
- 82: def `aPrimeC`
- 106: lemma `aPrimeC_ofReal`
- 927: lemma `aPrimeC_analyticOnNhd`

### Dim8/MagicFunction/g/CohnElkies/AnotherIntegral/A/Continuation.lean (247 ll · 1 public · ~3 hidden)
- 149: theorem `aRadial_eq_another_integral_analytic_continuation_of_gt2`

### Dim8/MagicFunction/g/CohnElkies/AnotherIntegral/A/Core.lean (41 ll · 2 public · ~0 hidden)
- 28: def `aAnotherIntegrand`
- 36: def `aAnotherIntegral`

### Dim8/MagicFunction/g/CohnElkies/AnotherIntegral/A/IntegralLemmas.lean (146 ll · 7 public · ~0 hidden)
- 35: lemma `integral_add_add`
- 46: lemma `integral_exp_neg_pi_mul_Ioi_complex`
- 60: lemma `integral_mul_exp_neg_pi_mul_Ioi_complex`
- 80: lemma `integral_exp_two_pi_mul_exp_neg_pi_mul_Ioi_complex`
- 97: lemma `integrableOn_exp_neg_pi_mul_Ioi_complex`
- 111: lemma `integrableOn_mul_exp_neg_pi_mul_Ioi_complex`
- 129: lemma `integrableOn_exp_two_pi_mul_exp_neg_pi_mul_Ioi_complex`

### Dim8/MagicFunction/g/CohnElkies/AnotherIntegral/A/Parametric.lean (378 ll · 5 public · ~3 hidden)
- 53: def `aAnotherBase`
- 60: def `aAnotherIntegrandC`
- 64: def `aAnotherIntegralC`
- 83: lemma `aAnotherIntegralC_ofReal`
- 89: lemma `aAnotherIntegralC_analyticOnNhd`

### Dim8/MagicFunction/g/CohnElkies/AnotherIntegral/A/Representation.lean (388 ll · 1 public · ~4 hidden)
- 372: theorem `aRadial_eq_another_integral_main`

### Dim8/MagicFunction/g/CohnElkies/AnotherIntegral/A/Cancellation/ImagAxis.lean (597 ll · 13 public · ~16 hidden)
- 46: def `zI`
- 50: lemma `zI_im`
- 64: lemma `imag_I_div`
- 69: lemma `norm_ofReal_exp`
- 73: lemma `modular_S_smul_zI`
- 80: lemma `exp_neg_two_pi_lt_one`
- 84: lemma `q_le_q1`
- 92: lemma `norm_φ₀_imag_le`
- 225: lemma `exists_E4_sub_one_bound`
- 240: lemma `exists_E4_sub_one_sub_240q_bound`
- 265: lemma `exists_Delta_sub_q_bound`
- 281: lemma `exists_Delta_sub_q_sub_neg24_qsq_bound`
- 300: lemma `exists_E2E4_sub_E6_sub_720q_bound`

### Dim8/MagicFunction/g/CohnElkies/AnotherIntegral/A/Cancellation/Integrability.lean (864 ll · 1 public · ~6 hidden)
- 840: lemma `aAnotherIntegrand_integrable_of_pos`

### Dim8/MagicFunction/g/CohnElkies/AnotherIntegral/A/Cancellation/LargeImagApprox.lean (547 ll · 2 public · ~9 hidden)
- 42: lemma `exists_phi2'_sub_720_bound_ge`
- 352: lemma `exists_phi4'_sub_exp_sub_504_bound_ge`

### Dim8/MagicFunction/g/CohnElkies/AnotherIntegral/B/AnotherIntegral.lean (223 ll · 2 public · ~2 hidden)
- 42: def `bAnotherIntegrand`
- 209: theorem `bRadial_eq_another_integral_main`

### Dim8/MagicFunction/g/CohnElkies/AnotherIntegral/B/BPrimeExtension.lean (677 ll · 3 public · ~29 hidden)
- 84: def `bPrimeC`
- 88: lemma `bPrimeC_ofReal`
- 667: lemma `bPrimeC_analyticOnNhd`

### Dim8/MagicFunction/g/CohnElkies/AnotherIntegral/B/Cancellation.lean (356 ll · 3 public · ~4 hidden)
- 50: def `bAnotherBase`
- 183: lemma `bAnotherBase_integrable_exp`
- 238: lemma `bAnotherBase_integrable_mul_exp`

### Dim8/MagicFunction/g/CohnElkies/AnotherIntegral/B/Continuation.lean (188 ll · 1 public · ~4 hidden)
- 144: theorem `bRadial_eq_another_integral_analytic_continuation_of_gt2`

### Dim8/MagicFunction/g/CohnElkies/AnotherIntegral/B/Parametric.lean (229 ll · 5 public · ~0 hidden)
- 37: def `bAnotherIntegrandC`
- 41: def `bAnotherIntegralC`
- 50: lemma `bAnotherIntegrandC_ofReal`
- 55: lemma `bAnotherIntegralC_ofReal`
- 62: lemma `bAnotherIntegralC_analyticOnNhd`

### Dim8/MagicFunction/g/CohnElkies/AnotherIntegral/B/PsiICancellation.lean (628 ll · 2 public · ~7 hidden)
- 64: lemma `psiI'_mul_I_eq_resToImagAxis`
- 82: lemma `exists_bound_norm_psiI'_mul_I_sub_exp_add_const_Ici_one`

### Dim8/MagicFunction/g/CohnElkies/AnotherIntegral/B/ThetaAxis/HExpansions.lean (930 ll · 4 public · ~3 hidden)
- 77: lemma `exists_bound_norm_H2_resToImagAxis_sub_two_terms_Ici_one`
- 529: lemma `exists_bound_norm_H4_resToImagAxis_sub_two_terms_Ici_one`
- 705: lemma `exists_bound_norm_H3_add_H4_resToImagAxis_sub_two_sub_main_Ici_one`
- 740: lemma `exists_bound_norm_inv_H3_sq_sub_one_Ici_one`

### Dim8/MagicFunction/g/CohnElkies/AnotherIntegral/B/ThetaAxis/InvH2Sq.lean (739 ll · 1 public · ~7 hidden)
- 525: lemma `exists_bound_norm_inv_H2_sq_sub_exp_add_const_Ici_one`

### Dim8/MagicFunction/g/CohnElkies/AnotherIntegral/B/ThetaAxis/QExpansion.lean (600 ll · 8 public · ~6 hidden)
- 40: lemma `norm_exp_neg_pi_mul_le_one`
- 63: lemma `Theta3_eq_jacobiTheta`
- 96: lemma `exists_bound_norm_Theta2_resToImagAxis_Ici_one`
- 224: lemma `exists_bound_norm_Theta3_resToImagAxis_sub_one_Ici_one`
- 232: lemma `exists_bound_norm_Theta4_resToImagAxis_sub_one_Ici_one`
- 241: lemma `exists_bound_norm_Theta2_resToImagAxis_sub_two_terms_Ici_one`
- 400: lemma `exists_bound_norm_Theta3_resToImagAxis_sub_one_sub_two_exp_Ici_one`
- 488: lemma `exists_bound_norm_Theta4_resToImagAxis_sub_one_add_two_exp_Ici_one`

### Dim8/MagicFunction/g/CohnElkies/IntegralReps/ACDomain.lean (102 ll · 2 public · ~0 hidden)
- 31: def `ACDomain`
- 34: lemma `ACDomain_isPreconnected`

### Dim8/MagicFunction/g/CohnElkies/LaplaceA/Basic.lean (495 ll · 4 public · ~3 hidden)
- 40: lemma `exp_two_pi_mul_mul_exp_neg_pi_mul`
- 51: def `aLaplaceIntegrand`
- 76: lemma `integrableOn_sq_mul_exp_neg`
- 116: lemma `aLaplaceIntegral_convergent`

### Dim8/MagicFunction/g/CohnElkies/LaplaceA/FiniteDifference.lean (115 ll · 4 public · ~0 hidden)
- 25: lemma `Φ₁'_shift_left`
- 31: lemma `Φ₃'_shift_right`
- 38: lemma `Φ₅'_imag_axis_eq_neg_aLaplaceIntegrand`
- 59: lemma `Φ_finite_difference_imag_axis`

### Dim8/MagicFunction/g/CohnElkies/LaplaceA/LaplaceRepresentation.lean (141 ll · 1 public · ~0 hidden)
- 27: theorem `aRadial_eq_laplace_phi0_main`

### Dim8/MagicFunction/g/CohnElkies/LaplaceA/StripBounds.lean (786 ll · 7 public · ~6 hidden)
- 46: lemma `exists_phi2'_phi4'_bound_exp`
- 147: lemma `φ₀_S_transform_mul_sq`
- 252: lemma `integrableOn_Φ₅'_imag_axis`
- 294: lemma `norm_phi0S_mul_sq_le`
- 608: lemma `integrableOn_Φ₂'_imag_axis`
- 629: lemma `integrableOn_Φ₄'_imag_axis`
- 661: lemma `I₁'_add_I₃'_add_I₅'_eq_imag_axis`

### Dim8/MagicFunction/g/CohnElkies/LaplaceA/TailDeformation.lean (710 ll · 2 public · ~12 hidden)
- 32: lemma `integrableOn_Φ₅'_imag_axis_Ioi0`
- 654: lemma `I₂'_add_I₄'_add_I₆'_eq_imag_axis_tail`

### Dim8/MagicFunction/g/CohnElkies/LaplaceB/Basic.lean (422 ll · 3 public · ~1 hidden)
- 40: def `bLaplaceIntegrand`
- 72: lemma `exists_ψI_bound_exp`
- 148: lemma `bLaplaceIntegral_convergent`

### Dim8/MagicFunction/g/CohnElkies/LaplaceB/ContourIdentities.lean (190 ll · 14 public · ~2 hidden)
- 32: def `bContourWeight`
- 36: lemma `bContourWeight_add`
- 41: def `bContourIntegrandI`
- 45: def `bContourIntegrandT`
- 49: def `bContourIntegrandS`
- 53: lemma `bContourWeight_mul_I`
- 66: lemma `bContourIntegrandI_mul_I_eq_bLaplaceIntegrand`
- 71: lemma `bContourIntegrandT_mul_I`
- 77: lemma `ψT'_eq_ψI'_add_one`
- 85: lemma `ψT'_neg_one_add_I_mul`
- 91: lemma `ψT'_one_add_I_mul`
- 109: lemma `ψT'_I_mul`
- 170: lemma `differentiableOn_bContourIntegrandT`
- 184: lemma `continuousOn_bContourIntegrandT`

### Dim8/MagicFunction/g/CohnElkies/LaplaceB/LaplaceRepresentation.lean (922 ll · 1 public · ~1 hidden)
- 39: theorem `bRadial_eq_laplace_psiI_main`


## ForMathlib/ — 38 files · 118 public · ~13 hidden

### ForMathlib/AtImInfty.lean (17 ll · 2 public · ~0 hidden)
- 9: lemma `Filter.eventually_atImInfty`
- 15: lemma `Filter.tendsto_im_atImInfty`

### ForMathlib/BoundsOnIcc.lean (53 ll · 4 public · ~0 hidden)
- 24: lemma `exists_upper_bound_on_Icc`
- 34: lemma `exists_upper_bound_on_uIoc`
- 41: lemma `Continuous.exists_upper_bound_on_Icc`
- 48: lemma `exists_lower_bound_pos_on_Icc`

### ForMathlib/ComplexI.lean (15 ll · 0 public · ~0 hidden)

### ForMathlib/ContDiffOnByDeriv.lean (58 ll · 2 public · ~0 hidden)
- 32: lemma `contDiffOn_family_nat_of_hasDerivAt`
- 48: theorem `contDiffOn_family_infty_of_hasDerivAt`

### ForMathlib/Cusps.lean (41 ll · 3 public · ~0 hidden)
- 16: theorem `zero_at_cusps_of_zero_at_infty`
- 26: theorem `bounded_at_cusps_of_bounded_at_infty`
- 36: theorem `isBoundedAtImInfty_slash_of_slash_eq`

### ForMathlib/DerivHelpers.lean (101 ll · 11 public · ~0 hidden)
- 21: lemma `hasDerivAt_ofReal_mul_const`
- 26: lemma `hasDerivAt_cexp_ofReal_mul_const`
- 31: lemma `hasDerivAt_mul_cexp_ofReal_mul_const`
- 38: lemma `hasDerivAt_pow_mul_mul_cexp_ofReal_mul_const`
- 46: lemma `abs_le_abs_add_of_mem_ball`
- 53: lemma `norm_mul_pi_I_le_two_pi`
- 59: lemma `norm_neg_two_mul_le`
- 66: lemma `norm_cexp_ofReal_mul_le_exp_mul_of_norm_le`
- 77: lemma `norm_add₆_le`
- 87: lemma `mul_le_add₆_of_le_add₆`
- 97: lemma `nonneg_of_nonneg_le_mul`

### ForMathlib/ENNReal.lean (29 ll · 1 public · ~0 hidden)
- 16: theorem `ENNReal.div_div_div_cancel_left`

### ForMathlib/Encard.lean (108 ll · 7 public · ~6 hidden)
- 20: theorem `ENat.tsum_const`
- 39: theorem `ENat.tsum_set_const`
- 44: theorem `ENat.tsum_one`
- 48: theorem `ENat.tsum_set_one`
- 60: theorem `hasSum`
- 68: theorem `tsum_eq_iSup_sum`
- 104: theorem `Set.encard_iUnion_of_pairwiseDisjoint`

### ForMathlib/ExpBounds.lean (90 ll · 4 public · ~0 hidden)
- 16: lemma `exists_bound_pow_mul_exp_neg_mul`
- 43: lemma `exists_bound_pow_mul_exp_neg_mul_sqrt`
- 54: lemma `exp_neg_pi_div_mul_exp_neg_pi_mul_le`
- 84: lemma `exp_neg_mul_mul_le_exp_neg_mul_of_one_le`

### ForMathlib/ExpNormSqDiv.lean (34 ll · 1 public · ~0 hidden)
- 18: lemma `continuousOn_exp_norm_sq_div`

### ForMathlib/ExpPiIMulMulI.lean (51 ll · 4 public · ~0 hidden)
- 19: lemma `exp_pi_I_mul_mul_I_eq_real_exp`
- 33: lemma `norm_cexp_two_pi_I_mul`
- 38: lemma `norm_cexp_two_pi_I_mul_le_of_le_im`
- 43: lemma `norm_cexp_two_pi_I_mul_nat_mul_le_pow_of_le_im`

### ForMathlib/Fourier.lean (61 ll · 3 public · ~0 hidden) [NON-MODULE: everything visible]
- 27: def `HasFourierSeries`
- 35: def `Has2PiFourierSeries`
- 43: theorem `hasFourierSeries_iff_has2PiFourierSeries`

### ForMathlib/FourierLinearEquiv.lean (64 ll · 1 public · ~0 hidden)
- 26: theorem `fourier_comp_linearEquiv`

### ForMathlib/FourierPhase.lean (73 ll · 4 public · ~0 hidden)
- 37: lemma `norm_phase_eq_one`
- 42: lemma `norm_phase_mul`
- 51: lemma `aestronglyMeasurable_phase`
- 64: lemma `ae_norm_phase_le_one`

### ForMathlib/FunctionsBoundedAtInfty.lean (17 ll · 1 public · ~0 hidden)
- 12: theorem `isBoundedAtImInfty_neg_iff`

### ForMathlib/GaussianFourierCommon.lean (119 ll · 6 public · ~1 hidden)
- 23: lemma `norm_cexp_pi_mul_I_mul_sq`
- 30: lemma `integrable_gaussian_cexp_pi_mul_I_mul`
- 45: lemma `fourier_gaussian_pi_mul_I_mul_even`
- 85: lemma `integral_phase_gaussian_pi_mul_I_mul_even`
- 95: lemma `fourier_gaussian_norm_sq_div_even`
- 109: lemma `integral_phase_gaussian_even`

### ForMathlib/GaussianRexpIntegrable.lean (34 ll · 2 public · ~0 hidden)
- 22: lemma `integrable_gaussian_rexp_even`
- 30: lemma `integrable_gaussian_rexp`

### ForMathlib/GaussianRexpIntegral.lean (44 ll · 2 public · ~0 hidden)
- 23: lemma `integral_gaussian_rexp_even`
- 40: lemma `integral_gaussian_rexp`

### ForMathlib/IntegrablePowMulExp.lean (29 ll · 2 public · ~0 hidden)
- 17: lemma `integrableOn_pow_mul_exp_neg_mul_Ioi`
- 24: lemma `integrableOn_pow_mul_exp_neg_mul_Ici`

### ForMathlib/IntegralProd.lean (31 ll · 1 public · ~0 hidden)
- 23: lemma `aestronglyMeasurable_integral_norm_prod_right'`

### ForMathlib/IntervalIntegral.lean (29 ll · 2 public · ~0 hidden)
- 18: lemma `intervalIntegral_comp_one_sub_eq`
- 24: lemma `intervalIntegral_neg_one_mul_comp_one_sub_eq_neg`

### ForMathlib/InvPowSummability.lean (327 ll · 6 public · ~0 hidden) [NON-MODULE: everything visible]
- 36: def `Exists_Inv_Pow_Norm_Summable_Over_Set_Euclidean`
- 42: def `IsDecayingMap`
- 77: theorem `Summable_of_Inv_Pow_Summable'`
- 142: theorem `Summable_of_Inv_Pow_Summable`
- 169: theorem `Summable_of_Inv_Pow_Summable'`
- 262: theorem `Summable_Inverse_Powers_of_Finite_Orbits`

### ForMathlib/IteratedDeriv.lean (251 ll · 12 public · ~0 hidden)
- 26: lemma `iteratedDeriv_eq_of_hasDerivAt_succ`
- 37: lemma `differentiable_iteratedDeriv_of_hasDerivAt_succ`
- 45: theorem `contDiff_of_hasDerivAt_succ`
- 55: lemma `eqOn_iteratedDeriv_eq_of_deriv_eq`
- 74: lemma `iteratedDeriv_cexp_mul_const`
- 89: lemma `norm_iteratedFDeriv_cexp_mul_pi_I_le`
- 109: lemma `norm_iteratedFDeriv_smul_cexp_mul_pi_I_le`
- 139: lemma `iteratedFDeriv_add₆_apply'`
- 159: lemma `norm_iteratedFDeriv_add₆_le`
- 171: lemma `decay_iteratedFDeriv_add₆_of_decay`
- 192: lemma `contDiffOn_add₆_right_of_contDiff`
- 203: theorem `decay_iteratedFDeriv_mul_of_bound_left`

### ForMathlib/ScalarOneForm.lean (22 ll · 1 public · ~0 hidden)
- 15: def `scalarOneForm`

### ForMathlib/ScalarOneFormDiffContOnCl.lean (33 ll · 1 public · ~1 hidden)
- 27: lemma `diffContOnCl_scalarOneForm`

### ForMathlib/ScalarOneFormFDeriv.lean (48 ll · 2 public · ~0 hidden)
- 24: lemma `fderiv_scalarOneForm_symm`
- 39: lemma `fderivWithin_scalarOneForm_symm_of_isOpen`

### ForMathlib/SigmaBounds.lean (35 ll · 2 public · ~1 hidden)
- 28: lemma `sigma_three_le_pow_four`
- 32: lemma `sigma_five_le_pow_six`

### ForMathlib/SigmaSummability.lean (48 ll · 2 public · ~0 hidden)
- 20: lemma `summable_norm_sigma_shift_mul_exp`
- 28: lemma `summable_norm_mul_sigma_shift_mul_exp`

### ForMathlib/SlashActions.lean (42 ll · 0 public · ~0 hidden)

### ForMathlib/SpecificLimits.lean (53 ll · 2 public · ~0 hidden) [NON-MODULE: everything visible]
- 26: theorem `summable_real_norm_mul_geometric_of_norm_lt_one`
- 35: theorem `summable_pow_shift_mul_exp`

### ForMathlib/Tprod.lean (25 ll · 1 public · ~0 hidden) [NON-MODULE: everything visible]
- 22: lemma `tprod_le_of_nonneg_of_multipliable`

### ForMathlib/UpperHalfPlane.lean (32 ll · 2 public · ~0 hidden)
- 14: theorem `ModularGroup.coe_S_smul`
- 30: theorem `ModularGroup.coe_ST_smul`

### ForMathlib/VolumeOfBalls.lean (25 ll · 2 public · ~0 hidden)
- 17: theorem `EuclideanSpace.volume_ball_pos`
- 22: theorem `EuclideanSpace.volume_ball_lt_top`

### ForMathlib/ZLattice.lean (60 ll · 2 public · ~1 hidden)
- 29: theorem `ZSpan.floor_eq_zero`
- 50: def `basis_index_equiv`

### ForMathlib/CauchyGoursat/OpenRectangular.lean (285 ll · 1 public · ~0 hidden) [NON-MODULE: everything visible]
- 218: theorem `rect_deform_of_tendsto_top`

### ForMathlib/RadialSchwartz/Cutoff.lean (96 ll · 5 public · ~0 hidden)
- 29: def `cutoff`
- 46: lemma `cutoff_contDiff`
- 51: def `cutoffC`
- 68: lemma `cutoffC_contDiff`
- 82: lemma `contDiff_cutoffC_mul_of_contDiffOn_Ioi_neg1`

### ForMathlib/RadialSchwartz/Multidimensional.lean (53 ll · 4 public · ~0 hidden) [NON-MODULE: everything visible]
- 27: lemma `hasFDerivAt_norm_sq`
- 31: lemma `differentiableAt_norm_sq`
- 35: lemma `differentiable_norm_sq`
- 42: def `schwartzMap_multidimensional_of_schwartzMap_real`

### ForMathlib/RadialSchwartz/OneSided.lean (169 ll · 10 public · ~3 hidden)
- 44: theorem `cutoffC_mul_decay_of_nonneg_of_contDiff`
- 81: theorem `cutoffC_mul_decay_of_nonneg`
- 97: def `fCut`
- 100: lemma `fCut_contDiff`
- 105: lemma `fCut_decay`
- 113: def `fCutSchwartz`
- 122: def `schwartzMap_norm_sq_of_contDiff_decay_nonneg`
- 130: theorem `schwartzMap_norm_sq_of_contDiff_decay_nonneg_apply`
- 142: def `schwartzMap_norm_sq_of_cutoffMul_contDiff_decay_nonneg`
- 154: theorem `schwartzMap_norm_sq_of_cutoffMul_contDiff_decay_nonneg_apply`


## Integration/ — 9 files · 54 public · ~4 hidden

### Integration/DifferentiationUnderIntegral.lean (304 ll · 11 public · ~3 hidden)
- 33: def `g`
- 36: def `gN`
- 40: lemma `continuousOn_g_Ioo`
- 51: lemma `continuousOn_gN_Ioo`
- 99: lemma `ae_bound_gN_succ_Ioo`
- 125: lemma `integrable_gN_Ioo`
- 151: lemma `hasDerivAt_integral_gN_Ioo`
- 205: theorem `contDiff_integral_g_Ioo`
- 221: theorem `contDiff_of_eq_integral_g_Ioo`
- 234: lemma `hasDerivAt_integral_gN`
- 280: lemma `hasDerivAt_integral_gN_of_continuous`

### Integration/EndpointIntegrability.lean (69 ll · 1 public · ~0 hidden)
- 31: lemma `integrableOn_one_div_sq_mul_exp_neg_div`

### Integration/FubiniIoc01.lean (50 ll · 2 public · ~0 hidden)
- 23: lemma `integral_integral_swap_muIoc01`
- 39: lemma `integral_integral_swap_Ioc01`

### Integration/InvChangeOfVariables.lean (93 ll · 6 public · ~0 hidden)
- 36: lemma `cexp_neg_pi_mul_div_one_div`
- 45: lemma `one_div_pow_two_mul_one_div_zpow`
- 53: lemma `Ici_one_eq_image_inv_Ioc`
- 65: lemma `integral_Ici_one_eq_integral_image_inv`
- 70: lemma `integral_image_inv_eq_integral_abs_deriv_smul`
- 84: lemma `integral_Ici_one_eq_integral_abs_deriv_smul`

### Integration/J6Integrable.lean (87 ll · 2 public · ~0 hidden)
- 19: def `gN_J6_integrand`
- 25: lemma `integrable_gN_J6`

### Integration/Measure.lean (138 ll · 12 public · ~0 hidden)
- 25: def `μIoc01`
- 37: def `μIoo01`
- 51: def `μIciOne`
- 59: def `μIoi0`
- 69: lemma `ae_mem_Ioo01_muIoo01`
- 73: lemma `integrable_const_mul_pow_muIoo01`
- 89: lemma `integral_nonneg_const_mul_pow_muIoo01`
- 104: lemma `integral_restrict_Ioc01_eq_intervalIntegral`
- 109: lemma `prod_restrict_Ioc01_eq_restrict`
- 117: lemma `prod_muIoc01_eq_restrict`
- 122: lemma `integral_dir_mul_restrict_Ioc01_eq_curveIntegral_segment`
- 131: lemma `integral_dir_mul_muIoc01_eq_curveIntegral_segment`

### Integration/SmoothIntegralCommon.lean (191 ll · 8 public · ~1 hidden)
- 29: def `I`
- 45: lemma `iteratedDeriv_eq_I`
- 62: theorem `contDiff_integral`
- 75: theorem `contDiff_of_eq_I0`
- 87: lemma `norm_cexp_ofReal_mul_coeff_eq`
- 93: theorem `decay_integral`
- 163: theorem `decay_integral_of_coeff_re`
- 177: theorem `decay_of_eq_I0_of_coeff_re`

### Integration/SmoothIntegralIciOne.lean (153 ll · 6 public · ~0 hidden)
- 31: def `coeff`
- 34: def `g`
- 38: def `gN`
- 42: lemma `coeff_norm`
- 47: lemma `g_norm_bound`
- 52: lemma `hasDerivAt_integral_gN`

### Integration/UpperHalfPlaneComp.lean (66 ll · 6 public · ~0 hidden)
- 20: lemma `im_neg_one_div_ofReal_add_I`
- 25: lemma `im_neg_one_div_neg_ofReal_add_I`
- 30: lemma `one_half_lt_one_div_sq_add_one_of_mem_Ioo01`
- 40: lemma `im_neg_one_div_pos_of_im_pos`
- 52: lemma `continuous_comp_upperHalfPlane_mk`
- 60: lemma `exists_bound_norm_uIoc_zero_one_of_continuous`


## MagicFunction/ — 5 files · 61 public · ~3 hidden

### MagicFunction/IntegralParametrisations.lean (267 ll · 38 public · ~0 hidden) [NON-MODULE: everything visible]
- 36: def `z₁`
- 42: def `z₁'`
- 45: def `z₂`
- 51: def `z₂'`
- 54: def `z₃`
- 60: def `z₃'`
- 63: def `z₄`
- 69: def `z₄'`
- 72: def `z₅`
- 78: def `z₅'`
- 81: def `z₆`
- 87: def `z₆'`
- 90: lemma `im_z₂'_pos_all`
- 94: lemma `im_z₄'_pos_all`
- 98: lemma `im_z₂'_eq_one`
- 102: lemma `im_z₄'_eq_one`
- 106: lemma `norm_z₅'_le_one`
- 114: lemma `norm_z₁'_le_two`
- 132: lemma `norm_z₂'_le_two`
- 152: lemma `norm_z₄'_le_two`
- 183: lemma `z₁'_mapsto`
- 188: lemma `im_z₁'_pos`
- 192: lemma `z₂'_mapsto`
- 197: lemma `im_z₂'_pos`
- 201: lemma `z₃'_mapsto`
- 206: lemma `im_z₃'_pos`
- 210: lemma `z₄'_mapsto`
- 215: lemma `im_z₄'_pos`
- 219: lemma `z₅'_mapsto`
- 224: lemma `im_z₅'_pos`
- 228: lemma `z₆'_mapsto`
- 238: lemma `z₁'_eq_of_mem`
- 242: lemma `z₂'_eq_of_mem`
- 246: lemma `z₃'_eq_of_mem`
- 250: lemma `z₄'_eq_of_mem`
- 254: lemma `z₅'_eq_of_mem`
- 258: lemma `z₆'_eq_of_mem`
- 262: lemma `z₃'_eq_z₅'_add_one`

### MagicFunction/IntegralParametrisationsContinuity.lean (93 ll · 11 public · ~1 hidden)
- 24: lemma `continuous_z₁`
- 28: lemma `continuous_z₁'`
- 33: lemma `pi_I_mul_z₁'_eq_of_mem`
- 55: lemma `continuous_z₂`
- 59: lemma `continuous_z₂'`
- 64: lemma `continuous_z₃`
- 68: lemma `continuous_z₃'`
- 73: lemma `continuous_z₄`
- 78: lemma `continuous_z₄'`
- 83: lemma `continuous_z₅`
- 87: lemma `continuous_z₅'`

### MagicFunction/PolyFourierCoeffBound.lean (903 ll · 6 public · ~0 hidden) [NON-MODULE: everything visible]
- 45: def `fouterm`
- 57: def `DivDiscBound`
- 334: theorem `DivDiscBoundOfPolyFourierCoeff`
- 389: theorem `DivDiscBound_pos`
- 850: theorem `norm_φ₀_le`
- 876: lemma `norm_φ₀''_le_mul_exp_neg_pi_of_one_half_lt_im`

### MagicFunction/PsiTPrimeZ1.lean (130 ll · 5 public · ~2 hidden)
- 25: lemma `continuousOn_ψT'_Ioc_of`
- 46: lemma `continuousOn_ψT'_z₁'_of`
- 56: lemma `exists_bound_norm_ψT'_z₁'_of`
- 102: lemma `norm_modular_rewrite_Ioc_bound`
- 120: lemma `norm_modular_rewrite_Ioc_exp_bound`

### MagicFunction/PsiTPrimeZ1Integrability.lean (115 ll · 1 public · ~0 hidden)
- 31: lemma `integrable_norm_ψT'_z₁line_mul_one_div_pow_add_two`


## ModularForms/ — 48 files · 442 public · ~429 hidden

### ModularForms/BigO.lean (37 ll · 4 public · ~0 hidden)
- 16: lemma `linear_bigO`
- 22: lemma `linear_bigO_pow`
- 28: lemma `linear_bigO_nat`
- 34: lemma `linear_bigO'`

### ModularForms/CLogArgLemmas.lean (91 ll · 2 public · ~7 hidden)
- 82: lemma `clog_pow2`
- 87: lemma `log_summable_pow`

### ModularForms/CSqrt.lean (65 ll · 5 public · ~1 hidden)
- 22: def `csqrt`
- 29: lemma `csqrt_deriv`
- 46: lemma `csqrt_differentiableAt`
- 52: lemma `csqrt_pow_24`
- 62: lemma `csqrt_I`

### ModularForms/Cauchylems.lean (278 ll · 16 public · ~5 hidden)
- 26: lemma `zeta_two_eqn`
- 38: lemma `cc`
- 77: lemma `sum_Icc_eq_sum_Ico_succ`
- 83: lemma `CauchySeq_Icc_iff_CauchySeq_Ico`
- 114: theorem `extracted_2`
- 120: theorem `extracted_2_δ`
- 127: theorem `telescope_aux`
- 136: theorem `tendstozero_inv_linear`
- 141: theorem `tendstozero_inv_linear_neg`
- 147: theorem `extracted_3`
- 163: theorem `extracted_4`
- 175: lemma `CauchySeq.congr`
- 179: lemma `cauchy_seq_mul_const`
- 197: lemma `t8`
- 245: theorem `G2_c_tendsto`
- 271: lemma `G2_cauchy`

### ModularForms/CuspFormIsoModforms.lean (85 ll · 2 public · ~6 hidden)
- 54: def `CuspForms_iso_Modforms`
- 78: lemma `IsCuspForm_weight_lt_eq_zero`

### ModularForms/Derivative.lean (1329 ll · 47 public · ~15 hidden)
- 36: def `D`
- 40: lemma `MDifferentiableAt_DifferentiableAt`
- 48: lemma `DifferentiableAt_MDifferentiableAt`
- 59: theorem `D_differentiable`
- 65: theorem `E₂_holo'`
- 79: theorem `D_add`
- 89: theorem `D_neg`
- 98: theorem `D_sub`
- 105: theorem `D_smul`
- 114: theorem `D_mul`
- 127: theorem `D_sq`
- 135: theorem `D_cube`
- 144: theorem `D_const`
- 167: theorem `D_qexp_term`
- 185: theorem `D_qexp_tsum`
- 256: theorem `D_qexp_tsum_pnat`
- 290: def `serre_D`
- 294: theorem `serre_D_add`
- 301: theorem `serre_D_sub`
- 308: theorem `serre_D_smul`
- 315: theorem `serre_D_mul`
- 322: theorem `serre_D_differentiable`
- 354: lemma `differentiableAt_denom`
- 360: lemma `differentiableAt_num`
- 367: lemma `deriv_moebius`
- 387: lemma `deriv_denom_zpow`
- 400: lemma `D_slash`
- 491: lemma `E₂_slash`
- 522: theorem `serre_D_slash_equivariant`
- 569: theorem `serre_D_slash_invariant`
- 588: theorem `deriv_resToImagAxis_eq`
- 609: theorem `hasDerivAt_re_resToImagAxis`
- 620: lemma `mul_re_of_im_eq_zero`
- 655: theorem `D_Delta_eq_E₂_mul_Delta`
- 704: theorem `antiSerreDerPos`
- 821: lemma `diffContOnCl_comp_ofComplex_of_mdifferentiable`
- 834: lemma `closedBall_center_subset_upperHalfPlane`
- 847: lemma `norm_D_le_of_sphere_bound`
- 885: lemma `D_isBoundedAtImInfty_of_bounded`
- 902: lemma `D_isZeroAtImInfty_of_bounded`
- 927: theorem `serre_D_isBoundedAtImInfty`
- 1047: theorem `ramanujan_E₂'`
- 1246: theorem `ramanujan_E₄'`
- 1266: theorem `ramanujan_E₆'`
- 1293: theorem `ramanujan_E₂`
- 1304: theorem `ramanujan_E₄`
- 1316: theorem `ramanujan_E₆`

### ModularForms/DimensionFormulas.lean (573 ll · 6 public · ~19 hidden)
- 37: lemma `Delta_E4_E6_eq`
- 86: theorem `Delta_E4_eqn`
- 104: lemma `Delta_apply_eq_one_div_1728_mul_E4_pow_three_sub_E6_sq`
- 116: lemma `Delta_q_exp_two`
- 342: lemma `ModularForm.dimension_level_one`
- 503: lemma `dim_gen_cong_levels`

### ModularForms/Eisenstein.lean (182 ll · 6 public · ~6 hidden)
- 32: def `A_E`
- 35: def `A_E_coeff`
- 39: def `A_E_term`
- 43: lemma `norm_A_E_coeff`
- 129: theorem `E₂_mul_E₄_sub_E₆`
- 163: lemma `A_E_eq_tsum`

### ModularForms/EisensteinBase.lean (990 ll · 40 public · ~28 hidden)
- 33: def `E₄`
- 37: def `E₆`
- 41: lemma `E4_eq`
- 44: lemma `E6_eq`
- 53: lemma `E₄_periodic`
- 57: lemma `E₆_periodic`
- 75: lemma `E₄_S_transform`
- 79: lemma `E₆_S_transform`
- 89: def `φ₀`
- 92: def `φ₂'`
- 95: def `φ₄'`
- 98: def `φ₀''`
- 101: def `φ₂''`
- 104: def `φ₄''`
- 300: lemma `sigma_bound`
- 393: lemma `Ek_q_exp_zero`
- 409: lemma `E4_q_exp`
- 423: lemma `E4_q_exp_zero`
- 465: lemma `E6_q_exp`
- 479: lemma `E6_q_exp_zero`
- 483: theorem `E4E6_coeff_zero_eq_zero`
- 526: def `Delta_E4_E6_aux`
- 570: lemma `tendstoLocallyUniformlyOn_prod_range_one_sub_pow`
- 621: lemma `Delta_q_one_term`
- 641: lemma `E4_q_exp_one`
- 645: lemma `E6_q_exp_one`
- 649: lemma `antidiagonal_one`
- 660: lemma `Ek_ne_zero`
- 665: lemma `E4_ne_zero`
- 669: lemma `E6_ne_zero`
- 673: lemma `modularForm_normalise`
- 718: lemma `riemannZeta_even_im_eq_zero`
- 789: theorem `E₄_imag_axis_real`
- 793: theorem `E₆_imag_axis_real`
- 797: theorem `E₂_imag_axis_real`
- 845: lemma `norm_exp_two_pi_I_le_exp_neg_two_pi`
- 852: lemma `norm_tsum_logDeriv_expo_le`
- 887: lemma `norm_tsum_logDeriv_expo_le_of_norm_le`
- 905: lemma `E₂_isBoundedAtImInfty`
- 985: theorem `tendsto_E₂_atImInfty`

### ModularForms/Eisensteinqexpansions.lean (330 ll · 3 public · ~17 hidden)
- 37: def `standardcongruencecondition`
- 40: def `E`
- 296: lemma `E_k_q_expansion`

### ModularForms/Equivs.lean (48 ll · 6 public · ~0 hidden)
- 22: def `negEquiv`
- 28: def `succEquiv`
- 35: def `swap`
- 39: lemma `swap_apply`
- 42: lemma `swap_involutive`
- 47: def `swap_equiv`

### ModularForms/Eta.lean (341 ll · 6 public · ~10 hidden)
- 32: def `η`
- 50: lemma `prod_tendstoUniformlyOn_tprod'`
- 64: lemma `eta_nonzero_on_UpperHalfPlane`
- 104: lemma `eta_DifferentiableAt_UpperHalfPlane`
- 117: lemma `eta_logDeriv`
- 324: lemma `eta_equality`

### ModularForms/IsCuspForm.lean (153 ll · 7 public · ~0 hidden)
- 36: def `ModForm_mk`
- 44: def `CuspForm_to_ModularForm`
- 55: def `CuspFormSubmodule`
- 60: def `CuspForm_iso_CuspFormSubmodule`
- 88: def `IsCuspForm`
- 92: def `IsCuspForm_to_CuspForm`
- 114: lemma `IsCuspForm_iff_coeffZero_eq_zero`

### ModularForms/IteratedDerivs.lean (108 ll · 5 public · ~1 hidden)
- 21: theorem `upper_ne_int`
- 26: theorem `aut_iter_deriv`
- 55: theorem `aut_contDiffOn`
- 66: theorem `iter_div_aut_add`
- 100: theorem `exp_iter_deriv_within`

### ModularForms/JacobiTheta.lean (1307 ll · 64 public · ~50 hidden)
- 45: def `Θ₂_term`
- 48: def `Θ₃_term`
- 50: def `Θ₄_term`
- 53: def `Θ₂`
- 55: def `Θ₃`
- 57: def `Θ₄`
- 59: def `H₂`
- 61: def `H₃`
- 63: def `H₄`
- 70: theorem `Θ₂_term_as_jacobiTheta₂_term`
- 76: theorem `Θ₂_as_jacobiTheta₂`
- 81: theorem `Θ₃_term_as_jacobiTheta₂_term`
- 86: theorem `Θ₃_as_jacobiTheta₂`
- 90: theorem `Θ₄_term_as_jacobiTheta₂_term`
- 96: theorem `Θ₄_as_jacobiTheta₂`
- 207: theorem `H₂_imag_axis_real`
- 216: theorem `H₂_imag_axis_pos`
- 244: theorem `H₄_imag_axis_real`
- 257: lemma `H₂_negI_action`
- 260: lemma `H₃_negI_action`
- 263: lemma `H₄_negI_action`
- 296: lemma `H₃_T_action`
- 312: lemma `H₄_T_action`
- 333: lemma `H₂_α_action`
- 337: lemma `H₃_α_action`
- 341: lemma `H₄_α_action`
- 346: lemma `H₂_S_action`
- 398: lemma `H₃_S_action`
- 418: lemma `H₄_S_action`
- 423: theorem `H₄_imag_axis_pos`
- 452: lemma `H₂_β_action`
- 460: lemma `H₃_β_action`
- 466: lemma `H₄_β_action`
- 473: def `H₂_SIF`
- 478: def `H₃_SIF`
- 483: def `H₄_SIF`
- 493: lemma `H₂_SIF_MDifferentiable`
- 518: lemma `mdifferentiable_H₂`
- 526: lemma `H₃_SIF_MDifferentiable`
- 534: lemma `mdifferentiable_H₃`
- 538: lemma `H₄_SIF_MDifferentiable`
- 546: lemma `mdifferentiable_H₄`
- 557: lemma `jacobiTheta₂_term_half_apply`
- 572: lemma `Complex.norm_exp_mul_I`
- 683: theorem `isBoundedAtImInfty_H_slash`
- 728: theorem `isBoundedAtImInfty_H₂_slash`
- 734: theorem `isBoundedAtImInfty_H₃_slash`
- 740: theorem `isBoundedAtImInfty_H₄_slash`
- 748: def `H₂_MF`
- 755: def `H₃_MF`
- 762: def `H₄_MF`
- 843: theorem `jacobiTheta₂_half_mul_apply_tendsto_atImInfty`
- 963: theorem `Θ₂_tendsto_atImInfty`
- 977: theorem `Θ₃_tendsto_atImInfty`
- 981: theorem `Θ₄_tendsto_atImInfty`
- 985: theorem `H₂_tendsto_atImInfty`
- 989: theorem `H₃_tendsto_atImInfty`
- 993: theorem `H₄_tendsto_atImInfty`
- 1044: theorem `jacobi_identity`
- 1130: lemma `Delta_eq_H₂_H₃_H₄`
- 1290: lemma `H₂_mul_H₃_mul_H₄_ne_zero`
- 1298: lemma `H₂_ne_zero`
- 1302: lemma `H₃_ne_zero`
- 1306: lemma `H₄_ne_zero`

### ModularForms/LimUnderLemmas.lean (49 ll · 5 public · ~0 hidden)
- 23: lemma `limUnder_add`
- 29: lemma `limUnder_mul_const`
- 35: lemma `limUnder_sub`
- 41: lemma `limUnder_congr_eventually`
- 47: lemma `tsum_limUnder_atTop`

### ModularForms/LogDerivLemmas.lean (60 ll · 2 public · ~4 hidden)
- 34: lemma `logDeriv_one_sub_exp_comp`
- 43: lemma `logDeriv_q_expo_summable`

### ModularForms/Lv1Lv2Identities.lean (238 ll · 6 public · ~20 hidden)
- 39: def `thetaE4`
- 107: lemma `tendsto_E₄_atImInfty`
- 116: theorem `E₄_eq_thetaE4`
- 133: def `thetaE6`
- 215: lemma `tendsto_E₆_atImInfty`
- 224: theorem `E₆_eq_thetaE6`

### ModularForms/MultipliableLemmas.lean (105 ll · 8 public · ~5 hidden)
- 30: theorem `term_ne_zero`
- 43: theorem `multipliable_lt_one`
- 51: lemma `MultipliableEtaProductExpansion`
- 61: lemma `MultipliableEtaProductExpansion_pnat`
- 68: lemma `tprod_ne_zero`
- 76: lemma `Multipliable_pow`
- 81: lemma `MultipliableDeltaProductExpansion_pnat`
- 87: lemma `tprod_pow`

### ModularForms/PhiTransform.lean (76 ll · 2 public · ~0 hidden) [NON-MODULE: everything visible]
- 32: theorem `φ₀_periodic`
- 39: theorem `φ₀_S_transform`

### ModularForms/PhiTransformLemmas.lean (65 ll · 6 public · ~1 hidden)
- 25: theorem `φ₂'_periodic`
- 29: theorem `φ₄'_periodic`
- 37: theorem `φ₂'_periodic_neg_one`
- 41: theorem `φ₄'_periodic_neg_one`
- 45: theorem `φ₀_periodic_neg_one`
- 49: theorem `φ₀_S_transform_mul_sq`

### ModularForms/QExpansion.lean (106 ll · 2 public · ~5 hidden)
- 65: lemma `tendsto_nat`
- 87: lemma `tendsto_int`

### ModularForms/ResToImagAxis.lean (371 ll · 21 public · ~4 hidden)
- 38: def `ResToImagAxis`
- 44: def `resToImagAxis`
- 57: lemma `continuousOn_resToImagAxis_Ioi_of`
- 72: lemma `continuousOn_resToImagAxis_Ici_one_of`
- 80: lemma `resToImagAxis_ne_zero_of_pos`
- 85: lemma `tendsto_resToImagAxis_atImInfty`
- 133: def `ResToImagAxis.Real`
- 139: def `ResToImagAxis.Pos`
- 146: def `ResToImagAxis.EventuallyPos`
- 152: theorem `ResToImagAxis.Differentiable`
- 169: theorem `ResToImagAxis.SlashActionS`
- 181: theorem `ResToImagAxis.Real.add`
- 187: theorem `ResToImagAxis.Real.mul`
- 193: theorem `ResToImagAxis.Real.smul`
- 199: theorem `ResToImagAxis.Real.neg`
- 204: theorem `ResToImagAxis.Real.sub`
- 209: theorem `ResToImagAxis.Pos.add`
- 214: theorem `ResToImagAxis.Pos.mul`
- 223: theorem `ResToImagAxis.Pos.smul`
- 297: lemma `isBigO_atImInfty_of_fourier_shift`
- 364: theorem `tendsto_rpow_mul_resToImagAxis_of_fourier_shift`

### ModularForms/SlashActionAuxil.lean (339 ll · 15 public · ~23 hidden)
- 33: def `negI`
- 36: def `α`
- 41: def `β`
- 46: theorem `α_eq_T_sq`
- 54: theorem `β_eq_negI_mul_S_mul_α_inv_mul_S`
- 63: theorem `ModularGroup.modular_negI_inv`
- 70: lemma `mul_slash_SL2_2_4`
- 86: theorem `modular_slash_negI_of_even`
- 92: theorem `modular_slash_S_apply`
- 98: theorem `modular_slash_T_apply`
- 110: theorem `SL2Z_generate`
- 245: theorem `Γ2_generate`
- 312: theorem `slashaction_generators_SL2Z`
- 320: theorem `slashaction_generators_GL2R`
- 331: theorem `slashaction_generators_Γ2`

### ModularForms/TSumDerivWithin.lean (254 ll · 8 public · ~7 hidden)
- 31: theorem `exp_upperHalfPlane_lt_one`
- 36: theorem `exp_upperHalfPlane_lt_one_nat`
- 46: lemma `exp_periodo`
- 60: lemma `upper_half_plane_isOpen`
- 64: theorem `hasDerivAt_tsum_fun_core`
- 84: theorem `derivWithin_tsum_fun'`
- 190: theorem `hasDerivAt_tsum_fun`
- 201: theorem `hasDerivWithinAt_tsum_fun`

### ModularForms/TendsToLemmas.lean (48 ll · 5 public · ~0 hidden)
- 24: lemma `int_tendsto_nat`
- 29: lemma `pnat_tendsto_nat`
- 35: lemma `nat_tendsto_pnat`
- 41: lemma `tendsto_of_tendsto_sub`
- 46: lemma `tendsto_one_sub_pow_atTop`

### ModularForms/ThetaDerivIdentities.lean (609 ll · 3 public · ~48 hidden)
- 591: theorem `serre_D_two_H₂`
- 595: theorem `serre_D_two_H₃`
- 600: theorem `serre_D_two_H₄`

### ModularForms/Delta/Basic.lean (134 ll · 13 public · ~1 hidden)
- 23: def `Δ`
- 27: lemma `DiscriminantProductFormula`
- 35: lemma `Delta_eq_eta_pow`
- 46: lemma `Δ_ne_zero`
- 50: lemma `Discriminant_T_invariant`
- 62: lemma `Discriminant_S_invariant`
- 74: def `Discriminant_SIF`
- 80: lemma `Δ_periodic`
- 84: lemma `Δ_S_transform`
- 98: instance `natPosSMul`
- 104: theorem `natPosSMul_apply`
- 108: def `pnat_smul_stable`
- 112: lemma `atImInfy_pnat_mono`

### ModularForms/Delta/ImagAxis.lean (467 ll · 13 public · ~7 hidden)
- 76: theorem `Delta_boundedfactor`
- 159: lemma `Discriminant_zeroAtImInfty`
- 183: def `Delta`
- 206: lemma `Delta_apply`
- 209: lemma `Delta_ne_zero`
- 214: lemma `Delta_isTheta_rexp`
- 247: def `CuspForm_div_Discriminant`
- 342: lemma `CuspForm_div_Discriminant_apply`
- 346: theorem `CuspForm_div_Discriminant_Add`
- 354: lemma `Complex.im_pow_eq_zero_of_im_eq_zero`
- 379: lemma `Delta_imag_axis_real`
- 411: lemma `re_ResToImagAxis_Delta_eq_real_prod`
- 456: lemma `Delta_imag_axis_pos`

### ModularForms/DimGenCongLevels/Aux.lean (251 ll · 3 public · ~6 hidden)
- 34: lemma `modularForm_tendsto_valueAtInfty`
- 56: lemma `cuspFunction_isBigO_pow_of_qExpansion_coeff_eq_zero`
- 121: lemma `qExpansion_coeff_eq_zero_of_cuspFunction_isBigO_pow`

### ModularForms/DimGenCongLevels/Basic.lean (61 ll · 2 public · ~1 hidden)
- 28: lemma `finiteDimensional_modularForm_neg_weight`
- 41: lemma `finiteDimensional_modularForm_weight_zero`

### ModularForms/DimGenCongLevels/FiniteDimensional.lean (114 ll · 1 public · ~4 hidden)
- 93: lemma `exists_qCoeff_injective`

### ModularForms/DimGenCongLevels/NormReduction.lean (105 ll · 7 public · ~1 hidden)
- 38: lemma `instIsArithmetic`
- 43: def `cuspWidth`
- 46: lemma `cuspWidth_pos`
- 52: lemma `cuspWidth_mem_strictPeriods`
- 57: lemma `cuspWidth_mem_strictPeriods_levelOne`
- 78: def `restProd`
- 88: lemma `restProd_isBoundedAtImInfty`

### ModularForms/DimGenCongLevels/NormTransfer.lean (208 ll · 1 public · ~6 hidden)
- 136: lemma `qExpansion_coeff_eq_zero_norm_of_qExpansion_coeff_eq_zero`

### ModularForms/E2/Basic.lean (412 ll · 7 public · ~11 hidden)
- 39: def `G₂`
- 43: def `G₂_a`
- 47: def `E₂`
- 58: lemma `coe2_mul`
- 62: def `D₂`
- 291: theorem `poly_id`
- 353: lemma `G2_inde_lhs`

### ModularForms/E2/Transform.lean (376 ll · 7 public · ~16 hidden)
- 210: lemma `G2_q_exp`
- 230: lemma `E₂_periodic`
- 236: lemma `G₂_transform`
- 279: lemma `E₂_transform`
- 300: lemma `E₂_S_transform`
- 313: lemma `tsum_eq_tsum_sigma`
- 354: lemma `E₂_eq`

### ModularForms/FG/AsymptoticsTools.lean (82 ll · 4 public · ~0 hidden)
- 25: lemma `tendsto_ofComplex_I_mul_atTop_atImInfty`
- 36: lemma `mdifferentiable_cexp_mul`
- 45: lemma `D_cexp_mul`
- 62: lemma `ResToImagAxis.Real.D_of_real`

### ModularForms/FG/Basic.lean (473 ll · 19 public · ~5 hidden)
- 38: def `F`
- 41: def `G`
- 44: def `negDE₂`
- 47: def `Δ_fun`
- 50: def `L₁₀`
- 53: def `SerreDer_22_L₁₀`
- 56: def `FReal`
- 59: def `GReal`
- 62: def `FmodGReal`
- 71: theorem `F_eq_FReal`
- 80: theorem `G_eq_GReal`
- 105: theorem `FmodG_eq_FmodGReal`
- 114: theorem `F_holo`
- 120: theorem `G_holo`
- 127: theorem `L₁₀_holo`
- 133: theorem `FReal_Differentiable`
- 138: theorem `GReal_Differentiable`
- 210: theorem `MLDE_F`
- 260: theorem `MLDE_G`

### ModularForms/FG/Inequalities.lean (623 ll · 4 public · ~29 hidden)
- 104: theorem `FmodG_antitone`
- 539: theorem `FmodG_rightLimitAt_zero`
- 580: theorem `FG_inequality_1`
- 614: theorem `FG_inequality_2`

### ModularForms/FG/L10OverAsymptotics.lean (765 ll · 1 public · ~22 hidden)
- 762: lemma `L₁₀_eventuallyPos`

### ModularForms/FG/Positivity.lean (721 ll · 9 public · ~2 hidden)
- 30: lemma `F_pos`
- 195: lemma `G_pos`
- 219: lemma `E₂_eq_sigma_qexp`
- 244: lemma `E₂_eq_qexp`
- 365: lemma `negDE₂_pos`
- 670: lemma `L₁₀_SerreDer`
- 673: lemma `SerreDer_22_L₁₀_SerreDer`
- 693: lemma `SerreDer_22_L₁₀_form`
- 703: lemma `SerreDer_22_L₁₀_pos`

### ModularForms/QExpansionLemmas/LimitsAtInfinity.lean (68 ll · 3 public · ~0 hidden)
- 25: theorem `modform_tendto_ndhs_zero`
- 40: theorem `modularForm_tendsto_atImInfty`
- 65: lemma `qExpansion_mul_coeff`

### ModularForms/QExpansionLemmas/QExpansionAlgebra.lean (64 ll · 4 public · ~1 hidden)
- 37: lemma `qExpansion_ext2`
- 44: lemma `qExpansion_sub1`
- 51: lemma `qExpansion_smul2`
- 59: lemma `qExpansion_pow`

### ModularForms/SummableLemmas/Basic.lean (117 ll · 13 public · ~0 hidden)
- 50: lemma `pos_nat_div_upper`
- 55: lemma `pnat_div_upper`
- 59: lemma `neg_one_pow_mul_factorial_ne_zero`
- 64: theorem `int_sum_neg`
- 68: theorem `summable_neg`
- 73: lemma `tsum_pnat_eq_tsum_succ3`
- 78: theorem `nat_pos_tsum2`
- 88: theorem `tsum_pNat`
- 96: lemma `tsum_pnat_coe_mul_geometric`
- 100: theorem `nat_pos_tsum2'`
- 105: theorem `int_tsum_pNat`
- 112: theorem `upp_half_not_ints`
- 116: lemma `upper_half_plane_ne_int_add`

### ModularForms/SummableLemmas/Cotangent.lean (306 ll · 8 public · ~7 hidden)
- 64: theorem `lhs_summable`
- 86: theorem `sum_int_even`
- 92: theorem `summable_diff`
- 119: lemma `sum_int_pnat3`
- 146: lemma `summable_hammerTime_nat`
- 175: lemma `summable_pain`
- 256: lemma `G_2_alt_summable`
- 305: def `δ`

### ModularForms/SummableLemmas/G2.lean (98 ll · 6 public · ~0 hidden)
- 23: lemma `G_2_alt_summable_δ`
- 41: theorem `G2_prod_summable1`
- 47: theorem `G2_prod_summable1_δ`
- 53: lemma `G2_alt_indexing_δ`
- 66: lemma `G2_alt_indexing2_δ`
- 82: theorem `summable_pow_inv_of_linear_bigO`

### ModularForms/SummableLemmas/IntPNat.lean (82 ll · 1 public · ~5 hidden)
- 77: lemma `sum_int_pnat2_pnat`

### ModularForms/SummableLemmas/QExpansion.lean (784 ll · 14 public · ~23 hidden)
- 56: theorem `a33`
- 72: lemma `hsum`
- 85: theorem `summable_auxil_1`
- 126: lemma `sum_range_zero`
- 552: lemma `EisensteinSeries_Identity`
- 588: theorem `q_exp_iden`
- 653: theorem `tsum_sigma_eqn2`
- 681: lemma `G2_summable_aux`
- 686: theorem `tsum_sigma_eqn`
- 694: lemma `exp_aux`
- 700: theorem `summable_exp_pow`
- 710: theorem `a1`
- 723: theorem `a4`
- 736: lemma `t9`


## Tactic/ — 4 files · 1 public · ~0 hidden

### Tactic/FunPropExt.lean (79 ll · 1 public · ~0 hidden)
- 48: theorem `mdifferentiable_ofNat`

### Tactic/NormNumI.lean (270 ll · 0 public · ~0 hidden) [NON-MODULE: everything visible]

### Tactic/Test/FunPropExt.lean (91 ll · 0 public · ~0 hidden)

### Tactic/Test/NormNumI.lean (108 ll · 0 public · ~0 hidden)

