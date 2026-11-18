/-
Copyright (c) 2026 Brandt-FCC-Kerr Framework. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandt-FCC-Kerr Framework
-/
import YMClosure

/-!
# `AxiomCheck` — verify ch15's woven YM closure is axiom-clean

`#print axioms` on the assembled theorems + the 5 bridge theorems
(BCSK25, Cha21, Viazovska, CKMRV, CNS25) to verify they all depend
only on Mathlib's three foundational axioms.
-/

-- Core YM theorems (the closed-form arithmetic)
#print axioms Framework.YMClosure.Theorem_YM1.YM_1_2_mass_gap_closed_form
#print axioms Framework.YMClosure.Theorem_YM1.YM_1_2_mass_gap_identity
#print axioms Framework.YMClosure.Theorem_YM1.YM_1_assembled
#print axioms Framework.YMClosure.Theorem_YM2.YM_2_assembled
#print axioms Framework.YMClosure.Theorem_YM3.YM_3_assembled
#print axioms Framework.YMClosure.ClayCorollary.clay_corollary
#print axioms Framework.YMClosure.ClayCorollary.yang_mills_closure

-- Bridge theorems (the weaving)
#print axioms Framework.YMClosure.BCSK25SurfaceSumLink.framework_gap_in_BCSK25_band
#print axioms Framework.YMClosure.BCSK25SurfaceSumLink.bcsk25_q1_answered_by_cascade
#print axioms Framework.YMClosure.Cha21AreaLawComposition.framework_q3_satisfies_Cha21_hypothesis
#print axioms Framework.YMClosure.Cha21AreaLawComposition.framework_area_law_via_Cha21
#print axioms Framework.YMClosure.Viazovska_E8_Cascade_d8.framework_d8_substrate_IS_E8_holds
#print axioms Framework.YMClosure.Viazovska_E8_Cascade_d8.viazovska_applies_to_framework_d8
#print axioms Framework.YMClosure.CKMRV_Leech_Cascade_d24.Leech_kissing_factorization
#print axioms Framework.YMClosure.CKMRV_Leech_Cascade_d24.framework_d24_substrate_IS_Leech_holds
#print axioms Framework.YMClosure.CKMRV_Leech_Cascade_d24.cascade_anchored_at_optimal_packings
#print axioms Framework.YMClosure.CNS25_SigmaModel_FromBrandt.framework_q3_satisfies_CNS25_hypothesis
#print axioms Framework.YMClosure.CNS25_SigmaModel_FromBrandt.framework_area_law_via_both_routes
#print axioms Framework.YMClosure.CascadeAsProjectiveLimit.framework_mass_gap_survives_projective_limit
