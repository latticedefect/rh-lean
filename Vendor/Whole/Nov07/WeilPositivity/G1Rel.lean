-- MOVED from intake/raw/plans_2026-11-07/weil_positivity/G1Rel.lean@b75b7a677 (whole file, raw).
import Vendor.FLT.Definitions.Def_ModularCurve_ModuliPlace
import Vendor.FLT.Definitions.Def_ModularCurve_CharLDegeneracyHecke
/-! ## Test (rh-lean, 2026-11-07): (G1) in relational form, with no uniqueness of moduli places.
For a `ModuliTestDatum` `D` of a level-`Nℓ` point and its restriction `x'` to level `N` (generator `ℓ • gen`), FLT's
`isModuliPlaceOf_restrictAlong_inclusion` makes the level-`N` restriction of `D.place` a moduli place of `x'`, and the
`α`-restriction of the roof place is the same valuation subring (both are `D.W` pulled back along the same inclusion of
`K(j, j_N)` into the full field of level `Nℓ`). Not part of the build. -/

open ModularCurve AlgebraicCurve IsLocalRing WeierstrassCurve WeierstrassCurve.Affine

namespace RHIntake.G1Rel

universe u

theorem roof_le_full (K : Type*) [Field K] (N ℓ : ℕ) [NeZero N] [NeZero ℓ] :
    charLDegeneracyRoof K N ℓ ≤ modularFunctionFieldFullC K (N * ℓ) := by
  unfold charLDegeneracyRoof
  rw [IntermediateField.adjoin_le_iff]
  rintro x (rfl | rfl | rfl | rfl)
  · exact jqModC_mem_full K (N * ℓ)
  · exact jqModCd_mem_full K (N * ℓ) (Dvd.intro ℓ rfl)
  · exact jqModCd_mem_full K (N * ℓ) (Dvd.intro_left N rfl)
  · exact jqModCd_mem_full K (N * ℓ) dvd_rfl

variable {K : Type u} [Field K] [DecidableEq K] {N ℓ : ℕ} [NeZero N] [NeZero ℓ]
  {x : ModuliPoint (N * ℓ) K} {Ω : Type u} [Field Ω] [DecidableEq Ω] [Algebra K Ω]
  (D : ModuliTestDatum K (N * ℓ) x Ω)

/-- **(G1), relational.** -/
theorem g1_rel (x' : ModuliPoint N K)
    (hx' : letI := Classical.decEq (ResidueField D.W.toValuationSubring)
      ModuliPoint.map D.res
        (Quot.mk _ (⟨D.curve.map (residue D.W.toValuationSubring),
          ⟨isUnit_iff_ne_zero.mpr D.map_Δ_ne_zero⟩, reduceHom D.map_Δ_ne_zero ((N * ℓ / N) • D.gen),
            D.addOrderOf_reduceHom_levelGen (Dvd.intro ℓ rfl)⟩ :
              Gamma0Pair N (ResidueField D.W.toValuationSubring))) = x')
    (hι : (IntermediateField.inclusion (full_degeneracyC_le K (Dvd.intro ℓ rfl : N ∣ N * ℓ))).toRingHom.IsIntegral)
    (hr : (IntermediateField.inclusion (roof_le_full K N ℓ)).toRingHom.IsIntegral)
    (hα : (heckeAlphaC K N ℓ).toRingHom.IsIntegral)
    (hN : (IntermediateField.inclusion (modularFunctionFieldC_le_full K N)).toRingHom.IsIntegral) :
    IsModuliPlaceOf K N x'
        (D.place.restrictAlong (IntermediateField.inclusion (full_degeneracyC_le K (Dvd.intro ℓ rfl : N ∣ N * ℓ))) hι) ∧
      ((D.place.restrictAlong (IntermediateField.inclusion (roof_le_full K N ℓ)) hr).restrictAlong
          (heckeAlphaC K N ℓ) hα).toValuationSubring =
        ((D.place.restrictAlong (IntermediateField.inclusion (full_degeneracyC_le K (Dvd.intro ℓ rfl : N ∣ N * ℓ))) hι).restrictAlong
          (IntermediateField.inclusion (modularFunctionFieldC_le_full K N)) hN).toValuationSubring :=
  ⟨D.isModuliPlaceOf_restrictAlong_inclusion (Dvd.intro ℓ rfl) x' hx' hι rfl, rfl⟩

end RHIntake.G1Rel

#print axioms RHIntake.G1Rel.g1_rel
