-- MOVED from intake/raw/plans_2026-11-07/weil_positivity/G1Fields.lean@b75b7a677 (whole file, raw).
import Vendor.FLT.Definitions.Def_ModularCurve_CharLDegeneracyHecke
import Vendor.FLT.Definitions.Def_ModularCurve_X0ModL
/-! ## Test (rh-lean, 2026-11-07): the fields behind (G1). The degeneracy roof `K(j, j_N, j_ℓ, j_{Nℓ})` lies in FLT's full
field of level `N ℓ`, and so does the full field of level `N` (FLT `full_degeneracyC_le`). Not part of the build. -/

open ModularCurve

namespace RHIntake.G1

variable (K : Type*) [Field K] (N ℓ : ℕ) [NeZero N] [NeZero ℓ]

theorem roof_le_full : charLDegeneracyRoof K N ℓ ≤ modularFunctionFieldFullC K (N * ℓ) := by
  unfold charLDegeneracyRoof
  rw [IntermediateField.adjoin_le_iff]
  rintro x (rfl | rfl | rfl | rfl)
  · exact jqModC_mem_full K (N * ℓ)
  · exact jqModCd_mem_full K (N * ℓ) (Dvd.intro ℓ rfl)
  · exact jqModCd_mem_full K (N * ℓ) (Dvd.intro_left N rfl)
  · exact jqModCd_mem_full K (N * ℓ) dvd_rfl

theorem full_le_full : modularFunctionFieldFullC K N ≤ modularFunctionFieldFullC K (N * ℓ) :=
  full_degeneracyC_le K (Dvd.intro ℓ rfl)

end RHIntake.G1

#print axioms RHIntake.G1.roof_le_full
#print axioms RHIntake.G1.full_le_full
