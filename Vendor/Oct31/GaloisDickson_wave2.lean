-- VENDORED from intake/raw/plans_2026-10-31/cfsg/GaloisDickson.lean@95ba21d (namespace RH.Wiring and the Anthropic FLT closure; lines 46-82, 16391-20003, 20034-20172: its copy of Dickson.lean left out): the declarations of module Plans.Oct31.GaloisDickson that depend on the
-- wave-2 bundles ['Def_RH_Wiring_TorsionBasis'] (moved out of Vendor.Oct31.GaloisDickson, which may not import them: rule J2), each with its scoped context;
-- namespaces {'CFSG': 'RH.CFSG'} applied, node theorems renamed `_vendored`. Generator: scripts/pipeline/vendor.py unit17. Do not edit; regenerate.
import Vendor.Oct31.GaloisDickson
import Definitions.Def_RH_Wiring_TorsionBasis

namespace RH.Wiring

section
universe r s v
open WeierstrassCurve WeierstrassCurve.Affine WeierstrassCurve.Affine.Point
open scoped WeierstrassCurve.Affine
variable {F K : Type*} [Field F] [Field K] [DecidableEq K] [Algebra F K] [IsAlgClosed K]
  (W : WeierstrassCurve F) [W.IsElliptic] (ℓ : ℕ) [Fact ℓ.Prime]

/-- **Dickson for Galois images (odd `ℓ`), for a chosen basis.** The special projective image of the mod-`ℓ`
representation on `E[ℓ]` is solvable, all of `PSL₂(𝔽_ℓ)`, or `A₅` (only if `ℓ = 5` or `5 ∣ ℓ² − 1`). -/
theorem galoisImage_cases_vendored (hℓ2 : ℓ ≠ 2) (hℓ : (ℓ : K) ≠ 0) :
    Group.IsSolvable (specialProjImage (galoisRep W ℓ hℓ)) ∨ specialProjImage (galoisRep W ℓ hℓ) = ⊤ ∨
      (Nonempty (specialProjImage (galoisRep W ℓ hℓ) ≃* alternatingGroup (Fin 5)) ∧ (ℓ = 5 ∨ 5 ∣ ℓ ^ 2 - 1)) :=
  specialProjImage_cases_vendored hℓ2 (galoisRep W ℓ hℓ)

end

end RH.Wiring

namespace RH.Wiring

section
universe r s v
open WeierstrassCurve WeierstrassCurve.Affine WeierstrassCurve.Affine.Point
open scoped WeierstrassCurve.Affine
variable {F K : Type*} [Field F] [Field K] [DecidableEq K] [Algebra F K] [IsAlgClosed K]
  (W : WeierstrassCurve F) [W.IsElliptic] (ℓ : ℕ) [Fact ℓ.Prime]

/-- The full nine-type Dickson ladder for the Galois image (the proof term; its type is the verbatim Dickson
disjunction at `F = 𝔽_ℓ`, `f = 1`). -/
noncomputable def galoisImage_dickson (hℓ : (ℓ : K) ≠ 0) := specialProjImage_dickson (galoisRep W ℓ hℓ)

end

end RH.Wiring

namespace RH.Wiring

section
universe r s v
open WeierstrassCurve WeierstrassCurve.Affine WeierstrassCurve.Affine.Point
open scoped WeierstrassCurve.Affine

/-- **Dickson for `Gal(ℚ̄/ℚ)` acting on `E[ℓ]`, `ℓ` odd.** -/
theorem galoisImage_cases_Q_vendored (E : WeierstrassCurve ℚ) [E.IsElliptic] (ℓ : ℕ) [Fact ℓ.Prime] (hℓ2 : ℓ ≠ 2) :
    Group.IsSolvable (specialProjImage (galoisRepQ E ℓ)) ∨ specialProjImage (galoisRepQ E ℓ) = ⊤ ∨
      (Nonempty (specialProjImage (galoisRepQ E ℓ) ≃* alternatingGroup (Fin 5)) ∧ (ℓ = 5 ∨ 5 ∣ ℓ ^ 2 - 1)) :=
  specialProjImage_cases_vendored hℓ2 (galoisRepQ E ℓ)

end

end RH.Wiring
