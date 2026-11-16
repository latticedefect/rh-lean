-- VENDORED from intake/raw/plans_2026-11-07/weil_deligne/FrSurjectiveFromFLT.lean@802d7dae (whole file, sealed as it is; source sha256 33fb8ffc98b728fd79bef4811d049836264b983776544158e2faf36efc6bc48e): only the import lines are mapped to the
-- build's modules.
-- Generator: scripts/seal_whole.py. Do not edit; regenerate.
import Vendor.Whole.Nov07.ESWeilFromFLT
import Vendor.FLT.Definitions.Def_ModularCurve_CharLFrobeniusGeomLevel
/-! ## Test (rh-lean, 2026-11-07): `Fr` is surjective on `Pic⁰`, from FLT — the cited `hsurj` of the chain, discharged.
Laid out after `ESWeilFromFLT.lean` (`layout_chain.sh`; uses `RHIntake.FLTLink.FrE`, `test_ramanujan_of_flt`).
Used, compiled (vendored FLT): `frobOnPlacesGeomLevel_bijective` (Frobenius is a bijection on places),
`degree_frobeniusPushforwardGeomLevel` (push-forward preserves degree), `frobeniusPushforwardGeomLevelPic0OfIsCurveOver_mk`.
Not part of the build. -/

open AlgebraicCurve ModularCurve

namespace RHIntake.FrSurj

variable (K : Type*) [Field K] (N : ℕ) [NeZero N] [IsAlgClosed K]
  [IsCurveOver K (modularFunctionFieldC K N)] {ℓ : ℕ} [Fact ℓ.Prime] [CharP K ℓ]
  (data : ModularPolynomialData ℓ) (hKr : KroneckerCongruence ℓ data)

/-- The Frobenius push-forward is surjective on `Pic⁰`: a degree-zero divisor is the push-forward of its transport along
the inverse of the Frobenius bijection on places. -/
theorem frE_surjective : Function.Surjective (RHIntake.FLTLink.FrE K N data hKr) := by
  classical
  intro y
  obtain ⟨D', rfl⟩ := Pic0.mk_surjective y
  have hb := frobOnPlacesGeomLevel_bijective K N data hKr (perfect_of_isAlgClosed K)
  set e := Equiv.ofBijective _ hb with he
  set D0 : Divisor K (modularFunctionFieldC K N) :=
    Finsupp.mapDomain e.symm (D' : Divisor K (modularFunctionFieldC K N)) with hD0def
  have hcomp : (frobOnPlacesGeomLevel K N data hKr) ∘ e.symm = id := by
    funext w; exact e.apply_symm_apply w
  have hpush : frobeniusPushforwardGeomLevel K N data hKr D0 = D' := by
    change Finsupp.mapDomain (frobOnPlacesGeomLevel K N data hKr) (Finsupp.mapDomain e.symm _) = _
    rw [← Finsupp.mapDomain_comp, hcomp, Finsupp.mapDomain_id]
  have hD0 : D0 ∈ Divisor.degZero (K := K) (F := modularFunctionFieldC K N) := by
    have h0 := D'.2
    rw [Divisor.mem_degZero] at h0 ⊢
    rw [← degree_frobeniusPushforwardGeomLevel K N data hKr (deg_eq_one_modularFunctionFieldC K N) D0, hpush]
    exact h0
  refine ⟨Pic0.mk ⟨D0, hD0⟩, ?_⟩
  change frobeniusPushforwardGeomLevelPic0OfIsCurveOver K N data hKr (Pic0.mk ⟨D0, hD0⟩) = _
  rw [frobeniusPushforwardGeomLevelPic0OfIsCurveOver_mk]
  congr 1
  exact Subtype.ext hpush

/-- The FLT link with `hsurj` discharged: a Tate realization `ρ` and the Weil property of `ρ Fr` give Ramanujan for `ρ T`. -/
theorem test_ramanujan_of_flt' (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : AddMonoid.End (Pic0 K (modularFunctionFieldC K N)) →+* Module.End ℂ V)
    (hweil : ∀ α : ℂ, Module.End.HasEigenvalue (ρ (RHIntake.FLTLink.FrE K N data hKr)) α → ‖α‖ = Real.sqrt ℓ)
    (a : ℂ) (ha : Module.End.HasEigenvalue (ρ (RHIntake.FLTLink.TE K N data hKr)) a) :
    a.im = 0 ∧ |a.re| ≤ 2 * Real.sqrt ℓ :=
  RHIntake.FLTLink.test_ramanujan_of_flt K N data hKr (frE_surjective K N data hKr) V ρ hweil a ha

end RHIntake.FrSurj

#print axioms RHIntake.FrSurj.frE_surjective
#print axioms RHIntake.FrSurj.test_ramanujan_of_flt'
