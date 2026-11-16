-- VENDORED from intake/raw/plans_2026-11-07/weil_deligne/ESWeilFromFLT.lean@9e10e989 (whole file, sealed as it is; source sha256 0a48908035a1f163768039f9b3fdbda76710199e41b3312bfe508524c612a449): only the import lines are mapped to the
-- build's modules.
-- Generator: scripts/seal_whole.py. Do not edit; regenerate.
import Vendor.FLT.Definitions.Def_ModularCurve_CharLFrobeniusGeomLevel
import Theorems.Thm_RH_EsTower_ESWeilDatum_hecke_eigenvalue_bound
/-! ## Test (rh-lean, 2026-11-07): FLT's Eichler–Shimura on `Pic⁰` gives the algebraic fields of `RH.EsTower.ESWeilDatum`.
Used, compiled (vendored anthropics/fermats-last-theorem @ 6e837e753555, `Vendor/FLT`): on `Pic⁰` of
`modularFunctionFieldC K N` in characteristic `ℓ` (`K` algebraically closed), the Frobenius push-forward `Fr`, pull-back
`Ver` and Hecke fibre `T`, with `Ver ∘ Fr = ℓ` (`frobeniusPullbackPushforwardGeomLevelPic0OfIsCurveOver`) and
`T = Fr + Ver` (`heckeFibreGeomLevelPic0OfIsCurveOver_eq_add`).
Cited, taken as hypotheses (rh-lean's wording):
* `hsurj`: `Fr` is surjective on `Pic⁰` (a purely inseparable isogeny is bijective on points over `K = K̄`);
* `ρ`: the Tate-module realization, a ring map `End(Pic⁰) → End_ℂ(V)` with `V` finite-dimensional;
* `hweil`: the eigenvalues of `ρ Fr` have absolute value `√ℓ` (derived in `ESWeilFromWeilKummer.lean` from AxiomMath's
  Weil conjectures, their Kummer sequence and Deligne's Lemme 1.5.2).
Not part of the build. -/

open AlgebraicCurve ModularCurve

namespace RHIntake.FLTLink

variable (K : Type*) [Field K] (N : ℕ) [NeZero N] [IsAlgClosed K]
  [IsCurveOver K (modularFunctionFieldC K N)] {ℓ : ℕ} [Fact ℓ.Prime] [CharP K ℓ]
  (data : ModularPolynomialData ℓ) (hKr : KroneckerCongruence ℓ data)

/-- FLT's Frobenius push-forward, pull-back and Hecke fibre on `Pic⁰`, as elements of the ring `AddMonoid.End`. -/
noncomputable def FrE : AddMonoid.End (Pic0 K (modularFunctionFieldC K N)) :=
  frobeniusPushforwardGeomLevelPic0OfIsCurveOver K N data hKr
noncomputable def VerE : AddMonoid.End (Pic0 K (modularFunctionFieldC K N)) :=
  frobeniusPullbackGeomLevelPic0OfIsCurveOver K N data hKr
noncomputable def TE : AddMonoid.End (Pic0 K (modularFunctionFieldC K N)) :=
  heckeFibreGeomLevelPic0OfIsCurveOver K N data hKr

/-- FLT: `Ver ∘ Fr = ℓ` on `Pic⁰`. -/
theorem ver_mul_fr : VerE K N data hKr * FrE K N data hKr = (ℓ : AddMonoid.End _) := by
  refine AddMonoidHom.ext fun x => ?_
  change frobeniusPullbackGeomLevelPic0OfIsCurveOver K N data hKr
    (frobeniusPushforwardGeomLevelPic0OfIsCurveOver K N data hKr x) = (ℓ : AddMonoid.End _) x
  rw [frobeniusPullbackPushforwardGeomLevelPic0OfIsCurveOver, AddMonoid.End.natCast_apply, natCast_zsmul]

/-- `Fr ∘ Ver = ℓ` on `Pic⁰` (not in FLT), from `Ver ∘ Fr = ℓ` and the surjectivity of `Fr`. -/
theorem fr_mul_ver (hsurj : Function.Surjective (FrE K N data hKr)) :
    FrE K N data hKr * VerE K N data hKr = (ℓ : AddMonoid.End _) := by
  refine AddMonoidHom.ext fun y => ?_
  obtain ⟨x, rfl⟩ := hsurj y
  have h : VerE K N data hKr (FrE K N data hKr x) = ℓ • x := by
    change (VerE K N data hKr * FrE K N data hKr) x = ℓ • x
    rw [ver_mul_fr, AddMonoid.End.natCast_apply]
  change FrE K N data hKr (VerE K N data hKr (FrE K N data hKr x)) = (ℓ : AddMonoid.End _) (FrE K N data hKr x)
  rw [h, map_nsmul, AddMonoid.End.natCast_apply]

/-- FLT: `T = Fr + Ver` on `Pic⁰`. -/
theorem T_eq_add : TE K N data hKr = FrE K N data hKr + VerE K N data hKr := by
  refine AddMonoidHom.ext fun x => ?_
  exact heckeFibreGeomLevelPic0OfIsCurveOver_eq_add K N data hKr x

/-- **The chain.** FLT's `Fr, Ver, T` on `Pic⁰`, realized on `V` by `ρ`, form an `ESWeilDatum ℓ`, so every eigenvalue
of `ρ T` (the Hecke operator at `ℓ`) is real of absolute value at most `2 √ℓ` (the sealed `hecke_eigenvalue_bound`). -/
theorem test_ramanujan_of_flt (hsurj : Function.Surjective (FrE K N data hKr))
    (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : AddMonoid.End (Pic0 K (modularFunctionFieldC K N)) →+* Module.End ℂ V)
    (hweil : ∀ α : ℂ, Module.End.HasEigenvalue (ρ (FrE K N data hKr)) α → ‖α‖ = Real.sqrt ℓ)
    (a : ℂ) (ha : Module.End.HasEigenvalue (ρ (TE K N data hKr)) a) :
    a.im = 0 ∧ |a.re| ≤ 2 * Real.sqrt ℓ := by
  let D : RH.EsTower.ESWeilDatum ℓ :=
    { V := V
      Fr := ρ (FrE K N data hKr)
      Ver := ρ (VerE K N data hKr)
      Fr_Ver := by rw [← map_mul, fr_mul_ver K N data hKr hsurj]; exact map_natCast ρ ℓ
      Ver_Fr := by rw [← map_mul, ver_mul_fr K N data hKr]; exact map_natCast ρ ℓ
      T := ρ (TE K N data hKr)
      T_eq := by rw [T_eq_add K N data hKr, map_add]
      weil := hweil }
  exact RH.EsTower.ESWeilDatum.hecke_eigenvalue_bound D (Fact.out : ℓ.Prime).pos a ha

end RHIntake.FLTLink

#print axioms RHIntake.FLTLink.test_ramanujan_of_flt
