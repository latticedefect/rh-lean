-- VENDORED from intake/raw/plans_2026-11-07/weil_deligne/BrandtHalfFromEmbedding.lean@b8738266 (whole file, sealed as it is; source sha256 247f261a2c38d88d152d5bfdca26b075b3206b54786bbc3116f174d0c6425274): only the import lines are mapped to the
-- build's modules.
-- Generator: scripts/seal_whole.py. Do not edit; regenerate.
import Vendor.Whole.Nov07.EichlerFromFLTWeil
import Mathlib.Data.Complex.Basic
/-! ## Test (rh-lean, 2026-11-07): the Brandt half from one Hecke-equivariant embedding per prime.
Laid out after `ESWeilFromFLT.lean` and `EichlerFromFLTWeil.lean` (`layout_chain.sh`); uses `RHIntake.EichlerAll.BrandtHalf`.
Cited, taken as hypotheses (rh-lean's wording): at each Hecke prime `ℓ`, FLT's modular curve in characteristic `ℓ` with a
Tate realization `ρ` (`Fr` surjective, the Weil property of `ρ Fr`), and a `ℂ`-linear `φ` from the Brandt module into `V`,
injective on mass-orthogonal real vectors and intertwining `B ℓ` with `ρ T` (the Brandt module's cusp part as the character
group of the toric reduction of `J₀(q)`, Hecke-equivariantly: Deuring, Eichler, Ribet). In FLT the Deuring bijection
`ClassSet ≃ ssPlaces` is itself a hypothesis (`ssFrobMatrixC_apply_eq_classSetHeckeMatrix…`, `e`, `he`); no file of
FLT or AxiomMath/Weil constructs `φ`. Not part of the build. -/

open AlgebraicCurve ModularCurve Matrix

namespace RHIntake.BrandtEmbed

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- A Hecke-equivariant embedding of the Brandt cusp module gives the Brandt half. -/
theorem brandtHalf_of_embedding {m : ι → ℝ} {B : ℕ → Matrix ι ι ℝ} {primes : Set ℕ}
    (h : ∀ ℓ ∈ primes,
      ∃ (K : Type) (_ : Field K) (N : ℕ) (_ : NeZero N) (_ : IsAlgClosed K)
        (_ : IsCurveOver K (modularFunctionFieldC K N)) (_ : Fact ℓ.Prime) (_ : CharP K ℓ)
        (data : ModularPolynomialData ℓ) (hKr : KroneckerCongruence ℓ data)
        (V : Type) (_ : AddCommGroup V) (_ : Module ℂ V) (_ : FiniteDimensional ℂ V)
        (ρ : AddMonoid.End (Pic0 K (modularFunctionFieldC K N)) →+* Module.End ℂ V)
        (φ : (ι → ℂ) →ₗ[ℂ] V),
        Function.Surjective (RHIntake.FLTLink.FrE K N data hKr) ∧
        (∀ α : ℂ, Module.End.HasEigenvalue (ρ (RHIntake.FLTLink.FrE K N data hKr)) α → ‖α‖ = Real.sqrt ℓ) ∧
        (∀ v : ι → ℝ, m ⬝ᵥ v = 0 → φ (fun i => (v i : ℂ)) = 0 → v = 0) ∧
        (∀ w : ι → ℂ, φ ((B ℓ).map (Complex.ofRealHom) *ᵥ w) = ρ (RHIntake.FLTLink.TE K N data hKr) (φ w))) :
    RHIntake.EichlerAll.BrandtHalf m B primes := by
  intro ℓ hℓ v lam hv hperp hev
  obtain ⟨K, _, N, _, _, _, _, _, data, hKr, V, _, _, _, ρ, φ, hsurj, hweil, hinj, hint⟩ := h ℓ hℓ
  refine ⟨K, inferInstance, N, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, data, hKr,
    V, inferInstance, inferInstance, inferInstance, ρ, hsurj, hweil, ?_⟩
  set w : ι → ℂ := fun i => (v i : ℂ) with hw
  have hBw : (B ℓ).map Complex.ofRealHom *ᵥ w = (lam : ℂ) • w := by
    funext i
    have := congrFun hev i
    have h2 := RingHom.map_mulVec Complex.ofRealHom (B ℓ) v i
    rw [this] at h2
    change ((B ℓ).map Complex.ofRealHom *ᵥ (Complex.ofRealHom ∘ v)) i = _
    rw [← h2]
    simp [hw]
  have hφ0 : φ w ≠ 0 := fun h0 => hv (hinj v hperp h0)
  apply Module.End.hasEigenvalue_of_hasEigenvector (x := φ w)
  refine ⟨?_, hφ0⟩
  rw [Module.End.mem_eigenspace_iff, ← hint, hBw, map_smul]

end RHIntake.BrandtEmbed

#print axioms RHIntake.BrandtEmbed.brandtHalf_of_embedding
