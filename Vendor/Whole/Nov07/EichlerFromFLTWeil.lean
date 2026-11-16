-- VENDORED from intake/raw/plans_2026-11-07/weil_deligne/EichlerFromFLTWeil.lean@215e3cf7 (whole file, sealed as it is; source sha256 8084f88aadde2c17a0faceabbd707d297410578619752dc2b9c178d1fa5d2b6f): only the import lines are mapped to the
-- build's modules.
-- Generator: scripts/seal_whole.py. Do not edit; regenerate.
import Vendor.Whole.Nov07.ESWeilFromFLT
import Theorems.Thm_RH_EsTower_pencil_hodge_of_eichler
/-! ## Test (rh-lean, 2026-11-07): every Brandt level's Hodge hypothesis from Eichler–Shimura, no certificates.
Laid out after `ESWeilFromFLT.lean` (it uses `RHIntake.FLTLink.FrE`, `VerE`, `TE`, `fr_mul_ver`, `ver_mul_fr`, `T_eq_add`:
FLT's compiled Eichler–Shimura on `Pic⁰` in characteristic `ℓ`).
Cited, taken as the hypothesis `BrandtHalf` (rh-lean's wording): for each Hecke prime `ℓ` of a level and each
mass-orthogonal eigenpair of the Brandt matrix `B ℓ`, FLT's modular curve in characteristic `ℓ`, a Tate realization
`ρ` of its `Pic⁰`, the surjectivity of `Fr` and the Weil property of `ρ Fr` (AxiomMath's Weil conjectures, Kummer,
Deligne's Lemme 1.5.2: `ESWeilFromWeilKummer.lean`), with the Brandt eigenvalue an eigenvalue of `ρ T` (the Brandt
module as the Hecke module of `J₀(q)`: Deuring, Eichler, Ribet). Not part of the build. -/

open AlgebraicCurve ModularCurve Matrix RH.EsTower

namespace RHIntake.EichlerAll

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The Brandt half of the Eichler correspondence, with FLT's Eichler–Shimura data at each Hecke prime. -/
def BrandtHalf (m : ι → ℝ) (B : ℕ → Matrix ι ι ℝ) (primes : Set ℕ) : Prop :=
  ∀ ℓ ∈ primes, ∀ (v : ι → ℝ) (lam : ℝ), v ≠ 0 → m ⬝ᵥ v = 0 → B ℓ *ᵥ v = lam • v →
    ∃ (K : Type) (_ : Field K) (N : ℕ) (_ : NeZero N) (_ : IsAlgClosed K)
      (_ : IsCurveOver K (modularFunctionFieldC K N)) (_ : Fact ℓ.Prime) (_ : CharP K ℓ)
      (data : ModularPolynomialData ℓ) (hKr : KroneckerCongruence ℓ data)
      (V : Type) (_ : AddCommGroup V) (_ : Module ℂ V) (_ : FiniteDimensional ℂ V)
      (ρ : AddMonoid.End (Pic0 K (modularFunctionFieldC K N)) →+* Module.End ℂ V),
      Function.Surjective (RHIntake.FLTLink.FrE K N data hKr) ∧
      (∀ α : ℂ, Module.End.HasEigenvalue (ρ (RHIntake.FLTLink.FrE K N data hKr)) α → ‖α‖ = Real.sqrt ℓ) ∧
      Module.End.HasEigenvalue (ρ (RHIntake.FLTLink.TE K N data hKr)) (lam : ℂ)

/-- FLT's Eichler–Shimura data and the Brandt half give the Eichler correspondence for every Hecke prime. -/
theorem eichlerCorrespondence_of_brandtHalf {m : ι → ℝ} {B : ℕ → Matrix ι ι ℝ} {primes : Set ℕ}
    (h : BrandtHalf m B primes) : EichlerCorrespondence m B primes := by
  intro ℓ hℓ v lam hv hperp hev
  obtain ⟨K, _, N, _, _, _, _, _, data, hKr, V, _, _, _, ρ, hsurj, hweil, hlam⟩ := h ℓ hℓ v lam hv hperp hev
  refine ⟨{ V := V
            Fr := ρ (RHIntake.FLTLink.FrE K N data hKr)
            Ver := ρ (RHIntake.FLTLink.VerE K N data hKr)
            Fr_Ver := by rw [← map_mul, RHIntake.FLTLink.fr_mul_ver K N data hKr hsurj]; exact map_natCast ρ ℓ
            Ver_Fr := by rw [← map_mul, RHIntake.FLTLink.ver_mul_fr K N data hKr]; exact map_natCast ρ ℓ
            T := ρ (RHIntake.FLTLink.TE K N data hKr)
            T_eq := by rw [RHIntake.FLTLink.T_eq_add K N data hKr, map_add]
            weil := hweil }, hlam⟩

/-- **Every level at once.** For any Brandt level `L` with the Brandt half, the sealed `pencil_hodge_of_eichler` gives the
Hodge hypothesis of its pencil form at every Hecke prime: the per-level input of the tower route, without a certificate. -/
theorem test_hodge_of_brandtHalf [Nonempty ι] (L : LevelData ι) (h : BrandtHalf L.m L.B L.primes)
    (ℓ : ℕ) (hℓ : ℓ ∈ L.primes) :
    RH.WeilCS.HodgeHyp (pencilForm L.m (2 * Real.sqrt ℓ) (L.B ℓ)) (fun _ => 1) :=
  pencil_hodge_of_eichler L (eichlerCorrespondence_of_brandtHalf h) ℓ hℓ

end RHIntake.EichlerAll
