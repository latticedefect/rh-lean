-- VENDORED from intake/raw/plans_2026-11-07/weil_deligne/EichlerFromRamanujan.lean@589da6b5 (whole file, sealed as it is; source sha256 543485ff4f50d7ec2b6e496b131fb250187e4984a9f881b80bfaebbebd5ff296): only the import lines are mapped to the
-- build's modules.
-- Generator: scripts/seal_whole.py. Do not edit; regenerate.
import Theorems.Thm_RH_EsTower_pencil_hodge_of_eichler
/-! ## Test (rh-lean, 2026-11-07): Ramanujan for the Brandt cusp eigenvalues gives `EichlerCorrespondence`, hence every
level's Hodge hypothesis. With `RamanujanFromPointCount.lean` (Ramanujan from AxiomMath's Weil conjectures and the cited
point count of `X₀(q) mod ℓ`), this closes the chain to the sealed `pencil_hodge_of_eichler`. Compiles in place.
Not part of the build. -/

open Matrix RH.EsTower ComplexConjugate

namespace RHIntake.EichlerRam

/-- The Satake parameter of a real `λ` with `λ² ≤ 4ℓ`: `α = (λ + i √(4ℓ − λ²)) / 2`. -/
noncomputable def satake (ℓ : ℕ) (lam : ℝ) : ℂ := ⟨lam / 2, Real.sqrt (4 * ℓ - lam ^ 2) / 2⟩

theorem satake_add_conj (ℓ : ℕ) (lam : ℝ) : satake ℓ lam + conj (satake ℓ lam) = lam := by
  apply Complex.ext <;> simp [satake]

theorem normSq_satake {ℓ : ℕ} {lam : ℝ} (h : lam ^ 2 ≤ 4 * ℓ) : Complex.normSq (satake ℓ lam) = ℓ := by
  rw [satake, Complex.normSq_mk]
  have hs := Real.mul_self_sqrt (show (0 : ℝ) ≤ 4 * ℓ - lam ^ 2 by linarith)
  rw [show Real.sqrt (4 * ℓ - lam ^ 2) / 2 * (Real.sqrt (4 * ℓ - lam ^ 2) / 2)
      = (Real.sqrt (4 * ℓ - lam ^ 2) * Real.sqrt (4 * ℓ - lam ^ 2)) / 4 by ring, hs]
  ring

theorem satake_mul_conj {ℓ : ℕ} {lam : ℝ} (h : lam ^ 2 ≤ 4 * ℓ) :
    satake ℓ lam * conj (satake ℓ lam) = (ℓ : ℂ) := by
  rw [Complex.mul_conj, normSq_satake h]; simp

theorem norm_satake {ℓ : ℕ} {lam : ℝ} (h : lam ^ 2 ≤ 4 * ℓ) : ‖satake ℓ lam‖ = Real.sqrt ℓ := by
  have h2 : ‖satake ℓ lam‖ ^ 2 = ℓ := by
    rw [← Complex.normSq_eq_norm_sq, normSq_satake h]
  rw [← h2, Real.sqrt_sq (norm_nonneg _)]

/-- **The two-dimensional datum.** For `λ² ≤ 4ℓ`, `Fr = diag(α, ᾱ)` and `Ver = diag(ᾱ, α)` on `ℂ²` form an
`ESWeilDatum ℓ` whose Hecke operator `T = λ` has `λ` as an eigenvalue. -/
theorem exists_datum {ℓ : ℕ} {lam : ℝ} (h : lam ^ 2 ≤ 4 * ℓ) :
    ∃ D : ESWeilDatum ℓ, Module.End.HasEigenvalue D.T (lam : ℂ) := by
  set α := satake ℓ lam with hα
  let d : Fin 2 → ℂ := ![α, conj α]
  let d' : Fin 2 → ℂ := ![conj α, α]
  have hdd0 : α * conj α = ℓ := satake_mul_conj h
  have hdd1 : conj α * α = ℓ := by rw [mul_comm]; exact hdd0
  have hFV : Matrix.toLin' (diagonal d) * Matrix.toLin' (diagonal d') = ((ℓ : ℕ) : Module.End ℂ (Fin 2 → ℂ)) := by
    refine LinearMap.ext fun v => funext fun i => ?_
    fin_cases i <;> simp [Module.End.mul_apply, mulVec_diagonal, d, d', ← mul_assoc, hdd0, hdd1]
  have hVF : Matrix.toLin' (diagonal d') * Matrix.toLin' (diagonal d) = ((ℓ : ℕ) : Module.End ℂ (Fin 2 → ℂ)) := by
    refine LinearMap.ext fun v => funext fun i => ?_
    fin_cases i <;> simp [Module.End.mul_apply, mulVec_diagonal, d, d', ← mul_assoc, hdd0, hdd1]
  have hweil : ∀ μ : ℂ, Module.End.HasEigenvalue (Matrix.toLin' (diagonal d)) μ → ‖μ‖ = Real.sqrt ℓ := by
    intro μ hμ
    obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
    have happ := hv.apply_eq_smul
    have hv0 : v ≠ 0 := hv.2
    by_cases h0 : v 0 = 0
    · have h1 : v 1 ≠ 0 := by
        intro h1; apply hv0; funext i; fin_cases i <;> simp [h0, h1]
      have := congrFun happ 1
      simp [mulVec_diagonal, d] at this
      have hμ' : μ = conj α := (this.resolve_right h1).symm
      rw [hμ', Complex.norm_conj]; exact norm_satake h
    · have := congrFun happ 0
      simp [mulVec_diagonal, d] at this
      have hμ' : μ = α := (this.resolve_right h0).symm
      rw [hμ']; exact norm_satake h
  refine ⟨{ V := Fin 2 → ℂ, Fr := Matrix.toLin' (diagonal d), Ver := Matrix.toLin' (diagonal d'),
            Fr_Ver := hFV, Ver_Fr := hVF, T := Matrix.toLin' (diagonal d) + Matrix.toLin' (diagonal d'),
            T_eq := rfl, weil := hweil }, ?_⟩
  apply Module.End.hasEigenvalue_of_hasEigenvector (x := (Pi.single 0 1 : Fin 2 → ℂ))
  refine ⟨?_, by simp⟩
  rw [Module.End.mem_eigenspace_iff]
  funext i; fin_cases i
  · simp [mulVec_diagonal, d, d', ← satake_add_conj ℓ lam, hα]
  · simp [mulVec_diagonal, d, d']

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Ramanujan on the mass-orthogonal part, at every Hecke prime, gives the Eichler correspondence. -/
theorem eichlerCorrespondence_of_ramanujan {m : ι → ℝ} {B : ℕ → Matrix ι ι ℝ} {primes : Set ℕ}
    (hR : ∀ ℓ ∈ primes, ∀ (v : ι → ℝ) (lam : ℝ), v ≠ 0 → m ⬝ᵥ v = 0 → B ℓ *ᵥ v = lam • v →
      |lam| ≤ 2 * Real.sqrt ℓ) : EichlerCorrespondence m B primes := by
  intro ℓ hℓ v lam hv hperp hev
  have hb := hR ℓ hℓ v lam hv hperp hev
  have h2 : lam ^ 2 ≤ 4 * ℓ := by
    have hs : Real.sqrt ℓ ^ 2 = ℓ := Real.sq_sqrt (Nat.cast_nonneg _)
    nlinarith [abs_nonneg lam, sq_abs lam, Real.sqrt_nonneg (ℓ : ℝ)]
  exact exists_datum h2

/-- **Every level from Ramanujan.** The sealed `pencil_hodge_of_eichler` gives each Brandt level's Hodge hypothesis at
every Hecke prime from Ramanujan on its mass-orthogonal part. -/
theorem test_hodge_of_ramanujan [Nonempty ι] (L : LevelData ι)
    (hR : ∀ ℓ ∈ L.primes, ∀ (v : ι → ℝ) (lam : ℝ), v ≠ 0 → L.m ⬝ᵥ v = 0 → L.B ℓ *ᵥ v = lam • v →
      |lam| ≤ 2 * Real.sqrt ℓ) (ℓ : ℕ) (hℓ : ℓ ∈ L.primes) :
    RH.WeilCS.HodgeHyp (pencilForm L.m (2 * Real.sqrt ℓ) (L.B ℓ)) (fun _ => 1) :=
  pencil_hodge_of_eichler L (eichlerCorrespondence_of_ramanujan hR) ℓ hℓ

end RHIntake.EichlerRam

#print axioms RHIntake.EichlerRam.test_hodge_of_ramanujan
