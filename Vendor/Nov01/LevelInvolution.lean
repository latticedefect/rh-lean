-- VENDORED from intake/raw/plans_2026-11-01/levelinv/LevelInvolution.lean@6f42937 (whole file; namespace RH.Thesis.Ricci.LevelInv): the module laid out at Gate A as Plans.Nov01.LevelInvolution, minus the
-- declarations frozen in [], namespaces {} applied, node theorems renamed `_vendored`.
-- Generator: scripts/pipeline/vendor.py unit19. Do not edit; regenerate.
import Vendor.FLT.Theorems.Thm_QuaternionAlgebra_IsEichlerOrder_exists_primeHeckeSet_eq_setOf_mul_of_isDefiniteRamifiedExactlyAt

/-!
# The level Hecke operator on FLT's quaternion class set is an involution fixing the photon (2026-11-01)

At the prime `q'` where the definite algebra `ℍ[ℚ, a, b]` ramifies, FLT's `primeHeckeSet S q'` of an Eichler order `S`
is one coset `π U` (`U` the finite-idele stabiliser of `S`) with `π` normalising `U` and `π * π = diag(q') * u`, `u ∈ U`,
and `classSetHeckeMatrix U (primeHeckeSet S q')` is the matrix of the shift `[x] ↦ [x π]`
(`IsEichlerOrder.exists_primeHeckeSet_eq_setOf_mul_of_isDefiniteRamifiedExactlyAt`). Since `π` normalises `U`, the shift
is `[x] ↦ [x π]` on every representative; since `diag(q')` is central and `[x * u] = [x]`, `[δ x] = [x]`, the shift squares
to the identity. So the level matrix is the permutation matrix of an involution: its square is `1`, it is symmetric, and it
fixes the all-ones vector (the photon). These are the actual-object versions of the fields `T_level_sq` and
`photon_level` of `RH.BrandtTower`, over `ℤ` and cast to `ℂ`. The finiteness of the class set (`Fintype`, needed to
multiply matrices) is a hypothesis.
-/

set_option autoImplicit false

open scoped Quaternion TensorProduct NumberField Pointwise
open IsDedekindDomain QuaternionAlgebra CerednikDrinfeld
open scoped Matrix

namespace RH.Thesis.Ricci.LevelInv

variable {a b : ℚ}

/-- **The shift by a normaliser of `U` is right multiplication on every representative**: `[x] ↦ [x π]`. -/
theorem classSetShift_mk_of_normalizes {U : Subgroup (ℍ[ℚ, a, b] ⊗[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ}
    (π : (ℍ[ℚ, a, b] ⊗[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ)
    (hπ : ∀ u : (ℍ[ℚ, a, b] ⊗[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ, u ∈ U ↔ π * u * π⁻¹ ∈ U)
    (x : (ℍ[ℚ, a, b] ⊗[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ) :
    classSetShift U π (ClassSet.mk U x) = ClassSet.mk U (x * π) := by
  obtain ⟨δ, u, hδ, hu, hout⟩ :=
    DoubleCoset.mk_out_eq_mul (Submodule.finiteIdeleDiagonal ℍ[ℚ, a, b]).range U x
  obtain ⟨δ', rfl⟩ := MonoidHom.mem_range.mp hδ
  have hconj : π⁻¹ * u * π ∈ U := by
    rw [hπ]; simpa [mul_assoc] using hu
  unfold classSetShift
  rw [show (ClassSet.mk U x).out = _ from hout, mul_assoc, mul_assoc, ClassSet.mk_diagonal_mul,
    show u * π = π * (π⁻¹ * u * π) by group, ← mul_assoc, ClassSet.mk_mul_of_mem _ _ hconj]

/-- **The diagonal idele of a rational scalar `q` is central.** -/
theorem mul_finiteIdeleDiagonal_natCast_comm (q : ℕ) (hq : (q : ℚ) ≠ 0)
    (x : (ℍ[ℚ, a, b] ⊗[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ) :
    x * Submodule.finiteIdeleDiagonal ℍ[ℚ, a, b]
        (Units.map (algebraMap ℚ ℍ[ℚ, a, b]).toMonoidHom (Units.mk0 (q : ℚ) hq)) =
      Submodule.finiteIdeleDiagonal ℍ[ℚ, a, b]
        (Units.map (algebraMap ℚ ℍ[ℚ, a, b]).toMonoidHom (Units.mk0 (q : ℚ) hq)) * x := by
  ext
  simp only [Submodule.finiteIdeleDiagonal, Units.val_mul, Units.coe_map, MonoidHom.coe_coe,
    RingHom.toMonoidHom_eq_coe, Units.val_mk0, Algebra.TensorProduct.includeLeftRingHom_apply]
  rw [← Algebra.TensorProduct.algebraMap_apply]
  exact (Algebra.commutes _ _).symm


/-- **The shift by a normaliser `π` with `π * π = diag(q) * u` (`u ∈ U`) is an involution of the class set.** -/
theorem classSetShift_involutive_of_sq {U : Subgroup (ℍ[ℚ, a, b] ⊗[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ}
    (π : (ℍ[ℚ, a, b] ⊗[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ)
    (hπ : ∀ u : (ℍ[ℚ, a, b] ⊗[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ, u ∈ U ↔ π * u * π⁻¹ ∈ U)
    (q : ℕ) (hq : (q : ℚ) ≠ 0)
    (hsq : ∃ u ∈ U, π * π = Submodule.finiteIdeleDiagonal ℍ[ℚ, a, b]
        (Units.map (algebraMap ℚ ℍ[ℚ, a, b]).toMonoidHom (Units.mk0 (q : ℚ) hq)) * u) :
    Function.Involutive (classSetShift U π) := by
  obtain ⟨u, hu, hππ⟩ := hsq
  intro c
  obtain ⟨x, rfl⟩ := ClassSet.mk_surjective c
  rw [classSetShift_mk_of_normalizes π hπ, classSetShift_mk_of_normalizes π hπ, mul_assoc, hππ,
    ← mul_assoc, ClassSet.mk_mul_of_mem _ _ hu, mul_finiteIdeleDiagonal_natCast_comm,
    ClassSet.mk_diagonal_mul]

/-- **The level Hecke matrix is the permutation matrix of the involution `[x] ↦ [x π]`** (definite algebra ramified
exactly at `q'`, `S` an Eichler order; `π ∈ primeHeckeSet S q'` is FLT's uniformiser). -/
theorem levelHecke_isPerm_vendored {q' : ℕ} (hq' : q'.Prime) (hdef : IsDefiniteRamifiedExactlyAt a b q')
    {S : Submodule ℤ ℍ[ℚ, a, b]} {N : ℕ} (hS : IsEichlerOrder S N)
    [DecidableEq (ClassSet (Submodule.finiteIdeleStabilizer S))] :
    ∃ π ∈ primeHeckeSet S q', ∃ σ : Equiv.Perm (ClassSet (Submodule.finiteIdeleStabilizer S)),
      (∀ x : (ℍ[ℚ, a, b] ⊗[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ,
        σ (ClassSet.mk (Submodule.finiteIdeleStabilizer S) x) =
          ClassSet.mk (Submodule.finiteIdeleStabilizer S) (x * π)) ∧
      σ * σ = 1 ∧
      classSetHeckeMatrix (Submodule.finiteIdeleStabilizer S) (primeHeckeSet S q') = σ.permMatrix ℤ := by
  obtain ⟨π, hπS, -, hnorm, hsq, -, hmat, -⟩ :=
    IsEichlerOrder.exists_primeHeckeSet_eq_setOf_mul_of_isDefiniteRamifiedExactlyAt hq' hdef hS
  have hinv := classSetShift_involutive_of_sq π hnorm q' _ hsq
  refine ⟨π, hπS, hinv.toPerm _, fun x => classSetShift_mk_of_normalizes π hnorm x,
    Equiv.ext fun c => hinv c, ?_⟩
  rw [hmat]
  ext i j
  simp only [Matrix.of_apply, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, Option.mem_def,
    Option.some.injEq, Function.Involutive.coe_toPerm]
  by_cases h : classSetShift (Submodule.finiteIdeleStabilizer S) π j = i
  · rw [if_pos h, if_pos (by rw [← h, hinv j])]
  · rw [if_neg h, if_neg (fun h' => h (by rw [← h', hinv i]))]

/-- **The level Hecke matrix squares to the identity** (`T_level_sq`, over `ℤ`). -/
theorem levelHecke_sq_vendored {q' : ℕ} (hq' : q'.Prime) (hdef : IsDefiniteRamifiedExactlyAt a b q')
    {S : Submodule ℤ ℍ[ℚ, a, b]} {N : ℕ} (hS : IsEichlerOrder S N)
    [Fintype (ClassSet (Submodule.finiteIdeleStabilizer S))]
    [DecidableEq (ClassSet (Submodule.finiteIdeleStabilizer S))] :
    classSetHeckeMatrix (Submodule.finiteIdeleStabilizer S) (primeHeckeSet S q') *
      classSetHeckeMatrix (Submodule.finiteIdeleStabilizer S) (primeHeckeSet S q') = 1 := by
  obtain ⟨π, -, σ, -, hσ, hM⟩ := levelHecke_isPerm_vendored hq' hdef hS
  rw [hM, ← Matrix.permMatrix_mul, hσ, Matrix.permMatrix_one]

/-- **The level Hecke matrix fixes the all-ones vector** (`photon_level`, over `ℤ`). -/
theorem levelHecke_mulVec_one_vendored {q' : ℕ} (hq' : q'.Prime) (hdef : IsDefiniteRamifiedExactlyAt a b q')
    {S : Submodule ℤ ℍ[ℚ, a, b]} {N : ℕ} (hS : IsEichlerOrder S N)
    [Fintype (ClassSet (Submodule.finiteIdeleStabilizer S))] :
    classSetHeckeMatrix (Submodule.finiteIdeleStabilizer S) (primeHeckeSet S q') *ᵥ (fun _ => 1) =
      fun _ => 1 := by
  classical
  obtain ⟨π, -, σ, -, -, hM⟩ := levelHecke_isPerm_vendored hq' hdef hS
  rw [hM, Matrix.permMatrix_mulVec]
  rfl

/-- **The level Hecke matrix is symmetric.** -/
theorem levelHecke_transpose_vendored {q' : ℕ} (hq' : q'.Prime) (hdef : IsDefiniteRamifiedExactlyAt a b q')
    {S : Submodule ℤ ℍ[ℚ, a, b]} {N : ℕ} (hS : IsEichlerOrder S N) :
    (classSetHeckeMatrix (Submodule.finiteIdeleStabilizer S) (primeHeckeSet S q')).transpose =
      classSetHeckeMatrix (Submodule.finiteIdeleStabilizer S) (primeHeckeSet S q') := by
  classical
  obtain ⟨π, -, σ, -, hσ, hM⟩ := levelHecke_isPerm_vendored hq' hdef hS
  rw [hM, Matrix.transpose_permMatrix, inv_eq_of_mul_eq_one_right hσ]

/-- **The level Hecke matrix, cast to `ℂ`, squares to the identity** (`T_level_sq`). -/
theorem levelHecke_sq_complex_vendored {q' : ℕ} (hq' : q'.Prime) (hdef : IsDefiniteRamifiedExactlyAt a b q')
    {S : Submodule ℤ ℍ[ℚ, a, b]} {N : ℕ} (hS : IsEichlerOrder S N)
    [Fintype (ClassSet (Submodule.finiteIdeleStabilizer S))]
    [DecidableEq (ClassSet (Submodule.finiteIdeleStabilizer S))] :
    (classSetHeckeMatrix (Submodule.finiteIdeleStabilizer S) (primeHeckeSet S q')).map
        (Int.cast : ℤ → ℂ) *
      (classSetHeckeMatrix (Submodule.finiteIdeleStabilizer S) (primeHeckeSet S q')).map
        (Int.cast : ℤ → ℂ) = 1 := by
  have h : ∀ M : Matrix (ClassSet (Submodule.finiteIdeleStabilizer S))
      (ClassSet (Submodule.finiteIdeleStabilizer S)) ℤ,
      M.map (Int.cast : ℤ → ℂ) = M.map (Int.castRingHom ℂ) := fun _ => rfl
  rw [h, ← Matrix.map_mul, levelHecke_sq_vendored hq' hdef hS, Matrix.map_one _ (map_zero _) (map_one _)]

/-- **The level Hecke matrix, cast to `ℂ`, fixes the all-ones vector** (`photon_level`). -/
theorem levelHecke_mulVec_one_complex_vendored {q' : ℕ} (hq' : q'.Prime) (hdef : IsDefiniteRamifiedExactlyAt a b q')
    {S : Submodule ℤ ℍ[ℚ, a, b]} {N : ℕ} (hS : IsEichlerOrder S N)
    [Fintype (ClassSet (Submodule.finiteIdeleStabilizer S))] :
    (classSetHeckeMatrix (Submodule.finiteIdeleStabilizer S) (primeHeckeSet S q')).map
        (Int.cast : ℤ → ℂ) *ᵥ (fun _ => 1) = fun _ => 1 := by
  classical
  obtain ⟨π, -, σ, -, -, hM⟩ := levelHecke_isPerm_vendored hq' hdef hS
  rw [hM]
  have : (σ.permMatrix ℤ).map (Int.cast : ℤ → ℂ) = σ.permMatrix ℂ := by
    ext i j
    simp only [Matrix.map_apply, PEquiv.toMatrix_apply]
    split_ifs <;> simp
  rw [this, Matrix.permMatrix_mulVec]
  rfl

end RH.Thesis.Ricci.LevelInv
