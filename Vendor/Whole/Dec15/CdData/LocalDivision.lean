import Vendor.Whole.Dec14.CdBalance.CdBalance
import Vendor.FLT.Definitions.Def_QuaternionAlgebra_EichlerOrder
import Mathlib.Algebra.QuaternionBasis
import Mathlib.RingTheory.TensorProduct.Basic

/-!
# Local division as anisotropy of the reduced norm

The FLT tree's `IsDefiniteRamifiedExactlyAt a b q` asks that, at every finite place `v`, the local algebra
`ℍ[ℚ, a, b] ⊗[ℚ] ℚ_v` is a division algebra (every nonzero element a unit) exactly when `v` is `q`. This file reduces it
to the reduced norm:

* **base change** (`toLocal`, `toLocalEquiv`): `ℍ[ℚ, a, b] ⊗[ℚ] K ≃ ℍ[K, a, b]` as rings, for any field `K ⊇ ℚ`
  (`1, i, j, k` go to `1, i, j, k`);
* **units are the elements of nonzero norm** (`isUnit_iff_nrd_ne_zero`): in `ℍ[K, a, b]`, `y` is a unit exactly when
  `nrd y ≠ 0` (inverse `ȳ / nrd y`);
* **division is anisotropy** (`forall_isUnit_tensor_iff`): every nonzero element of `ℍ[ℚ, a, b] ⊗[ℚ] K` is a unit exactly
  when `nrd` has no nonzero zero over `K`;
* **the reduction** (`isDefiniteRamifiedExactlyAt_iff`): `IsDefiniteRamifiedExactlyAt a b q` holds exactly when `a < 0`,
  `b < 0`, and at every finite place `v`, `nrd` is anisotropic over `ℚ_v` exactly when `v` is `q`.
-/

set_option autoImplicit false

noncomputable section

open QuaternionAlgebra IsDedekindDomain NumberField
open scoped Quaternion TensorProduct

namespace RH.CdData

section Units

variable {K : Type*} [Field K] {a b : K}

theorem nrd_eq (y : ℍ[K, a, b]) : nrd y = y.re ^ 2 - a * y.imI ^ 2 - b * y.imJ ^ 2 + a * b * y.imK ^ 2 := rfl

theorem coe_eq_mk (r : K) : ((r : K) : ℍ[K, a, b]) = (⟨r, 0, 0, 0⟩ : ℍ[K, a, b]) := by
  ext <;> simp

theorem mul_star_eq_nrd (y : ℍ[K, a, b]) : y * star y = ((nrd y : K) : ℍ[K, a, b]) := by
  rw [coe_eq_mk]
  ext <;> simp [nrd_eq] <;> ring

theorem star_mul_eq_nrd (y : ℍ[K, a, b]) : star y * y = ((nrd y : K) : ℍ[K, a, b]) := by
  rw [coe_eq_mk]
  ext <;> simp [nrd_eq] <;> ring

/-- **Units are the elements of nonzero reduced norm**, over a field. -/
theorem isUnit_iff_nrd_ne_zero (y : ℍ[K, a, b]) : IsUnit y ↔ nrd y ≠ 0 := by
  constructor
  · rintro ⟨u, rfl⟩ h0
    have h1 : nrd (((u⁻¹ : (ℍ[K, a, b])ˣ) : ℍ[K, a, b]) * (u : ℍ[K, a, b])) = (1 : K) := by
      rw [Units.inv_mul]
      simp [nrd_eq]
    rw [RH.CdBalance.nrd_mul, h0, mul_zero] at h1
    exact zero_ne_one h1
  · intro h
    refine ⟨⟨y, (nrd y)⁻¹ • star y, ?_, ?_⟩, rfl⟩
    · rw [mul_smul_comm, mul_star_eq_nrd]
      ext <;> simp [h]
    · rw [smul_mul_assoc, star_mul_eq_nrd]
      ext <;> simp [h]

end Units

section BaseChange

variable (K : Type*) [Field K] [Algebra ℚ K] (a b : ℚ)

theorem rat_smul_mk (r : ℚ) (p₀ p₁ p₂ p₃ : K) :
    (r • (⟨p₀, p₁, p₂, p₃⟩ : ℍ[K, algebraMap ℚ K a, algebraMap ℚ K b])) =
      ⟨algebraMap ℚ K r * p₀, algebraMap ℚ K r * p₁, algebraMap ℚ K r * p₂, algebraMap ℚ K r * p₃⟩ := by
  ext
  · show r • p₀ = _
    rw [Algebra.smul_def]
  · show r • p₁ = _
    rw [Algebra.smul_def]
  · show r • p₂ = _
    rw [Algebra.smul_def]
  · show r • p₃ = _
    rw [Algebra.smul_def]

theorem smul_one_eq (r : ℚ) :
    (r • (1 : ℍ[K, algebraMap ℚ K a, algebraMap ℚ K b])) = ⟨algebraMap ℚ K r, 0, 0, 0⟩ := by
  have h1 : (1 : ℍ[K, algebraMap ℚ K a, algebraMap ℚ K b]) = ⟨1, 0, 0, 0⟩ := rfl
  rw [h1, rat_smul_mk]
  simp

theorem algebraMap_rat_eq (r : ℚ) :
    algebraMap ℚ ℍ[K, algebraMap ℚ K a, algebraMap ℚ K b] r = ⟨algebraMap ℚ K r, 0, 0, 0⟩ := by
  rw [Algebra.algebraMap_eq_smul_one (A := ℍ[K, algebraMap ℚ K a, algebraMap ℚ K b]) r, smul_one_eq]

/-- The images of `i`, `j`, `k` in `ℍ[K, a, b]`. -/
def localBasis : QuaternionAlgebra.Basis ℍ[K, algebraMap ℚ K a, algebraMap ℚ K b] a 0 b where
  i := ⟨0, 1, 0, 0⟩
  j := ⟨0, 0, 1, 0⟩
  k := ⟨0, 0, 0, 1⟩
  i_mul_i := by
    rw [smul_one_eq, zero_smul, add_zero]
    ext <;> simp
  j_mul_j := by
    rw [smul_one_eq]
    ext <;> simp
  i_mul_j := by ext <;> simp
  j_mul_i := by
    rw [zero_smul, zero_sub]
    ext <;> simp

/-- **Base change** `ℍ[ℚ, a, b] ⊗[ℚ] K → ℍ[K, a, b]`. -/
def toLocal : ℍ[ℚ, a, b] ⊗[ℚ] K →ₐ[ℚ] ℍ[K, algebraMap ℚ K a, algebraMap ℚ K b] :=
  Algebra.TensorProduct.lift (localBasis K a b).liftHom
    ((Algebra.ofId K ℍ[K, algebraMap ℚ K a, algebraMap ℚ K b]).restrictScalars ℚ)
    (fun x y => (Algebra.commutes y ((localBasis K a b).liftHom x)).symm)

/-- The inverse of `toLocal`, on coordinates. -/
def fromLocal (y : ℍ[K, algebraMap ℚ K a, algebraMap ℚ K b]) : ℍ[ℚ, a, b] ⊗[ℚ] K :=
  (1 : ℍ[ℚ, a, b]) ⊗ₜ y.re + (⟨0, 1, 0, 0⟩ : ℍ[ℚ, a, b]) ⊗ₜ y.imI +
    (⟨0, 0, 1, 0⟩ : ℍ[ℚ, a, b]) ⊗ₜ y.imJ + (⟨0, 0, 0, 1⟩ : ℍ[ℚ, a, b]) ⊗ₜ y.imK

theorem toLocal_tmul (x : ℍ[ℚ, a, b]) (c : K) :
    toLocal K a b (x ⊗ₜ c) = ⟨algebraMap ℚ K x.re * c, algebraMap ℚ K x.imI * c, algebraMap ℚ K x.imJ * c,
      algebraMap ℚ K x.imK * c⟩ := by
  rw [toLocal]
  erw [Algebra.TensorProduct.lift_tmul]
  rw [AlgHom.coe_restrictScalars', Algebra.ofId_apply, QuaternionAlgebra.Basis.liftHom_apply]
  simp only [QuaternionAlgebra.Basis.lift, localBasis, algebraMap_rat_eq, rat_smul_mk]
  rw [QuaternionAlgebra.algebraMap_eq]
  ext <;> simp

theorem toLocal_fromLocal (y : ℍ[K, algebraMap ℚ K a, algebraMap ℚ K b]) : toLocal K a b (fromLocal K a b y) = y := by
  simp only [fromLocal, map_add, toLocal_tmul]
  ext <;> simp

theorem fromLocal_toLocal (x : ℍ[ℚ, a, b] ⊗[ℚ] K) : fromLocal K a b (toLocal K a b x) = x := by
  induction x using TensorProduct.induction_on with
  | zero => simp [fromLocal]
  | tmul x c =>
    rw [toLocal_tmul]
    simp only [fromLocal]
    have hx : x = x.re • (1 : ℍ[ℚ, a, b]) + x.imI • (⟨0, 1, 0, 0⟩ : ℍ[ℚ, a, b]) +
        x.imJ • (⟨0, 0, 1, 0⟩ : ℍ[ℚ, a, b]) + x.imK • (⟨0, 0, 0, 1⟩ : ℍ[ℚ, a, b]) := by
      ext <;> simp
    conv_rhs => rw [hx]
    simp only [TensorProduct.add_tmul, TensorProduct.smul_tmul]
    simp only [Algebra.smul_def]
  | add x y hx hy =>
    have hfx : ∀ u v : ℍ[K, algebraMap ℚ K a, algebraMap ℚ K b],
        fromLocal K a b (u + v) = fromLocal K a b u + fromLocal K a b v := by
      intro u v
      simp only [fromLocal, QuaternionAlgebra.re_add, QuaternionAlgebra.imI_add, QuaternionAlgebra.imJ_add,
        QuaternionAlgebra.imK_add, TensorProduct.tmul_add]
      abel
    rw [map_add, hfx, hx, hy]

/-- **Base change as a ring isomorphism** `ℍ[ℚ, a, b] ⊗[ℚ] K ≃+* ℍ[K, a, b]`. -/
def toLocalEquiv : ℍ[ℚ, a, b] ⊗[ℚ] K ≃+* ℍ[K, algebraMap ℚ K a, algebraMap ℚ K b] :=
  RingEquiv.ofBijective (toLocal K a b).toRingHom
    ⟨Function.LeftInverse.injective (g := fromLocal K a b) (fromLocal_toLocal K a b),
      Function.RightInverse.surjective (g := fromLocal K a b) (toLocal_fromLocal K a b)⟩

theorem toLocalEquiv_apply (x : ℍ[ℚ, a, b] ⊗[ℚ] K) : toLocalEquiv K a b x = toLocal K a b x := rfl

/-- **Division is anisotropy.** Every nonzero element of `ℍ[ℚ, a, b] ⊗[ℚ] K` is a unit exactly when the reduced norm has
no nonzero zero in `ℍ[K, a, b]`. -/
theorem forall_isUnit_tensor_iff :
    (∀ x : ℍ[ℚ, a, b] ⊗[ℚ] K, x ≠ 0 → IsUnit x) ↔
      ∀ y : ℍ[K, algebraMap ℚ K a, algebraMap ℚ K b], nrd y = 0 → y = 0 := by
  constructor
  · intro h y hy
    by_contra hy0
    have hx0 : (toLocalEquiv K a b).symm y ≠ 0 := by
      intro h0
      apply hy0
      rw [← (toLocalEquiv K a b).apply_symm_apply y, h0, map_zero]
    have hu := (h _ hx0).map (toLocalEquiv K a b)
    rw [RingEquiv.apply_symm_apply, isUnit_iff_nrd_ne_zero] at hu
    exact hu hy
  · intro h x hx
    have hy : toLocalEquiv K a b x ≠ 0 := fun h0 => hx ((toLocalEquiv K a b).map_eq_zero_iff.mp h0)
    have hu : IsUnit (toLocalEquiv K a b x) := (isUnit_iff_nrd_ne_zero _).mpr (fun h0 => hy (h _ h0))
    have := hu.map (toLocalEquiv K a b).symm
    rwa [RingEquiv.symm_apply_apply] at this

/-- **The reduction.** `IsDefiniteRamifiedExactlyAt a b q` holds exactly when `a < 0`, `b < 0`, and at every finite place
`v` the reduced norm is anisotropic over `ℚ_v` exactly when `v` is `q`. -/
theorem isDefiniteRamifiedExactlyAt_iff (q : ℕ) :
    IsDefiniteRamifiedExactlyAt a b q ↔ a < 0 ∧ b < 0 ∧
      ∀ v : HeightOneSpectrum (𝓞 ℚ),
        (∀ y : ℍ[v.adicCompletion ℚ, algebraMap ℚ (v.adicCompletion ℚ) a,
            algebraMap ℚ (v.adicCompletion ℚ) b], nrd y = 0 → y = 0) ↔ ((q : 𝓞 ℚ) ∈ v.asIdeal) := by
  unfold IsDefiniteRamifiedExactlyAt
  constructor
  · rintro ⟨ha, hb, h⟩
    exact ⟨ha, hb, fun v => (forall_isUnit_tensor_iff (v.adicCompletion ℚ) a b).symm.trans (h v)⟩
  · rintro ⟨ha, hb, h⟩
    exact ⟨ha, hb, fun v => (forall_isUnit_tensor_iff (v.adicCompletion ℚ) a b).trans (h v)⟩

end BaseChange

end RH.CdData
