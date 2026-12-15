import Vendor.Whole.Dec14.AbsoluteShtuka.AbsoluteShtuka
import Definitions.Def_QuaternionAlgebra_ReducedNorm

/-!
# Čerednik–Drinfeld at the lattice level, with `∞` as a leg

The absolute-shtuka candidate (`RH.AbsoluteShtuka`) wires Čerednik–Drinfeld at the moduli level (`cd_frobenius`: the
one-leg modification at `p` is the shift `c ↦ c·π`) and records that at the lattice level the shift `I ↦ Iπ` is not
balanced at a fixed metric. This file proves that and the fix:

* **the determinant** (`det_mulRight`): on `ℍ[R, a, b]` right multiplication by `x` has determinant `nrd(x)²`, over any
  commutative ring;
* **the index** (`relIndex_mulRight`): for a lattice `I` spanned by a `ℚ`-basis with `Iπ ⊆ I`, `[I : Iπ] = nrd(π)²`;
* **the shift as a modification** (`cdMod`, `cdMod_degChange`, `cdMod_not_balanced`): with `nrd π = q`, `L = I`,
  `L' = Iπ`, legs the primes of `q`: `down = q²`, `up = 1`, change of degree `−2 log q`; never balanced for `q > 1`,
  and rescaling by `ℚ×` moves the degree of a rank-4 lattice only in steps of `4 log q`;
* **`∞` as a leg** (`degChangeInf`, `cdMod_balancedInf_iff`): adding the archimedean term `−(n/2) log c` for the form at
  `∞` scaled by `c`, the shift is balanced exactly at `c = q⁻¹`, i.e. lengths scaled by `q^{−1/2}`, the half twist
  (`cd_length_scale`);
* **the meaning of that scale** (`nrd_mul`, `nrd_mulRight_div`): `x ↦ xπ` multiplies the reduced norm by `q`, so with the
  form at `∞` divided by `q` it is an isometry `(I, nrd) → (Iπ, nrd/q)`.

The `1/2` is the same normalization as the spin circle `|α| = √q` (`RH.FreyStitch.spin_circle`): the Frobenius `π` of norm
`q` is unitary after dividing by `√q`.
-/

set_option autoImplicit false

noncomputable section

open Quaternion QuaternionAlgebra

namespace RH.CdBalance

section Det

variable {R : Type*} [CommRing R] {a b : R}

/-- The matrix of right multiplication by `x` on `ℍ[R, a, b]` in the basis `1, i, j, k`. -/
theorem toMatrix_mulRight (x : ℍ[R, a, b]) :
    LinearMap.toMatrix (basisOneIJK a 0 b) (basisOneIJK a 0 b) (LinearMap.mulRight R x) =
      !![x.re, a * x.imI, b * x.imJ, -(a * b) * x.imK;
         x.imI, x.re, -(b * x.imK), b * x.imJ;
         x.imJ, a * x.imK, x.re, -(a * x.imI);
         x.imK, x.imJ, -x.imI, x.re] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [LinearMap.toMatrix_apply, basisOneIJK, Module.Basis.coe_ofEquivFun]

/-- **`det(x ↦ x·π) = nrd(π)²`** on the quaternion algebra `ℍ[R, a, b]`, over any commutative ring. On the absolute
shtuka it is the index of the Čerednik–Drinfeld shift `I ↦ Iπ`. -/
theorem det_mulRight (x : ℍ[R, a, b]) : LinearMap.det (LinearMap.mulRight R x) = nrd x ^ 2 := by
  rw [← LinearMap.det_toMatrix (basisOneIJK a 0 b), toMatrix_mulRight, Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_four, Matrix.det_fin_three, Fin.succAbove, nrd]
  ring

/-- The reduced norm is multiplicative: `nrd(y x) = nrd(y) nrd(x)`. -/
theorem nrd_mul (x y : ℍ[R, a, b]) : nrd (y * x) = nrd y * nrd x := by
  simp only [nrd, QuaternionAlgebra.re_mul, QuaternionAlgebra.imI_mul, QuaternionAlgebra.imJ_mul,
    QuaternionAlgebra.imK_mul]
  ring

end Det

section Index

variable {a b : ℚ}

/-- **The index of the shift.** For a lattice `I` spanned by a `ℚ`-basis of `ℍ[ℚ, a, b]` and `π` with `nrd π ≠ 0` and
`Iπ ⊆ I`: `[I : Iπ] = nrd(π)²` (Mathlib's `AddSubgroup.relIndex_eq_abs_det` with `det_mulRight`). -/
theorem relIndex_mulRight (bI : Module.Basis (Fin 4) ℚ ℍ[ℚ, a, b]) (π : ℍ[ℚ, a, b]) (hπ : nrd π ≠ 0)
    (hle : (AddSubgroup.closure (Set.range bI)).map (LinearMap.mulRight ℚ π).toAddMonoidHom ≤
      AddSubgroup.closure (Set.range bI)) :
    (((AddSubgroup.closure (Set.range bI)).map (LinearMap.mulRight ℚ π).toAddMonoidHom).relIndex
      (AddSubgroup.closure (Set.range bI)) : ℚ) = nrd π ^ 2 := by
  set f := LinearMap.mulRight ℚ π
  have hdet : LinearMap.det f ≠ 0 := by rw [det_mulRight]; exact pow_ne_zero 2 hπ
  let e : ℍ[ℚ, a, b] ≃ₗ[ℚ] ℍ[ℚ, a, b] := LinearEquiv.ofIsUnitDet (f := f) (v := bI) (v' := bI)
    (by rw [LinearMap.det_toMatrix]; exact isUnit_iff_ne_zero.mpr hdet)
  have he : ∀ x, e x = f x := fun x => rfl
  have h₁ : (AddSubgroup.closure (Set.range bI)).map f.toAddMonoidHom =
      AddSubgroup.closure (Set.range (bI.map e)) := by
    rw [AddMonoidHom.map_closure]
    congr 1
    ext y
    simp [Module.Basis.map_apply, he]
  rw [AddSubgroup.relIndex_eq_abs_det _ _ hle (bI.map e) bI h₁ rfl]
  have : bI.det (bI.map e) = LinearMap.det f := by
    have hc : ⇑(bI.map e) = f ∘ bI := by funext i; simp [Module.Basis.map_apply, he]
    rw [hc, Module.Basis.det_comp, Module.Basis.det_self, mul_one]
  rw [this, det_mulRight, abs_of_nonneg (sq_nonneg _)]

end Index

section Modification

variable {a b : ℚ}

/-- **The Čerednik–Drinfeld shift as a modification.** `L = I`, `L' = Iπ`, legs the primes of `q = nrd π`, for `I`
spanned by a `ℚ`-basis with `Iπ ⊆ I`. -/
def cdMod (bI : Module.Basis (Fin 4) ℚ ℍ[ℚ, a, b]) (π : ℍ[ℚ, a, b]) (q : ℕ) (hq0 : q ≠ 0) (hq : nrd π = q)
    (hle : (AddSubgroup.closure (Set.range bI)).map (LinearMap.mulRight ℚ π).toAddMonoidHom ≤
      AddSubgroup.closure (Set.range bI)) : RH.AbsoluteShtuka.LegModification ℍ[ℚ, a, b] where
  L := AddSubgroup.closure (Set.range bI)
  L' := (AddSubgroup.closure (Set.range bI)).map (LinearMap.mulRight ℚ π).toAddMonoidHom
  legs := q.primeFactors
  legs_prime _ hp := Nat.prime_of_mem_primeFactors hp
  down_ne_zero := by
    rw [inf_eq_right.mpr hle]
    have h := relIndex_mulRight bI π (by rw [hq]; exact_mod_cast hq0) hle
    intro h0
    rw [h0, hq] at h
    push_cast at h
    exact pow_ne_zero 2 (by exact_mod_cast hq0 : (q : ℚ) ≠ 0) h.symm
  up_ne_zero := by rw [inf_eq_right.mpr hle, AddSubgroup.relIndex_self]; exact one_ne_zero
  down_legs := by
    rw [inf_eq_right.mpr hle]
    have h := relIndex_mulRight bI π (by rw [hq]; exact_mod_cast hq0) hle
    rw [hq] at h
    have h' : ((AddSubgroup.closure (Set.range bI)).map (LinearMap.mulRight ℚ π).toAddMonoidHom).relIndex
        (AddSubgroup.closure (Set.range bI)) = q ^ 2 := by exact_mod_cast h
    rw [h', Nat.primeFactors_pow _ two_ne_zero]
  up_legs := by rw [inf_eq_right.mpr hle, AddSubgroup.relIndex_self]; simp

/-- `down = q²` and `up = 1`: the step down is the index `[I : Iπ] = nrd(π)²`, and `Iπ ⊆ I` leaves nothing up. -/
theorem cdMod_down_up (bI : Module.Basis (Fin 4) ℚ ℍ[ℚ, a, b]) (π : ℍ[ℚ, a, b]) (q : ℕ) (hq0 : q ≠ 0)
    (hq : nrd π = q) (hle : (AddSubgroup.closure (Set.range bI)).map (LinearMap.mulRight ℚ π).toAddMonoidHom ≤
      AddSubgroup.closure (Set.range bI)) :
    (cdMod bI π q hq0 hq hle).down = q ^ 2 ∧ (cdMod bI π q hq0 hq hle).up = 1 := by
  constructor
  · show (AddSubgroup.closure (Set.range bI) ⊓
        (AddSubgroup.closure (Set.range bI)).map (LinearMap.mulRight ℚ π).toAddMonoidHom).relIndex
        (AddSubgroup.closure (Set.range bI)) = q ^ 2
    rw [inf_eq_right.mpr hle]
    have h := relIndex_mulRight bI π (by rw [hq]; exact_mod_cast hq0) hle
    rw [hq] at h
    exact_mod_cast h
  · show (AddSubgroup.closure (Set.range bI) ⊓
        (AddSubgroup.closure (Set.range bI)).map (LinearMap.mulRight ℚ π).toAddMonoidHom).relIndex
        ((AddSubgroup.closure (Set.range bI)).map (LinearMap.mulRight ℚ π).toAddMonoidHom) = 1
    rw [inf_eq_right.mpr hle, AddSubgroup.relIndex_self]

/-- **The change of degree at the finite legs is `−2 log q`.** -/
theorem cdMod_degChange (bI : Module.Basis (Fin 4) ℚ ℍ[ℚ, a, b]) (π : ℍ[ℚ, a, b]) (q : ℕ) (hq0 : q ≠ 0)
    (hq : nrd π = q) (hle : (AddSubgroup.closure (Set.range bI)).map (LinearMap.mulRight ℚ π).toAddMonoidHom ≤
      AddSubgroup.closure (Set.range bI)) :
    (cdMod bI π q hq0 hq hle).degChange = -(2 * Real.log q) := by
  obtain ⟨hd, hu⟩ := cdMod_down_up bI π q hq0 hq hle
  rw [RH.AbsoluteShtuka.LegModification.degChange, hd, hu]
  push_cast
  rw [Real.log_one, Real.log_pow]
  ring

/-- **Not balanced at a fixed metric**: the shift is balanced at the finite legs only when `q = 1`. -/
theorem cdMod_not_balanced (bI : Module.Basis (Fin 4) ℚ ℍ[ℚ, a, b]) (π : ℍ[ℚ, a, b]) (q : ℕ) (hq0 : q ≠ 0)
    (hq : nrd π = q) (hle : (AddSubgroup.closure (Set.range bI)).map (LinearMap.mulRight ℚ π).toAddMonoidHom ≤
      AddSubgroup.closure (Set.range bI)) :
    (cdMod bI π q hq0 hq hle).Balanced ↔ q = 1 := by
  rw [RH.AbsoluteShtuka.LegModification.balanced_iff]
  obtain ⟨hd, hu⟩ := cdMod_down_up bI π q hq0 hq hle
  rw [hd, hu, pow_eq_one_iff]
  simp

/-- **Rescaling by `ℚ×` cannot balance it**: scaling a rank-`4` lattice by `t ∈ ℚ×` moves the degree by `4 log |t|`, and
`4 log |t| = 2 log q` would make `q = t²`, a square. For `q` not a square (a prime, the Čerednik–Drinfeld case) no
rational rescaling closes the gap `2 log q`: half a step is missing. -/
theorem rescale_cannot_balance (q : ℕ) (hq : ¬ IsSquare q) (t : ℚ) (ht : t ≠ 0) :
    4 * Real.log |(t : ℝ)| ≠ 2 * Real.log q := by
  intro h
  have hq0 : (q : ℝ) ≠ 0 := by
    rintro h0
    exact hq ⟨0, by exact_mod_cast (by simpa using h0 : q = 0)⟩
  have hpos : 0 < |(t : ℝ)| := abs_pos.mpr (by exact_mod_cast ht)
  have hqpos : (0 : ℝ) < q := lt_of_le_of_ne (Nat.cast_nonneg q) (Ne.symm hq0)
  have h2 : Real.log (|(t : ℝ)| ^ 2) = Real.log q := by rw [Real.log_pow]; push_cast; linarith
  have h3 : |(t : ℝ)| ^ 2 = q := Real.log_injOn_pos (Set.mem_Ioi.mpr (by positivity)) (Set.mem_Ioi.mpr hqpos) h2
  rw [sq_abs] at h3
  have h4 : t ^ 2 = (q : ℚ) := by exact_mod_cast h3
  -- `t² = q` with `t` rational forces `q` to be a square of an integer
  have h5 : IsSquare (q : ℚ) := ⟨t, by rw [← h4, sq]⟩
  exact hq ((Rat.isSquare_natCast_iff).mp h5)

/-- **The archimedean leg.** For a modification of rank-`n` lattices with the form at `∞` scaled by `c > 0` on `L'`
(lengths by `√c`, covolume by `c^{n/2}`), the change of degree with `∞` as a leg: the finite part plus `−(n/2) log c`. -/
def degChangeInf {V : Type*} [AddCommGroup V] (E : RH.AbsoluteShtuka.LegModification V) (n : ℕ) (c : ℝ) : ℝ :=
  E.degChange - (n / 2 : ℝ) * Real.log c

/-- **Balanced with `∞` as a leg**: the shift `I ↦ Iπ` with the form at `∞` scaled by `c > 0` has change of degree `0`
exactly when `c = q⁻¹`. -/
theorem cdMod_balancedInf_iff (bI : Module.Basis (Fin 4) ℚ ℍ[ℚ, a, b]) (π : ℍ[ℚ, a, b]) (q : ℕ) (hq0 : q ≠ 0)
    (hq : nrd π = q) (hle : (AddSubgroup.closure (Set.range bI)).map (LinearMap.mulRight ℚ π).toAddMonoidHom ≤
      AddSubgroup.closure (Set.range bI)) {c : ℝ} (hc : 0 < c) :
    degChangeInf (cdMod bI π q hq0 hq hle) 4 c = 0 ↔ c = (q : ℝ)⁻¹ := by
  rw [degChangeInf, cdMod_degChange]
  have hqpos : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero hq0
  constructor
  · intro h
    have hl : Real.log c = Real.log ((q : ℝ)⁻¹) := by rw [Real.log_inv]; push_cast at h ⊢; linarith
    exact Real.log_injOn_pos (Set.mem_Ioi.mpr hc) (Set.mem_Ioi.mpr (inv_pos.mpr hqpos)) hl
  · rintro rfl
    rw [Real.log_inv]
    push_cast
    ring

/-- **The half twist.** The balancing scale of the form is `q⁻¹`, so lengths scale by `√(q⁻¹) = q^{−1/2}`. -/
theorem cd_length_scale (q : ℕ) (hq0 : q ≠ 0) : Real.sqrt ((q : ℝ)⁻¹) = (q : ℝ) ^ (-(1 / 2 : ℝ)) := by
  have hqpos : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero hq0
  rw [Real.sqrt_eq_rpow, Real.rpow_neg hqpos.le, Real.inv_rpow hqpos.le]

/-- **What the scale means**: right multiplication by `π` multiplies the reduced norm by `nrd π`, so dividing the form
at `∞` by `nrd π` makes `x ↦ xπ` an isometry `(I, nrd) → (Iπ, nrd / nrd π)`. -/
theorem nrd_mulRight_div (π x : ℍ[ℚ, a, b]) (hπ : nrd π ≠ 0) : nrd (x * π) / nrd π = nrd x := by
  rw [nrd_mul, mul_div_assoc, div_self hπ, mul_one]

end Modification

section Lipschitz

/-- Hamilton's quaternions over `ℚ`, `ℍ[ℚ, −1, −1]`. -/
abbrev Ham := ℍ[ℚ, -1, -1]

/-- The basis `1, i, j, k`; its `ℤ`-span is the Lipschitz order. -/
noncomputable def lip : Module.Basis (Fin 4) ℚ Ham := basisOneIJK (-1) 0 (-1)

/-- `π = 1 + i`. -/
def piOneI : Ham := ⟨1, 1, 0, 0⟩

/-- `nrd(1 + i) = 2`. -/
theorem nrd_piOneI : nrd piOneI = ((2 : ℕ) : ℚ) := by simp [nrd, piOneI]; norm_num

/-- `ℤ⟨1, i, j, k⟩ · (1 + i) ⊆ ℤ⟨1, i, j, k⟩`: `1·π = 1 + i`, `i·π = i − 1`, `j·π = j − k`, `k·π = k + j`. -/
theorem lip_mul_le : (AddSubgroup.closure (Set.range lip)).map (LinearMap.mulRight ℚ piOneI).toAddMonoidHom ≤
    AddSubgroup.closure (Set.range lip) := by
  rw [AddSubgroup.map_le_iff_le_comap, AddSubgroup.closure_le]
  rintro _ ⟨j, rfl⟩
  simp only [SetLike.mem_coe, AddSubgroup.mem_comap]
  have m : ∀ i, lip i ∈ AddSubgroup.closure (Set.range lip) := fun i => AddSubgroup.subset_closure ⟨i, rfl⟩
  fin_cases j
  · show (LinearMap.mulRight ℚ piOneI).toAddMonoidHom (lip 0) ∈ _
    have : (LinearMap.mulRight ℚ piOneI).toAddMonoidHom (lip 0) = lip 0 + lip 1 := by
      ext <;> simp [lip, piOneI, basisOneIJK, Module.Basis.coe_ofEquivFun]
    rw [this]; exact add_mem (m 0) (m 1)
  · show (LinearMap.mulRight ℚ piOneI).toAddMonoidHom (lip 1) ∈ _
    have : (LinearMap.mulRight ℚ piOneI).toAddMonoidHom (lip 1) = lip 1 - lip 0 := by
      ext <;> simp [lip, piOneI, basisOneIJK, Module.Basis.coe_ofEquivFun]
    rw [this]; exact sub_mem (m 1) (m 0)
  · show (LinearMap.mulRight ℚ piOneI).toAddMonoidHom (lip 2) ∈ _
    have : (LinearMap.mulRight ℚ piOneI).toAddMonoidHom (lip 2) = lip 2 - lip 3 := by
      ext <;> simp [lip, piOneI, basisOneIJK, Module.Basis.coe_ofEquivFun]
    rw [this]; exact sub_mem (m 2) (m 3)
  · show (LinearMap.mulRight ℚ piOneI).toAddMonoidHom (lip 3) ∈ _
    have : (LinearMap.mulRight ℚ piOneI).toAddMonoidHom (lip 3) = lip 3 + lip 2 := by
      ext <;> simp [lip, piOneI, basisOneIJK, Module.Basis.coe_ofEquivFun]
    rw [this]; exact add_mem (m 3) (m 2)

/-- **Test 1 of the absolute shtuka, at `q' = 2`.** For the Lipschitz order `I = ℤ⟨1, i, j, k⟩` and `π = 1 + i`:
`[I : Iπ] = 4`, `[Iπ : Iπ] = 1`, the change of degree at the finite leg `2` is `−2 log 2`, it is not balanced at a fixed
metric, and with `∞` as a leg it is balanced exactly when the form at `∞` is scaled by `1/2` (lengths by `2^{−1/2}`). -/
theorem lipschitz_shift :
    (cdMod lip piOneI 2 two_ne_zero nrd_piOneI lip_mul_le).down = 4 ∧
      (cdMod lip piOneI 2 two_ne_zero nrd_piOneI lip_mul_le).up = 1 ∧
      (cdMod lip piOneI 2 two_ne_zero nrd_piOneI lip_mul_le).degChange = -(2 * Real.log 2) ∧
      ¬ (cdMod lip piOneI 2 two_ne_zero nrd_piOneI lip_mul_le).Balanced ∧
      ∀ c : ℝ, 0 < c → (degChangeInf (cdMod lip piOneI 2 two_ne_zero nrd_piOneI lip_mul_le) 4 c = 0 ↔ c = 1 / 2) := by
  obtain ⟨hd, hu⟩ := cdMod_down_up lip piOneI 2 two_ne_zero nrd_piOneI lip_mul_le
  refine ⟨by rw [hd]; norm_num, hu, ?_, ?_, fun c hc => ?_⟩
  · rw [cdMod_degChange]; push_cast; ring
  · rw [cdMod_not_balanced]; norm_num
  · rw [cdMod_balancedInf_iff _ _ _ _ _ _ hc]; push_cast; rw [one_div]

end Lipschitz

end RH.CdBalance
