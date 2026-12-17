import Vendor.Nov01.Octavians
import Vendor.Whole.Dec14.CdBalance.CdShtuka

/-!
# The Čerednik–Drinfeld modification at `2` lifted to the octavians

The record's octavians (`RH.Connect.Octavians`: the octonion product of the thesis, the 240 unit octavians in doubled
coordinates, the `E₈` simple roots, `lattice_ring`) carry the same modification as the Hurwitz order at `q' = 2`, one rank
up the Cayley–Dickson ladder:

* **left multiplication by `1 + i`** (`gMul`) is the integer matrix `gMat` with `gMatᵀ gMat = 2` (the norm of `1 + i` is
  `2` and the norm is multiplicative), so `|det gMat| = 2⁴ = 16`;
* **it maps the octavian lattice into itself** (`gMul_simpleRoots`: each `(1 + i)·bᵢ` is an integral combination of the
  simple roots);
* **the octavian modification** (`octInfMod`): `L` the octavian lattice in `ℝ⁸`, `L' = (1 + i)L`, leg `2`, `down = 16`,
  `up = 1`, scale `1/2`, **balanced with `∞` as a leg** (`octInfMod_balancedInf`) and not at the finite leg;
* **the lift** (`gMul_ofQuat`, `oct_lift_two`): on the quaternion line `gMul` is Hamilton's left multiplication by `1 + i`,
  and the octavian modification has the same leg `2` and the same scale `1/2` as the Hurwitz one (`cd_inf_two`), with
  `down = 2⁴` in rank `8` against `2²` in rank `4`.
-/

set_option autoImplicit false

noncomputable section

open Matrix RH.Connect.Octavians RH.CdBalance
open scoped Quaternion

namespace RH.OctavianLift

/-- The octavian `1 + i`, in true coordinates. -/
def g : Oct ℤ := ⟨1, 1, 0, 0, 0, 0, 0, 0⟩

/-- **Left multiplication by `1 + i`**: on doubled coordinates it is `x ↦ g x` (the product is bilinear). -/
def gMul (x : Oct ℤ) : Oct ℤ := Oct.mul g x

/-- The matrix of `gMul`: column `l` is `gMul eₗ`. -/
def gMat : Matrix (Fin 8) (Fin 8) ℤ := Matrix.of fun k l => (gMul (Oct.e l)).toVec k

/-- The doubled coordinates of the simple roots, as rows. -/
def rootMat : Matrix (Fin 8) (Fin 8) ℤ := Matrix.of fun i k => (simpleRoots i).toVec k

theorem gMul_toVec (x : Oct ℤ) : (gMul x).toVec = gMat *ᵥ x.toVec := by
  funext k
  fin_cases k <;>
    simp [gMul, g, Oct.mul, gMat, Oct.e, Oct.toVec, mulVec, dotProduct, Fin.sum_univ_eight] <;> ring

/-- **`1 + i` is a similarity of factor `2`**: `gMatᵀ gMat = 2`. -/
theorem gMat_transpose_mul : ∀ k l : Fin 8, (gMat.transpose * gMat) k l = if k = l then 2 else 0 := by
  decide +kernel

/-- **The simple roots have Gram matrix `2·C(E₈)`** in doubled coordinates. -/
theorem rootMat_mul_transpose : ∀ i j : Fin 8, (rootMat * rootMat.transpose) i j = 2 * cartanE8 i j := by
  decide +kernel

/-- `C(E₈)` is invertible over `ℤ`. -/
theorem cartan_mul_inv : ∀ i j : Fin 8, (cartanE8 * cartanE8Inv) i j = if i = j then 1 else 0 := by
  decide +kernel

/-- **`(1 + i)·bᵢ` is in the octavian lattice**: its coordinates in the simple roots are integral. -/
theorem gMul_simpleRoots : ∀ i : Fin 8, fromCoords (coords (gMul (simpleRoots i))) = gMul (simpleRoots i) := by
  decide +kernel

/-- `|det gMat| = 16`: `det(gMatᵀ gMat) = 2⁸`. -/
theorem det_gMat_sq : gMat.det ^ 2 = 256 := by
  have h : gMat.transpose * gMat = (2 : ℤ) • (1 : Matrix (Fin 8) (Fin 8) ℤ) := by
    ext k l
    rw [gMat_transpose_mul]
    by_cases hkl : k = l <;> simp [hkl]
  have h2 := congrArg Matrix.det h
  rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_smul, Matrix.det_one, Fintype.card_fin] at h2
  rw [sq, h2]
  norm_num

theorem abs_det_gMat : |gMat.det| = 16 := by
  have h := det_gMat_sq
  have h0 : 0 ≤ |gMat.det| := abs_nonneg _
  have h1 : |gMat.det| ^ 2 = 16 ^ 2 := by rw [sq_abs, h]; norm_num
  nlinarith [h1, h0]

/-- The simple roots are independent: `det(rootMat)² = det(2·C(E₈)) ≠ 0`. -/
theorem det_rootMat_ne_zero : rootMat.det ≠ 0 := by
  have h1 : rootMat * rootMat.transpose = (2 : ℤ) • cartanE8 := by
    ext i j
    rw [rootMat_mul_transpose]
    simp
  have h2 : cartanE8 * cartanE8Inv = 1 := by
    ext i j
    rw [cartan_mul_inv]
    by_cases hij : i = j <;> simp [hij, Matrix.one_apply]
  have hc : cartanE8.det ≠ 0 := by
    intro h0
    have h3 := congrArg Matrix.det h2
    rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at h3
    exact zero_ne_one h3
  intro h0
  have h3 := congrArg Matrix.det h1
  rw [Matrix.det_mul, Matrix.det_transpose, h0, zero_mul, Matrix.det_smul, Fintype.card_fin] at h3
  apply hc
  have : (2 : ℤ) ^ 8 ≠ 0 := by norm_num
  exact (mul_eq_zero.mp h3.symm).resolve_left this

/-- Doubled coordinates to true real coordinates. -/
def octReal (x : Oct ℤ) : Fin 8 → ℝ := fun k => (x.toVec k : ℝ) / 2

/-- The rows of the octavian lattice and of its image under `1 + i`. -/
def rootRows : Fin 8 → Fin 8 → ℝ := fun i => octReal (simpleRoots i)
def imgRows : Fin 8 → Fin 8 → ℝ := fun i => octReal (gMul (simpleRoots i))

theorem of_rootRows : Matrix.of rootRows = (2⁻¹ : ℝ) • (rootMat.map (Int.cast : ℤ → ℝ)) := by
  ext i k
  simp [rootRows, octReal, rootMat, div_eq_inv_mul]

theorem of_imgRows : Matrix.of imgRows = Matrix.of rootRows * (gMat.map (Int.cast : ℤ → ℝ)).transpose := by
  ext i k
  simp only [imgRows, octReal, Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply,
    rootRows]
  rw [gMul_toVec]
  simp only [mulVec, dotProduct, Int.cast_sum, Int.cast_mul, Finset.sum_div]
  refine Finset.sum_congr rfl fun l _ => ?_
  ring

theorem det_map_intCast (M : Matrix (Fin 8) (Fin 8) ℤ) : (M.map (Int.cast : ℤ → ℝ)).det = (M.det : ℝ) :=
  (RingHom.map_det (Int.castRingHom ℝ) M).symm

theorem det_rootRows_ne_zero : (Matrix.of rootRows).det ≠ 0 := by
  rw [of_rootRows, Matrix.det_smul, det_map_intCast]
  exact mul_ne_zero (by norm_num) (by exact_mod_cast det_rootMat_ne_zero)

theorem det_imgRows : (Matrix.of imgRows).det = (Matrix.of rootRows).det * (gMat.det : ℝ) := by
  rw [of_imgRows, Matrix.det_mul, Matrix.det_transpose, det_map_intCast]

theorem det_imgRows_ne_zero : (Matrix.of imgRows).det ≠ 0 := by
  rw [det_imgRows]
  refine mul_ne_zero det_rootRows_ne_zero ?_
  have : gMat.det ≠ 0 := by
    intro h0
    have := abs_det_gMat
    rw [h0, abs_zero] at this
    norm_num at this
  exact_mod_cast this

/-- The real basis of the octavian lattice. -/
def octBasis : Module.Basis (Fin 8) ℝ (Fin 8 → ℝ) :=
  basisOfLinearIndependentOfCardEqFinrank (Matrix.linearIndependent_rows_of_det_ne_zero det_rootRows_ne_zero)
    (by simp)

/-- The real basis of `(1 + i)·(octavians)`. -/
def imgBasis : Module.Basis (Fin 8) ℝ (Fin 8 → ℝ) :=
  basisOfLinearIndependentOfCardEqFinrank (Matrix.linearIndependent_rows_of_det_ne_zero det_imgRows_ne_zero)
    (by simp)

theorem octBasis_apply (i : Fin 8) : octBasis i = rootRows i := by
  rw [octBasis, coe_basisOfLinearIndependentOfCardEqFinrank]
  rfl

theorem imgBasis_apply (i : Fin 8) : imgBasis i = imgRows i := by
  rw [imgBasis, coe_basisOfLinearIndependentOfCardEqFinrank]
  rfl

/-- **The octavian lattice** in `ℝ⁸` (true coordinates). -/
abbrev octLat : Submodule ℤ (Fin 8 → ℝ) := Submodule.span ℤ (Set.range octBasis)

/-- **Its image under `1 + i`.** -/
abbrev imgLat : Submodule ℤ (Fin 8 → ℝ) := Submodule.span ℤ (Set.range imgBasis)

theorem octReal_fromCoords (c : Fin 8 → ℤ) : octReal (fromCoords c) = ∑ j, c j • rootRows j := by
  funext k
  have hv : ∀ v : Fin 8 → ℤ, (Oct.ofVec v).toVec = v := by
    intro v
    funext m
    fin_cases m <;> rfl
  simp only [Finset.sum_apply, Pi.smul_apply]
  simp only [zsmul_eq_mul, octReal, fromCoords, hv, rootRows, Int.cast_sum, Int.cast_mul, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

/-- **`(1 + i)` maps the octavian lattice into itself.** -/
theorem imgLat_le : imgLat ≤ octLat := by
  rw [Submodule.span_le]
  rintro _ ⟨i, rfl⟩
  rw [imgBasis_apply, imgRows, ← gMul_simpleRoots i, octReal_fromCoords]
  refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, ?_⟩)
  rw [octBasis_apply]

theorem covolume_imgLat : ZLattice.covolume imgLat = 16 * ZLattice.covolume octLat := by
  rw [covolume_span, covolume_span]
  have h1 : (Matrix.of fun i => imgBasis i) = Matrix.of imgRows := by
    ext i k
    rw [Matrix.of_apply, imgBasis_apply]
    rfl
  have h2 : (Matrix.of fun i => octBasis i) = Matrix.of rootRows := by
    ext i k
    rw [Matrix.of_apply, octBasis_apply]
    rfl
  rw [h1, h2, det_imgRows, abs_mul, mul_comm]
  congr 1
  have := abs_det_gMat
  rw [← Int.cast_abs, this]
  norm_num

/-- **The index is `2⁴ = 16`.** -/
theorem relIndex_imgLat : imgLat.toAddSubgroup.relIndex octLat.toAddSubgroup = 16 := by
  have h := ZLattice.covolume_div_covolume_eq_relIndex imgLat octLat imgLat_le
  have hpos : 0 < ZLattice.covolume octLat := ZLattice.covolume_pos _ _
  rw [covolume_imgLat, mul_div_assoc, div_self hpos.ne', mul_one] at h
  exact_mod_cast h.symm

theorem relIndex_imgLat' : imgLat.toAddSubgroup.relIndex octLat.toAddSubgroup = 2 ^ 4 := by
  rw [relIndex_imgLat]
  norm_num

/-- **The octavian modification at `2`**: `L` the octavian lattice, `L' = (1 + i)L`, leg `2`, scale `1/2`. -/
def octInfMod : InfModification (Fin 8) where
  L := octLat.toAddSubgroup
  L' := imgLat.toAddSubgroup
  legs := {2}
  legs_prime p hp' := by
    rw [Finset.mem_singleton] at hp'
    rw [hp']
    exact Nat.prime_two
  down_ne_zero := by
    rw [inf_eq_right.mpr (Submodule.toAddSubgroup_mono imgLat_le), relIndex_imgLat]
    norm_num
  up_ne_zero := by
    rw [inf_eq_right.mpr (Submodule.toAddSubgroup_mono imgLat_le), AddSubgroup.relIndex_self]
    exact one_ne_zero
  down_legs := by
    rw [inf_eq_right.mpr (Submodule.toAddSubgroup_mono imgLat_le), relIndex_imgLat',
      Nat.primeFactors_pow _ (by norm_num), Nat.prime_two.primeFactors]
  up_legs := by
    rw [inf_eq_right.mpr (Submodule.toAddSubgroup_mono imgLat_le), AddSubgroup.relIndex_self]
    simp
  Lz := octLat
  L'z := imgLat
  L_eq := rfl
  L'_eq := rfl
  scale := 2⁻¹
  scale_pos := by norm_num

/-- **`down = 2⁴`, `up = 1`.** -/
theorem octInfMod_down_up : octInfMod.down = 2 ^ 4 ∧ octInfMod.up = 1 := by
  constructor
  · dsimp only [RH.AbsoluteShtuka.LegModification.down, octInfMod]
    rw [inf_eq_right.mpr (Submodule.toAddSubgroup_mono imgLat_le), relIndex_imgLat']
  · dsimp only [RH.AbsoluteShtuka.LegModification.up, octInfMod]
    rw [inf_eq_right.mpr (Submodule.toAddSubgroup_mono imgLat_le), AddSubgroup.relIndex_self]

/-- **Balanced with `∞` as a leg at scale `1/2`**: `covol(√(1/2)·(1 + i)L) = 2⁻⁴·16·covol L = covol L`. -/
theorem octInfMod_balancedInf : octInfMod.BalancedInf := by
  dsimp only [InfModification.BalancedInf, octInfMod]
  rw [covolume_scaleLattice, covolume_imgLat]
  have h8 : |Real.sqrt (2⁻¹ : ℝ)| ^ Fintype.card (Fin 8) = (16 : ℝ)⁻¹ := by
    rw [abs_of_pos (Real.sqrt_pos.mpr (by norm_num)), Fintype.card_fin, show (8 : ℕ) = 2 * 4 from rfl, pow_mul,
      Real.sq_sqrt (by norm_num)]
    norm_num
  rw [h8, ← mul_assoc, inv_mul_cancel₀ (by norm_num), one_mul]

/-- **Not balanced at the finite leg**: `down = 16 ≠ 1 = up`. -/
theorem octInfMod_not_balanced : ¬ octInfMod.Balanced := by
  rw [RH.AbsoluteShtuka.LegModification.balanced_iff]
  obtain ⟨hd, hu⟩ := octInfMod_down_up
  rw [hd, hu]
  norm_num

/-- The Hamilton quaternion `1 + i`. -/
def oneI : ℍ[ℤ] := ⟨1, 1, 0, 0⟩

/-- **On the quaternion line, `gMul` is Hamilton's left multiplication by `1 + i`.** -/
theorem gMul_ofQuat (p : ℍ[ℤ]) : gMul (ofQuat p) = ofQuat (oneI * p) := by
  rw [ofQuat_mul_vendored]
  rfl

/-- **The lift.** The octavian modification by `1 + i` has leg `2`, `down = 2⁴`, `up = 1`, scale `1/2`, and is balanced
with `∞` as a leg; the Hurwitz order's Čerednik–Drinfeld modification at `2` has the same leg and the same scale, with
`down = 2²` (`cd_inf_two`). -/
theorem oct_lift_two :
    (octInfMod.legs = {2} ∧ octInfMod.down = 2 ^ 4 ∧ octInfMod.up = 1 ∧ octInfMod.scale = (2 : ℝ)⁻¹ ∧
      octInfMod.BalancedInf ∧ ¬ octInfMod.Balanced) ∧
    ∃ γ : (ℍ[ℚ, -1, -1])ˣ, QuaternionAlgebra.nrd (γ : ℍ[ℚ, -1, -1]) = 2 ∧
      ∃ E : InfModification (Fin 4), IsCdInf vHurwitz (γ : ℍ[ℚ, -1, -1]) 2 E ∧ E.down = 2 ^ 2 ∧
        E.scale = (2 : ℝ)⁻¹ := by
  refine ⟨⟨rfl, octInfMod_down_up.1, octInfMod_down_up.2, rfl, octInfMod_balancedInf, octInfMod_not_balanced⟩, ?_⟩
  obtain ⟨γ, hγ, E, hE⟩ := cd_inf_two
  refine ⟨γ, hγ, E, hE, hE.2.2.2.1, ?_⟩
  rw [hE.2.2.2.2.2.1]
  norm_num

end RH.OctavianLift
