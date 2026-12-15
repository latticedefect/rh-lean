import Vendor.Whole.Dec14.CdBalance.CdShtuka
import Vendor.FLT.Theorems.Thm_Submodule_exists_ne_zero_natCast_smul_mem_finiteAdeleBox
import Vendor.FLT.Theorems.Thm_QuaternionAlgebra_IsOrder_exists_intCast_eq_nrd_and_exists_intCast_eq_trd
import Vendor.FLT.P2M.Sol.S_CerednikDrinfeld_exists_kernelIdealSet_eq_star_smul_ofFiniteIdele

/-!
# Class number one from Euclidean division

The class set of the FLT tree, `ClassSet U = ℍˣ \ (ℍ ⊗ 𝔸_f)ˣ / U` with `U` the stabilizer of an order `O`, has one element
when every lattice `ofFiniteIdele O g` is principal, `γO`. That holds when `O` is **norm-Euclidean**: every `x ∈ ℍ` is
within reduced norm `< 1` of `O`.

* **the lattice of an idele** (`exists_natCast_smul_mem_of_mem_ofFiniteIdele`, `exists_natCast_mem_ofFiniteIdele`): some
  `N ≠ 0` has `N·L ⊆ O` (so the norms on `L` are discrete) and `N ∈ L` (so `L ≠ 0`); `L` is a right `O`-module
  (the FLT tree's `mul_mem_ofFiniteIdele`);
* **Euclid** (`principal_of_isNormEuclidean`): an element `γ` of least norm in `L \ 0` generates it: for `x ∈ L`, `q ∈ O`
  near `γ⁻¹x` gives `x − γq ∈ L` of norm `nrd γ · nrd(γ⁻¹x − q) < nrd γ`, so `x = γq`;
* **one class** (`classSet_eq_of_isNormEuclidean`, `subsingleton_classSet_of_isNormEuclidean`): `L = γO` is the lattice
  of `diag γ`, so `g` and `1` differ by `ℍˣ` and `U` (`ofFiniteIdele_eq_ofFiniteIdele_iff`);
* **at `q' = 2` and `3`** (`classNumberOne_two`, `classNumberOne_three`): the Hurwitz order (distance `≤ 1/2`, the record's
  `exists_hurwitz_near`) and `Lam1 0` (rounding the `j, k` coordinates to `½ℤ` and then `1, i` to `ℤ`: distance `≤ 7/8`).
-/

set_option autoImplicit false

noncomputable section

open QuaternionAlgebra RH.Thesis.Ricci.CMOrders IsDedekindDomain NumberField
open scoped Quaternion Pointwise TensorProduct
open P2MW.S_CerednikDrinfeld_exists_kernelIdealSet_eq_star_smul_ofFiniteIdele.CerednikDrinfeld.KernelIdealClasses
  (mul_mem_finiteAdeleBox mul_mem_ofFiniteIdele)

namespace RH.CdBalance

section ClassOne

variable {a b : ℚ}

/-- **Norm-Euclidean**: every element of `ℍ[ℚ, a, b]` is within reduced norm `< 1` of `Λ`. -/
def IsNormEuclidean (Λ : Submodule ℤ ℍ[ℚ, a, b]) : Prop := ∀ x : ℍ[ℚ, a, b], ∃ q ∈ Λ, nrd (x - q) < 1

theorem nrd_eq_def (x : ℍ[ℚ, a, b]) : nrd x = x.re ^ 2 - a * x.imI ^ 2 - b * x.imJ ^ 2 + a * b * x.imK ^ 2 := by
  simp only [nrd]

/-- A definite algebra: `nrd x > 0` for `x ≠ 0`. -/
theorem nrd_pos_of_ne_zero (ha : a < 0) (hb : b < 0) {x : ℍ[ℚ, a, b]} (hx : x ≠ 0) : 0 < nrd x := by
  rw [nrd_eq_def]
  have hab : 0 < a * b := mul_pos_of_neg_of_neg ha hb
  have t0 := sq_nonneg x.re
  have t1 := mul_nonneg (neg_nonneg.mpr ha.le) (sq_nonneg x.imI)
  have t2 := mul_nonneg (neg_nonneg.mpr hb.le) (sq_nonneg x.imJ)
  have t3 := mul_nonneg hab.le (sq_nonneg x.imK)
  by_contra h
  rw [not_lt] at h
  have h0 : x.re ^ 2 = 0 := by nlinarith
  have h1 : -a * x.imI ^ 2 = 0 := by nlinarith
  have h2 : -b * x.imJ ^ 2 = 0 := by nlinarith
  have h3 : a * b * x.imK ^ 2 = 0 := by nlinarith
  have e1 : x.imI ^ 2 = 0 := (mul_eq_zero.mp h1).resolve_left (by linarith)
  have e2 : x.imJ ^ 2 = 0 := (mul_eq_zero.mp h2).resolve_left (by linarith)
  have e3 : x.imK ^ 2 = 0 := (mul_eq_zero.mp h3).resolve_left hab.ne'
  exact hx (by ext <;> simp_all)

theorem nrd_smul_rat (c : ℚ) (x : ℍ[ℚ, a, b]) : nrd (c • x) = c ^ 2 * nrd x := by
  simp only [nrd_eq_def, QuaternionAlgebra.re_smul, QuaternionAlgebra.imI_smul, QuaternionAlgebra.imJ_smul,
    QuaternionAlgebra.imK_smul, smul_eq_mul]
  ring

/-- `x · x̄ = nrd x`. -/
theorem algebraMap_eq_mk (r : ℚ) : algebraMap ℚ ℍ[ℚ, a, b] r = (⟨r, 0, 0, 0⟩ : ℍ[ℚ, a, b]) := by
  ext <;> simp

theorem mul_star_eq_nrd (x : ℍ[ℚ, a, b]) : x * star x = algebraMap ℚ ℍ[ℚ, a, b] (nrd x) := by
  rw [algebraMap_eq_mk]
  ext <;> simp [nrd_eq_def] <;> ring

theorem star_mul_eq_nrd (x : ℍ[ℚ, a, b]) : star x * x = algebraMap ℚ ℍ[ℚ, a, b] (nrd x) := by
  rw [algebraMap_eq_mk]
  ext <;> simp [nrd_eq_def] <;> ring

/-- A nonzero element of a definite algebra as a unit, with inverse `x̄ / nrd x`. -/
def unitOfNe (ha : a < 0) (hb : b < 0) (x : ℍ[ℚ, a, b]) (hx : x ≠ 0) : (ℍ[ℚ, a, b])ˣ where
  val := x
  inv := (nrd x)⁻¹ • star x
  val_inv := by
    rw [mul_smul_comm, mul_star_eq_nrd, Algebra.smul_def, ← map_mul,
      inv_mul_cancel₀ (nrd_pos_of_ne_zero ha hb hx).ne', map_one]
  inv_val := by
    rw [smul_mul_assoc, star_mul_eq_nrd, Algebra.smul_def, ← map_mul,
      inv_mul_cancel₀ (nrd_pos_of_ne_zero ha hb hx).ne', map_one]

/-- **Denominators**: some `N ≠ 0` has `N·x ∈ Λ` for every `x` in the lattice of `g`. -/
theorem exists_natCast_smul_mem_of_mem_ofFiniteIdele (Λ : Submodule ℤ ℍ[ℚ, a, b]) (hΛ : IsOrder Λ)
    (g : (ℍ[ℚ, a, b] ⊗[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ) :
    ∃ N : ℕ, N ≠ 0 ∧ ∀ x ∈ Submodule.ofFiniteIdele Λ g, (N : ℚ) • x ∈ Λ := by
  obtain ⟨N, hN0, hN⟩ := Submodule.exists_ne_zero_natCast_smul_mem_finiteAdeleBox Λ hΛ.spanTop
    (g : ℍ[ℚ, a, b] ⊗[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ)
  refine ⟨N, hN0, fun x hx => ?_⟩
  rw [Submodule.mem_ofFiniteIdele_iff, AddSubgroup.mem_map] at hx
  obtain ⟨w, hw, hwx⟩ := hx
  rw [← Submodule.ofFiniteIdele_one Λ hΛ.fg hΛ.spanTop, Submodule.mem_ofFiniteIdele_iff, AddSubgroup.mem_map]
  refine ⟨((N : ℚ) • x) ⊗ₜ[ℚ] (1 : FiniteAdeleRing (𝓞 ℚ) ℚ), ?_, by simp⟩
  rw [← TensorProduct.smul_tmul', ← hwx, AddMonoidHom.coe_mulLeft, ← smul_mul_assoc]
  exact mul_mem_finiteAdeleBox hΛ hN hw

/-- **The lattice of `g` is not zero**: some `N ≠ 0` lies in it. -/
theorem exists_natCast_mem_ofFiniteIdele (Λ : Submodule ℤ ℍ[ℚ, a, b]) (hΛ : IsOrder Λ)
    (g : (ℍ[ℚ, a, b] ⊗[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ) :
    ∃ N : ℕ, N ≠ 0 ∧ ((N : ℚ) • (1 : ℍ[ℚ, a, b])) ∈ Submodule.ofFiniteIdele Λ g := by
  obtain ⟨N, hN0, hN⟩ := Submodule.exists_ne_zero_natCast_smul_mem_finiteAdeleBox Λ hΛ.spanTop
    ((g⁻¹ : (ℍ[ℚ, a, b] ⊗[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ) : ℍ[ℚ, a, b] ⊗[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ)
  refine ⟨N, hN0, ?_⟩
  rw [Submodule.mem_ofFiniteIdele_iff, AddSubgroup.mem_map]
  refine ⟨_, hN, ?_⟩
  rw [AddMonoidHom.coe_mulLeft, mul_smul_comm, Units.mul_inv, ← TensorProduct.smul_tmul',
    Algebra.TensorProduct.one_def]

/-- **Euclid**: for a norm-Euclidean order of a definite algebra, the lattice of every finite idele is principal. -/
theorem principal_of_isNormEuclidean (ha : a < 0) (hb : b < 0) (Λ : Submodule ℤ ℍ[ℚ, a, b]) (hΛ : IsOrder Λ)
    (heuc : IsNormEuclidean Λ) (g : (ℍ[ℚ, a, b] ⊗[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ) :
    ∃ γ : (ℍ[ℚ, a, b])ˣ, Submodule.ofFiniteIdele Λ g = γ • Λ := by
  classical
  set L := Submodule.ofFiniteIdele Λ g
  obtain ⟨N, hN0, hN⟩ := exists_natCast_smul_mem_of_mem_ofFiniteIdele Λ hΛ g
  have hNq : (N : ℚ) ≠ 0 := by exact_mod_cast hN0
  -- the scaled norms on `L` are natural numbers
  have hnat : ∀ x ∈ L, ∃ n : ℕ, (N : ℚ) ^ 2 * nrd x = n := by
    intro x hx
    obtain ⟨⟨m, hm⟩, -⟩ := hΛ.exists_intCast_eq_nrd_and_exists_intCast_eq_trd (hN x hx)
    rw [nrd_smul_rat] at hm
    have hm0 : (0 : ℚ) ≤ m := by
      rw [hm]
      by_cases hx0 : x = 0
      · rw [hx0]; simp
      · exact (mul_pos (pow_pos (by positivity) 2) (nrd_pos_of_ne_zero ha hb hx0)).le
    refine ⟨m.toNat, ?_⟩
    rw [← hm]
    have : (0 : ℤ) ≤ m := by exact_mod_cast hm0
    exact_mod_cast (Int.toNat_of_nonneg this).symm
  obtain ⟨M, hM0, hM⟩ := exists_natCast_mem_ofFiniteIdele Λ hΛ g
  have hM1 : ((M : ℚ) • (1 : ℍ[ℚ, a, b])) ≠ 0 := by
    intro h
    have := congrArg QuaternionAlgebra.re h
    simp at this
    exact hM0 this
  have hex : ∃ n : ℕ, ∃ x ∈ L, x ≠ 0 ∧ (N : ℚ) ^ 2 * nrd x = n := by
    obtain ⟨n, hn⟩ := hnat _ hM
    exact ⟨n, _, hM, hM1, hn⟩
  obtain ⟨γ0, hγL, hγ0, hγn⟩ := Nat.find_spec hex
  have hmin : ∀ x ∈ L, x ≠ 0 → nrd γ0 ≤ nrd x := by
    intro x hx hx0
    obtain ⟨n, hn⟩ := hnat x hx
    have hle := Nat.find_min' hex ⟨x, hx, hx0, hn⟩
    have h1 : (N : ℚ) ^ 2 * nrd γ0 ≤ (N : ℚ) ^ 2 * nrd x := by
      rw [hγn, hn]
      exact_mod_cast hle
    exact le_of_mul_le_mul_left h1 (by positivity)
  let γ := unitOfNe ha hb γ0 hγ0
  have hγpos : 0 < nrd γ0 := nrd_pos_of_ne_zero ha hb hγ0
  refine ⟨γ, le_antisymm (fun x hx => ?_) ?_⟩
  · set γi : ℍ[ℚ, a, b] := ((γ⁻¹ : (ℍ[ℚ, a, b])ˣ) : ℍ[ℚ, a, b]) with hγi
    obtain ⟨q, hq, hlt⟩ := heuc (γi * x)
    have hr : x - γ0 * q ∈ L := L.sub_mem hx (mul_mem_ofFiniteIdele hΛ g hγL hq)
    have hrn : nrd (x - γ0 * q) = nrd γ0 * nrd (γi * x - q) := by
      rw [← nrd_mul]
      congr 1
      rw [mul_sub, ← mul_assoc]
      have h1 : γ0 * γi = 1 := Units.mul_inv γ
      rw [h1, one_mul]
    have hr0 : x - γ0 * q = 0 := by
      by_contra hr0
      have h1 := hmin _ hr hr0
      rw [hrn] at h1
      have : nrd γ0 * nrd (γi * x - q) < nrd γ0 * 1 := mul_lt_mul_of_pos_left hlt hγpos
      linarith
    exact (Submodule.mem_smul_pointwise_iff_exists _ _ _).mpr ⟨q, hq, (sub_eq_zero.mp hr0).symm⟩
  · intro x hx
    obtain ⟨q, hq, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hx
    exact mul_mem_ofFiniteIdele hΛ g hγL hq

/-- **One class**: for a norm-Euclidean order of a definite algebra, every finite idele is in the class of `1`. -/
theorem classSet_eq_of_isNormEuclidean (ha : a < 0) (hb : b < 0) (Λ : Submodule ℤ ℍ[ℚ, a, b]) (hΛ : IsOrder Λ)
    (heuc : IsNormEuclidean Λ) (g : (ℍ[ℚ, a, b] ⊗[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ) :
    ClassSet.mk (Submodule.finiteIdeleStabilizer Λ) g = ClassSet.mk (Submodule.finiteIdeleStabilizer Λ) 1 := by
  obtain ⟨γ, hγ⟩ := principal_of_isNormEuclidean ha hb Λ hΛ heuc g
  have h1 : Submodule.ofFiniteIdele Λ g =
      Submodule.ofFiniteIdele Λ (Submodule.finiteIdeleDiagonal ℍ[ℚ, a, b] γ) := by
    rw [hγ, ← mul_one (Submodule.finiteIdeleDiagonal ℍ[ℚ, a, b] γ), Submodule.ofFiniteIdele_diagonal_mul,
      Submodule.ofFiniteIdele_one Λ hΛ.fg hΛ.spanTop]
  have h2 := (Submodule.ofFiniteIdele_eq_ofFiniteIdele_iff Λ hΛ.fg hΛ.spanTop g _).mp h1
  refine (DoubleCoset.eq _ _ _ _).mpr ⟨Submodule.finiteIdeleDiagonal ℍ[ℚ, a, b] γ⁻¹, ⟨γ⁻¹, rfl⟩, _, h2, ?_⟩
  rw [map_inv]
  group

/-- **Class number one** for a norm-Euclidean order of a definite algebra: the FLT tree's class set has one element. -/
theorem subsingleton_classSet_of_isNormEuclidean (ha : a < 0) (hb : b < 0) (Λ : Submodule ℤ ℍ[ℚ, a, b])
    (hΛ : IsOrder Λ) (heuc : IsNormEuclidean Λ) : Subsingleton (ClassSet (Submodule.finiteIdeleStabilizer Λ)) := by
  refine ⟨fun c d => ?_⟩
  obtain ⟨g, rfl⟩ := ClassSet.mk_surjective c
  obtain ⟨g', rfl⟩ := ClassSet.mk_surjective d
  rw [classSet_eq_of_isNormEuclidean ha hb Λ hΛ heuc g, classSet_eq_of_isNormEuclidean ha hb Λ hΛ heuc g']

/-- **The Hurwitz order is norm-Euclidean** (distance `≤ 1/2`, the record's `exists_hurwitz_near`). -/
theorem isNormEuclidean_hurwitzOrder : IsNormEuclidean hurwitzOrder := by
  intro x
  obtain ⟨h, hh, hle⟩ := DesertOctavian.V172.exists_hurwitz_near (ofH x)
  refine ⟨toH h, (toH_mem_hurwitzOrder).mpr hh, ?_⟩
  have e : x - toH h = toH (ofH x - h) := rfl
  rw [e, nrd_toH]
  linarith

/-- **`q' = 2`: class number one.** The class set of the Hurwitz order of `(−1, −1)` has one element. -/
theorem classNumberOne_two : Subsingleton (ClassSet (Submodule.finiteIdeleStabilizer hurwitzOrder)) :=
  subsingleton_classSet_of_isNormEuclidean (by norm_num) (by norm_num) hurwitzOrder isOrder_hurwitzOrder
    isNormEuclidean_hurwitzOrder

/-- **`Lam1 0` is norm-Euclidean** (distance `≤ 7/8`): round the `j`, `k` coordinates to `½ℤ` with `f₂ = (1+j)/2`,
`f₃ = (i+k)/2`, then the `1`, `i` coordinates to `ℤ` with `f₀ = 1`, `f₁ = i`. -/
theorem isNormEuclidean_Lam1_zero : IsNormEuclidean (Lam1 0) := by
  intro x
  set c2 : ℤ := round (2 * x.imJ)
  set c3 : ℤ := round (2 * x.imK)
  set c0 : ℤ := round (x.re - c2 / 2)
  set c1 : ℤ := round (x.imI - c3 / 2)
  have h2 : |2 * x.imJ - c2| ≤ 1 / 2 := abs_sub_round _
  have h3 : |2 * x.imK - c3| ≤ 1 / 2 := abs_sub_round _
  have h0 : |(x.re - c2 / 2) - c0| ≤ 1 / 2 := abs_sub_round _
  have h1 : |(x.imI - c3 / 2) - c1| ≤ 1 / 2 := abs_sub_round _
  refine ⟨c0 • f0 0 + c1 • f1 0 + c2 • f2 0 + c3 • f3 0, mem_Lam1_vendored.mpr ⟨_, _, _, _, rfl⟩, ?_⟩
  have e : nrd (x - (c0 • f0 0 + c1 • f1 0 + c2 • f2 0 + c3 • f3 0)) =
      ((x.re - c2 / 2) - c0) ^ 2 + ((x.imI - c3 / 2) - c1) ^ 2 + 3 * ((2 * x.imJ - c2) / 2) ^ 2 +
        3 * ((2 * x.imK - c3) / 2) ^ 2 := by
    simp [nrd_eq_def, f0, f1, f2, f3]
    ring
  rw [e]
  have b0 := abs_le.mp h0
  have b1 := abs_le.mp h1
  have b2 := abs_le.mp h2
  have b3 := abs_le.mp h3
  nlinarith [b0.1, b0.2, b1.1, b1.2, b2.1, b2.2, b3.1, b3.2]

/-- **`q' = 3`: class number one.** The class set of `Lam1 0 = ℤ⟨1, i, (1+j)/2, (i+k)/2⟩` in `(−1, −3)` has one
element. -/
theorem classNumberOne_three : Subsingleton (ClassSet (Submodule.finiteIdeleStabilizer (Lam1 0))) :=
  subsingleton_classSet_of_isNormEuclidean (by norm_num) (by norm_num) (Lam1 0) (isOrder_Lam1_vendored 0)
    isNormEuclidean_Lam1_zero

end ClassOne

end RH.CdBalance
