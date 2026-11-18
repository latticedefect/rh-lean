-- VENDORED from intake/raw/plans_2026-11-17/eisenstein_congruence/EisensteinIndex.lean@3178229cb (whole file, sealed as it is; source sha256 f5ea81b874e86097dcf611bcaf70c3c1333c08998b49305c01c95296c872d51e): only the import lines are mapped to the
-- build's modules.
-- Generator: scripts/seal_whole.py. Do not edit; regenerate.
-- rh-lean's own (2026-11-17), hint H102 (Tom: "see if there is any number theory and stuff I had worked out for RH that
-- could be useful that got flattened or disproved in thesis final", "yeah make tasks for all of these and get them in").
-- The Eisenstein congruence on the sealed Brandt data of `RH.FillM8`: at each certified level `11 ≤ q ≤ 293` the photon
-- line and the cusp lattice span a sublattice of index `numerator((q - 1)/12)`, with cyclic quotient, and the cusp lattice
-- holds a vector on which `T₂` acts as `3 = 2 + 1` modulo that index. The door at the end (Tom: "Yes, write it") is the
-- sealed Brandt–Banach door with its vectors in the span of the congruence vectors; its open input is `hbanach`. Compile:
-- `lake env lean intake/raw/plans_2026-11-17/eisenstein_congruence/EisensteinIndex.lean`.
-- Intake only: not built, not in the DAG.
import Definitions.Def_RH_Tower_FillM8
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.GCDMonoid.Nat
import Mathlib.Data.ZMod.QuotientGroup
import Mathlib.GroupTheory.Index
import Mathlib.Data.Matrix.Mul
import Vendor.Whole.Nov16.RicciHorth
import Vendor.Whole.Nov03.DoorWiden

set_option autoImplicit false

namespace RH.FillM8.BrandtCert.Eisenstein

open RH.FillM8 Matrix

variable {n : ℕ}

/-! ## The lattice: degree, cusp lattice, photon, Hecke operator -/

/-- The degree of an integral vector on the classes of a level: its coordinate sum. -/
def deg : (Fin n → ℤ) →+ ℤ :=
  AddMonoidHom.mk' (fun x => ∑ i, x i) (fun x y => by simp [Finset.sum_add_distrib])

theorem deg_apply (x : Fin n → ℤ) : deg x = ∑ i, x i := rfl

/-- The cusp lattice of a level: the integral vectors of degree zero. -/
def cusp : AddSubgroup (Fin n → ℤ) := (deg (n := n)).ker

theorem mem_cusp {x : Fin n → ℤ} : x ∈ cusp ↔ deg x = 0 := AddMonoidHom.mem_ker

/-- The photon of a level as an integral vector: the masses `12/|Aut|` divided by their gcd, the primitive integral vector
on the line of the mass vector (the photon of the cascade level, the eigenvector of `Bᵀ` for the eigenvalue `3`). -/
def photon (c : BrandtCert n) : Fin n → ℤ := fun i => c.mass i / Finset.univ.gcd c.mass

/-- The Hecke operator `T₂` of a level on integral vectors, `x ↦ Bᵀ x`: the action whose eigenvector for `3` is the mass
vector and which keeps the degree-zero vectors. -/
def hecke (c : BrandtCert n) (x : Fin n → ℤ) : Fin n → ℤ := x ᵥ* Matrix.of c.B

/-- The sublattice `ℤ·v + (cusp lattice)`. -/
def photonLattice (v : Fin n → ℤ) : AddSubgroup (Fin n → ℤ) := AddSubgroup.zmultiples v ⊔ cusp

/-! ## The index: `ℤ·v + cusp = deg⁻¹(ℤ·deg v)` -/

/-- `ℤ·v + (cusp lattice)` is the set of integral vectors whose degree is a multiple of `deg v`. -/
theorem photonLattice_eq_comap (v : Fin n → ℤ) :
    photonLattice v = (AddSubgroup.zmultiples (deg v)).comap deg := by
  apply le_antisymm
  · refine sup_le ?_ ?_
    · rw [AddSubgroup.zmultiples_le]
      exact AddSubgroup.mem_zmultiples (deg v)
    · intro x hx
      rw [AddSubgroup.mem_comap, mem_cusp.mp hx]
      exact zero_mem _
  · intro x hx
    rw [AddSubgroup.mem_comap, AddSubgroup.mem_zmultiples_iff] at hx
    obtain ⟨k, hk⟩ := hx
    have h1 : k • v ∈ AddSubgroup.zmultiples v := AddSubgroup.mem_zmultiples_iff.mpr ⟨k, rfl⟩
    have h2 : x - k • v ∈ (cusp : AddSubgroup (Fin n → ℤ)) := by
      rw [mem_cusp, map_sub, map_zsmul, hk, sub_self]
    have := AddSubgroup.add_mem_sup h1 h2
    rwa [add_sub_cancel] at this

theorem deg_surjective [NeZero n] : Function.Surjective (deg (n := n)) := fun k =>
  ⟨Pi.single 0 k, by simp [deg_apply]⟩

/-- **The index of `ℤ·v + (cusp lattice)` in `ℤⁿ` is `|deg v|`**, for every integral vector `v` (`n ≥ 1`). -/
theorem index_photonLattice [NeZero n] (v : Fin n → ℤ) :
    (photonLattice v).index = (deg v).natAbs := by
  rw [photonLattice_eq_comap, AddSubgroup.index_comap_of_surjective _ deg_surjective, Int.index_zmultiples]

/-- **The quotient `ℤⁿ / (ℤ·v + cusp)` is cyclic of order `|deg v|`**: the content of the Smith form
`diag(1, …, 1, |deg v|)` of the matrix whose columns are `v` and a basis of the cusp lattice. -/
theorem quotient_photonLattice [NeZero n] (v : Fin n → ℤ) :
    Nonempty ((Fin n → ℤ) ⧸ photonLattice v ≃+ ZMod (deg v).natAbs) := by
  let φ : (Fin n → ℤ) →+ ℤ ⧸ AddSubgroup.zmultiples (deg v) :=
    (QuotientAddGroup.mk' (AddSubgroup.zmultiples (deg v))).comp deg
  have hφ : Function.Surjective φ :=
    (QuotientAddGroup.mk'_surjective _).comp deg_surjective
  have hker : photonLattice v = φ.ker := by
    rw [photonLattice_eq_comap, ← AddMonoidHom.comap_ker, QuotientAddGroup.ker_mk']
  exact ⟨(QuotientAddGroup.quotientAddEquivOfEq hker).trans
    ((QuotientAddGroup.quotientKerEquivOfSurjective φ hφ).trans (Int.quotientZMultiplesEquivZMod (deg v)))⟩

/-! ## The Hecke operator on the two pieces (from the sealed checks `Good`) -/

section Hecke

variable (c : BrandtCert n) {q : ℕ}

theorem hecke_sub (x y : Fin n → ℤ) : hecke c (x - y) = hecke c x - hecke c y := by
  simp [hecke, Matrix.sub_vecMul]

theorem hecke_zsmul (k : ℤ) (x : Fin n → ℤ) : hecke c (k • x) = k • hecke c x := by
  funext j
  simp only [hecke, vecMul, dotProduct, Matrix.of_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

/-- At a good level, `T₂` multiplies the degree by `3` (the rows of `B` sum to `3`). -/
theorem deg_hecke (hg : c.Good q) (x : Fin n → ℤ) : deg (hecke c x) = 3 * deg x := by
  simp only [deg_apply, hecke, vecMul, dotProduct, Matrix.of_apply]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, c.good_row hg, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

/-- At a good level, `T₂` keeps the cusp lattice. -/
theorem hecke_mem_cusp (hg : c.Good q) {x : Fin n → ℤ} (hx : x ∈ cusp) : hecke c x ∈ cusp := by
  rw [mem_cusp] at hx ⊢
  rw [deg_hecke c hg, hx, mul_zero]

theorem gcd_mass_ne_zero (hg : c.Good q) (i₀ : Fin n) : Finset.univ.gcd c.mass ≠ 0 := by
  intro h
  rw [Finset.gcd_eq_zero_iff] at h
  exact (c.good_pos hg i₀).ne' (h i₀ (Finset.mem_univ _))

/-- At a good level, the photon is the eigenvector of `T₂` for `3`: `Bᵀ v = 3 v` (from `mᵢ Bᵢⱼ = mⱼ Bⱼᵢ`). -/
theorem hecke_photon (hg : c.Good q) : hecke c (photon c) = (3 : ℤ) • photon c := by
  funext j
  have hG := gcd_mass_ne_zero c hg j
  set G := Finset.univ.gcd c.mass
  have hdvd : ∀ i, G ∣ c.mass i := fun i => Finset.gcd_dvd (Finset.mem_univ i)
  apply mul_left_cancel₀ hG
  simp only [hecke, vecMul, dotProduct, Matrix.of_apply, photon, Pi.smul_apply, smul_eq_mul]
  rw [Finset.mul_sum]
  calc ∑ i, G * (c.mass i / G * c.B i j) = ∑ i, c.mass j * c.B j i := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← mul_assoc, Int.mul_ediv_cancel' (hdvd i), c.good_sa hg i j]
    _ = c.mass j * 3 := by rw [← Finset.mul_sum, c.good_row hg j]
    _ = G * (3 * (c.mass j / G)) := by rw [mul_left_comm, Int.mul_ediv_cancel' (hdvd j), mul_comm]

/-- At a good level the photon is primitive: its coordinates have gcd `1`. -/
theorem gcd_photon (hg : c.Good q) (i₀ : Fin n) : Finset.univ.gcd (photon c) = 1 := by
  obtain ⟨g', hg', hgcd⟩ := Finset.extract_gcd c.mass (Finset.univ_nonempty_iff.mpr ⟨i₀⟩)
  have hG := gcd_mass_ne_zero c hg i₀
  have : photon c = g' := by
    funext b
    simp only [photon]
    rw [hg' b (Finset.mem_univ _), Int.mul_ediv_cancel_left _ hG]
  rw [this, hgcd]

/-- The Eisenstein congruence vector at the class `i₀`: `w = N·e_{i₀} − v`, `N = deg v`, `v` the photon. -/
def congrVec (i₀ : Fin n) : Fin n → ℤ := deg (photon c) • Pi.single i₀ 1 - photon c

/-- **The Eisenstein congruence on the cusp lattice.** At a good level, with `N = deg v` the degree of the photon `v`,
the vector `w = N·e_{i₀} − v` lies in the cusp lattice, `T₂ w − 3 w = N·u` for some `u` in the cusp lattice, and no
integer `r ≠ ±1` dividing `N` divides every coordinate of `w`. So for every prime `r ∣ N`, `w` is a nonzero vector of the
cusp lattice modulo `r` on which `T₂` acts as `3 = 2 + 1`, the photon's eigenvalue. On the proof path: the photon line,
where `ζ` sits on a level, is coupled to the cusp lattice modulo `N`; the metric separation of the two (the clip's
`B`-orthogonality to the photon) does not see this coupling. -/
theorem eisenstein_congruence (hg : c.Good q) (i₀ : Fin n) :
    congrVec c i₀ ∈ cusp ∧
    (∃ u ∈ (cusp : AddSubgroup (Fin n → ℤ)),
      hecke c (congrVec c i₀) - (3 : ℤ) • congrVec c i₀ = deg (photon c) • u) ∧
    ∀ r : ℤ, r ∣ deg (photon c) → (∀ i, r ∣ congrVec c i₀ i) → IsUnit r := by
  have he : deg (Pi.single i₀ (1 : ℤ)) = 1 := by simp [deg_apply]
  refine ⟨?_, ⟨hecke c (Pi.single i₀ 1) - (3 : ℤ) • Pi.single i₀ 1, ?_, ?_⟩, ?_⟩
  · rw [mem_cusp, congrVec, map_sub, map_zsmul, he, smul_eq_mul, mul_one, sub_self]
  · rw [mem_cusp, map_sub, deg_hecke c hg, map_zsmul, he, smul_eq_mul, sub_self]
  · rw [congrVec, hecke_sub, hecke_zsmul, hecke_photon c hg]
    funext j
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  · intro r hr hw
    have hv : ∀ i, r ∣ photon c i := by
      intro i
      have : photon c i = deg (photon c) * (Pi.single i₀ (1 : ℤ) : Fin n → ℤ) i - congrVec c i₀ i := by
        simp [congrVec]
      rw [this]
      exact dvd_sub (dvd_mul_of_dvd_left hr _) (hw i)
    have : r ∣ Finset.univ.gcd (photon c) := Finset.dvd_gcd fun i _ => hv i
    rw [gcd_photon c hg i₀] at this
    exact isUnit_of_dvd_one this

end Hecke

/-! ## The certified levels: the photon's degree is `numerator((q − 1)/12)` -/

/-- At a level whose photon has degree `numerator((q − 1)/12)`, the photon line and the cusp lattice span a sublattice of
index `numerator((q − 1)/12)` with cyclic quotient. -/
theorem index_eq_num [NeZero n] (c : BrandtCert n) (q : ℕ) (h : deg (photon c) = (((q : ℚ) - 1) / 12).num) :
    (photonLattice (photon c)).index = (((q : ℚ) - 1) / 12).num.natAbs ∧
    Nonempty ((Fin n → ℤ) ⧸ photonLattice (photon c) ≃+ ZMod (((q : ℚ) - 1) / 12).num.natAbs) := by
  rw [← h]
  exact ⟨index_photonLattice _, quotient_photonLattice _⟩

/-- The kernel check at each certified level: `deg (photon c_q) = numerator((q − 1)/12)`. -/
abbrev MazurDeg (c : BrandtCert n) (q : ℕ) : Prop := deg (photon c) = (((q : ℚ) - 1) / 12).num

theorem mazur11 : MazurDeg c11 11 := by decide +kernel
theorem mazur13 : MazurDeg c13 13 := by decide +kernel
theorem mazur17 : MazurDeg c17 17 := by decide +kernel
theorem mazur19 : MazurDeg c19 19 := by decide +kernel
theorem mazur23 : MazurDeg c23 23 := by decide +kernel
theorem mazur29 : MazurDeg c29 29 := by decide +kernel
theorem mazur31 : MazurDeg c31 31 := by decide +kernel
theorem mazur37 : MazurDeg c37 37 := by decide +kernel
theorem mazur41 : MazurDeg c41 41 := by decide +kernel
theorem mazur43 : MazurDeg c43 43 := by decide +kernel
theorem mazur47 : MazurDeg c47 47 := by decide +kernel
theorem mazur53 : MazurDeg c53 53 := by decide +kernel
theorem mazur59 : MazurDeg c59 59 := by decide +kernel
theorem mazur61 : MazurDeg c61 61 := by decide +kernel
theorem mazur67 : MazurDeg c67 67 := by decide +kernel
theorem mazur71 : MazurDeg c71 71 := by decide +kernel
theorem mazur73 : MazurDeg c73 73 := by decide +kernel
theorem mazur79 : MazurDeg c79 79 := by decide +kernel
theorem mazur83 : MazurDeg c83 83 := by decide +kernel
theorem mazur89 : MazurDeg c89 89 := by decide +kernel
theorem mazur97 : MazurDeg c97 97 := by decide +kernel
theorem mazur101 : MazurDeg c101 101 := by decide +kernel
theorem mazur103 : MazurDeg c103 103 := by decide +kernel
theorem mazur107 : MazurDeg c107 107 := by decide +kernel
theorem mazur109 : MazurDeg c109 109 := by decide +kernel
theorem mazur113 : MazurDeg c113 113 := by decide +kernel
theorem mazur127 : MazurDeg c127 127 := by decide +kernel
theorem mazur131 : MazurDeg c131 131 := by decide +kernel
theorem mazur137 : MazurDeg c137 137 := by decide +kernel
theorem mazur139 : MazurDeg c139 139 := by decide +kernel
theorem mazur149 : MazurDeg c149 149 := by decide +kernel
theorem mazur151 : MazurDeg c151 151 := by decide +kernel
theorem mazur157 : MazurDeg c157 157 := by decide +kernel
theorem mazur163 : MazurDeg c163 163 := by decide +kernel
theorem mazur167 : MazurDeg c167 167 := by decide +kernel
theorem mazur173 : MazurDeg c173 173 := by decide +kernel
theorem mazur179 : MazurDeg c179 179 := by decide +kernel
theorem mazur181 : MazurDeg c181 181 := by decide +kernel
theorem mazur191 : MazurDeg c191 191 := by decide +kernel
theorem mazur193 : MazurDeg c193 193 := by decide +kernel
theorem mazur197 : MazurDeg c197 197 := by decide +kernel
theorem mazur199 : MazurDeg c199 199 := by decide +kernel
theorem mazur211 : MazurDeg c211 211 := by decide +kernel
theorem mazur223 : MazurDeg c223 223 := by decide +kernel
theorem mazur227 : MazurDeg c227 227 := by decide +kernel
theorem mazur229 : MazurDeg c229 229 := by decide +kernel
theorem mazur233 : MazurDeg c233 233 := by decide +kernel
theorem mazur239 : MazurDeg c239 239 := by decide +kernel
theorem mazur241 : MazurDeg c241 241 := by decide +kernel
theorem mazur251 : MazurDeg c251 251 := by decide +kernel
theorem mazur257 : MazurDeg c257 257 := by decide +kernel
theorem mazur263 : MazurDeg c263 263 := by decide +kernel
theorem mazur269 : MazurDeg c269 269 := by decide +kernel
theorem mazur271 : MazurDeg c271 271 := by decide +kernel
theorem mazur277 : MazurDeg c277 277 := by decide +kernel
theorem mazur281 : MazurDeg c281 281 := by decide +kernel
theorem mazur283 : MazurDeg c283 283 := by decide +kernel
theorem mazur293 : MazurDeg c293 293 := by decide +kernel

/-- **The index at level `167`**: `ℤ·photon + cusp` has index `83 = numerator(166/12)` in `ℤ¹⁵`, cyclic quotient. -/
theorem index167 : (photonLattice (photon c167)).index = 83 ∧
    Nonempty ((Fin 15 → ℤ) ⧸ photonLattice (photon c167) ≃+ ZMod 83) := by
  have := index_eq_num c167 167 mazur167
  have h83 : ((((167 : ℕ) : ℚ) - 1) / 12).num.natAbs = 83 := by decide +kernel
  rwa [h83] at this

/-- **The Eisenstein congruence at level `167`**: `w = 83·e₀ − v` in the cusp lattice with `T₂ w ≡ 3 w` modulo `83` times
the cusp lattice, and `w` not divisible by `83`. -/
theorem eisenstein_congruence167 :
    congrVec c167 0 ∈ cusp ∧
    (∃ u ∈ (cusp : AddSubgroup (Fin 15 → ℤ)),
      hecke c167 (congrVec c167 0) - (3 : ℤ) • congrVec c167 0 = (83 : ℤ) • u) ∧
    ∀ r : ℤ, r ∣ 83 → (∀ i, r ∣ congrVec c167 0 i) → IsUnit r := by
  have h83 : deg (photon c167) = 83 := by decide +kernel
  have := eisenstein_congruence c167 good167 0
  rwa [h83] at this

/-! ## The door: the Brandt–Banach door with its vectors in the span of the congruence vectors -/

/-- The cusp component of the class `i` over the reals: the congruence vector `w = N·eᵢ − v` divided by the modulus
`N = deg v`. -/
noncomputable def cuspClass (c : BrandtCert n) (i : Fin n) : Fin n → ℝ :=
  fun j => (congrVec c i j : ℝ) / (deg (photon c) : ℝ)

/-- `wᵢ / N = eᵢ − v / N`: the class vector minus its component on the photon line along the cusp lattice. -/
theorem cuspClass_eq (c : BrandtCert n) (i : Fin n) (hN : deg (photon c) ≠ 0) :
    cuspClass c i = fun j => (Pi.single i (1 : ℝ) : Fin n → ℝ) j - (photon c j : ℝ) / (deg (photon c) : ℝ) := by
  have hN' : (deg (photon c) : ℝ) ≠ 0 := by exact_mod_cast hN
  funext j
  rcases eq_or_ne j i with rfl | h
  · simp only [cuspClass, congrVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same, mul_one]
    push_cast
    field_simp
  · simp only [cuspClass, congrVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_of_ne h, mul_zero,
      zero_sub]
    push_cast
    ring

/-- At a good level the cusp component of every class has coordinate sum `0`. -/
theorem sum_cuspClass {q : ℕ} (c : BrandtCert n) (hg : c.Good q) (i : Fin n) : ∑ j, cuspClass c i j = 0 := by
  have h := mem_cusp.mp (eisenstein_congruence c hg i).1
  rw [deg_apply] at h
  have h' : (∑ j, (congrVec c i j : ℝ)) = 0 := by exact_mod_cast h
  simp only [cuspClass]
  rw [← Finset.sum_div, h', zero_div]

/-- A real combination of the cusp components of the classes. -/
noncomputable def congrSpan (c : BrandtCert n) (a : Fin n → ℝ) : Fin n → ℝ := ∑ i, a i • cuspClass c i

theorem sum_congrSpan {q : ℕ} (c : BrandtCert n) (hg : c.Good q) (a : Fin n → ℝ) : ∑ j, congrSpan c a j = 0 := by
  simp only [congrSpan, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, sum_cuspClass c hg, mul_zero, Finset.sum_const_zero]

/-- The cascade levels of a sequence of Brandt certificates good at primes `q k ≠ 2`. -/
noncomputable def congrLevels (nk : ℕ → ℕ) (c : (k : ℕ) → BrandtCert (nk k)) (q : ℕ → ℕ)
    (hq : ∀ k, (q k).Prime) (hq2 : ∀ k, q k ≠ 2) (hg : ∀ k, (c k).Good (q k)) :
    ℕ → RH.CascadeBridge.CascadeLevel :=
  fun k => (c k).cascadeLevel (hq k) (hq2 k) (hg k)

/-- The door's vectors: at step `n`, level `k` and window `g`, the combination `a n k g` of the cusp components of the
classes of level `k`. -/
noncomputable def congrU (nk : ℕ → ℕ) (c : (k : ℕ) → BrandtCert (nk k)) (q : ℕ → ℕ)
    (hq : ∀ k, (q k).Prime) (hq2 : ∀ k, q k ≠ 2) (hg : ∀ k, (c k).Good (q k))
    (a : ℕ → (k : ℕ) → (ℝ → ℝ) → Fin (nk k) → ℝ) :
    ℕ → ∀ k : ℕ, (ℝ → ℝ) → (congrLevels nk c q hq hq2 hg k).V :=
  fun n k g => congrSpan (c k) (a n k g)

/-- The door's vectors are orthogonal to the photon in every level's form. -/
theorem congrU_orth (nk : ℕ → ℕ) (c : (k : ℕ) → BrandtCert (nk k)) (q : ℕ → ℕ)
    (hq : ∀ k, (q k).Prime) (hq2 : ∀ k, q k ≠ 2) (hg : ∀ k, (c k).Good (q k))
    (a : ℕ → (k : ℕ) → (ℝ → ℝ) → Fin (nk k) → ℝ) (n k : ℕ) (g : ℝ → ℝ) :
    (congrLevels nk c q hq hq2 hg k).B (congrU nk c q hq hq2 hg a n k g) (congrLevels nk c q hq hq2 hg k).H = 0 := by
  have := (c k).nonempty (hq k) (hg k)
  have h := RH.RicciHorth.esForm_mass ((c k).toLevelData (hq k) (hq2 k) (hg k)) (congrSpan (c k) (a n k g))
  show ((c k).toLevelData (hq k) (hq2 k) (hg k)).toCascadeLevel.B (congrSpan (c k) (a n k g))
      ((c k).toLevelData (hq k) (hq2 k) (hg k)).toCascadeLevel.H = 0
  rw [h, sum_congrSpan (c k) (hg k), zero_mul]

/-- **The Eisenstein-congruence door.** Let `c k` be Brandt certificates good at primes `q k ≠ 2` and `a n k g` real
coefficients on the classes of level `k`; put `U n k g = Σᵢ a n k g i · wᵢ / N_k`, a combination of the congruence
vectors over the modulus. If for every `n ≥ 2` and every pole-free window `g` of level `n + 1` there is `κ ∈ [0, 1)`
with `|−B_{k+1}(U, U) − weilForm n g| ≤ κ |−B_k(U, U) − weilForm n g|` at every `k`, then `RiemannHypothesis`. On the
proof path: the widening step through the Brandt–Banach door, with its photon-orthogonality supplied by the cusp lattice
the congruence vectors span; the contraction `hbanach` is the open input. -/
theorem rh_of_congruence_banach (nk : ℕ → ℕ) (c : (k : ℕ) → BrandtCert (nk k)) (q : ℕ → ℕ)
    (hq : ∀ k, (q k).Prime) (hq2 : ∀ k, q k ≠ 2) (hg : ∀ k, (c k).Good (q k))
    (a : ℕ → (k : ℕ) → (ℝ → ℝ) → Fin (nk k) → ℝ)
    (hbanach : ∀ n : ℕ, 2 ≤ n → ∀ g : ℝ → ℝ, RH.Thesis.IsWindow ((n : ℝ) + 1) g → RH.Thesis.poleMoment g = 0 →
      ∃ κ : ℝ, 0 ≤ κ ∧ κ < 1 ∧
        ∀ k, |(-(congrLevels nk c q hq hq2 hg (k + 1)).B (congrU nk c q hq hq2 hg a n (k + 1) g)
                (congrU nk c q hq hq2 hg a n (k + 1) g)) - RH.Thesis.weilForm (n : ℝ) g|
          ≤ κ * |(-(congrLevels nk c q hq hq2 hg k).B (congrU nk c q hq hq2 hg a n k g)
                (congrU nk c q hq hq2 hg a n k g)) - RH.Thesis.weilForm (n : ℝ) g|) :
    RiemannHypothesis :=
  RH.Plans.DoorWiden.rh_of_brandt_banach (congrLevels nk c q hq hq2 hg) (congrU nk c q hq hq2 hg a)
    (fun n _ g _ _ k => congrU_orth nk c q hq hq2 hg a n k g) hbanach

end RH.FillM8.BrandtCert.Eisenstein

#print axioms RH.FillM8.BrandtCert.Eisenstein.rh_of_congruence_banach
#print axioms RH.FillM8.BrandtCert.Eisenstein.congrU_orth
#print axioms RH.FillM8.BrandtCert.Eisenstein.cuspClass_eq
#print axioms RH.FillM8.BrandtCert.Eisenstein.index_photonLattice
#print axioms RH.FillM8.BrandtCert.Eisenstein.quotient_photonLattice
#print axioms RH.FillM8.BrandtCert.Eisenstein.hecke_photon
#print axioms RH.FillM8.BrandtCert.Eisenstein.eisenstein_congruence
#print axioms RH.FillM8.BrandtCert.Eisenstein.index_eq_num
#print axioms RH.FillM8.BrandtCert.Eisenstein.mazur11
#print axioms RH.FillM8.BrandtCert.Eisenstein.mazur13
#print axioms RH.FillM8.BrandtCert.Eisenstein.mazur17
#print axioms RH.FillM8.BrandtCert.Eisenstein.mazur19
#print axioms RH.FillM8.BrandtCert.Eisenstein.mazur23
#print axioms RH.FillM8.BrandtCert.Eisenstein.mazur29
#print axioms RH.FillM8.BrandtCert.Eisenstein.mazur31
#print axioms RH.FillM8.BrandtCert.Eisenstein.mazur37
#print axioms RH.FillM8.BrandtCert.Eisenstein.mazur41
#print axioms RH.FillM8.BrandtCert.Eisenstein.mazur43
#print axioms RH.FillM8.BrandtCert.Eisenstein.mazur47
#print axioms RH.FillM8.BrandtCert.Eisenstein.mazur53
#print axioms RH.FillM8.BrandtCert.Eisenstein.mazur59
#print axioms RH.FillM8.BrandtCert.Eisenstein.mazur61
#print axioms RH.FillM8.BrandtCert.Eisenstein.mazur67
#print axioms RH.FillM8.BrandtCert.Eisenstein.mazur71
#print axioms RH.FillM8.BrandtCert.Eisenstein.mazur73
#print axioms RH.FillM8.BrandtCert.Eisenstein.mazur79
#print axioms RH.FillM8.BrandtCert.Eisenstein.mazur83
#print axioms RH.FillM8.BrandtCert.Eisenstein.mazur89
#print axioms RH.FillM8.BrandtCert.Eisenstein.mazur97
#print axioms RH.FillM8.BrandtCert.Eisenstein.mazur101
#print axioms RH.FillM8.BrandtCert.Eisenstein.mazur103
#print axioms RH.FillM8.BrandtCert.Eisenstein.mazur107
#print axioms RH.FillM8.BrandtCert.Eisenstein.mazur109
#print axioms RH.FillM8.BrandtCert.Eisenstein.mazur113
#print axioms RH.FillM8.BrandtCert.Eisenstein.mazur127
#print axioms RH.FillM8.BrandtCert.Eisenstein.mazur131
#print axioms RH.FillM8.BrandtCert.Eisenstein.mazur137
#print axioms RH.FillM8.BrandtCert.Eisenstein.mazur139
#print axioms RH.FillM8.BrandtCert.Eisenstein.mazur149
#print axioms RH.FillM8.BrandtCert.Eisenstein.mazur151
#print axioms RH.FillM8.BrandtCert.Eisenstein.mazur157
#print axioms RH.FillM8.BrandtCert.Eisenstein.mazur163
#print axioms RH.FillM8.BrandtCert.Eisenstein.mazur167
#print axioms RH.FillM8.BrandtCert.Eisenstein.mazur173
#print axioms RH.FillM8.BrandtCert.Eisenstein.mazur179
#print axioms RH.FillM8.BrandtCert.Eisenstein.mazur181
#print axioms RH.FillM8.BrandtCert.Eisenstein.mazur191
#print axioms RH.FillM8.BrandtCert.Eisenstein.mazur193
#print axioms RH.FillM8.BrandtCert.Eisenstein.mazur197
#print axioms RH.FillM8.BrandtCert.Eisenstein.mazur199
#print axioms RH.FillM8.BrandtCert.Eisenstein.mazur211
#print axioms RH.FillM8.BrandtCert.Eisenstein.mazur223
#print axioms RH.FillM8.BrandtCert.Eisenstein.mazur227
#print axioms RH.FillM8.BrandtCert.Eisenstein.mazur229
#print axioms RH.FillM8.BrandtCert.Eisenstein.mazur233
#print axioms RH.FillM8.BrandtCert.Eisenstein.mazur239
#print axioms RH.FillM8.BrandtCert.Eisenstein.mazur241
#print axioms RH.FillM8.BrandtCert.Eisenstein.mazur251
#print axioms RH.FillM8.BrandtCert.Eisenstein.mazur257
#print axioms RH.FillM8.BrandtCert.Eisenstein.mazur263
#print axioms RH.FillM8.BrandtCert.Eisenstein.mazur269
#print axioms RH.FillM8.BrandtCert.Eisenstein.mazur271
#print axioms RH.FillM8.BrandtCert.Eisenstein.mazur277
#print axioms RH.FillM8.BrandtCert.Eisenstein.mazur281
#print axioms RH.FillM8.BrandtCert.Eisenstein.mazur283
#print axioms RH.FillM8.BrandtCert.Eisenstein.mazur293
#print axioms RH.FillM8.BrandtCert.Eisenstein.index167
#print axioms RH.FillM8.BrandtCert.Eisenstein.eisenstein_congruence167
