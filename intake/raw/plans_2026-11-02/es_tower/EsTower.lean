import Mathlib
import Definitions.Def_RH_CascadeBridge
import Theorems.Thm_RH_Thesis_Ramanujan167_brandt167_row_sum
import Theorems.Thm_RH_Thesis_Ramanujan167_brandt167_selfAdjoint
import Theorems.Thm_RH_Thesis_Ramanujan167_frob167_comm
import Theorems.Thm_RH_Thesis_Ramanujan167_brandt167_ramanujan

/-!
# The Eichler–Shimura tower: Ramanujan and the natural Hodge level at every prime `q` (2026-11-02)
Tom: "we have so much Eichler–Shimura why don't we flex". Intake file, not built with `lake`; checked with the lean-lsp
tools only. See `NOTES.md` in this folder for the chain on paper and the status of each link.

## What is proved here (axioms: `propext`, `Classical.choice`, `Quot.sound` throughout; no `sorry`)
* `symm_bound`, `cusp_bound`: spectral lemmas (real symmetric `A`, `A s = μ s`, eigenvalues on `s^⊥` in `[-b, b]` ⇒ norm and
  numerical-radius bound `b` on `s^⊥`).
* `lap`, `lap_quad`, `lap_psd`: the weighted graph Laplacian `(μ − B) diag(1/m)` of a nonnegative mass-self-adjoint matrix
  with row sum `μ` is positive semidefinite (Perron–Frobenius; no Ramanujan).
* `lap_gap`, `pencil_bound`: the generic `M167R_quad_lower` and the pencil bound `4ℓ⟨v,v⟩ − ⟨Tv,Tv⟩ ≥ 0` from an eigenvalue bound on
  the photon-free part.
* `hodgeLap`, `hodgeLap_hodge`, `hodgeLap_pos`, `hodgeLap_negdef`: the level-generic `L167.BH`, with `HodgeHyp` (PF only).
* `pencilForm`, `pencilForm_hodge`, `pencilForm_pos`: the pencil Hodge form `P = (m·v)(m·w) − (b²⟨v,w⟩_m − ⟨Bv,Bw⟩_m)`, `HodgeHyp`
  with the photon `1` as ample class (needs the pencil bound, i.e. Ramanujan).
* `es_real_bound`, `ESWeilDatum`, `ESWeilDatum.hecke_eigenvalue_bound`: from `Fr·Ver = Ver·Fr = ℓ`, `T = Fr + Ver`, and
  `|eigenvalue of Fr| = √ℓ`: every eigenvalue of `T` is real with `|a| ≤ 2√ℓ`.
* `BrandtFacts`, `EichlerCorrespondence` (the one missing link, a hypothesis), `ramanujan_of_eichler`, `pencil_of_eichler`,
  `lap_gap_of_eichler`, `pencil_hodge_of_eichler`, `ihara_root_on_circle`.
* `LevelData`, `LevelData.toCascadeLevel`, `cascadeLevel_dim`: for any level data a `CascadeLevel` of dimension the number of
  classes with `hodge` proved; `L167data`, `L167data_level`, `L167_pencil_hodge`: the specialisation to the sealed level 167.
-/

open scoped RealInnerProductSpace

namespace RH.EsTower

section Spectral

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- A symmetric operator on a finite-dimensional real inner-product space, all of whose eigenvalues lie in
`[-b, b]`, has operator norm and numerical radius at most `b`. -/
theorem symm_bound (T : E →ₗ[ℝ] E) (hT : T.IsSymmetric) (b : ℝ)
    (hb : ∀ ν : ℝ, Module.End.HasEigenvalue T ν → abs ν ≤ b) (z : E) :
    ‖T z‖ ^ 2 ≤ b ^ 2 * ‖z‖ ^ 2 ∧ abs (inner ℝ (z) (T z)) ≤ b * ‖z‖ ^ 2 := by
  classical
  let e := hT.eigenvectorBasis rfl
  let ν := hT.eigenvalues rfl
  have hν : ∀ i, abs (ν i) ≤ b := fun i => hb _ (by simpa using hT.hasEigenvalue_eigenvalues rfl i)
  have hTe : ∀ i, T (e i) = ν i • e i := fun i => hT.apply_eigenvectorBasis rfl i
  have hin : ∀ i, (inner ℝ (e i) (T z)) = ν i * (inner ℝ (e i) (z)) := fun i => by
    rw [← hT (e i) z, hTe, real_inner_smul_left]
  have h1 : ‖T z‖ ^ 2 = ∑ i, ν i ^ 2 * (inner ℝ (e i) (z)) ^ 2 := by
    rw [← e.sum_sq_norm_inner_right (T z)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Real.norm_eq_abs, sq_abs, hin]; ring
  have h2 : (inner ℝ (z) (T z)) = ∑ i, ν i * (inner ℝ (e i) (z)) ^ 2 := by
    rw [← e.sum_inner_mul_inner z (T z)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hin, real_inner_comm z (e i)]; ring
  have h3 : ‖z‖ ^ 2 = ∑ i, (inner ℝ (e i) (z)) ^ 2 := by
    rw [← e.sum_sq_norm_inner_right z]
    exact Finset.sum_congr rfl fun i _ => by rw [Real.norm_eq_abs, sq_abs]
  refine ⟨?_, ?_⟩
  · rw [h1, h3, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have := sq_le_sq' (abs_le.mp (hν i)).1 (abs_le.mp (hν i)).2
    exact mul_le_mul_of_nonneg_right this (sq_nonneg _)
  · rw [h2, h3, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [abs_mul, abs_of_nonneg (sq_nonneg (inner ℝ (e i) z))]
    exact mul_le_mul_of_nonneg_right (hν i) (sq_nonneg _)

end Spectral


section Concrete

open Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
theorem inner_eq_dot (x y : EuclideanSpace ℝ ι) : inner ℝ x y = x.ofLp ⬝ᵥ y.ofLp := by
  simp [PiLp.inner_apply, dotProduct, mul_comm]

/-- **Spectral bound on the complement of a top eigenvector.** `A` is a real symmetric matrix with
`A s = μ s`, `s ≠ 0`. If every eigenvalue of `A` having an eigenvector orthogonal to `s` has absolute value `≤ b`,
then for every `z ⊥ s`: `‖A z‖² ≤ b² ‖z‖²` and `|z·A z| ≤ b ‖z‖²`. -/
theorem cusp_bound (A : Matrix ι ι ℝ) (hA : Aᵀ = A) (s : ι → ℝ) (μ : ℝ) (hs : A *ᵥ s = μ • s) (b : ℝ)
    (hb : ∀ (v : ι → ℝ) (ν : ℝ), v ≠ 0 → s ⬝ᵥ v = 0 → A *ᵥ v = ν • v → abs ν ≤ b)
    (z : ι → ℝ) (hz : s ⬝ᵥ z = 0) :
    (A *ᵥ z) ⬝ᵥ (A *ᵥ z) ≤ b ^ 2 * (z ⬝ᵥ z) ∧ abs (z ⬝ᵥ (A *ᵥ z)) ≤ b * (z ⬝ᵥ z) := by
  classical
  let T : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι := Matrix.toEuclideanLin A
  have hT : T.IsSymmetric := by
    rw [show T = Matrix.toEuclideanLin A from rfl, Matrix.isSymmetric_toEuclideanLin_iff]
    exact hA
  have hTap : ∀ x : EuclideanSpace ℝ ι, (T x).ofLp = A *ᵥ x.ofLp := fun x => by
    simp [T, Matrix.toEuclideanLin_apply]
  let S : EuclideanSpace ℝ ι := WithLp.toLp 2 s
  let K : Submodule ℝ (EuclideanSpace ℝ ι) := (ℝ ∙ S)ᗮ
  have hmemK : ∀ x : EuclideanSpace ℝ ι, x ∈ K ↔ s ⬝ᵥ x.ofLp = 0 := fun x => by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_eq_dot]
  have hV : ∀ v ∈ K, T v ∈ K := fun v hv => by
    rw [hmemK] at hv ⊢
    rw [hTap, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hA, hs, smul_dotProduct, hv, smul_zero]
  let R : K →ₗ[ℝ] K := T.restrict hV
  have hR : R.IsSymmetric := hT.restrict_invariant hV
  have hRb : ∀ ν : ℝ, Module.End.HasEigenvalue R ν → abs ν ≤ b := fun ν hν => by
    obtain ⟨x, hx⟩ := hν.exists_hasEigenvector
    have hx0 : (x : EuclideanSpace ℝ ι) ≠ 0 := fun h => hx.2 (Subtype.ext h)
    have hxK : s ⬝ᵥ (x : EuclideanSpace ℝ ι).ofLp = 0 := (hmemK _).mp x.2
    have hRx : A *ᵥ (x : EuclideanSpace ℝ ι).ofLp = ν • (x : EuclideanSpace ℝ ι).ofLp := by
      have := congrArg (fun y : K => (y : EuclideanSpace ℝ ι).ofLp) hx.apply_eq_smul
      simpa [R, hTap] using this
    exact hb _ ν (fun h => hx0 (by ext i; simpa using congrFun h i)) hxK hRx
  have hzK : WithLp.toLp 2 z ∈ K := (hmemK _).mpr (by simpa using hz)
  obtain ⟨h1, h2⟩ := symm_bound R hR b hRb ⟨WithLp.toLp 2 z, hzK⟩
  have hRz : ((R ⟨WithLp.toLp 2 z, hzK⟩ : K) : EuclideanSpace ℝ ι) = WithLp.toLp 2 (A *ᵥ z) := by
    simp [R, T]
  have e1 : ‖R ⟨WithLp.toLp 2 z, hzK⟩‖ ^ 2 = (A *ᵥ z) ⬝ᵥ (A *ᵥ z) := by
    rw [Submodule.coe_norm, hRz, ← real_inner_self_eq_norm_sq, inner_eq_dot]
  have e2 : ‖(⟨WithLp.toLp 2 z, hzK⟩ : K)‖ ^ 2 = z ⬝ᵥ z := by
    rw [Submodule.coe_norm, ← real_inner_self_eq_norm_sq, inner_eq_dot]
  have e3 : inner ℝ (⟨WithLp.toLp 2 z, hzK⟩ : K) (R ⟨WithLp.toLp 2 z, hzK⟩) = z ⬝ᵥ (A *ᵥ z) := by
    rw [Submodule.coe_inner, hRz, inner_eq_dot]
  rw [e1, e2] at h1
  rw [e3, e2] at h2
  exact ⟨h1, h2⟩

end Concrete


section Laplacian

open Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The weighted graph Laplacian `(μ − B) W`, `W = diag(1/m)` (the level-167 `M167R = (3 − B) D` with `D = diag(6/mass)`,
here with the constant `6` replaced by `1`). -/
noncomputable def lap (m : ι → ℝ) (μ : ℝ) (B : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  ((μ • (1 : Matrix ι ι ℝ)) - B) * Matrix.diagonal (fun j => (m j)⁻¹)

theorem lap_apply (m : ι → ℝ) (μ : ℝ) (B : Matrix ι ι ℝ) (i j : ι) :
    lap m μ B i j = ((if i = j then μ else 0) - B i j) * (m j)⁻¹ := by
  simp [lap, Matrix.mul_diagonal, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply]

theorem lap_form (m : ι → ℝ) (hm : ∀ i, 0 < m i) (B : Matrix ι ι ℝ) (μ : ℝ) (x : ι → ℝ) :
    x ⬝ᵥ (lap m μ B *ᵥ x) = ∑ i, (μ * x i ^ 2 / m i - ∑ j, B i j * x i * x j / m j) := by
  simp only [dotProduct, mulVec, lap_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 : ∑ j, (if i = j then μ else 0) * (m j)⁻¹ * x j = μ * (m i)⁻¹ * x i := by
    simp [ite_mul, Finset.sum_ite_eq]
  have h2 : ∑ j, ((if i = j then μ else 0) - B i j) * (m j)⁻¹ * x j
      = μ * (m i)⁻¹ * x i - ∑ j, B i j * (m j)⁻¹ * x j := by
    rw [← h1, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [h2, mul_sub, Finset.mul_sum]
  congr 1
  · field_simp
  · exact Finset.sum_congr rfl fun j _ => by field_simp

theorem lap_quad (m : ι → ℝ) (hm : ∀ i, 0 < m i) (B : Matrix ι ι ℝ) (μ : ℝ)
    (hrow : ∀ i, ∑ j, B i j = μ) (hsa : ∀ i j, m i * B i j = m j * B j i) (x : ι → ℝ) :
    2 * (x ⬝ᵥ (lap m μ B *ᵥ x))
      = ∑ i, ∑ j, B i j * (x i * m j - x j * m i) ^ 2 / (m i * m j ^ 2) := by
  have key : ∀ i j, B i j * (x i * m j - x j * m i) ^ 2 / (m i * m j ^ 2)
      = B i j * x i ^ 2 / m i - 2 * (B i j * x i * x j / m j) + B j i * x j ^ 2 / m j := by
    intro i j
    have hi := (hm i).ne'
    have hj := (hm j).ne'
    have h := hsa i j
    field_simp
    linear_combination (x j ^ 2 * m i) * h
  have lhs := lap_form m hm B μ x
  rw [lhs]
  simp only [key, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have e1 : ∑ i, ∑ j, B i j * x i ^ 2 / m i = ∑ i, μ * x i ^ 2 / m i := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_div, ← Finset.sum_mul, hrow i]
  have e2 : ∑ i, ∑ j, B j i * x j ^ 2 / m j = ∑ i, μ * x i ^ 2 / m i := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_div, ← Finset.sum_mul, hrow j]
  rw [e1, e2]
  ring

theorem lap_symm (m : ι → ℝ) (hm : ∀ i, 0 < m i) (B : Matrix ι ι ℝ) (μ : ℝ)
    (hsa : ∀ i j, m i * B i j = m j * B j i) (i j : ι) : lap m μ B i j = lap m μ B j i := by
  rw [lap_apply, lap_apply]
  by_cases h : i = j
  · subst h; rfl
  · have h' : j ≠ i := fun e => h e.symm
    simp only [h, h', if_false]
    have hi := (hm i).ne'
    have hj := (hm j).ne'
    have := hsa i j
    field_simp
    linarith

theorem lap_mulVec_m (m : ι → ℝ) (hm : ∀ i, 0 < m i) (B : Matrix ι ι ℝ) (μ : ℝ)
    (hrow : ∀ i, ∑ j, B i j = μ) : lap m μ B *ᵥ m = 0 := by
  ext i
  simp only [mulVec, dotProduct, lap_apply, Pi.zero_apply]
  have : ∀ j, ((if i = j then μ else 0) - B i j) * (m j)⁻¹ * m j = (if i = j then μ else 0) - B i j := fun j => by
    rw [mul_assoc, inv_mul_cancel₀ (hm j).ne', mul_one]
  simp only [this, Finset.sum_sub_distrib, hrow]
  simp

/-- **Perron–Frobenius route (no Ramanujan).** A nonnegative, mass-self-adjoint matrix with constant row sum `μ`
gives a positive semidefinite Laplacian: this is all the level-167 `BH_hodge` uses. -/
theorem lap_psd (m : ι → ℝ) (hm : ∀ i, 0 < m i) (B : Matrix ι ι ℝ) (μ : ℝ) (hnn : ∀ i j, 0 ≤ B i j)
    (hrow : ∀ i, ∑ j, B i j = μ) (hsa : ∀ i j, m i * B i j = m j * B j i) (x : ι → ℝ) :
    0 ≤ x ⬝ᵥ (lap m μ B *ᵥ x) := by
  have h := lap_quad m hm B μ hrow hsa x
  have : 0 ≤ ∑ i, ∑ j, B i j * (x i * m j - x j * m i) ^ 2 / (m i * m j ^ 2) :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      div_nonneg (mul_nonneg (hnn i j) (sq_nonneg _)) (mul_nonneg (hm i).le (sq_nonneg _))
  linarith

section Symmetrized

/-- `A = D^{1/2} B D^{-1/2}`. -/
noncomputable def symA (m : ι → ℝ) (B : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j => Real.sqrt (m i) * B i j / Real.sqrt (m j)

variable (m : ι → ℝ) (hm : ∀ i, 0 < m i) (B : Matrix ι ι ℝ) (μ : ℝ)

include hm in
theorem sqrt_ne (i : ι) : Real.sqrt (m i) ≠ 0 := (Real.sqrt_pos.mpr (hm i)).ne'

include hm in
theorem sqrt_sq (i : ι) : Real.sqrt (m i) ^ 2 = m i := Real.sq_sqrt (hm i).le

include hm in
theorem symA_symm (hsa : ∀ i j, m i * B i j = m j * B j i) : (symA m B)ᵀ = symA m B := by
  ext i j
  simp only [Matrix.transpose_apply, symA, Matrix.of_apply]
  have hi := sqrt_ne m hm i
  have hj := sqrt_ne m hm j
  have h := hsa i j
  have hi2 := sqrt_sq m hm i
  have hj2 := sqrt_sq m hm j
  field_simp
  rw [← hi2, ← hj2] at h
  nlinarith [h]

include hm in
theorem symA_s (hrow : ∀ i, ∑ j, B i j = μ) :
    symA m B *ᵥ (fun i => Real.sqrt (m i)) = μ • (fun i => Real.sqrt (m i)) := by
  ext i
  simp only [mulVec, dotProduct, symA, Matrix.of_apply, Pi.smul_apply, smul_eq_mul]
  have : ∀ j, Real.sqrt (m i) * B i j / Real.sqrt (m j) * Real.sqrt (m j) = Real.sqrt (m i) * B i j := fun j => by
    field_simp [sqrt_ne m hm j]
  simp only [this, ← Finset.mul_sum, hrow]
  ring

end Symmetrized

section Ramanujan

variable (m : ι → ℝ) (hm : ∀ i, 0 < m i) (B : Matrix ι ι ℝ) (μ : ℝ)

include hm in
/-- The eigenvalue hypothesis, transported to the symmetrization: if `|ν| ≤ b` for every eigenvalue of `B` having a
mass-orthogonal eigenvector, the same holds for `A = D^{1/2} B D^{-1/2}` and eigenvectors orthogonal to `√m`. -/
theorem symA_cusp (b : ℝ)
    (hb : ∀ (v : ι → ℝ) (ν : ℝ), v ≠ 0 → m ⬝ᵥ v = 0 → B *ᵥ v = ν • v → abs ν ≤ b)
    (v' : ι → ℝ) (ν : ℝ) (hv0 : v' ≠ 0) (hperp : (fun i => Real.sqrt (m i)) ⬝ᵥ v' = 0)
    (hev : symA m B *ᵥ v' = ν • v') : abs ν ≤ b := by
  let v : ι → ℝ := fun j => v' j / Real.sqrt (m j)
  refine hb v ν ?_ ?_ ?_
  · intro h
    apply hv0
    ext i
    have := congrFun h i
    simp only [v, Pi.zero_apply, div_eq_zero_iff] at this
    rcases this with h | h
    · exact h
    · exact absurd h (sqrt_ne m hm i)
  · have : m ⬝ᵥ v = (fun i => Real.sqrt (m i)) ⬝ᵥ v' := by
      simp only [dotProduct, v]
      refine Finset.sum_congr rfl fun i _ => ?_
      have h3 := sqrt_ne m hm i
      have h2 := sqrt_sq m hm i
      generalize Real.sqrt (m i) = r at h2 h3 ⊢
      rw [← h2]
      field_simp
    rw [this, hperp]
  · ext i
    have h := congrFun hev i
    simp only [mulVec, dotProduct, symA, Matrix.of_apply, Pi.smul_apply, smul_eq_mul] at h ⊢
    have hi := sqrt_ne m hm i
    have e : ∑ j, Real.sqrt (m i) * B i j / Real.sqrt (m j) * v' j
        = Real.sqrt (m i) * ∑ j, B i j * v j := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by simp only [v]; ring
    rw [e] at h
    show ∑ j, B i j * v j = ν * (v' i / Real.sqrt (m i))
    generalize ∑ j, B i j * v j = S at h ⊢
    field_simp
    linarith

variable (hrow : ∀ i, ∑ j, B i j = μ) (hsa : ∀ i j, m i * B i j = m j * B j i)

include hm hrow hsa in
/-- **The pencil bound** (`4ℓ ⟨v,v⟩ − ⟨T v, T v⟩ ≥ 0` on the cusp part): if every eigenvalue of `B` with a mass-orthogonal
eigenvector has `|ν| ≤ b`, then `‖B v‖_m² ≤ b² ‖v‖_m²` for `m ⬝ v = 0`. -/
theorem pencil_bound (b : ℝ)
    (hb : ∀ (v : ι → ℝ) (ν : ℝ), v ≠ 0 → m ⬝ᵥ v = 0 → B *ᵥ v = ν • v → abs ν ≤ b)
    (v : ι → ℝ) (hv : m ⬝ᵥ v = 0) :
    ∑ i, m i * (B *ᵥ v) i ^ 2 ≤ b ^ 2 * ∑ i, m i * v i ^ 2 := by
  let z : ι → ℝ := fun i => Real.sqrt (m i) * v i
  have hz : (fun i => Real.sqrt (m i)) ⬝ᵥ z = 0 := by
    have : (fun i => Real.sqrt (m i)) ⬝ᵥ z = m ⬝ᵥ v := by
      simp only [dotProduct, z]
      refine Finset.sum_congr rfl fun i _ => ?_
      have h2 := sqrt_sq m hm i
      rw [← mul_assoc, ← sq, h2]
    rw [this, hv]
  have hAz : symA m B *ᵥ z = fun i => Real.sqrt (m i) * (B *ᵥ v) i := by
    ext i
    simp only [mulVec, dotProduct, symA, Matrix.of_apply, z]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have := sqrt_ne m hm j
    field_simp
  have key := (cusp_bound (symA m B) (symA_symm m hm B hsa) _ μ (symA_s m hm B μ hrow) b
    (fun v' ν h1 h2 h3 => symA_cusp m hm B b hb v' ν h1 h2 h3) z hz).1
  rw [hAz] at key
  have e1 : ((fun i => Real.sqrt (m i) * (B *ᵥ v) i) ⬝ᵥ (fun i => Real.sqrt (m i) * (B *ᵥ v) i))
      = ∑ i, m i * (B *ᵥ v) i ^ 2 := by
    simp only [dotProduct]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h2 := sqrt_sq m hm i
    generalize Real.sqrt (m i) = r at h2 ⊢
    rw [← h2]; ring
  have e2 : z ⬝ᵥ z = ∑ i, m i * v i ^ 2 := by
    simp only [dotProduct, z]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h2 := sqrt_sq m hm i
    generalize Real.sqrt (m i) = r at h2 ⊢
    rw [← h2]; ring
  rw [e1, e2] at key
  exact key

include hm hrow hsa in
/-- **The spectral gap of the Laplacian** (generic `M167R_quad_lower`): if every eigenvalue of `B` with a mass-orthogonal
eigenvector has `|ν| ≤ b`, then on degree-zero classes `Σ x = 0`:
`(μ − b) Σ xᵢ²/mᵢ ≤ x · Lap x`. -/
theorem lap_gap (b : ℝ)
    (hb : ∀ (v : ι → ℝ) (ν : ℝ), v ≠ 0 → m ⬝ᵥ v = 0 → B *ᵥ v = ν • v → abs ν ≤ b)
    (x : ι → ℝ) (hx : ∑ i, x i = 0) :
    (μ - b) * ∑ i, x i ^ 2 / m i ≤ x ⬝ᵥ (lap m μ B *ᵥ x) := by
  let z : ι → ℝ := fun i => x i / Real.sqrt (m i)
  have hz : (fun i => Real.sqrt (m i)) ⬝ᵥ z = 0 := by
    simp only [dotProduct, z]
    rw [← hx]
    exact Finset.sum_congr rfl fun i _ => by field_simp [sqrt_ne m hm i]
  have key := (cusp_bound (symA m B) (symA_symm m hm B hsa) _ μ (symA_s m hm B μ hrow) b
    (fun v' ν h1 h2 h3 => symA_cusp m hm B b hb v' ν h1 h2 h3) z hz).2
  have e1 : z ⬝ᵥ z = ∑ i, x i ^ 2 / m i := by
    simp only [dotProduct, z]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h2 := sqrt_sq m hm i
    have h3 := sqrt_ne m hm i
    generalize Real.sqrt (m i) = r at h2 h3 ⊢
    rw [← h2]; field_simp
  have e2 : z ⬝ᵥ (symA m B *ᵥ z) = ∑ i, ∑ j, B i j * x i * x j / m j := by
    simp only [dotProduct, mulVec, symA, Matrix.of_apply, z]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h2 := sqrt_sq m hm j
    have h3 := sqrt_ne m hm j
    have h4 := sqrt_ne m hm i
    generalize Real.sqrt (m j) = r at h2 h3 ⊢
    rw [← h2]; field_simp
  have e3 : x ⬝ᵥ (lap m μ B *ᵥ x) = μ * (z ⬝ᵥ z) - z ⬝ᵥ (symA m B *ᵥ z) := by
    rw [lap_form m hm B μ x, e1, e2, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have h4 := (abs_le.mp key).2
  rw [e3, e1]
  rw [e1] at h4
  nlinarith [h4]

end Ramanujan

end Laplacian

section EichlerShimura

/-- **(c), the arithmetic of the relation `α² − aα + ℓ = 0` with `|α|² = ℓ`.** Then `a = α + ᾱ = 2 Re α` is real and
`|a| ≤ 2√ℓ`. -/
theorem es_real_bound (ℓ : ℕ) (hℓ : 0 < ℓ) (α a : ℂ) (hα : ‖α‖ = Real.sqrt ℓ)
    (hes : α ^ 2 - a * α + (ℓ : ℂ) = 0) : a.im = 0 ∧ abs a.re ≤ 2 * Real.sqrt ℓ := by
  have hℓ' : (0 : ℝ) < ℓ := by exact_mod_cast hℓ
  have hn : ‖α‖ ^ 2 = ℓ := by rw [hα, Real.sq_sqrt hℓ'.le]
  have hα0 : α ≠ 0 := by
    intro h
    rw [h, norm_zero] at hn
    linarith
  have hnn : α * (starRingEnd ℂ) α = (ℓ : ℂ) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hn]
    norm_cast
  have ha : a = α + (starRingEnd ℂ) α := by
    apply mul_right_cancel₀ hα0
    rw [← hnn] at hes
    linear_combination -hes
  have him : a.im = 0 := by
    rw [ha]; simp
  have hre : a.re = 2 * α.re := by
    rw [ha]; simp; ring
  refine ⟨him, ?_⟩
  rw [hre, abs_mul, abs_two, ← hα]
  exact mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm α) (by norm_num)

/-- **The Eichler–Shimura–Weil datum at a prime `ℓ`**: what FLT's `Pic⁰` argument and Weil's theorem supply, after the
passage to a finite-dimensional complex vector space `V` (the `ℓ'`-adic Tate module of `J₀(q) mod ℓ`, tensored to `ℂ`).
* `Fr`, `Ver`: Frobenius push-forward and pull-back (FLT `frobeniusPushforwardGeomLevelPic0`, `frobeniusPullbackGeomLevelPic0`),
  `Ver ∘ Fr = ℓ` (FLT `frobeniusPullbackGeomLevelPic0_frobeniusPushforwardGeomLevelPic0`); `Fr ∘ Ver = ℓ` follows from
  `Fr` being bijective on `Pic⁰ ` (not stated in FLT; recorded as a field).
* `T = Fr + Ver`: FLT `heckeFibreGeomLevelPic0_eq_add` (`heckeFibreGeomLevelDivisor` is defined as push + pull).
* `weil`: the eigenvalues of `Fr` have absolute value `√ℓ` (Weil's RH for curves: roots of the zeta numerator,
  `weil_conjectures_curves`, `‖a‖ = q^{i/2}` for `i = 1`). -/
structure ESWeilDatum (ℓ : ℕ) where
  V : Type
  [acg : AddCommGroup V]
  [mod : Module ℂ V]
  [fd : FiniteDimensional ℂ V]
  Fr : Module.End ℂ V
  Ver : Module.End ℂ V
  Fr_Ver : Fr * Ver = (ℓ : Module.End ℂ V)
  Ver_Fr : Ver * Fr = (ℓ : Module.End ℂ V)
  T : Module.End ℂ V
  T_eq : T = Fr + Ver
  weil : ∀ α : ℂ, Module.End.HasEigenvalue Fr α → ‖α‖ = Real.sqrt ℓ

attribute [instance] ESWeilDatum.acg ESWeilDatum.mod ESWeilDatum.fd

namespace ESWeilDatum

variable {ℓ : ℕ} (D : ESWeilDatum ℓ)

/-- The Eichler–Shimura relation `Fr² − T Fr + ℓ = 0` (FLT `eichlerShimura_special_fibre_pic0_level`). -/
theorem es_relation : D.Fr * D.Fr - D.T * D.Fr + (ℓ : Module.End ℂ D.V) = 0 := by
  rw [D.T_eq, add_mul, D.Ver_Fr]
  abel

theorem T_comm_Fr : D.T * D.Fr = D.Fr * D.T := by
  rw [D.T_eq, mul_add, add_mul, D.Ver_Fr, D.Fr_Ver]

/-- **(a)+(b)+(c) in one step**: every eigenvalue `a` of the Hecke operator `T = Fr + Ver` is a real number with
`|a| ≤ 2√ℓ`. -/
theorem hecke_eigenvalue_bound (hℓ : 0 < ℓ) (a : ℂ) (ha : Module.End.HasEigenvalue D.T a) :
    a.im = 0 ∧ abs a.re ≤ 2 * Real.sqrt ℓ := by
  classical
  let E : Submodule ℂ D.V := Module.End.eigenspace D.T a
  have hinv : ∀ v ∈ E, D.Fr v ∈ E := fun v hv => by
    rw [Module.End.mem_eigenspace_iff] at hv ⊢
    have : D.T (D.Fr v) = D.Fr (D.T v) := by
      have := congrArg (fun f : Module.End ℂ D.V => f v) D.T_comm_Fr
      simpa using this
    rw [this, hv, map_smul]
  have : Nontrivial E := by
    rw [Submodule.nontrivial_iff_ne_bot]
    exact ha
  obtain ⟨α, hα⟩ := Module.End.exists_eigenvalue (D.Fr.restrict hinv)
  obtain ⟨x, hx⟩ := hα.exists_hasEigenvector
  have hxv : (x : D.V) ≠ 0 := fun h => hx.2 (Subtype.ext h)
  have hFx : D.Fr (x : D.V) = α • (x : D.V) := by
    have := congrArg (fun y : E => (y : D.V)) hx.apply_eq_smul
    simpa using this
  have hTx : D.T (x : D.V) = a • (x : D.V) := Module.End.mem_eigenspace_iff.mp x.2
  have hαeig : Module.End.HasEigenvalue D.Fr α :=
    Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.mpr hFx, hxv⟩
  have hes := congrArg (fun f : Module.End ℂ D.V => f (x : D.V)) D.es_relation
  simp only [LinearMap.add_apply, LinearMap.sub_apply, Module.End.mul_apply, hFx, map_smul, hTx,
    LinearMap.zero_apply, Module.End.natCast_apply] at hes
  have hes' : (α ^ 2 - a * α + (ℓ : ℂ)) • (x : D.V) = 0 := by
    rw [← hes]
    module
  have hcoef : α ^ 2 - a * α + (ℓ : ℂ) = 0 := by
    rcases smul_eq_zero.mp hes' with h | h
    · exact h
    · exact absurd h hxv
  exact es_real_bound ℓ hℓ α a (D.weil α hαeig) hcoef

end ESWeilDatum

end EichlerShimura

section Chain

open Matrix

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- **The Brandt-module facts at level `q`**, as they hold for the actual Brandt matrices `B_ℓ(q)` on the `H(q)`
supersingular classes (at `q = 167`, `ℓ = 2` they are `brandt167_row_sum`, `brandt167_selfAdjoint`, `mass167_sum` and
nonnegativity by `decide`): positive Eichler masses, nonnegative entries, row sum `ℓ + 1`, self-adjointness for the mass
metric. -/
structure BrandtFacts (q : ℕ) (m : ι → ℝ) (B : ℕ → Matrix ι ι ℝ) (primes : Set ℕ) : Prop where
  q_prime : q.Prime
  primes_prime : ∀ ℓ ∈ primes, ℓ.Prime ∧ ℓ ≠ q
  m_pos : ∀ i, 0 < m i
  nonneg : ∀ ℓ ∈ primes, ∀ i j, 0 ≤ B ℓ i j
  rowSum : ∀ ℓ ∈ primes, ∀ i, ∑ j, B ℓ i j = (ℓ : ℝ) + 1
  selfAdj : ∀ ℓ ∈ primes, ∀ i j, m i * B ℓ i j = m j * B ℓ j i

/-- **THE missing link (d): the Eichler correspondence, in the form the chain consumes.** Every eigenvalue `λ` of the Brandt
matrix `B_ℓ(q)` on the photon-free part (a mass-orthogonal eigenvector) is a Hecke eigenvalue of `T_ℓ` on the
Eichler–Shimura–Weil datum of `J₀(q) mod ℓ`. Mathematically: Brandt module `= M₂(Γ₀(q))` as Hecke module (Eichler's basis
problem / Jacquet–Langlands at weight 2; geometrically divisors on the supersingular points of `X₀(q)` mod `q`,
Deligne–Rapoport, with the cusp part the character group of the toric part of `J₀(q)`, Ribet), and `T_ℓ` on `J₀(q)` is
`Fr + Ver` mod `ℓ` (Eichler–Shimura). Not in Lean. -/
def EichlerCorrespondence (m : ι → ℝ) (B : ℕ → Matrix ι ι ℝ) (primes : Set ℕ) : Prop :=
  ∀ ℓ ∈ primes, ∀ (v : ι → ℝ) (lam : ℝ), v ≠ 0 → m ⬝ᵥ v = 0 → B ℓ *ᵥ v = lam • v →
    ∃ D : ESWeilDatum ℓ, Module.End.HasEigenvalue D.T (lam : ℂ)

variable {q : ℕ} {m : ι → ℝ} {B : ℕ → Matrix ι ι ℝ} {primes : Set ℕ}

/-- **Ramanujan at every prime level**, from Eichler–Shimura + Weil, conditional on the Eichler correspondence. -/
theorem ramanujan_of_eichler (hF : BrandtFacts q m B primes) (hE : EichlerCorrespondence m B primes)
    (ℓ : ℕ) (hℓ : ℓ ∈ primes) (v : ι → ℝ) (lam : ℝ) (hv : v ≠ 0) (hperp : m ⬝ᵥ v = 0)
    (hev : B ℓ *ᵥ v = lam • v) : abs lam ≤ 2 * Real.sqrt ℓ := by
  obtain ⟨D, hD⟩ := hE ℓ hℓ v lam hv hperp hev
  have := (D.hecke_eigenvalue_bound (hF.primes_prime ℓ hℓ).1.pos _ hD).2
  simpa using this

/-- **The pencil form `4ℓ ⟨v,v⟩_m − ⟨B_ℓ v, B_ℓ v⟩_m ≥ 0` on the cusp part**, at every prime level. -/
theorem pencil_of_eichler (hF : BrandtFacts q m B primes) (hE : EichlerCorrespondence m B primes)
    (ℓ : ℕ) (hℓ : ℓ ∈ primes) (v : ι → ℝ) (hv : m ⬝ᵥ v = 0) :
    ∑ i, m i * (B ℓ *ᵥ v) i ^ 2 ≤ 4 * ℓ * ∑ i, m i * v i ^ 2 := by
  have h := pencil_bound m hF.m_pos (B ℓ) ((ℓ : ℝ) + 1) (hF.rowSum ℓ hℓ) (hF.selfAdj ℓ hℓ) (2 * Real.sqrt ℓ)
    (fun v lam h1 h2 h3 => ramanujan_of_eichler hF hE ℓ hℓ v lam h1 h2 h3) v hv
  have : (2 * Real.sqrt ℓ) ^ 2 = 4 * ℓ := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]; ring
  rwa [this] at h

/-- **The spectral gap of every level** (generic `M167R_quad_lower`): on degree-zero classes the weighted graph Laplacian
`(ℓ+1 − B_ℓ) W` of the supersingular `ℓ`-isogeny graph is bounded below by `(ℓ + 1 − 2√ℓ) Σ xᵢ²/mᵢ`; equivalently the
Ihara zeta of the graph satisfies RH. -/
theorem lap_gap_of_eichler (hF : BrandtFacts q m B primes) (hE : EichlerCorrespondence m B primes)
    (ℓ : ℕ) (hℓ : ℓ ∈ primes) (x : ι → ℝ) (hx : ∑ i, x i = 0) :
    ((ℓ : ℝ) + 1 - 2 * Real.sqrt ℓ) * ∑ i, x i ^ 2 / m i ≤ x ⬝ᵥ (lap m ((ℓ : ℝ) + 1) (B ℓ) *ᵥ x) :=
  lap_gap m hF.m_pos (B ℓ) ((ℓ : ℝ) + 1) (hF.rowSum ℓ hℓ) (hF.selfAdj ℓ hℓ) (2 * Real.sqrt ℓ)
    (fun v lam h1 h2 h3 => ramanujan_of_eichler hF hE ℓ hℓ v lam h1 h2 h3) x hx

end Chain

section Hodge

open Matrix RH.WeilCS

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The all-ones matrix. -/
def Jm : Matrix ι ι ℝ := Matrix.of fun _ _ => 1

/-- **The level-`q` Hodge form**, built like `L167.BH`: `B(x, y) = (Σ x)(Σ y) − x · Lap y`, `Lap = (μ − B) W`. -/
noncomputable def hodgeLap (m : ι → ℝ) (μ : ℝ) (B : Matrix ι ι ℝ) : LinearMap.BilinForm ℝ (ι → ℝ) :=
  Matrix.toBilin' (Jm - lap m μ B)

theorem hodgeLap_apply (m : ι → ℝ) (μ : ℝ) (B : Matrix ι ι ℝ) (x y : ι → ℝ) :
    hodgeLap m μ B x y = (∑ i, x i) * (∑ j, y j) - x ⬝ᵥ (lap m μ B *ᵥ y) := by
  rw [hodgeLap, Matrix.toBilin'_apply', Matrix.sub_mulVec, dotProduct_sub]
  congr 1
  simp [Jm, dotProduct, mulVec, Finset.sum_mul]

theorem hodgeLap_photon_right (m : ι → ℝ) (hm : ∀ i, 0 < m i) (μ : ℝ) (B : Matrix ι ι ℝ)
    (hrow : ∀ i, ∑ j, B i j = μ) (x : ι → ℝ) :
    hodgeLap m μ B x m = (∑ i, x i) * (∑ j, m j) := by
  rw [hodgeLap_apply, lap_mulVec_m m hm B μ hrow]
  simp

/-- **`HodgeHyp` at every level, by Perron–Frobenius alone** (nonnegative entries, constant row sum, mass
self-adjointness): the photon `m` is the ample class and every class `B`-orthogonal to it has non-positive square. No
Ramanujan, no Eichler–Shimura. This is exactly the content of `L167.BH_hodge`. -/
theorem hodgeLap_hodge [Nonempty ι] (m : ι → ℝ) (hm : ∀ i, 0 < m i) (B : Matrix ι ι ℝ) (μ : ℝ)
    (hnn : ∀ i j, 0 ≤ B i j) (hrow : ∀ i, ∑ j, B i j = μ) (hsa : ∀ i j, m i * B i j = m j * B j i) :
    HodgeHyp (hodgeLap m μ B) m := by
  intro D hD
  have hpos : 0 < ∑ j, m j := Finset.sum_pos (fun j _ => hm j) Finset.univ_nonempty
  rw [hodgeLap_photon_right m hm μ B hrow] at hD
  have hsum : ∑ i, D i = 0 := by
    rcases mul_eq_zero.mp hD with h | h
    · exact h
    · exact absurd h hpos.ne'
  rw [hodgeLap_apply, hsum]
  have := lap_psd m hm B μ hnn hrow hsa D
  linarith

theorem hodgeLap_pos [Nonempty ι] (m : ι → ℝ) (hm : ∀ i, 0 < m i) (B : Matrix ι ι ℝ) (μ : ℝ)
    (hrow : ∀ i, ∑ j, B i j = μ) : 0 < hodgeLap m μ B m m := by
  have hpos : 0 < ∑ j, m j := Finset.sum_pos (fun j _ => hm j) Finset.univ_nonempty
  rw [hodgeLap_photon_right m hm μ B hrow]
  exact mul_pos hpos hpos

/-- **The quantitative Hodge index** (needs Ramanujan): `B(D, D) ≤ −(μ − b) Σ Dᵢ²/mᵢ` for degree-zero `D`. -/
theorem hodgeLap_negdef (m : ι → ℝ) (hm : ∀ i, 0 < m i) (B : Matrix ι ι ℝ) (μ : ℝ)
    (hrow : ∀ i, ∑ j, B i j = μ) (hsa : ∀ i j, m i * B i j = m j * B j i) (b : ℝ)
    (hb : ∀ (v : ι → ℝ) (ν : ℝ), v ≠ 0 → m ⬝ᵥ v = 0 → B *ᵥ v = ν • v → abs ν ≤ b)
    (D : ι → ℝ) (hD : ∑ i, D i = 0) : hodgeLap m μ B D D ≤ -((μ - b) * ∑ i, D i ^ 2 / m i) := by
  rw [hodgeLap_apply, hD]
  have := lap_gap m hm B μ hrow hsa b hb D hD
  linarith

end Hodge

section Pencil

open Matrix RH.WeilCS

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- **The pencil Hodge form** (task (i), the level-generic version of the certificate `N = 83·M(8 − B²) + m mᵀ`, with the
sign of a Hodge index form): `P(v, w) = (m·v)(m·w) − (b² ⟨v,w⟩_m − ⟨B v, B w⟩_m)`, `⟨v,w⟩_m = Σ mᵢ vᵢ wᵢ`. -/
noncomputable def pencilForm (m : ι → ℝ) (b : ℝ) (B : Matrix ι ι ℝ) : LinearMap.BilinForm ℝ (ι → ℝ) :=
  Matrix.toBilin' (vecMulVec m m - (b ^ 2) • Matrix.diagonal m + Bᵀ * Matrix.diagonal m * B)

theorem pencilForm_apply (m : ι → ℝ) (b : ℝ) (B : Matrix ι ι ℝ) (v w : ι → ℝ) :
    pencilForm m b B v w = (m ⬝ᵥ v) * (m ⬝ᵥ w) - b ^ 2 * ∑ i, m i * v i * w i
      + ∑ i, m i * (B *ᵥ v) i * (B *ᵥ w) i := by
  have hD : ∀ u : ι → ℝ, Matrix.diagonal m *ᵥ u = fun i => m i * u i := fun u => by
    ext i; simp [Matrix.mulVec_diagonal]
  rw [pencilForm, Matrix.toBilin'_apply', Matrix.add_mulVec, Matrix.sub_mulVec, dotProduct_add, dotProduct_sub,
    Matrix.vecMulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.smul_mulVec, hD, hD]
  have h1 : v ⬝ᵥ (MulOpposite.op (m ⬝ᵥ w) • m) = (m ⬝ᵥ w) * (m ⬝ᵥ v) := by
    simp [dotProduct_smul, mul_comm, dotProduct_comm]
  have h2 : v ⬝ᵥ (b ^ 2 • fun i => m i * w i) = b ^ 2 * ∑ i, m i * v i * w i := by
    simp only [dotProduct, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have h3 : v ⬝ᵥ (Bᵀ *ᵥ ((fun i => m i * (B *ᵥ w) i))) = ∑ i, m i * (B *ᵥ v) i * (B *ᵥ w) i := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose]
    simp only [dotProduct]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [h1, h2, h3, mul_comm (m ⬝ᵥ w)]

theorem m_dot_mulVec (m : ι → ℝ) (B : Matrix ι ι ℝ) (μ : ℝ) (hrow : ∀ i, ∑ j, B i j = μ)
    (hsa : ∀ i j, m i * B i j = m j * B j i) (D : ι → ℝ) : m ⬝ᵥ (B *ᵥ D) = μ * (m ⬝ᵥ D) := by
  simp only [dotProduct, mulVec, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  have : ∀ i, m i * (B i j * D j) = D j * (m j * B j i) := fun i => by
    rw [← hsa i j]; ring
  simp only [this, ← Finset.mul_sum, hrow j]
  ring

/-- **The pencil Hodge form satisfies `HodgeHyp` with the photon `1` as ample class**, at any level: assume only
`b² ≤ μ²` (`4ℓ ≤ (ℓ+1)²`) and the pencil bound on the cusp part (what Ramanujan gives, `pencil_of_eichler`). -/
theorem pencilForm_hodge [Nonempty ι] (m : ι → ℝ) (hm : ∀ i, 0 < m i) (B : Matrix ι ι ℝ) (μ b : ℝ)
    (hrow : ∀ i, ∑ j, B i j = μ) (hsa : ∀ i j, m i * B i j = m j * B j i) (hbμ : b ^ 2 ≤ μ ^ 2)
    (hpen : ∀ v : ι → ℝ, m ⬝ᵥ v = 0 → ∑ i, m i * (B *ᵥ v) i ^ 2 ≤ b ^ 2 * ∑ i, m i * v i ^ 2) :
    HodgeHyp (pencilForm m b B) (fun _ => 1) := by
  intro D hD
  have hpos : 0 < ∑ j, m j := Finset.sum_pos (fun j _ => hm j) Finset.univ_nonempty
  have hB1 : B *ᵥ (fun _ => (1 : ℝ)) = fun _ => μ := by
    ext i; simp [mulVec, dotProduct, hrow i]
  rw [pencilForm_apply] at hD ⊢
  have e1 : m ⬝ᵥ (fun _ : ι => (1 : ℝ)) = ∑ j, m j := by simp [dotProduct]
  have e2 : ∑ i, m i * D i * (1 : ℝ) = m ⬝ᵥ D := by simp [dotProduct]
  have e3 : ∑ i, m i * (B *ᵥ D) i * (B *ᵥ fun _ => (1 : ℝ)) i = μ * (μ * (m ⬝ᵥ D)) := by
    rw [hB1, ← m_dot_mulVec m B μ hrow hsa D]
    simp only [dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [e1, e2, e3] at hD
  have hmD : m ⬝ᵥ D = 0 := by
    have : (m ⬝ᵥ D) * (∑ j, m j + (μ ^ 2 - b ^ 2)) = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · exact h
    · nlinarith
  rw [hmD]
  have := hpen D hmD
  have e4 : ∑ i, m i * D i * D i = ∑ i, m i * D i ^ 2 := Finset.sum_congr rfl fun i _ => by ring
  have e5 : ∑ i, m i * (B *ᵥ D) i * (B *ᵥ D) i = ∑ i, m i * (B *ᵥ D) i ^ 2 :=
    Finset.sum_congr rfl fun i _ => by ring
  rw [e4, e5]
  nlinarith [this]

theorem pencilForm_pos [Nonempty ι] (m : ι → ℝ) (hm : ∀ i, 0 < m i) (B : Matrix ι ι ℝ) (μ b : ℝ)
    (hrow : ∀ i, ∑ j, B i j = μ) (hbμ : b ^ 2 ≤ μ ^ 2) :
    0 < pencilForm m b B (fun _ => 1) (fun _ => 1) := by
  have hpos : 0 < ∑ j, m j := Finset.sum_pos (fun j _ => hm j) Finset.univ_nonempty
  have hB1 : B *ᵥ (fun _ => (1 : ℝ)) = fun _ => μ := by
    ext i; simp [mulVec, dotProduct, hrow i]
  rw [pencilForm_apply, hB1]
  simp only [dotProduct, mul_one]
  have : ∑ i : ι, m i * μ * μ = μ ^ 2 * ∑ i, m i := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
  rw [this]
  nlinarith [hpos]

end Pencil

section Cascade

open Matrix RH.WeilCS RH.CascadeBridge

variable {ι : Type} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
theorem bil_swap (K : Matrix ι ι ℝ) (hK : ∀ i j, K i j = K j i) (x y : ι → ℝ) :
    x ⬝ᵥ (K *ᵥ y) = y ⬝ᵥ (K *ᵥ x) := by
  simp only [dotProduct, mulVec, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hK i j]; ring

omit [DecidableEq ι] in
theorem bil_perm (σ : ι → ι) (hσ : Function.Involutive σ) (K : Matrix ι ι ℝ)
    (hK : ∀ i j, K (σ i) (σ j) = K i j) (x y : ι → ℝ) :
    (fun i => x (σ i)) ⬝ᵥ (K *ᵥ (fun j => y (σ j))) = x ⬝ᵥ (K *ᵥ y) := by
  let e : Equiv.Perm ι := hσ.toPerm σ
  have h1 : ∀ i, (K *ᵥ (fun j => y (σ j))) i = (K *ᵥ y) (σ i) := fun i => by
    simp only [mulVec, dotProduct]
    have := Equiv.sum_comp e (fun j => K (σ i) j * y j)
    calc ∑ j, K i j * y (σ j) = ∑ j, K (σ i) (σ j) * y (σ j) := by
          exact Finset.sum_congr rfl fun j _ => by rw [hK i j]
      _ = ∑ j, K (σ i) j * y j := this
  simp only [dotProduct, h1]
  exact Equiv.sum_comp e (fun i => x i * (K *ᵥ y) i)

/-- Everything needed to assemble the level-`q` cascade level: Brandt facts at the Hecke primes, the Fricke
(Atkin–Lehner = Frobenius) involution `fr` on the supersingular classes, and one base prime `ℓ₀` building the form. -/
structure LevelData (ι : Type) [Fintype ι] [DecidableEq ι] where
  q : ℕ
  m : ι → ℝ
  B : ℕ → Matrix ι ι ℝ
  primes : Set ℕ
  ℓ₀ : ℕ
  ℓ₀_mem : ℓ₀ ∈ primes
  facts : BrandtFacts q m B primes
  fr : ι → ι
  fr_invol : Function.Involutive fr
  m_fr : ∀ i, m (fr i) = m i
  B_fr : ∀ ℓ ∈ primes, ∀ i j, B ℓ (fr i) (fr j) = B ℓ i j
  B_comm : ∀ ℓ ∈ primes, B ℓ * B ℓ₀ = B ℓ₀ * B ℓ

namespace LevelData

variable (L : LevelData ι)

/-- `μ = ℓ₀ + 1`. -/
def μ : ℝ := (L.ℓ₀ : ℝ) + 1

/-- The Hodge form of the level. -/
noncomputable def form : LinearMap.BilinForm ℝ (ι → ℝ) := hodgeLap L.m L.μ (L.B L.ℓ₀)

/-- The kernel matrix `J − Lap`. -/
noncomputable def K : Matrix ι ι ℝ := Jm - lap L.m L.μ (L.B L.ℓ₀)

theorem form_eq (x y : ι → ℝ) : L.form x y = x ⬝ᵥ (L.K *ᵥ y) := by
  show Matrix.toBilin' (Jm - lap L.m L.μ (L.B L.ℓ₀)) x y = _
  rw [Matrix.toBilin'_apply']
  rfl

theorem rowSum0 : ∀ i, ∑ j, L.B L.ℓ₀ i j = L.μ := fun i => by
  rw [L.facts.rowSum L.ℓ₀ L.ℓ₀_mem i]; rfl

theorem K_symm (i j : ι) : L.K i j = L.K j i := by
  simp only [K, Matrix.sub_apply, Jm, Matrix.of_apply]
  rw [lap_symm L.m L.facts.m_pos _ L.μ (L.facts.selfAdj L.ℓ₀ L.ℓ₀_mem) i j]

theorem K_fr (i j : ι) : L.K (L.fr i) (L.fr j) = L.K i j := by
  simp only [K, Matrix.sub_apply, Jm, Matrix.of_apply, lap_apply, L.m_fr, L.B_fr L.ℓ₀ L.ℓ₀_mem]
  have : (L.fr i = L.fr j) ↔ (i = j) := L.fr_invol.injective.eq_iff
  simp only [this]

theorem BW (ℓ : ℕ) (hℓ : ℓ ∈ L.primes) :
    L.B ℓ * Matrix.diagonal (fun j => (L.m j)⁻¹) = Matrix.diagonal (fun j => (L.m j)⁻¹) * (L.B ℓ)ᵀ := by
  ext i j
  simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.transpose_apply]
  have hi := (L.facts.m_pos i).ne'
  have hj := (L.facts.m_pos j).ne'
  have := L.facts.selfAdj ℓ hℓ i j
  field_simp
  linarith

theorem BK (ℓ : ℕ) (hℓ : ℓ ∈ L.primes) : L.B ℓ * L.K = L.K * (L.B ℓ)ᵀ := by
  have hJ : L.B ℓ * Jm = Jm * (L.B ℓ)ᵀ := by
    ext i j
    simp only [Matrix.mul_apply, Jm, Matrix.of_apply, mul_one, one_mul, Matrix.transpose_apply]
    rw [L.facts.rowSum ℓ hℓ i, L.facts.rowSum ℓ hℓ j]
  have hc : L.B ℓ * (L.μ • (1 : Matrix ι ι ℝ) - L.B L.ℓ₀) = (L.μ • (1 : Matrix ι ι ℝ) - L.B L.ℓ₀) * L.B ℓ := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul,
      L.B_comm ℓ hℓ]
  have hl : L.B ℓ * lap L.m L.μ (L.B L.ℓ₀) = lap L.m L.μ (L.B L.ℓ₀) * (L.B ℓ)ᵀ := by
    rw [lap, ← Matrix.mul_assoc, hc, Matrix.mul_assoc, L.BW ℓ hℓ, ← Matrix.mul_assoc]
  rw [K, Matrix.mul_sub, Matrix.sub_mul, hJ, hl]

theorem sum_m_pos [Nonempty ι] : 0 < ∑ j, L.m j := Finset.sum_pos (fun j _ => L.facts.m_pos j) Finset.univ_nonempty

/-- **The cascade level at prime `q`**, built like `level167`: `V = ℝ^{H(q)}`, `B = J − (μ − B_{ℓ₀}) W`, photon the Eichler
mass vector, `F` the Fricke involution, `T ℓ = B_ℓᵀ`. `hodge` is Perron–Frobenius (`hodgeLap_hodge`). -/
noncomputable def toCascadeLevel [Nonempty ι] : CascadeLevel where
  V := ι → ℝ
  B := L.form
  H := L.m
  F := LinearMap.funLeft ℝ ℝ L.fr
  T := fun ℓ => Matrix.toLin' (L.B ℓ)ᵀ
  level := L.q
  level_prime := L.facts.q_prime
  primes := L.primes
  primes_prime := L.facts.primes_prime
  symm := fun a b => by
    rw [form_eq, form_eq]; exact bil_swap L.K L.K_symm a b
  pos := hodgeLap_pos L.m L.facts.m_pos (L.B L.ℓ₀) L.μ L.rowSum0
  hodge := hodgeLap_hodge L.m L.facts.m_pos (L.B L.ℓ₀) L.μ (L.facts.nonneg L.ℓ₀ L.ℓ₀_mem) L.rowSum0
    (L.facts.selfAdj L.ℓ₀ L.ℓ₀_mem)
  F_invol := fun v => by ext i; simp [LinearMap.funLeft_apply, L.fr_invol i]
  F_isom := fun a b => by
    rw [form_eq, form_eq]
    exact bil_perm L.fr L.fr_invol L.K L.K_fr a b
  F_H := by ext i; simp [LinearMap.funLeft_apply, L.m_fr i]
  T_selfAdj := fun ℓ hℓ a b => by
    rw [form_eq, form_eq]
    simp only [Matrix.toLin'_apply]
    have e1 : ((L.B ℓ)ᵀ *ᵥ a) ⬝ᵥ (L.K *ᵥ b) = a ⬝ᵥ ((L.B ℓ * L.K) *ᵥ b) := by
      rw [Matrix.mulVec_transpose, ← Matrix.mulVec_mulVec, ← Matrix.dotProduct_mulVec]
    have e2 : a ⬝ᵥ (L.K *ᵥ ((L.B ℓ)ᵀ *ᵥ b)) = a ⬝ᵥ ((L.K * (L.B ℓ)ᵀ) *ᵥ b) := by
      rw [Matrix.mulVec_mulVec]
    rw [e1, e2, L.BK ℓ hℓ]
  T_F := fun ℓ hℓ a => by
    ext i
    simp only [Matrix.toLin'_apply, LinearMap.funLeft_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    have := Equiv.sum_comp (L.fr_invol.toPerm L.fr) (fun j => L.B ℓ j (L.fr i) * a j)
    simp only [Function.Involutive.coe_toPerm] at this
    rw [← this]
    exact Finset.sum_congr rfl fun j _ => by rw [L.B_fr ℓ hℓ j i]
  T_H := fun ℓ hℓ => by
    ext i
    simp only [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.smul_apply, smul_eq_mul]
    have : ∀ j, L.B ℓ j i * L.m j = L.m i * L.B ℓ i j := fun j => by
      rw [mul_comm, ← L.facts.selfAdj ℓ hℓ i j]
    simp only [this, ← Finset.mul_sum, L.facts.rowSum ℓ hℓ i]
    ring

end LevelData

end Cascade

section Headline

open Matrix RH.WeilCS RH.CascadeBridge

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- **Ihara RH from the Ramanujan bound** (the graph RH of every level): a root `u` of the Ihara factor `ℓu² − λu + 1` with
`λ² ≤ 4ℓ` has `‖u‖² = 1/ℓ`. -/
theorem ihara_root_on_circle (ℓ : ℕ) (hℓ : 0 < ℓ) (lam : ℝ) (hlam : lam ^ 2 ≤ 4 * ℓ) (u : ℂ)
    (hu : (ℓ : ℂ) * u ^ 2 - lam * u + 1 = 0) : ‖u‖ ^ 2 = 1 / ℓ := by
  have hℓ' : (0 : ℝ) < ℓ := by exact_mod_cast hℓ
  have h1 := congrArg Complex.re hu
  have h2 := congrArg Complex.im hu
  simp [sq] at h1 h2
  rw [Complex.sq_norm, Complex.normSq_apply]
  by_cases hy : u.im = 0
  · rw [hy] at h1 ⊢
    simp at h1 ⊢
    have hd : (2 * ℓ * u.re - lam) ^ 2 = lam ^ 2 - 4 * ℓ := by nlinarith [h1]
    have hd0 : (2 * ℓ * u.re - lam) ^ 2 = 0 := by nlinarith [sq_nonneg (2 * ℓ * u.re - lam)]
    have hx : 2 * ℓ * u.re = lam := by nlinarith [pow_eq_zero_iff (two_ne_zero) |>.mp hd0]
    field_simp
    nlinarith [h1, hx]
  · have hx : 2 * ℓ * u.re = lam := by
      have : u.im * (2 * ℓ * u.re - lam) = 0 := by nlinarith [h2]
      rcases mul_eq_zero.mp this with h | h
      · exact absurd h hy
      · linarith
    field_simp
    linear_combination (-1 : ℝ) * h1 + u.re * hx

/-- The pencil Hodge form of the level, at the Hecke prime `ℓ`, given the Eichler correspondence. -/
theorem pencil_hodge_of_eichler [Nonempty ι] (L : LevelData ι) (hE : EichlerCorrespondence L.m L.B L.primes)
    (ℓ : ℕ) (hℓ : ℓ ∈ L.primes) :
    HodgeHyp (pencilForm L.m (2 * Real.sqrt ℓ) (L.B ℓ)) (fun _ => 1) := by
  refine pencilForm_hodge L.m L.facts.m_pos (L.B ℓ) ((ℓ : ℝ) + 1) (2 * Real.sqrt ℓ)
    (L.facts.rowSum ℓ hℓ) (L.facts.selfAdj ℓ hℓ) ?_ ?_
  · rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    nlinarith [sq_nonneg ((ℓ : ℝ) - 1)]
  · intro v hv
    have := pencil_of_eichler L.facts hE ℓ hℓ v hv
    have e : (2 * Real.sqrt ℓ) ^ 2 = 4 * ℓ := by rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]; ring
    rw [e]; exact this

/-- **The natural Hodge level at prime `q`**: for any level data, `toCascadeLevel` is a `CascadeLevel` of dimension equal to
the number of supersingular classes, with `hodge` proved (Perron–Frobenius). -/
theorem cascadeLevel_dim [Nonempty ι] (L : LevelData ι) :
    L.toCascadeLevel.level = L.q ∧ Module.finrank ℝ L.toCascadeLevel.V = Fintype.card ι := by
  refine ⟨rfl, ?_⟩
  exact Module.finrank_fintype_fun_eq_card ℝ

end Headline

section Level167

open Matrix RH.Thesis.Ramanujan167

/-- **Sanity check: the generic builder applies to the sealed level-167 data** (`ι = Fin 15`, `m = mass167`,
`B_2 = brandt167`, `fr = frob167`, `primes = {2}`). The `BrandtFacts` are the sealed `brandt167_row_sum`,
`brandt167_selfAdjoint`, kernel-decided nonnegativity and positivity; so `BrandtFacts` is not vacuous and `toCascadeLevel`
is the generic form of `level167` (same photon, same Fricke, same `T 2 = B₂ᵀ`; the Laplacian differs from `M167R` by the
constant `6`). -/
noncomputable def L167data : LevelData (Fin 15) where
  q := 167
  m := fun i => (mass167 i : ℝ)
  B := fun _ => brandt167.map (Int.cast : ℤ → ℝ)
  primes := {2}
  ℓ₀ := 2
  ℓ₀_mem := Set.mem_singleton 2
  facts :=
    { q_prime := by norm_num
      primes_prime := fun ℓ hℓ => by
        rw [Set.mem_singleton_iff.mp hℓ]; exact ⟨Nat.prime_two, by norm_num⟩
      m_pos := fun i => by
        have : ∀ i, 0 < mass167 i := by decide +kernel
        exact_mod_cast this i
      nonneg := fun ℓ _ i j => by
        have : ∀ i j : Fin 15, (0 : ℤ) ≤ brandt167 i j := by
          intro i j; fin_cases i <;> fin_cases j <;> decide
        simp only [Matrix.map_apply]
        exact_mod_cast this i j
      rowSum := fun ℓ hℓ i => by
        rw [Set.mem_singleton_iff.mp hℓ]
        have h := congrFun (brandt167_row_sum) i
        simp only [mulVec, dotProduct, mul_one] at h
        have : ((∑ j, brandt167 i j : ℤ) : ℝ) = 3 := by exact_mod_cast h
        push_cast at this
        simp only [Matrix.map_apply]
        rw [this]; norm_num
      selfAdj := fun ℓ _ i j => by
        have h := congrFun (congrFun brandt167_selfAdjoint i) j
        simp only [Matrix.diagonal_mul, Matrix.transpose_apply] at h
        simp only [Matrix.map_apply]
        exact_mod_cast h }
  fr := frob167
  fr_invol := fun i => by
    have : ∀ i, frob167 (frob167 i) = i := by decide
    exact this i
  m_fr := fun i => by
    have : ∀ i, mass167 (frob167 i) = mass167 i := by decide
    simp only [this]
  B_fr := fun ℓ _ i j => by
    have h := congrFun (congrFun frob167_comm i) j
    simp only [Matrix.submatrix_apply] at h
    simp only [Matrix.map_apply, h]
  B_comm := fun ℓ _ => rfl

theorem L167data_level : L167data.toCascadeLevel.level = 167 ∧ Module.finrank ℝ L167data.toCascadeLevel.V = 15 := by
  exact ⟨(cascadeLevel_dim L167data).1, by rw [(cascadeLevel_dim L167data).2]; simp⟩

/-- At level 167 the Ramanujan hypothesis of the generic chain is the sealed kernel-checked certificate
(`brandt167_ramanujan`, `λ² ≤ 8`), with no Eichler correspondence needed. -/
theorem L167_ramanujan_abs (v : Fin 15 → ℝ) (lam : ℝ) (hv : v ≠ 0) (hperp : L167data.m ⬝ᵥ v = 0)
    (hev : L167data.B 2 *ᵥ v = lam • v) : abs lam ≤ 2 * Real.sqrt 2 := by
  have h := RH.Thesis.Ramanujan167.brandt167_ramanujan v lam hev hperp hv
  have h2 : (2 * Real.sqrt 2) ^ 2 = 8 := by rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
  exact abs_le.mpr (abs_le_of_sq_le_sq' (by rw [h2]; exact h) (by positivity))

/-- The generic pencil Hodge form at level 167, from the sealed Ramanujan certificate alone. -/
theorem L167_pencil_hodge :
    RH.WeilCS.HodgeHyp (pencilForm L167data.m (2 * Real.sqrt 2) (L167data.B 2)) (fun _ => 1) := by
  refine pencilForm_hodge L167data.m L167data.facts.m_pos (L167data.B 2) 3 (2 * Real.sqrt 2)
    (fun i => by have := L167data.facts.rowSum 2 rfl i; norm_num at this ⊢; linarith) (L167data.facts.selfAdj 2 rfl)
    ?_ ?_
  · rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
  · intro v hv
    have := pencil_bound L167data.m L167data.facts.m_pos (L167data.B 2) 3
      (fun i => by have := L167data.facts.rowSum 2 rfl i; norm_num at this ⊢; linarith)
      (L167data.facts.selfAdj 2 rfl) (2 * Real.sqrt 2)
      (fun v lam h1 h2 h3 => L167_ramanujan_abs v lam h1 h2 h3) v hv
    have e : (2 * Real.sqrt 2) ^ 2 = 8 := by rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
    rwa [e] at this ⊢

end Level167

end RH.EsTower
