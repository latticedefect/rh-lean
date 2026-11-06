-- VENDORED from intake/raw/plans_2026-11-02/es_tower/EsTower.lean@37fa95b3 (whole file; commit 37fa95b3, the Eichler-Shimura tower data and its Ramanujan, Hodge and pencil lemmas): the module laid out at Gate A as Plans.Nov02.EsTower, minus the
-- declarations frozen in ['Def_RH_Tower_EsTower'], namespaces {'RH.Plans.FillM8': 'RH.FillM8'} applied, node theorems renamed `_vendored`.
-- Generator: scripts/pipeline/vendor.py unit37. Do not edit; regenerate.
import Mathlib
import Definitions.Def_RH_CascadeBridge
import Theorems.Thm_RH_Thesis_Ramanujan167_brandt167_row_sum
import Theorems.Thm_RH_Thesis_Ramanujan167_brandt167_selfAdjoint
import Theorems.Thm_RH_Thesis_Ramanujan167_frob167_comm
import Theorems.Thm_RH_Thesis_Ramanujan167_brandt167_ramanujan
import Definitions.Def_RH_Tower_EsTower

/-!
# The Eichler–Shimura tower: Ramanujan and the natural Hodge level at every prime `q` (2026-11-02)
Tom: "we have so much Eichler–Shimura why don't we flex". Intake file, not built with `lake`; checked with the lean-lsp
tools only. See `NOTES.md` in this folder for the chain on paper and the status of each link.

## What is proved here (axioms: `propext`, `Classical.choice`, `Quot.sound` throughout; no `so-rry`)
* `symm_bound_vendored`, `cusp_bound_vendored`: spectral lemmas (real symmetric `A`, `A s = μ s`, eigenvalues on `s^⊥` in `[-b, b]` ⇒ norm and
  numerical-radius bound `b` on `s^⊥`).
* `lap`, `lap_quad`, `lap_psd`: the weighted graph Laplacian `(μ − B) diag(1/m)` of a nonnegative mass-self-adjoint matrix
  with row sum `μ` is positive semidefinite (Perron–Frobenius; no Ramanujan).
* `lap_gap_vendored`, `pencil_bound_vendored`: the generic `M167R_quad_lower` and the pencil bound `4ℓ⟨v,v⟩ − ⟨Tv,Tv⟩ ≥ 0` from an eigenvalue bound on
  the photon-free part.
* `hodgeLap`, `hodgeLap_hodge`, `hodgeLap_pos`, `hodgeLap_negdef_vendored`: the level-generic `L167.BH`, with `HodgeHyp` (PF only).
* `pencilForm`, `pencilForm_hodge_vendored`, `pencilForm_pos_vendored`: the pencil Hodge form `P = (m·v)(m·w) − (b²⟨v,w⟩_m − ⟨Bv,Bw⟩_m)`, `HodgeHyp`
  with the photon `1` as ample class (needs the pencil bound, i.e. Ramanujan).
* `es_real_bound_vendored`, `ESWeilDatum`, `ESWeilDatum.hecke_eigenvalue_bound_vendored`: from `Fr·Ver = Ver·Fr = ℓ`, `T = Fr + Ver`, and
  `|eigenvalue of Fr| = √ℓ`: every eigenvalue of `T` is real with `|a| ≤ 2√ℓ`.
* `BrandtFacts`, `EichlerCorrespondence` (the one missing link, a hypothesis), `ramanujan_of_eichler_vendored`, `pencil_of_eichler_vendored`,
  `lap_gap_of_eichler_vendored`, `pencil_hodge_of_eichler_vendored`, `ihara_root_on_circle_vendored`.
* `LevelData`, `LevelData.toCascadeLevel`, `cascadeLevel_dim_vendored`: for any level data a `CascadeLevel` of dimension the number of
  classes with `hodge` proved; `L167data`, `L167data_level_vendored`, `L167_pencil_hodge_vendored`: the specialisation to the sealed level 167.
-/

open scoped RealInnerProductSpace

namespace RH.EsTower

section Spectral

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- A symmetric operator on a finite-dimensional real inner-product space, all of whose eigenvalues lie in
`[-b, b]`, has operator norm and numerical radius at most `b`. -/
theorem symm_bound_vendored (T : E →ₗ[ℝ] E) (hT : T.IsSymmetric) (b : ℝ)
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
theorem inner_eq_dot_vendored (x y : EuclideanSpace ℝ ι) : inner ℝ x y = x.ofLp ⬝ᵥ y.ofLp := by
  simp [PiLp.inner_apply, dotProduct, mul_comm]

/-- **Spectral bound on the complement of a top eigenvector.** `A` is a real symmetric matrix with
`A s = μ s`, `s ≠ 0`. If every eigenvalue of `A` having an eigenvector orthogonal to `s` has absolute value `≤ b`,
then for every `z ⊥ s`: `‖A z‖² ≤ b² ‖z‖²` and `|z·A z| ≤ b ‖z‖²`. -/
theorem cusp_bound_vendored (A : Matrix ι ι ℝ) (hA : Aᵀ = A) (s : ι → ℝ) (μ : ℝ) (hs : A *ᵥ s = μ • s) (b : ℝ)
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
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_eq_dot_vendored]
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
  obtain ⟨h1, h2⟩ := symm_bound_vendored R hR b hRb ⟨WithLp.toLp 2 z, hzK⟩
  have hRz : ((R ⟨WithLp.toLp 2 z, hzK⟩ : K) : EuclideanSpace ℝ ι) = WithLp.toLp 2 (A *ᵥ z) := by
    simp [R, T]
  have e1 : ‖R ⟨WithLp.toLp 2 z, hzK⟩‖ ^ 2 = (A *ᵥ z) ⬝ᵥ (A *ᵥ z) := by
    rw [Submodule.coe_norm, hRz, ← real_inner_self_eq_norm_sq, inner_eq_dot_vendored]
  have e2 : ‖(⟨WithLp.toLp 2 z, hzK⟩ : K)‖ ^ 2 = z ⬝ᵥ z := by
    rw [Submodule.coe_norm, ← real_inner_self_eq_norm_sq, inner_eq_dot_vendored]
  have e3 : inner ℝ (⟨WithLp.toLp 2 z, hzK⟩ : K) (R ⟨WithLp.toLp 2 z, hzK⟩) = z ⬝ᵥ (A *ᵥ z) := by
    rw [Submodule.coe_inner, hRz, inner_eq_dot_vendored]
  rw [e1, e2] at h1
  rw [e3, e2] at h2
  exact ⟨h1, h2⟩

end Concrete


section Laplacian

open Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]






















section Symmetrized




variable (m : ι → ℝ) (hm : ∀ i, 0 < m i) (B : Matrix ι ι ℝ) (μ : ℝ)

include hm in
theorem sqrt_ne_vendored (i : ι) : Real.sqrt (m i) ≠ 0 := (Real.sqrt_pos.mpr (hm i)).ne'

include hm in
theorem sqrt_sq_vendored (i : ι) : Real.sqrt (m i) ^ 2 = m i := Real.sq_sqrt (hm i).le

include hm in
theorem symA_symm_vendored (hsa : ∀ i j, m i * B i j = m j * B j i) : (symA m B)ᵀ = symA m B := by
  ext i j
  simp only [Matrix.transpose_apply, symA, Matrix.of_apply]
  have hi := sqrt_ne_vendored m hm i
  have hj := sqrt_ne_vendored m hm j
  have h := hsa i j
  have hi2 := sqrt_sq_vendored m hm i
  have hj2 := sqrt_sq_vendored m hm j
  field_simp
  rw [← hi2, ← hj2] at h
  nlinarith [h]

include hm in
theorem symA_s_vendored (hrow : ∀ i, ∑ j, B i j = μ) :
    symA m B *ᵥ (fun i => Real.sqrt (m i)) = μ • (fun i => Real.sqrt (m i)) := by
  ext i
  simp only [mulVec, dotProduct, symA, Matrix.of_apply, Pi.smul_apply, smul_eq_mul]
  have : ∀ j, Real.sqrt (m i) * B i j / Real.sqrt (m j) * Real.sqrt (m j) = Real.sqrt (m i) * B i j := fun j => by
    field_simp [sqrt_ne_vendored m hm j]
  simp only [this, ← Finset.mul_sum, hrow]
  ring

end Symmetrized

section Ramanujan

variable (m : ι → ℝ) (hm : ∀ i, 0 < m i) (B : Matrix ι ι ℝ) (μ : ℝ)

include hm in
/-- The eigenvalue hypothesis, transported to the symmetrization: if `|ν| ≤ b` for every eigenvalue of `B` having a
mass-orthogonal eigenvector, the same holds for `A = D^{1/2} B D^{-1/2}` and eigenvectors orthogonal to `√m`. -/
theorem symA_cusp_vendored (b : ℝ)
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
    · exact absurd h (sqrt_ne_vendored m hm i)
  · have : m ⬝ᵥ v = (fun i => Real.sqrt (m i)) ⬝ᵥ v' := by
      simp only [dotProduct, v]
      refine Finset.sum_congr rfl fun i _ => ?_
      have h3 := sqrt_ne_vendored m hm i
      have h2 := sqrt_sq_vendored m hm i
      generalize Real.sqrt (m i) = r at h2 h3 ⊢
      rw [← h2]
      field_simp
    rw [this, hperp]
  · ext i
    have h := congrFun hev i
    simp only [mulVec, dotProduct, symA, Matrix.of_apply, Pi.smul_apply, smul_eq_mul] at h ⊢
    have hi := sqrt_ne_vendored m hm i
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
theorem pencil_bound_vendored (b : ℝ)
    (hb : ∀ (v : ι → ℝ) (ν : ℝ), v ≠ 0 → m ⬝ᵥ v = 0 → B *ᵥ v = ν • v → abs ν ≤ b)
    (v : ι → ℝ) (hv : m ⬝ᵥ v = 0) :
    ∑ i, m i * (B *ᵥ v) i ^ 2 ≤ b ^ 2 * ∑ i, m i * v i ^ 2 := by
  let z : ι → ℝ := fun i => Real.sqrt (m i) * v i
  have hz : (fun i => Real.sqrt (m i)) ⬝ᵥ z = 0 := by
    have : (fun i => Real.sqrt (m i)) ⬝ᵥ z = m ⬝ᵥ v := by
      simp only [dotProduct, z]
      refine Finset.sum_congr rfl fun i _ => ?_
      have h2 := sqrt_sq_vendored m hm i
      rw [← mul_assoc, ← sq, h2]
    rw [this, hv]
  have hAz : symA m B *ᵥ z = fun i => Real.sqrt (m i) * (B *ᵥ v) i := by
    ext i
    simp only [mulVec, dotProduct, symA, Matrix.of_apply, z]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have := sqrt_ne_vendored m hm j
    field_simp
  have key := (cusp_bound_vendored (symA m B) (symA_symm_vendored m hm B hsa) _ μ (symA_s_vendored m hm B μ hrow) b
    (fun v' ν h1 h2 h3 => symA_cusp_vendored m hm B b hb v' ν h1 h2 h3) z hz).1
  rw [hAz] at key
  have e1 : ((fun i => Real.sqrt (m i) * (B *ᵥ v) i) ⬝ᵥ (fun i => Real.sqrt (m i) * (B *ᵥ v) i))
      = ∑ i, m i * (B *ᵥ v) i ^ 2 := by
    simp only [dotProduct]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h2 := sqrt_sq_vendored m hm i
    generalize Real.sqrt (m i) = r at h2 ⊢
    rw [← h2]; ring
  have e2 : z ⬝ᵥ z = ∑ i, m i * v i ^ 2 := by
    simp only [dotProduct, z]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h2 := sqrt_sq_vendored m hm i
    generalize Real.sqrt (m i) = r at h2 ⊢
    rw [← h2]; ring
  rw [e1, e2] at key
  exact key

include hm hrow hsa in
/-- **The spectral gap of the Laplacian** (generic `M167R_quad_lower`): if every eigenvalue of `B` with a mass-orthogonal
eigenvector has `|ν| ≤ b`, then on degree-zero classes `Σ x = 0`:
`(μ − b) Σ xᵢ²/mᵢ ≤ x · Lap x`. -/
theorem lap_gap_vendored (b : ℝ)
    (hb : ∀ (v : ι → ℝ) (ν : ℝ), v ≠ 0 → m ⬝ᵥ v = 0 → B *ᵥ v = ν • v → abs ν ≤ b)
    (x : ι → ℝ) (hx : ∑ i, x i = 0) :
    (μ - b) * ∑ i, x i ^ 2 / m i ≤ x ⬝ᵥ (lap m μ B *ᵥ x) := by
  let z : ι → ℝ := fun i => x i / Real.sqrt (m i)
  have hz : (fun i => Real.sqrt (m i)) ⬝ᵥ z = 0 := by
    simp only [dotProduct, z]
    rw [← hx]
    exact Finset.sum_congr rfl fun i _ => by field_simp [sqrt_ne_vendored m hm i]
  have key := (cusp_bound_vendored (symA m B) (symA_symm_vendored m hm B hsa) _ μ (symA_s_vendored m hm B μ hrow) b
    (fun v' ν h1 h2 h3 => symA_cusp_vendored m hm B b hb v' ν h1 h2 h3) z hz).2
  have e1 : z ⬝ᵥ z = ∑ i, x i ^ 2 / m i := by
    simp only [dotProduct, z]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h2 := sqrt_sq_vendored m hm i
    have h3 := sqrt_ne_vendored m hm i
    generalize Real.sqrt (m i) = r at h2 h3 ⊢
    rw [← h2]; field_simp
  have e2 : z ⬝ᵥ (symA m B *ᵥ z) = ∑ i, ∑ j, B i j * x i * x j / m j := by
    simp only [dotProduct, mulVec, symA, Matrix.of_apply, z]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h2 := sqrt_sq_vendored m hm j
    have h3 := sqrt_ne_vendored m hm j
    have h4 := sqrt_ne_vendored m hm i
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
theorem es_real_bound_vendored (ℓ : ℕ) (hℓ : 0 < ℓ) (α a : ℂ) (hα : ‖α‖ = Real.sqrt ℓ)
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




attribute [instance] ESWeilDatum.acg ESWeilDatum.mod ESWeilDatum.fd

namespace ESWeilDatum

variable {ℓ : ℕ} (D : ESWeilDatum ℓ)

/-- The Eichler–Shimura relation `Fr² − T Fr + ℓ = 0` (FLT `eichlerShimura_special_fibre_pic0_level`). -/
theorem es_relation_vendored : D.Fr * D.Fr - D.T * D.Fr + (ℓ : Module.End ℂ D.V) = 0 := by
  rw [D.T_eq, add_mul, D.Ver_Fr]
  abel

theorem T_comm_Fr_vendored : D.T * D.Fr = D.Fr * D.T := by
  rw [D.T_eq, mul_add, add_mul, D.Ver_Fr, D.Fr_Ver]

/-- **(a)+(b)+(c) in one step**: every eigenvalue `a` of the Hecke operator `T = Fr + Ver` is a real number with
`|a| ≤ 2√ℓ`. -/
theorem hecke_eigenvalue_bound_vendored (hℓ : 0 < ℓ) (a : ℂ) (ha : Module.End.HasEigenvalue D.T a) :
    a.im = 0 ∧ abs a.re ≤ 2 * Real.sqrt ℓ := by
  classical
  let E : Submodule ℂ D.V := Module.End.eigenspace D.T a
  have hinv : ∀ v ∈ E, D.Fr v ∈ E := fun v hv => by
    rw [Module.End.mem_eigenspace_iff] at hv ⊢
    have : D.T (D.Fr v) = D.Fr (D.T v) := by
      have := congrArg (fun f : Module.End ℂ D.V => f v) D.T_comm_Fr_vendored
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
  have hes := congrArg (fun f : Module.End ℂ D.V => f (x : D.V)) D.es_relation_vendored
  simp only [LinearMap.add_apply, LinearMap.sub_apply, Module.End.mul_apply, hFx, map_smul, hTx,
    LinearMap.zero_apply, Module.End.natCast_apply] at hes
  have hes' : (α ^ 2 - a * α + (ℓ : ℂ)) • (x : D.V) = 0 := by
    rw [← hes]
    module
  have hcoef : α ^ 2 - a * α + (ℓ : ℂ) = 0 := by
    rcases smul_eq_zero.mp hes' with h | h
    · exact h
    · exact absurd h hxv
  exact es_real_bound_vendored ℓ hℓ α a (D.weil α hαeig) hcoef

end ESWeilDatum

end EichlerShimura

section Chain

open Matrix

variable {ι : Type} [Fintype ι] [DecidableEq ι]







variable {q : ℕ} {m : ι → ℝ} {B : ℕ → Matrix ι ι ℝ} {primes : Set ℕ}

/-- **Ramanujan at every prime level**, from Eichler–Shimura + Weil, conditional on the Eichler correspondence. -/
theorem ramanujan_of_eichler_vendored (hF : BrandtFacts q m B primes) (hE : EichlerCorrespondence m B primes)
    (ℓ : ℕ) (hℓ : ℓ ∈ primes) (v : ι → ℝ) (lam : ℝ) (hv : v ≠ 0) (hperp : m ⬝ᵥ v = 0)
    (hev : B ℓ *ᵥ v = lam • v) : abs lam ≤ 2 * Real.sqrt ℓ := by
  obtain ⟨D, hD⟩ := hE ℓ hℓ v lam hv hperp hev
  have := (D.hecke_eigenvalue_bound_vendored (hF.primes_prime ℓ hℓ).1.pos _ hD).2
  simpa using this

/-- **The pencil form `4ℓ ⟨v,v⟩_m − ⟨B_ℓ v, B_ℓ v⟩_m ≥ 0` on the cusp part**, at every prime level. -/
theorem pencil_of_eichler_vendored (hF : BrandtFacts q m B primes) (hE : EichlerCorrespondence m B primes)
    (ℓ : ℕ) (hℓ : ℓ ∈ primes) (v : ι → ℝ) (hv : m ⬝ᵥ v = 0) :
    ∑ i, m i * (B ℓ *ᵥ v) i ^ 2 ≤ 4 * ℓ * ∑ i, m i * v i ^ 2 := by
  have h := pencil_bound_vendored m hF.m_pos (B ℓ) ((ℓ : ℝ) + 1) (hF.rowSum ℓ hℓ) (hF.selfAdj ℓ hℓ) (2 * Real.sqrt ℓ)
    (fun v lam h1 h2 h3 => ramanujan_of_eichler_vendored hF hE ℓ hℓ v lam h1 h2 h3) v hv
  have : (2 * Real.sqrt ℓ) ^ 2 = 4 * ℓ := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]; ring
  rwa [this] at h

/-- **The spectral gap of every level** (generic `M167R_quad_lower`): on degree-zero classes the weighted graph Laplacian
`(ℓ+1 − B_ℓ) W` of the supersingular `ℓ`-isogeny graph is bounded below by `(ℓ + 1 − 2√ℓ) Σ xᵢ²/mᵢ`; equivalently the
Ihara zeta of the graph satisfies RH. -/
theorem lap_gap_of_eichler_vendored (hF : BrandtFacts q m B primes) (hE : EichlerCorrespondence m B primes)
    (ℓ : ℕ) (hℓ : ℓ ∈ primes) (x : ι → ℝ) (hx : ∑ i, x i = 0) :
    ((ℓ : ℝ) + 1 - 2 * Real.sqrt ℓ) * ∑ i, x i ^ 2 / m i ≤ x ⬝ᵥ (lap m ((ℓ : ℝ) + 1) (B ℓ) *ᵥ x) :=
  lap_gap_vendored m hF.m_pos (B ℓ) ((ℓ : ℝ) + 1) (hF.rowSum ℓ hℓ) (hF.selfAdj ℓ hℓ) (2 * Real.sqrt ℓ)
    (fun v lam h1 h2 h3 => ramanujan_of_eichler_vendored hF hE ℓ hℓ v lam h1 h2 h3) x hx

end Chain

section Hodge

open Matrix RH.WeilCS

variable {ι : Type} [Fintype ι] [DecidableEq ι]



















/-- **The quantitative Hodge index** (needs Ramanujan): `B(D, D) ≤ −(μ − b) Σ Dᵢ²/mᵢ` for degree-zero `D`. -/
theorem hodgeLap_negdef_vendored (m : ι → ℝ) (hm : ∀ i, 0 < m i) (B : Matrix ι ι ℝ) (μ : ℝ)
    (hrow : ∀ i, ∑ j, B i j = μ) (hsa : ∀ i j, m i * B i j = m j * B j i) (b : ℝ)
    (hb : ∀ (v : ι → ℝ) (ν : ℝ), v ≠ 0 → m ⬝ᵥ v = 0 → B *ᵥ v = ν • v → abs ν ≤ b)
    (D : ι → ℝ) (hD : ∑ i, D i = 0) : hodgeLap m μ B D D ≤ -((μ - b) * ∑ i, D i ^ 2 / m i) := by
  rw [hodgeLap_apply, hD]
  have := lap_gap_vendored m hm B μ hrow hsa b hb D hD
  linarith

end Hodge

section Pencil

open Matrix RH.WeilCS

variable {ι : Type} [Fintype ι] [DecidableEq ι]




theorem pencilForm_apply_vendored (m : ι → ℝ) (b : ℝ) (B : Matrix ι ι ℝ) (v w : ι → ℝ) :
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

theorem m_dot_mulVec_vendored (m : ι → ℝ) (B : Matrix ι ι ℝ) (μ : ℝ) (hrow : ∀ i, ∑ j, B i j = μ)
    (hsa : ∀ i j, m i * B i j = m j * B j i) (D : ι → ℝ) : m ⬝ᵥ (B *ᵥ D) = μ * (m ⬝ᵥ D) := by
  simp only [dotProduct, mulVec, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  have : ∀ i, m i * (B i j * D j) = D j * (m j * B j i) := fun i => by
    rw [← hsa i j]; ring
  simp only [this, ← Finset.mul_sum, hrow j]
  ring

/-- **The pencil Hodge form satisfies `HodgeHyp` with the photon `1` as ample class**, at any level: assume only
`b² ≤ μ²` (`4ℓ ≤ (ℓ+1)²`) and the pencil bound on the cusp part (what Ramanujan gives, `pencil_of_eichler_vendored`). -/
theorem pencilForm_hodge_vendored [Nonempty ι] (m : ι → ℝ) (hm : ∀ i, 0 < m i) (B : Matrix ι ι ℝ) (μ b : ℝ)
    (hrow : ∀ i, ∑ j, B i j = μ) (hsa : ∀ i j, m i * B i j = m j * B j i) (hbμ : b ^ 2 ≤ μ ^ 2)
    (hpen : ∀ v : ι → ℝ, m ⬝ᵥ v = 0 → ∑ i, m i * (B *ᵥ v) i ^ 2 ≤ b ^ 2 * ∑ i, m i * v i ^ 2) :
    HodgeHyp (pencilForm m b B) (fun _ => 1) := by
  intro D hD
  have hpos : 0 < ∑ j, m j := Finset.sum_pos (fun j _ => hm j) Finset.univ_nonempty
  have hB1 : B *ᵥ (fun _ => (1 : ℝ)) = fun _ => μ := by
    ext i; simp [mulVec, dotProduct, hrow i]
  rw [pencilForm_apply_vendored] at hD ⊢
  have e1 : m ⬝ᵥ (fun _ : ι => (1 : ℝ)) = ∑ j, m j := by simp [dotProduct]
  have e2 : ∑ i, m i * D i * (1 : ℝ) = m ⬝ᵥ D := by simp [dotProduct]
  have e3 : ∑ i, m i * (B *ᵥ D) i * (B *ᵥ fun _ => (1 : ℝ)) i = μ * (μ * (m ⬝ᵥ D)) := by
    rw [hB1, ← m_dot_mulVec_vendored m B μ hrow hsa D]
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

theorem pencilForm_pos_vendored [Nonempty ι] (m : ι → ℝ) (hm : ∀ i, 0 < m i) (B : Matrix ι ι ℝ) (μ b : ℝ)
    (hrow : ∀ i, ∑ j, B i j = μ) (hbμ : b ^ 2 ≤ μ ^ 2) :
    0 < pencilForm m b B (fun _ => 1) (fun _ => 1) := by
  have hpos : 0 < ∑ j, m j := Finset.sum_pos (fun j _ => hm j) Finset.univ_nonempty
  have hB1 : B *ᵥ (fun _ => (1 : ℝ)) = fun _ => μ := by
    ext i; simp [mulVec, dotProduct, hrow i]
  rw [pencilForm_apply_vendored, hB1]
  simp only [dotProduct, mul_one]
  have : ∑ i : ι, m i * μ * μ = μ ^ 2 * ∑ i, m i := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
  rw [this]
  nlinarith [hpos]

end Pencil

section Cascade

open Matrix RH.WeilCS RH.CascadeBridge

variable {ι : Type} [Fintype ι] [DecidableEq ι]










namespace LevelData

variable (L : LevelData ι)


































end LevelData

end Cascade

section Headline

open Matrix RH.WeilCS RH.CascadeBridge

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- **Ihara RH from the Ramanujan bound** (the graph RH of every level): a root `u` of the Ihara factor `ℓu² − λu + 1` with
`λ² ≤ 4ℓ` has `‖u‖² = 1/ℓ`. -/
theorem ihara_root_on_circle_vendored (ℓ : ℕ) (hℓ : 0 < ℓ) (lam : ℝ) (hlam : lam ^ 2 ≤ 4 * ℓ) (u : ℂ)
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
theorem pencil_hodge_of_eichler_vendored [Nonempty ι] (L : LevelData ι) (hE : EichlerCorrespondence L.m L.B L.primes)
    (ℓ : ℕ) (hℓ : ℓ ∈ L.primes) :
    HodgeHyp (pencilForm L.m (2 * Real.sqrt ℓ) (L.B ℓ)) (fun _ => 1) := by
  refine pencilForm_hodge_vendored L.m L.facts.m_pos (L.B ℓ) ((ℓ : ℝ) + 1) (2 * Real.sqrt ℓ)
    (L.facts.rowSum ℓ hℓ) (L.facts.selfAdj ℓ hℓ) ?_ ?_
  · rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    nlinarith [sq_nonneg ((ℓ : ℝ) - 1)]
  · intro v hv
    have := pencil_of_eichler_vendored L.facts hE ℓ hℓ v hv
    have e : (2 * Real.sqrt ℓ) ^ 2 = 4 * ℓ := by rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]; ring
    rw [e]; exact this

/-- **The natural Hodge level at prime `q`**: for any level data, `toCascadeLevel` is a `CascadeLevel` of dimension equal to
the number of supersingular classes, with `hodge` proved (Perron–Frobenius). -/
theorem cascadeLevel_dim_vendored [Nonempty ι] (L : LevelData ι) :
    L.toCascadeLevel.level = L.q ∧ Module.finrank ℝ L.toCascadeLevel.V = Fintype.card ι := by
  refine ⟨rfl, ?_⟩
  exact Module.finrank_fintype_fun_eq_card ℝ

end Headline

section Level167

open Matrix RH.Thesis.Ramanujan167




theorem L167data_level_vendored : L167data.toCascadeLevel.level = 167 ∧ Module.finrank ℝ L167data.toCascadeLevel.V = 15 := by
  exact ⟨(cascadeLevel_dim_vendored L167data).1, by rw [(cascadeLevel_dim_vendored L167data).2]; simp⟩

/-- At level 167 the Ramanujan hypothesis of the generic chain is the sealed kernel-checked certificate
(`brandt167_ramanujan`, `λ² ≤ 8`), with no Eichler correspondence needed. -/
theorem L167_ramanujan_abs_vendored (v : Fin 15 → ℝ) (lam : ℝ) (hv : v ≠ 0) (hperp : L167data.m ⬝ᵥ v = 0)
    (hev : L167data.B 2 *ᵥ v = lam • v) : abs lam ≤ 2 * Real.sqrt 2 := by
  have h := RH.Thesis.Ramanujan167.brandt167_ramanujan v lam hev hperp hv
  have h2 : (2 * Real.sqrt 2) ^ 2 = 8 := by rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
  exact abs_le.mpr (abs_le_of_sq_le_sq' (by rw [h2]; exact h) (by positivity))

/-- The generic pencil Hodge form at level 167, from the sealed Ramanujan certificate alone. -/
theorem L167_pencil_hodge_vendored :
    RH.WeilCS.HodgeHyp (pencilForm L167data.m (2 * Real.sqrt 2) (L167data.B 2)) (fun _ => 1) := by
  refine pencilForm_hodge_vendored L167data.m L167data.facts.m_pos (L167data.B 2) 3 (2 * Real.sqrt 2)
    (fun i => by have := L167data.facts.rowSum 2 rfl i; norm_num at this ⊢; linarith) (L167data.facts.selfAdj 2 rfl)
    ?_ ?_
  · rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
  · intro v hv
    have := pencil_bound_vendored L167data.m L167data.facts.m_pos (L167data.B 2) 3
      (fun i => by have := L167data.facts.rowSum 2 rfl i; norm_num at this ⊢; linarith)
      (L167data.facts.selfAdj 2 rfl) (2 * Real.sqrt 2)
      (fun v lam h1 h2 h3 => L167_ramanujan_abs_vendored v lam h1 h2 h3) v hv
    have e : (2 * Real.sqrt 2) ^ 2 = 8 := by rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
    rwa [e] at this ⊢

end Level167

end RH.EsTower
