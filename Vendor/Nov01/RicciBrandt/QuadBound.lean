-- VENDORED from intake/raw/plans_2026-11-01/ricci_brandt/QuadBound.lean@ccc75e8 (whole file, as ported to the pin in ricci_brandt/NOTES.md): the module laid out at Gate A as Plans.Nov01.RicciBrandt.QuadBound, minus the
-- declarations frozen in [], namespaces {'ClassicalRH': 'RH.Thesis', 'RHClose': 'RH.Thesis', 'RiemannHypothesis': 'RH.Thesis', 'Framework': 'RH.Thesis.Framework', 'RicciBrandt167': 'RH.Thesis.RicciBrandt167'} applied, node theorems renamed `_vendored`.
-- Generator: scripts/pipeline/vendor.py unit23w2. Do not edit; regenerate.
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Algebra.Order.Star.Real
import Vendor.Nov01.RicciBrandt.SpectralSlice
import Definitions.Def_RH_Thesis_SpectralBridge

/-!
# From an eigenvalue bound to a quadratic-form bound (new glue, rh-lean intake)

The thesis' `RicciPhotonProjection` takes the cusp Ramanujan bound in QUADRATIC-FORM form
(`|w ⬝ᵥ A w| ≤ 2√q (w ⬝ᵥ w)` for `w` orthogonal to the photon), while the sealed level-167 certificate
(`brandt167_ramanujan`) is an EIGENVECTOR statement (`λ² ≤ 8`). For a real symmetric matrix the two are equivalent by
the spectral theorem; this file proves the direction needed, once, for any size. It uses only the thesis'
`SpectralBridge` slice (`inner_apply_eq_sum_sq`, `norm_sq_eq_sum_sq`) and Mathlib's `IsSymmetric.eigenvectorBasis`.
-/

namespace RH.Thesis.RicciBrandt167

open Matrix RH.Thesis.SpectralBridge
open scoped InnerProductSpace

/-- If every eigenvalue of the real symmetric matrix `A` has `l² ≤ c²`, then `|w ⬝ᵥ A w| ≤ c (w ⬝ᵥ w)`. -/
theorem quad_abs_le_of_eigen {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : Aᵀ = A) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ (v : Fin n → ℝ) (l : ℝ), v ≠ 0 → A *ᵥ v = l • v → l ^ 2 ≤ c ^ 2) (w : Fin n → ℝ) :
    |w ⬝ᵥ (A *ᵥ w)| ≤ c * (w ⬝ᵥ w) := by
  classical
  have hH : A.IsHermitian := by
    unfold Matrix.IsHermitian
    rw [Matrix.conjTranspose_eq_transpose_of_trivial]
    exact hA
  let T : Vec n →ₗ[ℝ] Vec n := Matrix.toEuclideanLin A
  have hsym : T.IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr hH
  have hn : Module.finrank ℝ (Vec n) = n := finrank_euclideanSpace_fin
  set b := hsym.eigenvectorBasis hn
  set g := hsym.eigenvalues hn
  have hg : ∀ i, T (b i) = g i • b i := hsym.apply_eigenvectorBasis hn
  have hgc : ∀ i, |g i| ≤ c := by
    intro i
    have hb0 : (b i).ofLp ≠ 0 := by
      intro h0
      have : b i = 0 := by
        apply WithLp.ofLp_injective 2
        simpa using h0
      have h1 := b.orthonormal.1 i
      rw [this] at h1
      simp at h1
    have hev : A *ᵥ (b i).ofLp = g i • (b i).ofLp := by
      have := congrArg WithLp.ofLp (hg i)
      simpa [T] using this
    exact abs_le_of_sq_le_sq (h _ _ hb0 hev) hc
  let x : Vec n := WithLp.toLp 2 w
  have hxT : ⟪x, T x⟫_ℝ = w ⬝ᵥ (A *ᵥ w) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [T, x, dotProduct_comm]
  have hxx : ‖x‖ ^ 2 = w ⬝ᵥ w := by
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]
    simp [x]
  rw [← hxT, inner_apply_eq_sum_sq b g hg x, ← hxx, norm_sq_eq_sum_sq b x, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [abs_mul, abs_sq]
  exact mul_le_mul_of_nonneg_right (hgc i) (sq_nonneg _)

/-- The same bound on the orthogonal complement of a photon `m` (`A m = α m`), from a bound on the eigenvalues of
photon-orthogonal eigenvectors only. -/
theorem quad_abs_le_cusp {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : Aᵀ = A) (m : Fin n → ℝ) (hm : m ≠ 0)
    (α : ℝ) (hAm : A *ᵥ m = α • m) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ (v : Fin n → ℝ) (l : ℝ), v ≠ 0 → m ⬝ᵥ v = 0 → A *ᵥ v = l • v → l ^ 2 ≤ c ^ 2)
    (w : Fin n → ℝ) (hw : m ⬝ᵥ w = 0) :
    |w ⬝ᵥ (A *ᵥ w)| ≤ c * (w ⬝ᵥ w) := by
  classical
  have hmm : 0 < m ⬝ᵥ m := by
    have h := (Matrix.dotProduct_self_star_pos_iff (v := m)).mpr hm
    simpa using h
  let k : ℝ := α / (m ⬝ᵥ m)
  let A' : Matrix (Fin n) (Fin n) ℝ := A - k • Matrix.vecMulVec m m
  have hA' : A'ᵀ = A' := by
    ext i j
    have := congrFun (congrFun hA i) j
    simp only [A', Matrix.transpose_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
      smul_eq_mul] at this ⊢
    rw [this, mul_comm (m j)]
  have hA'm : A' *ᵥ m = 0 := by
    simp only [A', Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.vecMulVec_mulVec, hAm]
    ext i
    simp [k]
    field_simp
    ring
  have hperp : ∀ v : Fin n → ℝ, m ⬝ᵥ (A' *ᵥ v) = 0 := by
    intro v
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hA', hA'm]
    simp
  have hA'v : ∀ v : Fin n → ℝ, A' *ᵥ v = A *ᵥ v - (k * (m ⬝ᵥ v)) • m := by
    intro v
    simp only [A', Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.vecMulVec_mulVec]
    ext i
    simp
    ring
  have hmain := quad_abs_le_of_eigen A' hA' hc (fun v l hv hvl => by
    have h0 : l * (m ⬝ᵥ v) = 0 := by
      have := hperp v
      rw [hvl, dotProduct_smul, smul_eq_mul] at this
      exact this
    by_cases hl : l = 0
    · simp [hl, sq_nonneg]
    · have hmv : m ⬝ᵥ v = 0 := (mul_eq_zero.mp h0).resolve_left hl
      refine h v l hv hmv ?_
      rw [← hvl, hA'v, hmv]
      simp) w
  have hw' : w ⬝ᵥ (A' *ᵥ w) = w ⬝ᵥ (A *ᵥ w) := by
    rw [hA'v, hw]
    simp
  rwa [hw'] at hmain

end RH.Thesis.RicciBrandt167
