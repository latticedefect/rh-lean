/-
Copyright (c) 2026 the Brandt-FCC-Kerr framework authors.
Released under Apache 2.0 license.
-/
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Gershgorin
import ClassicalRH.BrandtData

/-!
# RHClose.WardPositivity — Ward + nonnegativity ⟹ the spectral-gap operator is PSD

**REBUILD RULE (verbatim, binds this file).** SEARCH SPHERE PACKING FIRST — the vendored
Sphere-Packing-Lean corpus (and Mathlib under it) almost always already contains or has
REDUCED what you are about to build. Before any build, derivation, or agent dispatch:
(1) search the corpus under MATHEMATICAL names (not our project names — the nomenclature
differs); (2) name the corpus file whose reduction the work stands on; (3) if no file can be
named, the search has not happened — stop and search. Absence claims require an exhaustive
SHOWN search (terms listed). THE THIRD CORPUS: our own sibling namespaces — `ClassicalRH/`
(incl. `Confluence/`), `RiemannHypothesis/`, `PrimeNumberTheoremAnd/` under `lean_rh_final` —
are corpora under the SAME rule. Every search sweeps them; every absence claim covers them.

**The search (shown; it is `ClassicalRH/MarkovReflection.lean`'s own, re-run 2026-09-03).** Mathlib
carries Gershgorin (`Mathlib/LinearAlgebra/Matrix/Gershgorin.lean`, `Matrix.eigenvalue_mem_ball`)
but it lands on eigenvalue balls of a general matrix, and routing those back to `PosSemidef` costs
the spectral theorem. Terms `gershgorin`, `diagonal(ly) dominan*`, `row_sum`, `rowSum`, and a
"row sums ≤ C ⟹ C•1 − B PSD" statement over Mathlib and `SpherePacking/`: no such lemma
(SpherePacking's `rowSum` hits are Leech generator divisibility in `Dim24/LeechLattice/Norm.lean`
and `gegenbauerRowSum24`, unrelated). `ClassicalRH/MarkovReflection.lean` contains the elementary
argument in a comment but that module does not build in this pin (`conjTranspose_eq_transpose_of_isROrC`
renamed) and is not imported here. So the lemma is rebuilt from scratch below, standing only on
Mathlib's `Matrix.posSemidef_iff_dotProduct_mulVec` (or `PosSemidef` unfolded) and elementary algebra.

**The mathematics (thesis Ch4 §4.5.6, the Ward-identity paragraph).** For a real symmetric matrix
`B` with nonnegative entries whose row sums are all `≤ C`, AM–GM gives, for every real vector `x`,

`xᵀBx = Σᵢⱼ Bᵢⱼ xᵢ xⱼ ≤ Σᵢⱼ Bᵢⱼ (xᵢ² + xⱼ²)/2 = ½ Σᵢ (Σⱼ Bᵢⱼ) xᵢ² + ½ Σⱼ (Σᵢ Bᵢⱼ) xⱼ² ≤ C ‖x‖²`,

the second sum using symmetry to turn column sums into row sums. Hence `C • 1 − B ⪰ 0`. Applied to
the crystal: the Ward identity (`B_m · 1 = σ₁(m) · 1`, proved along the width in
`RHClose/WidthWard.lean`) plus Eichler nonnegativity gives `σ₁(m) • 1 − B_m ⪰ 0` at every Hecke
index — the photon saturates the bound, and the gap operator is positive semidefinite. That
positivity is what the chapter's Krein quantization needs, and it is the `≤ q + 1` half of the
Ramanujan picture, proved by counting rather than by Deligne.
-/

namespace RHClose.WardPositivity

open Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **Ward + nonnegativity ⟹ the quadratic form is bounded by `C‖x‖²`.** For a symmetric matrix
with nonnegative entries and row sums `≤ C`. -/
theorem dotProduct_mulVec_le_of_rowSum_le {B : Matrix n n ℝ} {C : ℝ}
    (hsymm : ∀ i j, B i j = B j i) (hnn : ∀ i j, 0 ≤ B i j)
    (hrow : ∀ i, ∑ j, B i j ≤ C) (x : n → ℝ) :
    x ⬝ᵥ B *ᵥ x ≤ C * (x ⬝ᵥ x) := by
  have hexpand : x ⬝ᵥ B *ᵥ x = ∑ i, ∑ j, B i j * (x i * x j) := by
    simp only [dotProduct, mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hpt : ∀ i j, B i j * (x i * x j) ≤ B i j * (x i ^ 2 / 2) + B i j * (x j ^ 2 / 2) := by
    intro i j
    have h3 : x i * x j ≤ x i ^ 2 / 2 + x j ^ 2 / 2 := by
      nlinarith [sq_nonneg (x i - x j)]
    have h4 := mul_le_mul_of_nonneg_left h3 (hnn i j)
    rw [mul_add] at h4
    exact h4
  have hsum1 : ∑ i, ∑ j, B i j * (x i * x j)
      ≤ ∑ i, ∑ j, (B i j * (x i ^ 2 / 2) + B i j * (x j ^ 2 / 2)) := by
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hpt i j
  have hsplit : ∑ i, ∑ j, (B i j * (x i ^ 2 / 2) + B i j * (x j ^ 2 / 2))
      = (∑ i, ∑ j, B i j * (x i ^ 2 / 2)) + (∑ i, ∑ j, B i j * (x j ^ 2 / 2)) := by
    simp [Finset.sum_add_distrib]
  have hterm1 : ∑ i, ∑ j, B i j * (x i ^ 2 / 2) ≤ C / 2 * ∑ i, x i ^ 2 := by
    have e1 : ∑ i, ∑ j, B i j * (x i ^ 2 / 2) = ∑ i, (∑ j, B i j) * (x i ^ 2 / 2) := by
      simp_rw [← Finset.sum_mul]
    rw [e1]
    calc ∑ i, (∑ j, B i j) * (x i ^ 2 / 2)
        ≤ ∑ i, C * (x i ^ 2 / 2) :=
          Finset.sum_le_sum fun i _ =>
            mul_le_mul_of_nonneg_right (hrow i) (by positivity)
      _ = C / 2 * ∑ i, x i ^ 2 := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by ring
  have hterm2 : ∑ i, ∑ j, B i j * (x j ^ 2 / 2) ≤ C / 2 * ∑ i, x i ^ 2 := by
    have e2 : ∑ i, ∑ j, B i j * (x j ^ 2 / 2) = ∑ j, ∑ i, B j i * (x j ^ 2 / 2) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ =>
        Finset.sum_congr rfl fun i _ => by rw [hsymm i j]
    have e3 : ∑ j, ∑ i, B j i * (x j ^ 2 / 2) = ∑ j, (∑ i, B j i) * (x j ^ 2 / 2) := by
      simp_rw [← Finset.sum_mul]
    rw [e2, e3]
    calc ∑ j, (∑ i, B j i) * (x j ^ 2 / 2)
        ≤ ∑ j, C * (x j ^ 2 / 2) :=
          Finset.sum_le_sum fun j _ =>
            mul_le_mul_of_nonneg_right (hrow j) (by positivity)
      _ = C / 2 * ∑ i, x i ^ 2 := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => by ring
  have hxx : x ⬝ᵥ x = ∑ i, x i ^ 2 := by
    simp [dotProduct, sq]
  have hfinal : C / 2 * ∑ i, x i ^ 2 + C / 2 * ∑ i, x i ^ 2 = C * ∑ i, x i ^ 2 := by ring
  rw [hexpand, hxx]
  rw [hsplit] at hsum1
  linarith [hsum1, hterm1, hterm2, hfinal]

/-- **The spectral-gap operator is positive semidefinite.** `C • 1 − B ⪰ 0` whenever `B` is
symmetric with nonnegative entries and row sums `≤ C`. -/
theorem posSemidef_smul_one_sub {B : Matrix n n ℝ} {C : ℝ}
    (hsymm : ∀ i j, B i j = B j i) (hnn : ∀ i j, 0 ≤ B i j)
    (hrow : ∀ i, ∑ j, B i j ≤ C) :
    (C • (1 : Matrix n n ℝ) - B).PosSemidef := by
  have hB : B.IsHermitian := by
    show Bᴴ = B
    ext i j
    rw [Matrix.conjTranspose_apply, star_trivial]
    exact (hsymm i j).symm
  have h1 : (C • (1 : Matrix n n ℝ)).IsHermitian := by
    show (C • (1 : Matrix n n ℝ))ᴴ = C • (1 : Matrix n n ℝ)
    rw [Matrix.conjTranspose_smul, star_trivial, Matrix.conjTranspose_one]
  have hHerm : (C • (1 : Matrix n n ℝ) - B).IsHermitian := h1.sub hB
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hHerm fun x => ?_
  rw [star_trivial]
  have hle := dotProduct_mulVec_le_of_rowSum_le hsymm hnn hrow x
  have hexp : (C • (1 : Matrix n n ℝ) - B) *ᵥ x = C • x - B *ᵥ x := by
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
  rw [hexp, dotProduct_sub, dotProduct_smul]
  simp only [smul_eq_mul]
  linarith [hle]

/-- **Every eigenvalue is `≤ C`** — the Gershgorin conclusion, obtained from the quadratic-form
bound rather than from `Matrix.eigenvalue_mem_ball`, so no spectral theorem is used: if `B v = μ v`
with `v ≠ 0` then `μ (v ⬝ᵥ v) = v ⬝ᵥ B *ᵥ v ≤ C (v ⬝ᵥ v)` and `v ⬝ᵥ v > 0`. -/
theorem eigenvalue_le_of_rowSum_le {B : Matrix n n ℝ} {C : ℝ}
    (hsymm : ∀ i j, B i j = B j i) (hnn : ∀ i j, 0 ≤ B i j)
    (hrow : ∀ i, ∑ j, B i j ≤ C) {μ : ℝ} {v : n → ℝ} (hv : v ≠ 0) (hev : B *ᵥ v = μ • v) :
    μ ≤ C := by
  have hle := dotProduct_mulVec_le_of_rowSum_le hsymm hnn hrow v
  rw [hev, dotProduct_smul] at hle
  simp only [smul_eq_mul] at hle
  have hvv_nonneg : 0 ≤ v ⬝ᵥ v := Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)
  have hvv_ne : v ⬝ᵥ v ≠ 0 := fun h => hv (dotProduct_self_eq_zero.mp h)
  have hvv_pos : 0 < v ⬝ᵥ v := lt_of_le_of_ne hvv_nonneg (Ne.symm hvv_ne)
  exact le_of_mul_le_mul_right hle hvv_pos

/-- **The weighted Ward bound** (the Eichler metric). For a symmetric matrix with nonnegative
entries whose row sums are bounded by `C * e i` with `e` a positive weight profile. -/
theorem dotProduct_mulVec_le_of_rowSum_le_weighted {N : Matrix n n ℝ} {C : ℝ} {e : n → ℝ}
    (hsymm : ∀ i j, N i j = N j i) (hnn : ∀ i j, 0 ≤ N i j)
    (hrow : ∀ i, ∑ j, N i j ≤ C * e i) (x : n → ℝ) :
    x ⬝ᵥ N *ᵥ x ≤ C * ∑ i, e i * x i ^ 2 := by
  have hexpand : x ⬝ᵥ N *ᵥ x = ∑ i, ∑ j, N i j * (x i * x j) := by
    simp only [dotProduct, mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hpt : ∀ i j, N i j * (x i * x j) ≤ N i j * (x i ^ 2 / 2) + N i j * (x j ^ 2 / 2) := by
    intro i j
    have h3 : x i * x j ≤ x i ^ 2 / 2 + x j ^ 2 / 2 := by
      nlinarith [sq_nonneg (x i - x j)]
    have h4 := mul_le_mul_of_nonneg_left h3 (hnn i j)
    rw [mul_add] at h4
    exact h4
  have hsum1 : ∑ i, ∑ j, N i j * (x i * x j)
      ≤ ∑ i, ∑ j, (N i j * (x i ^ 2 / 2) + N i j * (x j ^ 2 / 2)) := by
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hpt i j
  have hsplit : ∑ i, ∑ j, (N i j * (x i ^ 2 / 2) + N i j * (x j ^ 2 / 2))
      = (∑ i, ∑ j, N i j * (x i ^ 2 / 2)) + (∑ i, ∑ j, N i j * (x j ^ 2 / 2)) := by
    simp [Finset.sum_add_distrib]
  have hterm1 : ∑ i, ∑ j, N i j * (x i ^ 2 / 2) ≤ C / 2 * ∑ i, e i * x i ^ 2 := by
    have e1 : ∑ i, ∑ j, N i j * (x i ^ 2 / 2) = ∑ i, (∑ j, N i j) * (x i ^ 2 / 2) := by
      simp_rw [← Finset.sum_mul]
    rw [e1]
    calc ∑ i, (∑ j, N i j) * (x i ^ 2 / 2)
        ≤ ∑ i, (C * e i) * (x i ^ 2 / 2) :=
          Finset.sum_le_sum fun i _ =>
            mul_le_mul_of_nonneg_right (hrow i) (by positivity)
      _ = C / 2 * ∑ i, e i * x i ^ 2 := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by ring
  have hterm2 : ∑ i, ∑ j, N i j * (x j ^ 2 / 2) ≤ C / 2 * ∑ i, e i * x i ^ 2 := by
    have e2 : ∑ i, ∑ j, N i j * (x j ^ 2 / 2) = ∑ j, ∑ i, N j i * (x j ^ 2 / 2) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ =>
        Finset.sum_congr rfl fun i _ => by rw [hsymm i j]
    have e3 : ∑ j, ∑ i, N j i * (x j ^ 2 / 2) = ∑ j, (∑ i, N j i) * (x j ^ 2 / 2) := by
      simp_rw [← Finset.sum_mul]
    rw [e2, e3]
    calc ∑ j, (∑ i, N j i) * (x j ^ 2 / 2)
        ≤ ∑ j, (C * e j) * (x j ^ 2 / 2) :=
          Finset.sum_le_sum fun j _ =>
            mul_le_mul_of_nonneg_right (hrow j) (by positivity)
      _ = C / 2 * ∑ i, e i * x i ^ 2 := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => by ring
  have hfinal : C / 2 * ∑ i, e i * x i ^ 2 + C / 2 * ∑ i, e i * x i ^ 2
      = C * ∑ i, e i * x i ^ 2 := by ring
  rw [hexpand]
  rw [hsplit] at hsum1
  linarith [hsum1, hterm1, hterm2, hfinal]

/-- **The Eichler-metric Ward bound for a quasi-Hermitian nonnegative matrix.** If `B` has
nonnegative entries, positive weights `d` with the Eichler relation `B i j * d j = B j i * d i`,
and row sums `∑ j, B i j ≤ C`, then in the Eichler metric `⟨x, y⟩ = ∑ i, x i * y i / d i` the
quadratic form obeys `∑ i, ∑ j, B i j * x i * x j / d i ≤ C * ∑ i, x i ^ 2 / d i`. -/
theorem eichler_quadratic_form_le {B : Matrix n n ℝ} {C : ℝ} {d : n → ℝ}
    (hd : ∀ i, 0 < d i) (hnn : ∀ i j, 0 ≤ B i j)
    (heichler : ∀ i j, B i j * d j = B j i * d i)
    (hrow : ∀ i, ∑ j, B i j ≤ C) (x : n → ℝ) :
    (∑ i, ∑ j, B i j * (x i * x j) / d i) ≤ C * ∑ i, x i ^ 2 / d i := by
  have hsymmN : ∀ i j, B i j / d i = B j i / d j := by
    intro i j
    rw [div_eq_div_iff (hd i).ne' (hd j).ne']
    exact heichler i j
  have hnnN : ∀ i j, 0 ≤ B i j / d i := fun i j => div_nonneg (hnn i j) (hd i).le
  have hrowN : ∀ i, ∑ j, B i j / d i ≤ C * (1 / d i) := by
    intro i
    have heq : ∑ j, B i j / d i = (∑ j, B i j) * (1 / d i) := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ => div_eq_mul_one_div (B i j) (d i)
    rw [heq]
    exact mul_le_mul_of_nonneg_right (hrow i) (one_div_nonneg.mpr (hd i).le)
  have hmain := dotProduct_mulVec_le_of_rowSum_le_weighted
      (N := fun i j => B i j / d i) (e := fun i => 1 / d i) (C := C)
      hsymmN hnnN hrowN x
  have hlhs : x ⬝ᵥ (fun i j => B i j / d i : Matrix n n ℝ) *ᵥ x
      = ∑ i, ∑ j, B i j * (x i * x j) / d i := by
    simp only [dotProduct, mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hrhs : C * ∑ i, (1 / d i) * x i ^ 2 = C * ∑ i, x i ^ 2 / d i := by
    congr 1
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hlhs, hrhs] at hmain
  exact hmain

/-! ## The projection removes the weighting (Tom, 2026-09-04)

The Eichler weights at level 167 are `![2,1,1,1,1,1,1,1,1,1,1,3,1,1,1]`
(`ClassicalRH.BrandtData.eichlerWeights`): non-unit exactly at the two classes `0` and `11`, the
curves with extra automorphisms. The Ricci-flow surgery of thesis Ch4 §4.6.6 sheds exactly
`{0, 11, 12}` and keeps the 12-vertex core `{1,…,10,13,14}`. So **every weight on the core is `1`**:
the Eichler metric is flat there, the core block of `B167` is genuinely symmetric, and the
UNWEIGHTED Ward bound above applies to it with no modification. Globally the weighted form is the
correct object (`BrandtData`'s own note: `3·D167 − B167·D167`, not `3·I − B167`, carries the
Ramanujan bound); on the core the two coincide. -/

/-- The surgery core of thesis Ch4 §4.6.6: the 12 vertices kept by the Ricci flow. -/
def surgeryCore : Finset (Fin 15) := {1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14}

/-- **Every Eichler weight on the surgery core is `1`** — the projection removes the weighting. -/
theorem eichlerWeights_eq_one_on_core :
    ∀ i ∈ surgeryCore, ClassicalRH.BrandtData.eichlerWeights i = 1 := by decide

/-- **The non-unit weights sit exactly at two of the three shed vertices.** -/
theorem eichlerWeights_ne_one_iff :
    ∀ i : Fin 15, ClassicalRH.BrandtData.eichlerWeights i ≠ 1 ↔ (i = 0 ∨ i = 11) := by decide

/-- **The core block of `B167` is symmetric.** With all weights `1` on the core, the Eichler
relation `B i j * d j = B j i * d i` degenerates to plain symmetry there — checked directly. -/
theorem B167_symm_on_core :
    ∀ i ∈ surgeryCore, ∀ j ∈ surgeryCore,
      ClassicalRH.BrandtData.B167 i j = ClassicalRH.BrandtData.B167 j i := by decide


end RHClose.WardPositivity
