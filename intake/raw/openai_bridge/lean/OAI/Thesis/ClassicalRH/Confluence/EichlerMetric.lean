import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Data.Real.Sqrt
import OAI.Thesis.ClassicalRH.BrandtData

/-!
# `EichlerMetric` — quasi-Hermiticity with positive metric (C1)

The Eichler relation `B · D = D · Bᵀ` for a positive diagonal weight matrix `D`
makes the (generally non-symmetric) Brandt/Hecke matrix `B` **quasi-Hermitian**:
conjugating by `D^{1/2}` produces a genuinely symmetric matrix with the *same*
characteristic polynomial as `B`. Since a real symmetric matrix is Hermitian
(`TrivialStar ℝ`), its characteristic polynomial splits completely into real
roots (`Matrix.IsHermitian.roots_charpoly_eq_eigenvalues₀`). Transporting this
back along the equal-charpoly identity shows **all of `B`'s eigenvalues are
real**, with no symmetry assumption on `B` itself — only the weighted (Eichler)
relation.

This is `C1` of `CARVE_NEW_PROOF.md`: the concrete instance is level 167
(`ClassicalRH.BrandtData.B167`, `D167`), and the general theorem is stated for
arbitrary finite index sets.

## Weight vector

`ClassicalRH.BrandtData` already carries the verified Eichler weight vector
`eichlerWeights : Fin 15 → ℤ := ![2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 3, 1, 1, 1]`
(weight 2 at class 0, weight 3 at class 11, weight 1 elsewhere) together with
`D167 := Matrix.diagonal eichlerWeights` and the kernel-checked relation
`B167_eichler_relation : B167 * D167 = D167 * B167ᵀ` (kernel `decide`).

This vector was cross-checked directly against
`thesis_final/16_riemann_hypothesis/sage/_out/68_brandt_theta_degree_form.json`,
field `data.monodromy_weights = [2,1,1,1,1,1,1,1,1,1,1,3,1,1,1]` — an exact
match. (The work order's *candidate* vector
`diag(2,1,1,1,1,1,1,1,1,1,1,3,2,1,1)`, with an extra weight 2 at class 12, is
**not** the correct vector: class 12 carries weight 1. We do not hardcode a new
candidate here; we reuse `BrandtData`'s already-verified `eichlerWeights` /
`D167` / `B167_eichler_relation` directly, per the hard rule against editing
`BrandtData.lean`.)

## Source pointers

- `ClassicalRH/BrandtData.lean` — `B167`, `D167`, `eichlerWeights`,
  `B167_eichler_relation`, `eichlerWeights_pos`.
- `sage/_out/68_brandt_theta_degree_form.json` — `data.monodromy_weights`,
  the receipt the weight vector is checked against.
- `ClassicalRH/DelignePSD167.lean` — the companion use of the same Eichler
  relation to build the PSD Deligne bound; this file supplies the
  real-spectrum counterpart.
-/

namespace ClassicalRH.Confluence.EichlerMetric

open Matrix ClassicalRH.BrandtData

/-! ## §0. The concrete Eichler relation at level 167, as a symmetry statement

`BrandtData.B167_eichler_relation` states `B167 * D167 = D167 * B167ᵀ`. Since
`D167` is diagonal (hence symmetric), this is equivalent to `B167 * D167`
being a symmetric matrix — the form requested by C1. We re-derive that form
here, independently, by kernel `decide` (rather than merely massaging the
existing theorem), as the work order asks. -/

/-- **Eichler relation at level 167**, stated as symmetry of `B167 · D167`:
`(B167 * D167) = (B167 * D167)ᵀ`. Kernel-checked directly (`decide`),
independent of (and consistent with) `BrandtData.B167_eichler_relation`. -/
theorem eichler_relation_167 :
    B167 * D167 = (B167 * D167)ᵀ := by
  decide

/-! ## §1. General quasi-Hermitian ⟹ real-spectrum theorem

For `B : Matrix n n ℝ` and a *strictly positive* diagonal weight `d : n → ℝ`
with `B · diagonal d = diagonal d · Bᵀ` (the abstract Eichler/mass relation),
conjugating by the diagonal square root `S := diagonal (√d)` produces a
symmetric matrix `S⁻¹ · B · S` with the same characteristic polynomial as `B`.
We build the (two-sided) inverse of `S` by hand as `diagonal (√d)⁻¹` — this
avoids Mathlib's `Matrix.Inv`/nonsingular-inverse API entirely (option (c) of
the work order, "the clean core"). -/

section General

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **Quasi-Hermitian symmetrization.** If `B * diagonal d = diagonal d * Bᵀ`
with every `d i > 0`, there is a genuinely symmetric matrix `C` with
`C.charpoly = B.charpoly`: explicitly `C = S⁻¹ * B * S` with
`S = diagonal (fun i => Real.sqrt (d i))`. -/
theorem exists_symm_conjugate_of_eichler
    (B : Matrix n n ℝ) (d : n → ℝ) (hd : ∀ i, 0 < d i)
    (hEichler : B * Matrix.diagonal d = Matrix.diagonal d * Bᵀ) :
    ∃ C : Matrix n n ℝ, C.IsSymm ∧ C.charpoly = B.charpoly := by
  classical
  set s : n → ℝ := fun i => Real.sqrt (d i) with hs_def
  set t : n → ℝ := fun i => (Real.sqrt (d i))⁻¹ with ht_def
  have hs_ne : ∀ i, s i ≠ 0 := fun i => (Real.sqrt_pos.mpr (hd i)).ne'
  have hst : ∀ i, s i * t i = 1 := fun i => mul_inv_cancel₀ (hs_ne i)
  have hts : ∀ i, t i * s i = 1 := fun i => inv_mul_cancel₀ (hs_ne i)
  have hSS : Matrix.diagonal s * Matrix.diagonal s = Matrix.diagonal d := by
    rw [Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    show s i * s i = d i
    exact Real.mul_self_sqrt (hd i).le
  have hSt : Matrix.diagonal s * Matrix.diagonal t = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    rcases eq_or_ne i j with h | h
    · subst h; simp [hst i]
    · simp [h]
  have hTs : Matrix.diagonal t * Matrix.diagonal s = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    rcases eq_or_ne i j with h | h
    · subst h; simp [hts i]
    · simp [h]
  have hEichler' : B * (Matrix.diagonal s * Matrix.diagonal s)
      = (Matrix.diagonal s * Matrix.diagonal s) * Bᵀ := by rw [hSS]; exact hEichler
  refine ⟨Matrix.diagonal t * B * Matrix.diagonal s, ?_, ?_⟩
  · -- IsSymm: (T * B * S)ᵀ = T * B * S
    have hF : B * Matrix.diagonal s
        = Matrix.diagonal s * Matrix.diagonal s * Bᵀ * Matrix.diagonal t := by
      have h1 : B * Matrix.diagonal s * (Matrix.diagonal s * Matrix.diagonal t)
          = B * Matrix.diagonal s := by rw [hSt, Matrix.mul_one]
      have h2 : B * Matrix.diagonal s * (Matrix.diagonal s * Matrix.diagonal t)
          = B * (Matrix.diagonal s * Matrix.diagonal s) * Matrix.diagonal t := by
        rw [Matrix.mul_assoc B (Matrix.diagonal s) (Matrix.diagonal s * Matrix.diagonal t),
          ← Matrix.mul_assoc (Matrix.diagonal s), Matrix.mul_assoc B]
      have h3 : B * (Matrix.diagonal s * Matrix.diagonal s) * Matrix.diagonal t
          = Matrix.diagonal s * Matrix.diagonal s * Bᵀ * Matrix.diagonal t := by
        rw [hEichler']
      rw [← h1, h2, h3]
    have hG : Matrix.diagonal t * B * Matrix.diagonal s
        = Matrix.diagonal s * Bᵀ * Matrix.diagonal t := by
      rw [Matrix.mul_assoc, hF]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (Matrix.diagonal t) (Matrix.diagonal s), hTs, Matrix.one_mul]
    show (Matrix.diagonal t * B * Matrix.diagonal s)ᵀ = Matrix.diagonal t * B * Matrix.diagonal s
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.diagonal_transpose,
      Matrix.diagonal_transpose, hG]
    exact (Matrix.mul_assoc _ _ _).symm
  · -- charpoly invariance: no invertibility needed, just `charpoly_mul_comm`
    calc (Matrix.diagonal t * B * Matrix.diagonal s).charpoly
        = (Matrix.diagonal s * (Matrix.diagonal t * B)).charpoly :=
          Matrix.charpoly_mul_comm (Matrix.diagonal t * B) (Matrix.diagonal s)
      _ = (Matrix.diagonal s * Matrix.diagonal t * B).charpoly := by rw [Matrix.mul_assoc]
      _ = (1 * B).charpoly := by rw [hSt]
      _ = B.charpoly := by rw [Matrix.one_mul]

omit [Fintype n] [DecidableEq n] in
/-- Over `ℝ` (a `TrivialStar` ring), `IsHermitian` and `IsSymm` agree. The
pinned Mathlib revision here does not carry a general `isHermitian_iff_isSymm`
bridge lemma, so we derive it from `Matrix.conjTranspose_eq_transpose_of_trivial`
(the same lemma `DelignePSD167.lean` uses for the PSD/conjTranspose bridge). -/
theorem isHermitian_iff_isSymm_real {A : Matrix n n ℝ} : A.IsHermitian ↔ A.IsSymm := by
  unfold Matrix.IsHermitian Matrix.IsSymm
  rw [Matrix.conjTranspose_eq_transpose_of_trivial]

/-- **Quasi-Hermitian real spectrum.** If `B * diagonal d = diagonal d * Bᵀ`
with every `d i > 0`, then `B`'s characteristic polynomial splits *completely*
into real roots: there is a Hermitian `C` (so `C`'s spectral theory applies)
with the same charpoly as `B`, and `B.charpoly.roots` is exactly the multiset
of `C`'s (real) eigenvalues, one per index — in particular `B` has
`Fintype.card n` real eigenvalues, counted with multiplicity. -/
theorem quasi_hermitian_real_spectrum
    (B : Matrix n n ℝ) (d : n → ℝ) (hd : ∀ i, 0 < d i)
    (hEichler : B * Matrix.diagonal d = Matrix.diagonal d * Bᵀ) :
    ∃ (C : Matrix n n ℝ) (hC : C.IsHermitian),
      B.charpoly = C.charpoly ∧
      B.charpoly.roots = Multiset.map (RCLike.ofReal ∘ hC.eigenvalues₀) Finset.univ.val := by
  obtain ⟨C, hSymm, hCharpoly⟩ := exists_symm_conjugate_of_eichler B d hd hEichler
  have hC : C.IsHermitian := isHermitian_iff_isSymm_real.mpr hSymm
  exact ⟨C, hC, hCharpoly.symm, hCharpoly ▸ hC.roots_charpoly_eq_eigenvalues₀⟩

end General

/-! ## §2. Specialization to level 167

`BrandtData.B167` is not symmetric, but `B167 * D167 = D167 * B167ᵀ`
(`B167_eichler_relation`) with every Eichler weight strictly positive
(`eichlerWeights_pos`). Casting to `ℝ` and instantiating the general theorem
gives: **`B167`'s characteristic polynomial has 15 real roots (with
multiplicity)** — the concrete real-spectrum statement C1 asks for. -/

noncomputable section Level167

/-- `B167` cast to `ℝ`. -/
def B167R : Matrix (Fin 15) (Fin 15) ℝ := B167.map (Int.cast : ℤ → ℝ)

/-- The Eichler weight vector cast to `ℝ`. -/
def eichlerWeightsR : Fin 15 → ℝ := fun i => (eichlerWeights i : ℝ)

/-- The real-cast Eichler relation, transported from `BrandtData.B167_eichler_relation`
along the ring homomorphism `ℤ → ℝ`. -/
theorem B167R_eichler_relation :
    B167R * Matrix.diagonal eichlerWeightsR = Matrix.diagonal eichlerWeightsR * B167Rᵀ := by
  have hcast : (B167 * D167).map (Int.cast : ℤ → ℝ) = (D167 * B167ᵀ).map (Int.cast : ℤ → ℝ) := by
    rw [B167_eichler_relation]
  have hL : (B167 * D167).map (Int.cast : ℤ → ℝ) = B167R * Matrix.diagonal eichlerWeightsR := by
    ext i j
    have hDiag : D167 = Matrix.diagonal eichlerWeights := rfl
    simp [B167R, eichlerWeightsR, hDiag, Matrix.mul_apply, Matrix.map_apply,
      Matrix.diagonal_apply]
  have hR : (D167 * B167ᵀ).map (Int.cast : ℤ → ℝ) = Matrix.diagonal eichlerWeightsR * B167Rᵀ := by
    ext i j
    have hDiag : D167 = Matrix.diagonal eichlerWeights := rfl
    simp [B167R, eichlerWeightsR, hDiag, Matrix.mul_apply, Matrix.map_apply,
      Matrix.diagonal_apply, Matrix.transpose_apply]
  rw [← hL, hcast, hR]

theorem eichlerWeightsR_pos : ∀ i, 0 < eichlerWeightsR i := fun i => by
  show (0 : ℝ) < (eichlerWeights i : ℝ)
  exact_mod_cast eichlerWeights_pos i

/-- **`B167` (over `ℝ`) has a real spectrum.** All 15 eigenvalues of the
level-167 Brandt matrix are real, with multiplicity, as witnessed by an
explicit Hermitian conjugate `C` sharing its characteristic polynomial. -/
theorem B167R_real_spectrum :
    ∃ (C : Matrix (Fin 15) (Fin 15) ℝ) (hC : C.IsHermitian),
      B167R.charpoly = C.charpoly ∧
      B167R.charpoly.roots = Multiset.map (RCLike.ofReal ∘ hC.eigenvalues₀) Finset.univ.val :=
  quasi_hermitian_real_spectrum B167R eichlerWeightsR eichlerWeightsR_pos B167R_eichler_relation

end Level167

end ClassicalRH.Confluence.EichlerMetric
