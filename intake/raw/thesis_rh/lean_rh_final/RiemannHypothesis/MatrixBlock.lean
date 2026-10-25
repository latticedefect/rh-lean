/-
# MatrixBlock — the finite block of `FiniteCertificate` as a literal `J × J` matrix inequality

2026-09-02 (`proof.md` 2026-09-02c/e, brick (E) of the band reduction). The one
infinite-dimensional-looking hypothesis left in `headCertificate_of_finite`,

    hK : ∀ p ∈ K_J, λ‖p‖² ≤ Q(p),

is here rewritten as an inequality between two `J × J` real matrices contracted with an
arbitrary coefficient vector `c : Fin J → ℝ`:

    ∀ c, λ · Σ_{j,k} c_j c_k G_{jk} ≤ Σ_{j,k} c_j c_k M_{jk},
    G_{jk} = ∫_I w^{2j+2k},
    M_{jk} = 2·M₀(w^{2j})·M₀(w^{2k}) + μ·G_{jk} + (1/π)∫₀^T ĉ_j(τ) ĉ_k(τ) (m_x(τ) − μ) dτ,
    M₀(w^{2j}) = ∫_I w^{2j} cosh(w/2),   ĉ_j(τ) = ∫_I w^{2j} cos(τw).

Route: `crossForm` is symmetric and bilinear (`crossForm_comm`, `crossForm_sum_left`),
`quadForm v = crossForm v v`, so `Q(Σ c_k e_k) = Σ_{j,k} c_j c_k B(e_j, e_k)` and
`‖Σ c_k e_k‖² = Σ_{j,k} c_j c_k ⟪e_j, e_k⟫`; `K_J` is the span of the `monoLp` family
(`Submodule.mem_span_range_iff_exists_fun`). The entries are then unfolded to the integrals
above (`blockMat_eq`, `gram_eq_integral`). `headCertificate_of_matrix` restates the
reduction with this hypothesis: what is outside the kernel is literally a matrix pencil
`(M, G)` with elementary-integral entries and two real comparisons.

**REBUILD RULE (verbatim).** SEARCH SPHERE PACKING FIRST — the vendored
Sphere-Packing-Lean corpus (and Mathlib under it) almost always already
contains or has REDUCED what you are about to build. Before any build,
derivation, or agent dispatch: (1) search the corpus under MATHEMATICAL
names (not our project names — the nomenclature differs); (2) name the
corpus file whose reduction the work stands on; (3) if no file can be
named, the search has not happened — stop and search. Absence claims
require an exhaustive SHOWN search (terms listed).

**The search run (terms shown).** Mathlib: `Submodule.mem_span_range_iff_exists_fun`,
`sum_inner`, `inner_sum`, `real_inner_smul_left/right`, `integral_finset_sum`,
`integral_const_mul` (all used); `Matrix.PosSemidef` / `QuadraticMap` deliberately NOT
used — the statement is kept as double `Finset.sum`s so that the Sage side reads it
without Mathlib's matrix API. Corpus (terms `PosSemidef`, `QuadraticForm`,
`QuadraticMap`): `SpherePacking/.../ZonalKernelPSD.lean` (kernel positivity on `S²³`);
`ClassicalRH/WeilFromPhysics.lean`, `DelignePSD167.lean`, `DelignePSD167Kernel.lean`,
`ProofChain.lean`, `SharpRamanujan167.lean` (positive semidefiniteness of the Brandt /
Deligne kernels at 167 — a different object); nothing in `ClassicalRH/`,
`PrimeNumberTheoremAnd/`, `RiemannHypothesis/` represents a Gram/block pencil of window
functionals — confirmed absence. In-house inputs: `WindowL2.lean` (`crossForm`, `quadForm`, `inner_toLp`,
`integrableOn_crossIntegrand`), `FiniteCertificate.lean` (`monoLp`, `polySpace`,
`headCertificate_of_finite`).
-/
import RiemannHypothesis.FiniteCertificate

namespace RiemannHypothesis.MatrixBlock

open MeasureTheory Finset
open scoped RealInnerProductSpace
open RiemannHypothesis.WindowL2 RiemannHypothesis.FiniteCertificate

variable {a x T : ℝ}

/-! ## `crossForm` is symmetric and bilinear; `quadForm v = crossForm v v` -/

theorem crossForm_comm (v w : L2Box a) : crossForm x T a v w = crossForm x T a w v := by
  unfold crossForm
  have h1 : ⟪v, w⟫ = ⟪w, v⟫ := real_inner_comm w v
  have h2 : (∫ τ in Set.Ioc (0 : ℝ) T, ⟪v, cosLp a τ⟫ * ⟪w, cosLp a τ⟫
        * (Collapse.collapsedMultiplier x τ - StabilityBand.farFloor x T))
      = ∫ τ in Set.Ioc (0 : ℝ) T, ⟪w, cosLp a τ⟫ * ⟪v, cosLp a τ⟫
        * (Collapse.collapsedMultiplier x τ - StabilityBand.farFloor x T) :=
    setIntegral_congr_fun measurableSet_Ioc fun τ _ => by ring
  rw [h1, h2]
  ring

theorem quadForm_eq_crossForm_self (v : L2Box a) : quadForm x T a v = crossForm x T a v v := by
  unfold quadForm crossForm
  rw [← real_inner_self_eq_norm_sq]
  have h2 : (∫ τ in Set.Ioc (0 : ℝ) T, ⟪v, cosLp a τ⟫ ^ 2
        * (Collapse.collapsedMultiplier x τ - StabilityBand.farFloor x T))
      = ∫ τ in Set.Ioc (0 : ℝ) T, ⟪v, cosLp a τ⟫ * ⟪v, cosLp a τ⟫
        * (Collapse.collapsedMultiplier x τ - StabilityBand.farFloor x T) :=
    setIntegral_congr_fun measurableSet_Ioc fun τ _ => by ring
  rw [h2]
  ring

theorem crossForm_sum_left {ι : Type*} (s : Finset ι) (e : ι → L2Box a) (c : ι → ℝ)
    (w : L2Box a) :
    crossForm x T a (∑ i ∈ s, c i • e i) w = ∑ i ∈ s, c i * crossForm x T a (e i) w := by
  unfold crossForm
  simp only [sum_inner, real_inner_smul_left]
  have hint : (∫ τ in Set.Ioc (0 : ℝ) T, (∑ i ∈ s, c i * ⟪e i, cosLp a τ⟫) * ⟪w, cosLp a τ⟫
        * (Collapse.collapsedMultiplier x τ - StabilityBand.farFloor x T))
      = ∑ i ∈ s, c i * ∫ τ in Set.Ioc (0 : ℝ) T, ⟪e i, cosLp a τ⟫ * ⟪w, cosLp a τ⟫
        * (Collapse.collapsedMultiplier x τ - StabilityBand.farFloor x T) := by
    have h1 : (fun τ => (∑ i ∈ s, c i * ⟪e i, cosLp a τ⟫) * ⟪w, cosLp a τ⟫
          * (Collapse.collapsedMultiplier x τ - StabilityBand.farFloor x T))
        = fun τ => ∑ i ∈ s, c i * (⟪e i, cosLp a τ⟫ * ⟪w, cosLp a τ⟫
          * (Collapse.collapsedMultiplier x τ - StabilityBand.farFloor x T)) := by
      funext τ
      rw [Finset.sum_mul, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [h1, integral_finset_sum s
      (fun i _ => (integrableOn_crossIntegrand x T a (e i) w).const_mul (c i))]
    exact Finset.sum_congr rfl fun i _ => integral_const_mul _ _
  rw [hint]
  have e1 : 2 * (∑ i ∈ s, c i * ⟪e i, coshLp a⟫) * ⟪w, coshLp a⟫
      = ∑ i ∈ s, c i * (2 * ⟪e i, coshLp a⟫ * ⟪w, coshLp a⟫) := by
    rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  have e2 : StabilityBand.farFloor x T * (∑ i ∈ s, c i * ⟪e i, w⟫)
      = ∑ i ∈ s, c i * (StabilityBand.farFloor x T * ⟪e i, w⟫) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have e3 : (1 / Real.pi) * ∑ i ∈ s, c i * ∫ τ in Set.Ioc (0 : ℝ) T,
        ⟪e i, cosLp a τ⟫ * ⟪w, cosLp a τ⟫
          * (Collapse.collapsedMultiplier x τ - StabilityBand.farFloor x T)
      = ∑ i ∈ s, c i * ((1 / Real.pi) * ∫ τ in Set.Ioc (0 : ℝ) T,
        ⟪e i, cosLp a τ⟫ * ⟪w, cosLp a τ⟫
          * (Collapse.collapsedMultiplier x τ - StabilityBand.farFloor x T)) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [e1, e2, e3, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- `Q(Σ c_i e_i) = Σ_{i,j} c_i c_j B(e_i, e_j)`. -/
theorem quadForm_sum {ι : Type*} (s : Finset ι) (e : ι → L2Box a) (c : ι → ℝ) :
    quadForm x T a (∑ i ∈ s, c i • e i)
      = ∑ i ∈ s, ∑ j ∈ s, c i * c j * crossForm x T a (e i) (e j) := by
  rw [quadForm_eq_crossForm_self, crossForm_sum_left]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [crossForm_comm, crossForm_sum_left, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [crossForm_comm (e j) (e i)]
  ring

/-- `‖Σ c_i e_i‖² = Σ_{i,j} c_i c_j ⟪e_i, e_j⟫`. -/
theorem norm_sq_sum {ι : Type*} (s : Finset ι) (e : ι → L2Box a) (c : ι → ℝ) :
    ‖∑ i ∈ s, c i • e i‖ ^ 2 = ∑ i ∈ s, ∑ j ∈ s, c i * c j * ⟪e i, e j⟫ := by
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [real_inner_smul_left, inner_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [real_inner_smul_right]
  ring

/-! ## The two matrices -/

/-- The Gram matrix `G_{jk} = ⟪w^{2j}, w^{2k}⟫_{L²(I)}`. -/
noncomputable def gram (a : ℝ) (J : ℕ) (j k : Fin J) : ℝ := ⟪monoLp a j, monoLp a k⟫

/-- The block matrix `M_{jk} = B(w^{2j}, w^{2k})`. -/
noncomputable def blockMat (x T a : ℝ) (J : ℕ) (j k : Fin J) : ℝ :=
  crossForm x T a (monoLp a j) (monoLp a k)

/-- `M₀(w^{2j}) = ∫_I w^{2j} cosh(w/2)`. -/
noncomputable def monoCosh (a : ℝ) (j : ℕ) : ℝ := ∫ w in box a, w ^ (2 * j) * Real.cosh (w / 2)

/-- `ĉ_j(τ) = ∫_I w^{2j} cos(τw)`. -/
noncomputable def monoCos (a : ℝ) (j : ℕ) (τ : ℝ) : ℝ :=
  ∫ w in box a, w ^ (2 * j) * Real.cos (τ * w)

theorem gram_eq_integral (J : ℕ) (j k : Fin J) :
    gram a J j k = ∫ w in box a, w ^ (2 * (j : ℕ)) * w ^ (2 * (k : ℕ)) := by
  unfold gram monoLp
  rw [inner_toLp]

/-- **The block entries, explicitly.** -/
theorem blockMat_eq (J : ℕ) (j k : Fin J) :
    blockMat x T a J j k
      = 2 * monoCosh a j * monoCosh a k + StabilityBand.farFloor x T * gram a J j k
        + (1 / Real.pi) * ∫ τ in Set.Ioc (0 : ℝ) T, monoCos a j τ * monoCos a k τ
            * (Collapse.collapsedMultiplier x τ - StabilityBand.farFloor x T) := by
  unfold blockMat crossForm gram monoLp coshLp cosLp monoCosh monoCos
  simp only [inner_toLp]

/-! ## The block hypothesis from the matrix inequality -/

theorem mem_polySpace_iff (J : ℕ) (p : L2Box a) :
    p ∈ polySpace a J ↔ ∃ c : Fin J → ℝ, ∑ k, c k • monoLp a k = p := by
  unfold polySpace
  exact Submodule.mem_span_range_iff_exists_fun ℝ

/-- **`hK` from the matrix pencil.** -/
theorem block_of_matrix {J : ℕ} {lam : ℝ}
    (hM : ∀ c : Fin J → ℝ,
      lam * (∑ j, ∑ k, c j * c k * gram a J j k) ≤ ∑ j, ∑ k, c j * c k * blockMat x T a J j k) :
    ∀ p ∈ polySpace a J, lam * ‖p‖ ^ 2 ≤ quadForm x T a p := by
  intro p hp
  obtain ⟨c, rfl⟩ := (mem_polySpace_iff J p).mp hp
  rw [norm_sq_sum, quadForm_sum]
  exact hM c

/-- **`HeadCertificate x T` from the matrix pencil** — the reduction with its finite
hypothesis stated as a `J × J` matrix inequality with elementary-integral entries. -/
theorem headCertificate_of_matrix {x T : ℝ} (hx : 1 < x) (hT : 0 < T) (J : ℕ) {lam : ℝ}
    (hlam : 0 ≤ lam)
    (hJ : (T * halfWidth x) ^ 2 ≤ ((2 * J + 1) * (2 * J + 2) : ℝ) / 2)
    (hJh : (halfWidth x / 2) ^ 2 ≤ ((2 * J + 1) * (2 * J + 2) : ℝ) / 2)
    (hM : ∀ c : Fin J → ℝ,
      lam * (∑ j, ∑ k, c j * c k * gram (halfWidth x) J j k)
        ≤ ∑ j, ∑ k, c j * c k * blockMat x T (halfWidth x) J j k)
    (hδ : tailLoss (halfWidth x) x T J ≤ StabilityBand.farFloor x T)
    (hS : crossConst (halfWidth x) x T J ^ 2
      ≤ lam * (StabilityBand.farFloor x T - tailLoss (halfWidth x) x T J)) :
    StabilityBand.HeadCertificate x T :=
  headCertificate_of_finite hx hT J hlam hJ hJh (block_of_matrix hM) hδ hS

/-- **Stability on `(1, x]` from the matrix pencil.** -/
theorem stability_band_of_matrix {x T : ℝ} (hx : 1 < x) (hT : 0 < T) (J : ℕ) {lam : ℝ}
    (hlam : 0 ≤ lam)
    (hJ : (T * halfWidth x) ^ 2 ≤ ((2 * J + 1) * (2 * J + 2) : ℝ) / 2)
    (hJh : (halfWidth x / 2) ^ 2 ≤ ((2 * J + 1) * (2 * J + 2) : ℝ) / 2)
    (hM : ∀ c : Fin J → ℝ,
      lam * (∑ j, ∑ k, c j * c k * gram (halfWidth x) J j k)
        ≤ ∑ j, ∑ k, c j * c k * blockMat x T (halfWidth x) J j k)
    (hδ : tailLoss (halfWidth x) x T J ≤ StabilityBand.farFloor x T)
    (hS : crossConst (halfWidth x) x T J ^ 2
      ≤ lam * (StabilityBand.farFloor x T - tailLoss (halfWidth x) x T J)) :
    ∀ y : ℝ, 1 < y → y ≤ x → ∀ g : ℝ → ℝ, IsWindow y g → 0 ≤ weilForm y g :=
  StabilityBand.stability_band_of_certificate' hx hT
    (headCertificate_of_matrix hx hT J hlam hJ hJh hM hδ hS)

end RiemannHypothesis.MatrixBlock
