-- VENDORED from intake/raw/plans_2026-11-08/level_three/band_port/RiemannHypothesis/MatrixBlock.lean@6bca1bb1 (whole file; commit 6bca1bb1, the thesis band reduction (sliced port), module MatrixBlock): the module laid out at Gate A as Plans.Nov08.Lvl3MatrixBlock, minus the
-- declarations frozen in [], namespaces {} applied, node theorems renamed `_vendored`.
-- Generator: scripts/pipeline/vendor.py unit50. Do not edit; regenerate.
import Vendor.Nov08.Lvl3Collapse
import Vendor.Nov08.Lvl3FiniteCertificate
import Vendor.Nov08.Lvl3StabilityBand
import Vendor.Nov08.Lvl3WeilForm
import Vendor.Nov08.Lvl3WindowL2

-- PORT (2026-11-08): the declarations of RiemannHypothesis.MatrixBlock that the band theorems use (closure/band_closure.txt),
-- sliced from intake/raw/thesis_rh/lean_rh_final/RiemannHypothesis/MatrixBlock.lean by band_port/slice.py.
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace RiemannHypothesis.MatrixBlock
open MeasureTheory Finset
open scoped RealInnerProductSpace
open RiemannHypothesis.WindowL2 RiemannHypothesis.FiniteCertificate
variable {a x T : ℝ}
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
/-- The Gram matrix `G_{jk} = ⟪w^{2j}, w^{2k}⟫_{L²(I)}`. -/
noncomputable def gram (a : ℝ) (J : ℕ) (j k : Fin J) : ℝ := ⟪monoLp a j, monoLp a k⟫
/-- The block matrix `M_{jk} = B(w^{2j}, w^{2k})`. -/
noncomputable def blockMat (x T a : ℝ) (J : ℕ) (j k : Fin J) : ℝ :=
  crossForm x T a (monoLp a j) (monoLp a k)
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
