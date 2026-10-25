import Mathlib.Analysis.Matrix.Order
import Mathlib.Tactic.NoncommRing

/-!
# Constructing the finite golden energy adapter

For an energy Gram matrix K > 0 and a shifted Gram matrix D >= 0, define
S = sqrt(K)⁻¹ sqrt(D). Then Sᵀ K S = D. In particular, D = alpha K - G/8
gives the adapter equality required by GoldenWindowLiftEstimates.

This uses Mathlib/Analysis/Matrix/Order.lean and its CFC square roots.
The corpus search included SpherePacking, ClassicalRH, RiemannHypothesis
and PrimeNumberTheoremAnd; RiemannHypothesis/PairCorrelationKey.lean already
uses the same positive-Gram factorization API. No analytic window transport
or convergence is asserted here.
-/

namespace RHClose.GoldenEnergyAdapter

open Matrix
open scoped MatrixOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The finite adapter, fixed entirely by the two Gram matrices. -/
noncomputable def adapter (K D : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  (CFC.sqrt K)⁻¹ * CFC.sqrt D

/-- A positive matrix's canonical square root is a real Gram factor. -/
theorem sqrt_transpose_mul_self (K : Matrix ι ι ℝ) (hK : K.PosSemidef) :
    (CFC.sqrt K).transpose * CFC.sqrt K = K := by
  have hsym : (CFC.sqrt K).transpose = CFC.sqrt K := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (CFC.sqrt_nonneg K).posSemidef.isHermitian.eq
  rw [hsym]
  exact CFC.sqrt_mul_sqrt_self K hK.nonneg

/-- The square root of K cancels the explicitly constructed adapter. -/
theorem sqrt_mul_adapter (K D : Matrix ι ι ℝ) (hK : K.PosDef) :
    CFC.sqrt K * adapter K D = CFC.sqrt D := by
  have hunit : IsUnit (CFC.sqrt K) :=
    (CFC.isUnit_sqrt_iff K hK.posSemidef.nonneg).mpr hK.isUnit
  exact Matrix.mul_nonsing_inv_cancel_left _ _
    ((Matrix.isUnit_iff_isUnit_det _).mp hunit)

/-- The finite adapter equality is a theorem, not an input hypothesis. -/
theorem adapter_congruence (K D : Matrix ι ι ℝ)
    (hK : K.PosDef) (hD : D.PosSemidef) :
    (adapter K D).transpose * K * adapter K D = D := by
  calc
    (adapter K D).transpose * K * adapter K D =
        (adapter K D).transpose *
          ((CFC.sqrt K).transpose * CFC.sqrt K) * adapter K D := by
      rw [sqrt_transpose_mul_self K hK.posSemidef]
    _ =
        (CFC.sqrt K * adapter K D).transpose *
          (CFC.sqrt K * adapter K D) := by
      simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    _ = (CFC.sqrt D).transpose * CFC.sqrt D := by rw [sqrt_mul_adapter K D hK]
    _ = D := sqrt_transpose_mul_self D hD

/-- The output map on any vector space is genuinely linear. -/
noncomputable def adaptedLift {E : Type*} [AddCommGroup E] [Module ℝ E]
    (K D : Matrix ι ι ℝ) (U : E →ₗ[ℝ] (ι → ℝ)) :
    E →ₗ[ℝ] (ι → ℝ) :=
  (adapter K D).mulVecLin.comp U

omit [DecidableEq ι] in
/-- Pulling a quadratic form through a matrix is the congruence operation. -/
theorem quadratic_pullback {κ : Type*} [Fintype κ]
    (K : Matrix ι ι ℝ) (S : Matrix ι κ ℝ) (u : κ → ℝ) :
    (S *ᵥ u) ⬝ᵥ K *ᵥ (S *ᵥ u) =
      u ⬝ᵥ (S.transpose * K * S) *ᵥ u := by
  rw [Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec,
    ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]

/-- The adapter realizes the shifted quadratic form for every input vector. -/
theorem adapter_quadratic (K D : Matrix ι ι ℝ)
    (hK : K.PosDef) (hD : D.PosSemidef) (u : ι → ℝ) :
    (adapter K D *ᵥ u) ⬝ᵥ K *ᵥ (adapter K D *ᵥ u) =
      u ⬝ᵥ D *ᵥ u := by
  rw [quadratic_pullback, adapter_congruence K D hK hD]

/-- The one-eighth metric subtraction, including a fixed arithmetic scale. -/
theorem adaptedLift_energy {E : Type*} [AddCommGroup E] [Module ℝ E]
    (K G : Matrix ι ι ℝ) (alpha : ℝ)
    (hK : K.PosDef) (hshift : (alpha • K - (1 / 8 : ℝ) • G).PosSemidef)
    (U : E →ₗ[ℝ] (ι → ℝ)) (f : E) :
    let v := adaptedLift K (alpha • K - (1 / 8 : ℝ) • G) U f
    v ⬝ᵥ K *ᵥ v =
      alpha * (U f ⬝ᵥ K *ᵥ U f) - (1 / 8 : ℝ) * (U f ⬝ᵥ G *ᵥ U f) := by
  change (adapter K (alpha • K - (1 / 8 : ℝ) • G) *ᵥ U f) ⬝ᵥ
      K *ᵥ (adapter K (alpha • K - (1 / 8 : ℝ) • G) *ᵥ U f) = _
  rw [adapter_quadratic K _ hK hshift]
  simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub,
    dotProduct_smul, smul_eq_mul]

#print axioms adapter_congruence
#print axioms adapter_quadratic
#print axioms adaptedLift_energy

end RHClose.GoldenEnergyAdapter
