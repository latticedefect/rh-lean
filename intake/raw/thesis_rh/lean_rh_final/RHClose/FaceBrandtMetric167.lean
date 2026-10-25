import RHClose.OctantGoldenMetricStitch
import RHClose.GoldenMetricTraceTransport
import ClassicalRH.Confluence.EichlerMetric

/-!
# FaceBrandtMetric167 -- the metric-corrected octant/Brandt map at level 167

Receipt 198 gives the concrete golden Brandt basis

`b₁ = δ₄ - δ₆`, `b₂ = δ₇ - δ₈`

in the zero-based class ordering.  The raw map from the octant coefficients
to this basis intertwines the golden operator but does not preserve the
octant `A₂` metric.  `MetricCovariantGolden` already constructed the exact
triangular frame that repairs this mismatch.

This module composes those two existing bricks against the actual level-167
Brandt matrix and reciprocal Eichler metric.  The resulting `15 × 2` map is
an exact isometry from the octant `A₂` plane and exactly intertwines the
metric-covariant golden generator with `B₂(167)`.

This is the finite level-167 metric transport.  It does not construct the
analogous map at every golden level, identify its complete Hecke moments with
the Pólya limit, or prove RH.
-/

namespace RHClose.FaceBrandtMetric167

open Matrix
open RHClose.MetricCovariantGolden
open RHClose.GoldenMetricTraceTransport

noncomputable section

/-- Receipt 198's two concrete odd/golden Brandt columns. -/
def brandtGoldenBasis167 : Matrix (Fin 15) (Fin 2) ℝ :=
  ![![0, 0], ![0, 0], ![0, 0], ![0, 0], ![1, 0],
    ![0, 0], ![-1, 0], ![0, 1], ![0, -1], ![0, 0],
    ![0, 0], ![0, 0], ![0, 0], ![0, 0], ![0, 0]]

/-- The actual reciprocal Eichler Gram matrix at level 167. -/
def reciprocalEichlerGram167 : Matrix (Fin 15) (Fin 15) ℝ :=
  diagonal (fun i ↦
    1 / ClassicalRH.Confluence.EichlerMetric.eichlerWeightsR i)

/-- The concrete golden columns intertwine the actual Brandt matrix with the
symmetric golden companion operator. -/
theorem brandtGoldenBasis167_intertwines :
    ClassicalRH.Confluence.EichlerMetric.B167R * brandtGoldenBasis167 =
      brandtGoldenBasis167 * goldenOperator := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [ClassicalRH.Confluence.EichlerMetric.B167R,
      ClassicalRH.BrandtData.B167, brandtGoldenBasis167,
      goldenOperator, Matrix.mul_apply, Fin.sum_univ_succ]

/-- In the reciprocal Eichler metric, receipt 198's two columns have Gram
matrix `2I`.  Their four supported classes all have Eichler weight one. -/
theorem brandtGoldenBasis167_reciprocalGram :
    brandtGoldenBasis167.transpose * reciprocalEichlerGram167 *
        brandtGoldenBasis167 =
      (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [brandtGoldenBasis167,
      reciprocalEichlerGram167,
      ClassicalRH.Confluence.EichlerMetric.eichlerWeightsR,
      ClassicalRH.BrandtData.eichlerWeights, Matrix.diagonal_apply,
      Matrix.mul_apply,
      Fin.sum_univ_succ]

/-- The metric-corrected finite face-to-Brandt map. -/
def metricFaceToBrandt167 : Matrix (Fin 15) (Fin 2) ℝ :=
  brandtGoldenBasis167 * octantToGolden

/-- **Exact finite metric transport.**  Pulling the reciprocal Eichler metric
back through the corrected face-to-Brandt map gives precisely the octant
`A₂` Gram matrix. -/
theorem metricFaceToBrandt167_isometry :
    metricFaceToBrandt167.transpose * reciprocalEichlerGram167 *
        metricFaceToBrandt167 = octantGram := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [metricFaceToBrandt167, brandtGoldenBasis167,
      reciprocalEichlerGram167,
      ClassicalRH.Confluence.EichlerMetric.eichlerWeightsR,
      ClassicalRH.BrandtData.eichlerWeights, octantToGolden, octantGram,
      Matrix.mul_apply, Fin.sum_univ_succ]
  all_goals nlinarith [Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 3)]

/-- **Exact finite operator transport.**  The same corrected map intertwines
the metric-covariant octant generator with the actual level-167 Brandt
operator. -/
theorem metricFaceToBrandt167_intertwines :
    ClassicalRH.Confluence.EichlerMetric.B167R * metricFaceToBrandt167 =
      metricFaceToBrandt167 * covariantGoldenOperator := by
  unfold metricFaceToBrandt167
  calc
    ClassicalRH.Confluence.EichlerMetric.B167R *
          (brandtGoldenBasis167 * octantToGolden) =
        (ClassicalRH.Confluence.EichlerMetric.B167R *
          brandtGoldenBasis167) * octantToGolden := by
      rw [Matrix.mul_assoc]
    _ = (brandtGoldenBasis167 * goldenOperator) * octantToGolden := by
      rw [brandtGoldenBasis167_intertwines]
    _ = brandtGoldenBasis167 * (goldenOperator * octantToGolden) := by
      rw [Matrix.mul_assoc]
    _ = brandtGoldenBasis167 *
          (octantToGolden * covariantGoldenOperator) := by
      rw [octantToGolden_mul_covariantGoldenOperator]
    _ = (brandtGoldenBasis167 * octantToGolden) *
          covariantGoldenOperator := by
      rw [Matrix.mul_assoc]

/-- The metric left inverse recovers the intrinsic golden operator exactly
from the actual level-167 Brandt action. -/
theorem metricCompression_B167_eq_covariantGoldenOperator :
    metricCompression reciprocalEichlerGram167
        ClassicalRH.Confluence.EichlerMetric.B167R metricFaceToBrandt167 =
      covariantGoldenOperator :=
  metricCompression_eq _ _ _ _ metricFaceToBrandt167_isometry
    metricFaceToBrandt167_intertwines

/-- The complete square on the level-167 golden packet has intrinsic trace
`3`.  The ambient Brandt operator is squared before compression, so the two
golden eigenchannels and their interference are both retained. -/
theorem metricCompression_B167_sq_trace_eq_three :
    Matrix.trace (metricCompression reciprocalEichlerGram167
      (ClassicalRH.Confluence.EichlerMetric.B167R *
        ClassicalRH.Confluence.EichlerMetric.B167R)
      metricFaceToBrandt167) = 3 := by
  rw [trace_metricCompression_sq_eq reciprocalEichlerGram167
    ClassicalRH.Confluence.EichlerMetric.B167R metricFaceToBrandt167
    covariantGoldenOperator metricFaceToBrandt167_isometry
    metricFaceToBrandt167_intertwines]
  norm_num [covariantGoldenOperator, Matrix.trace, Matrix.mul_apply,
    Fin.sum_univ_two]
  nlinarith [Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 3)]

#print axioms brandtGoldenBasis167_intertwines
#print axioms brandtGoldenBasis167_reciprocalGram
#print axioms metricFaceToBrandt167_isometry
#print axioms metricFaceToBrandt167_intertwines
#print axioms metricCompression_B167_eq_covariantGoldenOperator
#print axioms metricCompression_B167_sq_trace_eq_three

end


end RHClose.FaceBrandtMetric167
