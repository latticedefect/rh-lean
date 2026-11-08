import CompositeRigidity
import MetricPolynomialSeparation

/-! Exact metric transport of the actual composite cross-gradient. The physical
polynomial uses V180's original PB coordinates and its normalized composite.
The diagonal covector law is generic in the parameters; actual positive shells
enter only when V182 supplies a nonzero polynomial. -/
noncomputable section
namespace DesertOctavian.V183
open MvPolynomial

/-- Oriented cross-gradient in the original physical PB variables. -/
def physicalCrossGradient (b i j : VecR) (r : Fin 8) : ClockPolyR :=
  V180.compositePolynomial b i j * pderiv r V180.inputPolynomial -
  V180.inputPolynomial * pderiv r (V180.compositePolynomial b i j)

theorem physicalCrossGradient_homogeneous (b i j : VecR) (r : Fin 8) :
    (physicalCrossGradient b i j r).IsHomogeneous 15 :=
  ((V180.compositePolynomial_homogeneous b i j).mul
    V180.inputPolynomial_homogeneous.pderiv).sub
    (V180.inputPolynomial_homogeneous.mul
      (V180.compositePolynomial_homogeneous b i j).pderiv)

theorem physicalCrossGradient_totalDegree (b i j : VecR) (r : Fin 8) :
    (physicalCrossGradient b i j r).totalDegree ≤ 15 :=
  (physicalCrossGradient_homogeneous b i j r).totalDegree_le

/-- One covector scale in addition to the degree-fifteen variable substitution. -/
theorem compositeCrossGradient_covector (b i j : VecR) (r : Fin 8) :
    V181.compositeCrossGradient b i j r =
      C (clockCoordinateScale r) *
        diagonalPolynomialScale clockCoordinateScale (physicalCrossGradient b i j r) := by
  simp only [V181.compositeCrossGradient, V180.orthonormalCompositePolynomial,
    V180.orthonormalInputPolynomial, diagonalPolynomialScale_pderiv,
    physicalCrossGradient, map_sub, map_mul]
  ring

theorem compositeCrossGradient_coeff (b i j : VecR) (r : Fin 8)
    (d : Fin 8 →₀ ℕ) :
    coeff d (V181.compositeCrossGradient b i j r) =
      clockCoordinateScale r * (coeff d (physicalCrossGradient b i j r) *
        d.prod (fun s k => clockCoordinateScale s ^ k)) := by
  rw [compositeCrossGradient_covector, coeff_C_mul, diagonalPolynomialScale_coeff]

/-- At most the explicit factor `6^16` is lost in physical-to-orthonormal transport. -/
theorem compositeCrossGradient_coeff_lower (b i j : VecR) (r : Fin 8)
    (d : Fin 8 →₀ ℕ) (hd : coeff d (physicalCrossGradient b i j r) ≠ 0) :
    (1 / 6 : ℝ)^16 * |coeff d (physicalCrossGradient b i j r)| ≤
      |coeff d (V181.compositeCrossGradient b i j r)| := by
  have hdeg : d.degree = 15 := by
    exact Classical.byContradiction fun h => hd
      ((physicalCrossGradient_homogeneous b i j r).coeff_eq_zero h)
  have hm := clockCoordinateScale_monomial_lower d
  rw [hdeg] at hm
  have hmpos : 0 ≤ d.prod (fun s k => clockCoordinateScale s ^ k) :=
    le_trans (by positivity) hm
  rw [compositeCrossGradient_coeff, abs_mul, abs_mul,
    abs_of_pos (clockCoordinateScale_pos r), abs_of_nonneg hmpos]
  calc
    (1 / 6 : ℝ)^16 * |coeff d (physicalCrossGradient b i j r)| =
        (1/6:ℝ) * (|coeff d (physicalCrossGradient b i j r)| * (1/6:ℝ)^15) := by ring
    _ ≤ clockCoordinateScale r *
        (|coeff d (physicalCrossGradient b i j r)| *
          d.prod (fun s k => clockCoordinateScale s ^ k)) := by
      apply mul_le_mul (clockCoordinateScale_lower r)
      · exact mul_le_mul_of_nonneg_left hm (abs_nonneg _)
      · positivity
      · exact (clockCoordinateScale_pos r).le

/-- Whole-sphere disagreement on actual shells gives a physical nonzero component. -/
theorem exists_physicalCrossGradient_ne_zero_of_not_outerProfileMatch
    (n : ℕ) (hn : 1 ≤ n) (m : ℕ) (hm : 1 ≤ m)
    (b : ShellIndex m) (i j : ShellIndex n)
    (h : ¬ V158.outerProfileMatch n hn m hm b i j) :
    ∃ r : Fin 8, physicalCrossGradient (physicalVec b.1)
      (physicalVec i.1) (physicalVec j.1) r ≠ 0 := by
  obtain ⟨r, hr⟩ := (V182.not_outerProfileMatch_iff_exists_crossGradient_ne_zero
    n hn m hm b i j).mp h
  refine ⟨r, fun hz => hr ?_⟩
  rw [compositeCrossGradient_covector, hz, map_zero, mul_zero]

end DesertOctavian.V183
