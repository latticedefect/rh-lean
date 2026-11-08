import StereographicPolynomial
import MetricPolynomialSeparation

/-! The stereographic numerator applied to the original complete-shell profiles.
No coefficient lower bound after chart substitution or chart measure estimate
is asserted by this module. -/
noncomputable section
namespace DesertOctavian
open MvPolynomial

def clockCrossGradientStereoNumerator (n : ℕ) (k l : VecZ) (i : Fin 8)
    (s : ℝ) : ChartPoly :=
  stereoNumerator (orthonormalClockCrossGradient n k l i) s

theorem clockCrossGradientStereoNumerator_totalDegree (n : ℕ) (k l : VecZ)
    (i : Fin 8) (s : ℝ) :
    (clockCrossGradientStereoNumerator n k l i s).totalDegree ≤ 30 :=
  stereoNumerator_degree_fifteen _ (orthonormalClockCrossGradient_homogeneous n k l i) s

theorem clockCrossGradientStereoNumerator_eval (n : ℕ) (k l : VecZ)
    (i : Fin 8) (s : ℝ) (w : Fin 7 → ℝ) :
    eval w (clockCrossGradientStereoNumerator n k l i s) =
      stereoDenominator w ^ 15 *
        (orthonormalClockCrossGradientVector n k l (stereoPoint s w)) i :=
  stereoNumerator_eval (orthonormalClockCrossGradient_homogeneous n k l i) s w

theorem clockCrossGradientStereoNumerator_eval_sphere (n : ℕ) (k l : VecZ)
    (i : Fin 8) (s : ℝ) (hs : s^2 = 1) (w : Fin 7 → ℝ) :
    eval w (clockCrossGradientStereoNumerator n k l i s) =
      stereoDenominator w ^ 15 *
        (orthonormalClockCrossGradientVector n k l (stereoSpherePoint s hs w).val) i :=
  clockCrossGradientStereoNumerator_eval n k l i s w

theorem clockProfileStereoNumerator_eval_sphere {n : ℕ} (hn : 1 ≤ n)
    {k : VecZ} (hk : k ∈ shell n) (s : ℝ) (hs : s^2 = 1) (w : Fin 7 → ℝ) :
    eval w (stereoNumerator (orthonormalClockPolynomial n k) s) =
      stereoDenominator w ^ 8 *
        sphereRotationProfile
          (clockRotation (physicalVec k) (physicalVec_norm_pos hn hk))
          (stereoSpherePoint s hs w) := by
  rw [stereoNumerator_eval_sphere (orthonormalClockPolynomial_homogeneous n k) s hs w,
    orthonormalClockPolynomial_eval_sphereProfile hn hk]

end DesertOctavian

#print axioms DesertOctavian.clockCrossGradientStereoNumerator_totalDegree
#print axioms DesertOctavian.clockCrossGradientStereoNumerator_eval
#print axioms DesertOctavian.clockCrossGradientStereoNumerator_eval_sphere
#print axioms DesertOctavian.clockProfileStereoNumerator_eval_sphere
