import CompositeDifferential
import CrossGradientRigidity

/-! Rigidity for the actual positive-shell composite, in orthonormal variables.
The normalized return-after-outer map is a sphere homeomorphism, so its field
norm has the same exact maximum one as the input profile. This fixes the scalar
in the generic polynomial cross-values identity. No generic real-parameter
rigidity, nonzero evaluation or quantitative separation is asserted. -/
noncomputable section
namespace DesertOctavian.V182
open MvPolynomial

/-- Equality of the actual orthonormal polynomials is exactly the independently
defined whole-sphere profile predicate, including zero inputs off the sphere. -/
theorem orthonormalCompositePolynomial_eq_iff_outerProfileMatch
    (n : ℕ) (hn : 1 ≤ n) (m : ℕ) (hm : 1 ≤ m)
    (b : ShellIndex m) (i j : ShellIndex n) :
    V180.orthonormalCompositePolynomial (physicalVec b.1)
      (physicalVec i.1) (physicalVec j.1) = V180.orthonormalInputPolynomial ↔
    V158.outerProfileMatch n hn m hm b i j := by
  constructor
  · intro h y
    have he := congrArg (eval (fun r => (y : ClockEuclidean) r)) h
    simpa only [V180.orthonormalCompositePolynomial_eval_sphere n hn m hm b i j,
      V180.orthonormalInputPolynomial_eval_sphere] using he
  · intro h
    have hp := (V162.outerProfileMatch_iff_pb n hn m hm b i j).mp h
    apply MvPolynomial.funext
    intro v
    change eval (fun r => (WithLp.toLp 2 v : ClockEuclidean) r)
        (V180.orthonormalCompositePolynomial (physicalVec b.1)
          (physicalVec i.1) (physicalVec j.1)) =
      eval (fun r => (WithLp.toLp 2 v : ClockEuclidean) r)
        V180.orthonormalInputPolynomial
    rw [V180.orthonormalCompositePolynomial_eval, V180.orthonormalInputPolynomial_eval]
    exact hp (unweigh (WithLp.toLp 2 v))

/-- All oriented cross-gradient coordinate polynomials vanish precisely for an
actual whole-sphere profile match. Both positive shells and physical k/12
indices are essential; the literal return-after-outer order is retained. -/
theorem compositeCrossGradient_zero_iff_outerProfileMatch
    (n : ℕ) (hn : 1 ≤ n) (m : ℕ) (hm : 1 ≤ m)
    (b : ShellIndex m) (i j : ShellIndex n) :
    (∀ r : Fin 8, V181.compositeCrossGradient (physicalVec b.1)
      (physicalVec i.1) (physicalVec j.1) r = 0) ↔
    V158.outerProfileMatch n hn m hm b i j := by
  constructor
  · intro h
    let c := sphereFieldNorm
      (V158.returnMap n hn i j (V158.outerMap m hm b sphereOne))
    have hprop (y : ClockSphere) :
        sphereFieldNorm (V158.returnMap n hn i j (V158.outerMap m hm b y)) =
          c * sphereFieldNorm y := by
      have he := polynomial_cross_values_of_crossGradient_zero
        V180.orthonormalInputPolynomial
        (V180.orthonormalCompositePolynomial (physicalVec b.1)
          (physicalVec i.1) (physicalVec j.1)) h
        (fun r => (sphereOne : ClockEuclidean) r) (fun r => (y : ClockEuclidean) r)
      rw [V180.orthonormalInputPolynomial_eval_sphere,
        V180.orthonormalCompositePolynomial_eval_sphere n hn m hm b i j,
        V180.orthonormalInputPolynomial_eval_sphere,
        V180.orthonormalCompositePolynomial_eval_sphere n hn m hm b i j,
        sphereFieldNorm_sphereOne, one_mul] at he
      simpa only [c, mul_comm] using he
    have hc0 : 0 ≤ c := fieldNormPoly_nonneg _
    have hc1 : c ≤ 1 := sphereFieldNorm_le_one _
    let z := (V158.outerMap m hm b).symm ((V158.returnMap n hn i j).symm sphereOne)
    have hz : sphereFieldNorm
        (V158.returnMap n hn i j (V158.outerMap m hm b z)) = 1 := by
      simp only [z, Homeomorph.apply_symm_apply, sphereFieldNorm_sphereOne]
    have he := hprop z
    rw [hz] at he
    have hle := mul_le_mul_of_nonneg_left (sphereFieldNorm_le_one z) hc0
    have hc : c = 1 := by linarith
    intro y
    simpa only [hc, one_mul] using hprop y
  · intro h r
    have he := (orthonormalCompositePolynomial_eq_iff_outerProfileMatch
      n hn m hm b i j).mpr h
    simp only [V181.compositeCrossGradient, he, sub_self]

/-- Failure of whole-sphere agreement supplies a nonzero coordinate polynomial.
This asserts no pointwise, almost-everywhere or quantitative lower bound. -/
theorem not_outerProfileMatch_iff_exists_crossGradient_ne_zero
    (n : ℕ) (hn : 1 ≤ n) (m : ℕ) (hm : 1 ≤ m)
    (b : ShellIndex m) (i j : ShellIndex n) :
    ¬V158.outerProfileMatch n hn m hm b i j ↔
      ∃ r : Fin 8, V181.compositeCrossGradient (physicalVec b.1)
        (physicalVec i.1) (physicalVec j.1) r ≠ 0 := by
  rw [← compositeCrossGradient_zero_iff_outerProfileMatch n hn m hm b i j]
  simp only [not_forall]

end DesertOctavian.V182
