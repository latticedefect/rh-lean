import RHClose.XiFourierDecay
import RHClose.NonnegativeSpectrumObstruction
import RHClose.PhiPositivity
import Mathlib.Analysis.Matrix.PosDef

/-!
# Raw Hankel convergence obstruction

The raw Pólya Hankel tower is positive semidefinite, so its complexified
characteristic-polynomial roots are real and nonnegative. Combined with the
generic nonnegative-spectrum obstruction and the two checked facts about
`Xi_line`, this rules out locally uniform convergence for every complex scalar
normalization. No bounded-spectrum hypothesis is used, and no claim is made
about shifted or symmetrized towers.
-/

namespace RHClose.HankelConvergenceObstruction

open Filter Polynomial
open scoped BigOperators

noncomputable section

theorem hankel_charpoly_roots_nonnegative (N : ℕ) (z : ℂ)
    (hz : z ∈ (((RHClose.HankelTower.hankel N).charpoly.map (algebraMap ℝ ℂ)).roots)) :
    z.im = 0 ∧ 0 ≤ z.re := by
  have hA := RHClose.PhiPositivity.hankel_posSemidef_unconditional N
  have heval : ((RHClose.HankelTower.hankel N).charpoly.map (algebraMap ℝ ℂ)).eval z = 0 :=
    (Polynomial.mem_roots (((RHClose.HankelTower.hankel N).charpoly_monic.map
      (algebraMap ℝ ℂ)).ne_zero)).mp hz
  rw [hA.isHermitian.charpoly_eq] at heval
  simp only [Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
    Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at heval
  obtain ⟨i, -, hi⟩ := Finset.prod_eq_zero_iff.mp heval
  have hzi : z = (hA.isHermitian.eigenvalues i : ℂ) := by
    have := sub_eq_zero.mp hi
    simpa using this
  rw [hzi]
  exact ⟨Complex.ofReal_im _, hA.eigenvalues_nonneg i⟩

theorem no_hankel_convergence (c : ℕ → ℂ) :
    ¬ TendstoLocallyUniformly
      (fun N z => c N *
        ((RHClose.HankelTower.hankel N).charpoly.map (algebraMap ℝ ℂ)).eval z)
      RiemannHypothesis.LeeYangBridge.Xi_line Filter.atTop := by
  apply RHClose.NonnegativeSpectrumObstruction.no_locally_uniform_limit_of_nonnegative_root_polynomials
    (fun N => (RHClose.HankelTower.hankel N).charpoly.map (algebraMap ℝ ℂ))
    (fun N => ((RHClose.HankelTower.hankel N).charpoly_monic.map _))
    (fun N r hr => (hankel_charpoly_roots_nonnegative N r hr).1)
    (fun N r hr => (hankel_charpoly_roots_nonnegative N r hr).2)
    c RiemannHypothesis.LeeYangBridge.Xi_line
    RHClose.XiFourierDecay.Xi_line_zero_ne_zero
    RHClose.XiFourierDecay.Xi_line_neg_real_tendsto_zero

end
end RHClose.HankelConvergenceObstruction
