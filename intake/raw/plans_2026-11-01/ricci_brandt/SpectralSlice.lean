import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# SpectralBridge, the slice RicciClip uses (rh-lean intake)

Verbatim from the thesis `RiemannHypothesis/SpectralBridge.lean` (lean_flt_base/rhclose_port copy, byte-identical to
lean_rh_final): the header (`Vec`) and Part F (`coordDiag`, `inner_eq_sum_repr`, `norm_sq_eq_sum_sq`,
`inner_apply_eq_sum_sq`). The rest of the file (Courant-Fischer, Parts A-E, G-N) is cut: RicciClip does not use it, and
the file's `PinningLemma` import (a 561-line module with its own large import cone) is dropped with it.
-/

namespace RiemannHypothesis.SpectralBridge

open scoped InnerProductSpace Pointwise

/-- The ambient rank-`n` real inner product space: `ℝ^n` realized as `EuclideanSpace`. -/
abbrev Vec (n : ℕ) := EuclideanSpace ℝ (Fin n)

variable {n : ℕ}

/-! ## Part F — the coordinate-diagonal action of an eigenbasis -/

/-- If `T` acts diagonally on the orthonormal basis `b` with eigenvalue list `g`, then it acts
diagonally on `b`'s coordinates too. -/
theorem coordDiag {T : Vec n →ₗ[ℝ] Vec n} (b : OrthonormalBasis (Fin n) ℝ (Vec n)) (g : Fin n → ℝ)
    (hg : ∀ i, T (b i) = g i • b i) (x : Vec n) (i : Fin n) :
    b.repr (T x) i = g i * b.repr x i := by
  classical
  have hTx : T x = ∑ j, (b.repr x j * g j) • b j := by
    conv_lhs => rw [← b.sum_repr x, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, hg j, smul_smul, mul_comm]
  rw [hTx, map_sum]
  simp [OrthonormalBasis.repr_self, Pi.single_apply, Finset.sum_ite_eq, mul_comm]

/-- The real inner product of `x, y` is the coordinate dot product in any orthonormal basis. -/
theorem inner_eq_sum_repr (b : OrthonormalBasis (Fin n) ℝ (Vec n)) (x y : Vec n) :
    ⟪x, y⟫_ℝ = ∑ i, b.repr x i * b.repr y i := by
  rw [← b.repr.inner_map_map x y, PiLp.inner_apply]
  simp [mul_comm]

/-- Parseval: the squared norm is the sum of squared coordinates. -/
theorem norm_sq_eq_sum_sq (b : OrthonormalBasis (Fin n) ℝ (Vec n)) (x : Vec n) :
    ‖x‖ ^ 2 = ∑ i, (b.repr x i) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_eq_sum_repr b]
  simp [sq]

/-- **The diagonal quadratic form.** If `T` acts diagonally on `b` with eigenvalue list `g`,
its quadratic form is the weighted sum of squared coordinates. -/
theorem inner_apply_eq_sum_sq {T : Vec n →ₗ[ℝ] Vec n} (b : OrthonormalBasis (Fin n) ℝ (Vec n))
    (g : Fin n → ℝ) (hg : ∀ i, T (b i) = g i • b i) (x : Vec n) :
    ⟪x, T x⟫_ℝ = ∑ i, g i * (b.repr x i) ^ 2 := by
  rw [inner_eq_sum_repr b x (T x)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [coordDiag b g hg]
  ring


end RiemannHypothesis.SpectralBridge
