-- GENERATED from new-physics/brandt_bridge/BrandtBridge/BrandtTower.lean @ 677706748 :: BrandtBridge.Bridge.BrandtTower.prime_pow_norm_bound
-- by skeleton subtraction (Stage 1/2 spans): the node's declaration verbatim with its proof, renamed `solution`, plus its
-- inline helpers ['Op_isSymmetric', 'Op_mapsTo_K', 'Op_toE', 'abs_T_le', 'abs_U_le', 'chebyshev_vec_bound', 'fromE_apply', 'fromE_toE', 'ip_def', 'ip_photon_mulVec', 'ip_photon_mulVec_cusp', 'ip_self_re_eq', 'ip_smul_left', 'mem_K', 'mem_K_toE', 'seq_eq', 'sq_pos', 'toE_apply', 'toE_fromE'] (each module's skeleton kept: namespaces, variables, opens),
-- declared `private` in their real namespaces (so dot notation finds them and files cannot clash); the node is `_root_.P2MW.S_RH_BrandtTower_prime_pow_norm_bound.solution`;
-- node dependencies imported as their Theorems/ stubs: ['RH_BrandtTower_ip_eq_inner', 'RH_BrandtTower_ip_mulVec_left'].
-- `import Mathlib` -> the Mathlib modules of the kept constants (translated to 0df444a) + tactic front doors. Do not edit; regenerate.
import Definitions.Def_RH_BrandtTower_Tower
import Definitions.Def_RH_BrandtTower_Metric
import Definitions.Def_RH_BrandtTower_Euclid
import Theorems.Thm_RH_BrandtTower_ip_eq_inner
import Theorems.Thm_RH_BrandtTower_ip_mulVec_left
import Mathlib.Algebra.Algebra.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.CharP.Defs
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.GroupWithZero.Action.Defs
import Mathlib.Algebra.GroupWithZero.Basic
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.GroupWithZero.Nat
import Mathlib.Algebra.GroupWithZero.NeZero
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Module.Submodule.Defs
import Mathlib.Algebra.Module.Submodule.LinearMap
import Mathlib.Algebra.NeZero
import Mathlib.Algebra.Notation.Pi.Defs
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Algebra.Order.Group.Abs
import Mathlib.Algebra.Order.Group.Unbundled.Abs
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Algebra.Order.GroupWithZero.Defs
import Mathlib.Algebra.Order.Monoid.Defs
import Mathlib.Algebra.Order.Monoid.Unbundled.Basic
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.Order.Ring.Defs
import Mathlib.Algebra.Order.Ring.Unbundled.Basic
import Mathlib.Algebra.Order.Star.Basic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Star.Basic
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.CStarAlgebra.Module.Constructions
import Mathlib.Analysis.CStarAlgebra.Module.Defs
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Complex.Order
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.InnerProductSpace.Orthogonal
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.InnerProductSpace.Subspace
import Mathlib.Analysis.InnerProductSpace.Symmetric
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.Normed.Group.Submodule
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.Normed.Lp.WithLp
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Data.Complex.Basic
import Mathlib.Data.ENNReal.Basic
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Diagonal
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Real.Basic
import Mathlib.Data.Real.Star
import Mathlib.Data.Set.Defs
import Mathlib.Data.Set.Operations
import Mathlib.Data.SetLike.Basic
import Mathlib.GroupTheory.GroupAction.Hom
import Mathlib.GroupTheory.GroupAction.Ring
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Span.Defs
import Mathlib.NumberTheory.ArithmeticFunction.Defs
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Order.Lattice
import Mathlib.Order.RelClasses
import Mathlib.RingTheory.PicardGroup
import Mathlib.RingTheory.Polynomial.Chebyshev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

-- ---- from BrandtTower.lean
namespace RH

noncomputable section
open scoped BigOperators
open Complex Matrix

namespace BrandtTower

variable {p : ℕ} (B : BrandtTower p)

/-! ### The Eichler inner product -/

private lemma ip_def (u v : Fin B.H → ℂ) :
    B.ip u v = ∑ i, (starRingEnd ℂ) (u i) * v i * (((B.weight i)⁻¹ : ℝ) : ℂ) := rfl

private lemma ip_smul_left (a : ℂ) (u v : Fin B.H → ℂ) :
    B.ip (a • u) v = (starRingEnd ℂ) a * B.ip u v := by
  simp only [ip_def, Pi.smul_apply, smul_eq_mul, map_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => by ring

/-! ### Self-adjointness and the photon -/

private lemma ip_photon_mulVec (n : ℕ) (hn : Nat.Coprime n p) (v : Fin B.H → ℂ) :
    B.ip (photon B.H) (B.T n *ᵥ v) = (sigma n : ℂ) * B.ip (photon B.H) v := by
  rw [← ip_mulVec_left, B.photon_eigen n hn, ip_smul_left, Complex.conj_ofReal]
  rfl

/-! ### The exact photon/cusp split -/

/-! ### The Chebyshev bound for a symmetric operator (real-variable and spectral parts) -/

private lemma abs_T_le (x : ℝ) (hx : |x| ≤ 1) (m : ℕ) : |(Polynomial.Chebyshev.T ℝ (m : ℤ)).eval x| ≤ 1 := by
  have h1 : -1 ≤ x := (abs_le.1 hx).1
  have h2 : x ≤ 1 := (abs_le.1 hx).2
  have := Polynomial.Chebyshev.T_real_cos (Real.arccos x) (m : ℤ)
  rw [Real.cos_arccos h1 h2] at this
  rw [this]
  exact Real.abs_cos_le_one _

private lemma abs_U_le (x : ℝ) (hx : |x| ≤ 1) (n : ℕ) : |(Polynomial.Chebyshev.U ℝ (n : ℤ)).eval x| ≤ n + 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have := Polynomial.Chebyshev.U_eq_X_mul_U_add_T (R := ℝ) (n : ℤ)
    push_cast
    rw [this]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X]
    calc |x * (Polynomial.Chebyshev.U ℝ (n : ℤ)).eval x + (Polynomial.Chebyshev.T ℝ ((n : ℤ) + 1)).eval x|
        ≤ |x * (Polynomial.Chebyshev.U ℝ (n : ℤ)).eval x| + |(Polynomial.Chebyshev.T ℝ ((n : ℤ) + 1)).eval x| := abs_add_le _ _
      _ ≤ (n + 1) + 1 := by
        gcongr
        · rw [abs_mul]
          calc |x| * |(Polynomial.Chebyshev.U ℝ (n : ℤ)).eval x| ≤ 1 * (n + 1) := by gcongr
            _ = n + 1 := one_mul _
        · exact_mod_cast abs_T_le x hx (n + 1)

private lemma seq_eq (c lam x : ℝ) (hlam : lam = 2 * c * x) (y : ℕ → ℂ)
    (h1 : y 1 = lam * y 0) (h2 : ∀ k, y (k + 2) = lam * y (k + 1) - ((c ^ 2 : ℝ) : ℂ) * y k) :
    ∀ k, y k = y 0 * ((c ^ k * (Polynomial.Chebyshev.U ℝ (k : ℤ)).eval x : ℝ) : ℂ) := by
  have key : ∀ k, y k = y 0 * ((c ^ k * (Polynomial.Chebyshev.U ℝ (k : ℤ)).eval x : ℝ) : ℂ) ∧
      y (k + 1) = y 0 * ((c ^ (k + 1) * (Polynomial.Chebyshev.U ℝ ((k + 1 : ℕ) : ℤ)).eval x : ℝ) : ℂ) := by
    intro k
    induction k with
    | zero =>
      refine ⟨by simp, ?_⟩
      rw [h1, hlam]
      simp [Polynomial.Chebyshev.U_one]
      ring
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      rw [h2 k, ih.1, ih.2]
      have hU := Polynomial.Chebyshev.U_add_two (R := ℝ) (k : ℤ)
      have e : ((k + 1 + 1 : ℕ) : ℤ) = (k : ℤ) + 2 := by push_cast; ring
      have e2 : (((k + 1 : ℕ) : ℤ)) = (k : ℤ) + 1 := by push_cast; ring
      rw [e, hU, e2]
      simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_ofNat]
      generalize (Polynomial.Chebyshev.U ℝ ((k : ℤ) + 1)).eval x = A
      generalize (Polynomial.Chebyshev.U ℝ (k : ℤ)).eval x = B
      rw [hlam]
      push_cast
      ring
  exact fun k => (key k).1

private lemma chebyshev_vec_bound {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [FiniteDimensional ℂ F]
    (A : F →ₗ[ℂ] F) (hA : A.IsSymmetric) (c : ℝ) (hc : 0 < c)
    (hbd : ∀ v : F, ‖inner ℂ v (A v)‖ ≤ 2 * c * ‖v‖ ^ 2)
    (x : ℕ → F) (h1 : x 1 = A (x 0))
    (h2 : ∀ k, x (k + 2) = A (x (k + 1)) - ((c ^ 2 : ℝ) : ℂ) • x k) (k : ℕ) :
    ‖x k‖ ≤ (k + 1) * c ^ k * ‖x 0‖ := by
  set b := hA.eigenvectorBasis rfl with hb
  set lam := hA.eigenvalues rfl with hlam
  have hAb : ∀ i, A (b i) = (lam i : ℂ) • b i := fun i => hA.apply_eigenvectorBasis rfl i
  have hlam_le : ∀ i, |lam i| ≤ 2 * c := by
    intro i
    have := hbd (b i)
    rw [hAb, inner_smul_right, b.orthonormal.1 i] at this
    simpa using this
  have hcoord : ∀ i, ∀ j, inner ℂ (b i) (x j) =
      inner ℂ (b i) (x 0) * ((c ^ j * (Polynomial.Chebyshev.U ℝ (j : ℤ)).eval (lam i / (2 * c)) : ℝ) : ℂ) := by
    intro i
    have hx : lam i = 2 * c * (lam i / (2 * c)) := by field_simp
    refine seq_eq c (lam i) (lam i / (2 * c)) hx (fun j => inner ℂ (b i) (x j)) ?_ ?_
    · show inner ℂ (b i) (x 1) = _
      rw [h1, ← hA (b i) (x 0), hAb, inner_smul_left]
      simp
    · intro j
      show inner ℂ (b i) (x (j + 2)) = _
      rw [h2, inner_sub_right, inner_smul_right, ← hA (b i) (x (j + 1)), hAb, inner_smul_left]
      simp
  have hrbd : ∀ i, |c ^ k * (Polynomial.Chebyshev.U ℝ (k : ℤ)).eval (lam i / (2 * c))| ≤
      c ^ k * (k + 1) := by
    intro i
    have hx : |lam i / (2 * c)| ≤ 1 := by
      rw [abs_div, abs_of_pos (by positivity : (0:ℝ) < 2 * c), div_le_one (by positivity)]
      exact hlam_le i
    rw [abs_mul, abs_of_pos (by positivity : (0:ℝ) < c ^ k)]
    gcongr
    exact abs_U_le _ hx k
  have hsq : ‖x k‖ ^ 2 ≤ (c ^ k * (k + 1) * ‖x 0‖) ^ 2 := by
    rw [← b.sum_sq_norm_inner_right (x k), mul_pow, ← b.sum_sq_norm_inner_right (x 0),
      Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [hcoord i k, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, mul_comm]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hrbd i) 2) (sq_nonneg _)
  have := abs_le_of_sq_le_sq' hsq (by positivity)
  calc ‖x k‖ ≤ c ^ k * (k + 1) * ‖x 0‖ := this.2
    _ = (k + 1) * c ^ k * ‖x 0‖ := by ring

/-! ### Transport to Mathlib's Euclidean space -/

private lemma sq_pos (i : Fin B.H) : 0 < B.sq i := Real.sqrt_pos.2 (B.weight_pos i)

private lemma toE_apply (v : Fin B.H → ℂ) (i : Fin B.H) : B.toE v i = v i / (B.sq i : ℂ) := rfl

private lemma fromE_apply (x : EuclideanSpace ℂ (Fin B.H)) (i : Fin B.H) :
    B.fromE x i = (B.sq i : ℂ) * x i := rfl

private lemma toE_fromE (x : EuclideanSpace ℂ (Fin B.H)) : B.toE (B.fromE x) = x := by
  ext i
  have : (B.sq i : ℂ) ≠ 0 := by exact_mod_cast (B.sq_pos i).ne'
  simp only [toE_apply, fromE_apply]
  field_simp

private lemma fromE_toE (v : Fin B.H → ℂ) : B.fromE (B.toE v) = v := by
  ext i
  have : (B.sq i : ℂ) ≠ 0 := by exact_mod_cast (B.sq_pos i).ne'
  simp only [toE_apply, fromE_apply]
  field_simp

private lemma ip_self_re_eq (v : Fin B.H → ℂ) : (B.ip v v).re = ‖B.toE v‖ ^ 2 := by
  rw [ip_eq_inner, inner_self_eq_norm_sq_to_K]
  norm_cast

private lemma Op_toE (n : ℕ) (v : Fin B.H → ℂ) : B.Op n (B.toE v) = B.toE (B.T n *ᵥ v) := by
  simp [Op, fromE_toE]

/-- Eichler self-adjointness, in Mathlib's `IsSymmetric` form. -/
private lemma Op_isSymmetric (n : ℕ) : (B.Op n).IsSymmetric := by
  intro x y
  have := B.ip_mulVec_left n (B.fromE x) (B.fromE y)
  rw [ip_eq_inner, ip_eq_inner, toE_fromE] at this
  have hx : B.Op n x = B.toE (B.T n *ᵥ B.fromE x) := rfl
  have hy : B.Op n y = B.toE (B.T n *ᵥ B.fromE y) := rfl
  rw [hx, hy]
  rw [toE_fromE] at this
  exact this

private lemma mem_K {x : EuclideanSpace ℂ (Fin B.H)} : x ∈ B.K ↔ B.ip (photon B.H) (B.fromE x) = 0 := by
  rw [K, Submodule.mem_orthogonal_singleton_iff_inner_right, ip_eq_inner, toE_fromE]

private lemma mem_K_toE {w : Fin B.H → ℂ} : B.toE w ∈ B.K ↔ B.ip (photon B.H) w = 0 := by
  rw [mem_K, fromE_toE]

/-- The cusp space is invariant under every `T n`, `n` coprime to the level. -/
private lemma ip_photon_mulVec_cusp (n : ℕ) (hn : Nat.Coprime n p) (w : Fin B.H → ℂ)
    (hw : B.ip (photon B.H) w = 0) : B.ip (photon B.H) (B.T n *ᵥ w) = 0 := by
  rw [ip_photon_mulVec B n hn, hw, mul_zero]

private lemma Op_mapsTo_K (n : ℕ) (hn : Nat.Coprime n p) : Set.MapsTo (B.Op n) B.K B.K := by
  intro x hx
  rw [SetLike.mem_coe, mem_K] at hx ⊢
  have : B.Op n x = B.toE (B.T n *ᵥ B.fromE x) := rfl
  rw [this, fromE_toE]
  exact B.ip_photon_mulVec_cusp n hn _ hx

/-- **Operator-norm bound on the cusp space at a prime power** (Hecke/Chebyshev): for `ℓ` prime to the level and
`w` in the cusp space, `‖T(ℓ^k) w‖ ≤ (k+1) ℓ^{k/2} ‖w‖` in the Eichler norm. -/
theorem _root_.P2MW.S_RH_BrandtTower_prime_pow_norm_bound.solution {ℓ : ℕ} (hℓ : ℓ.Prime) (hℓp : Nat.Coprime ℓ p) (w : Fin B.H → ℂ)
    (hw : B.ip (photon B.H) w = 0) (k : ℕ) :
    ‖B.toE (B.T (ℓ ^ k) *ᵥ w)‖ ≤ (k + 1) * Real.sqrt ℓ ^ k * ‖B.toE w‖ := by
  have hc : 0 < Real.sqrt ℓ := Real.sqrt_pos.2 (by exact_mod_cast hℓ.pos)
  have hc2 : Real.sqrt ℓ ^ 2 = (ℓ : ℝ) := Real.sq_sqrt (by positivity)
  have hmem : ∀ k : ℕ, B.toE (B.T (ℓ ^ k) *ᵥ w) ∈ B.K := fun k =>
    (B.mem_K_toE).2 (B.ip_photon_mulVec_cusp _ (Nat.Coprime.pow_left k hℓp) w hw)
  have hmapsto := B.Op_mapsTo_K ℓ hℓp
  let A : B.K →ₗ[ℂ] B.K := (B.Op ℓ).restrict hmapsto
  have hAsymm := (B.Op_isSymmetric ℓ).restrict_invariant hmapsto
  have hAcoe : ∀ y : B.K, ((A y : B.K) : EuclideanSpace ℂ (Fin B.H)) = B.Op ℓ y := fun y => rfl
  let xs : ℕ → B.K := fun k => ⟨B.toE (B.T (ℓ ^ k) *ᵥ w), hmem k⟩
  have h0 : ((xs 0 : B.K) : EuclideanSpace ℂ (Fin B.H)) = B.toE w := by
    simp [xs, B.T_one]
  have h1 : xs 1 = A (xs 0) := by
    apply Subtype.ext
    rw [hAcoe]
    show B.toE (B.T (ℓ ^ 1) *ᵥ w) = B.Op ℓ (B.toE (B.T (ℓ ^ 0) *ᵥ w))
    rw [Op_toE]
    simp [B.T_one]
  have h2 : ∀ k, xs (k + 2) = A (xs (k + 1)) - ((Real.sqrt ℓ ^ 2 : ℝ) : ℂ) • xs k := by
    intro k
    apply Subtype.ext
    rw [Submodule.coe_sub, Submodule.coe_smul, hAcoe]
    show B.toE (B.T (ℓ ^ (k + 2)) *ᵥ w) = B.Op ℓ (B.toE (B.T (ℓ ^ (k + 1)) *ᵥ w)) -
      ((Real.sqrt ℓ ^ 2 : ℝ) : ℂ) • B.toE (B.T (ℓ ^ k) *ᵥ w)
    rw [Op_toE, hc2, B.T_rec ℓ k hℓ hℓp, Matrix.sub_mulVec, Matrix.mulVec_mulVec,
      Matrix.smul_mulVec, map_sub, map_smul]
  have hbd : ∀ v : B.K, ‖inner ℂ v (A v)‖ ≤ 2 * Real.sqrt ℓ * ‖v‖ ^ 2 := by
    intro v
    obtain ⟨v, hv⟩ := v
    have hu : B.ip (photon B.H) (B.fromE v) = 0 := (B.mem_K).1 hv
    have hvE : B.toE (B.fromE v) = v := toE_fromE B v
    have := B.ramanujan ℓ hℓ hℓp (B.fromE v) hu
    have e1 : inner ℂ v (B.Op ℓ v) = B.ip (B.fromE v) (B.T ℓ *ᵥ B.fromE v) := by
      rw [ip_eq_inner, ← Op_toE, hvE]
    have e2 : ‖v‖ ^ 2 = (B.ip (B.fromE v) (B.fromE v)).re := by rw [ip_self_re_eq, hvE]
    show ‖inner ℂ v (B.Op ℓ v)‖ ≤ 2 * Real.sqrt ℓ * ‖v‖ ^ 2
    rw [e1, e2]
    exact this
  have := chebyshev_vec_bound A hAsymm (Real.sqrt ℓ) hc hbd xs h1 h2 k
  have e : ‖xs k‖ = ‖B.toE (B.T (ℓ ^ k) *ᵥ w)‖ := rfl
  have e0 : ‖xs 0‖ = ‖B.toE w‖ := by rw [← h0]; rfl
  rw [e, e0] at this
  exact this

end BrandtTower

end

end RH
