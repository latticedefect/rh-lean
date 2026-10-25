-- GENERATED from new-physics/brandt_bridge/BrandtBridge/LevelFull.lean @ 677706748 :: BrandtBridge.Bridge.BrandtTower.cusp_bound_full
-- by skeleton subtraction (Stage 1/2 spans): the node's declaration verbatim with its proof, renamed `solution`, plus its
-- inline helpers ['T_level_pow_mul', 'exists_level_decomp', 'ip_level_pow_self', 'ip_level_self', 'ip_self_re_eq'] (each module's skeleton kept: namespaces, variables, opens),
-- declared `private` in their real namespaces (so dot notation finds them and files cannot clash); the node is `_root_.P2MW.S_RH_BrandtTower_cusp_bound_full.solution`;
-- node dependencies imported as their Theorems/ stubs: ['RH_BrandtTower_cusp_norm_bound', 'RH_BrandtTower_ip_eq_inner', 'RH_BrandtTower_ip_mulVec_left'].
-- `import Mathlib` -> the Mathlib modules of the kept constants (translated to 0df444a) + tactic front doors. Do not edit; regenerate.
import Definitions.Def_RH_CMWindow_Level
import Definitions.Def_RH_BrandtTower_Tower
import Definitions.Def_RH_BrandtTower_Metric
import Definitions.Def_RH_BrandtTower_Euclid
import Theorems.Thm_RH_BrandtTower_cusp_norm_bound
import Theorems.Thm_RH_BrandtTower_ip_eq_inner
import Theorems.Thm_RH_BrandtTower_ip_mulVec_left
import Mathlib.Algebra.Algebra.Defs
import Mathlib.Algebra.CharZero.Defs
import Mathlib.Algebra.Divisibility.Basic
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.GroupWithZero.Action.Defs
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.GroupWithZero.Nat
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Algebra.Order.GroupWithZero.Defs
import Mathlib.Algebra.Order.Monoid.Defs
import Mathlib.Algebra.Order.Ring.Defs
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.CStarAlgebra.Module.Constructions
import Mathlib.Analysis.CStarAlgebra.Module.Defs
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Complex.Order
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.Normed.Lp.WithLp
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Complex.Basic
import Mathlib.Data.ENNReal.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Diagonal
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.NumberTheory.Divisors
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

/-! ### Self-adjointness and the photon -/

/-! ### The exact photon/cusp split -/

/-! ### The Chebyshev bound for a symmetric operator (real-variable and spectral parts) -/

/-! ### Transport to Mathlib's Euclidean space -/

private lemma ip_self_re_eq (v : Fin B.H → ℂ) : (B.ip v v).re = ‖B.toE v‖ ^ 2 := by
  rw [ip_eq_inner, inner_self_eq_norm_sq_to_K]
  norm_cast

end BrandtTower

end

end RH


-- ---- from LevelFull.lean
namespace RH

noncomputable section
open scoped BigOperators
open Complex Matrix

namespace BrandtTower

variable {p : ℕ} (B : BrandtTower p)

/-- **O0.5** The level involution preserves the Eichler norm. -/
private theorem ip_level_self (w : Fin B.H → ℂ) : B.ip (B.T p *ᵥ w) (B.T p *ᵥ w) = B.ip w w := by
  rw [ip_mulVec_left, Matrix.mulVec_mulVec, B.T_level_sq, Matrix.one_mulVec]

private lemma T_level_pow_mul (k m : ℕ) : B.T (p ^ k * m) = B.T p ^ k * B.T m := by
  induction k with
  | zero => simp
  | succ k ih =>
    have : p ^ (k + 1) * m = p * (p ^ k * m) := by ring
    rw [this, B.T_level_mul, ih, pow_succ', mul_assoc]

private lemma ip_level_pow_self (k : ℕ) (z : Fin B.H → ℂ) :
    B.ip (B.T p ^ k *ᵥ z) (B.T p ^ k *ᵥ z) = B.ip z z := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', ← Matrix.mulVec_mulVec, ip_level_self, ih]

private lemma exists_level_decomp (hp : p.Prime) (n : ℕ) (hn0 : 0 < n) :
    ∃ k m, 0 < m ∧ Nat.Coprime m p ∧ n = p ^ k * m := by
  obtain ⟨k, m, hm, h⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn0.ne' p hp.ne_one
  refine ⟨k, m, ?_, ((Nat.Prime.coprime_iff_not_dvd hp).2 hm).symm, h⟩
  rcases Nat.eq_zero_or_pos m with rfl | h'
  · simp at h; omega
  · exact h'

/-- **O0.6** Deligne at every index `n ≥ 1` on the cusp space. -/
theorem _root_.P2MW.S_RH_BrandtTower_cusp_bound_full.solution (n : ℕ) (hn0 : 0 < n) (w : Fin B.H → ℂ) (hw : B.ip (photon B.H) w = 0) :
    ‖B.ip w (B.T n *ᵥ w)‖ ≤ (n.divisors.card : ℝ) * Real.sqrt n * (B.ip w w).re := by
  obtain ⟨k, m, hm0, hmp, rfl⟩ := exists_level_decomp B.level_prime n hn0
  have hdvd : m ∣ p ^ k * m := dvd_mul_left m _
  have hcard : (m.divisors.card : ℝ) ≤ ((p ^ k * m).divisors.card : ℝ) := by
    exact_mod_cast Finset.card_le_card (Nat.divisors_subset_of_dvd hn0.ne' hdvd)
  have hsq : Real.sqrt m ≤ Real.sqrt ((p ^ k * m : ℕ) : ℝ) :=
    Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_of_dvd hn0 hdvd)
  have hm := B.cusp_norm_bound m hm0 hmp w hw
  have hnorm : ‖B.toE (B.T p ^ k *ᵥ (B.T m *ᵥ w))‖ = ‖B.toE (B.T m *ᵥ w)‖ := by
    have h := congrArg Complex.re (B.ip_level_pow_self k (B.T m *ᵥ w))
    rw [ip_self_re_eq, ip_self_re_eq] at h
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h
  rw [B.T_level_pow_mul, ← Matrix.mulVec_mulVec, ip_eq_inner, ip_self_re_eq]
  calc ‖inner ℂ (B.toE w) (B.toE (B.T p ^ k *ᵥ (B.T m *ᵥ w)))‖
      ≤ ‖B.toE w‖ * ‖B.toE (B.T p ^ k *ᵥ (B.T m *ᵥ w))‖ := norm_inner_le_norm _ _
    _ = ‖B.toE w‖ * ‖B.toE (B.T m *ᵥ w)‖ := by rw [hnorm]
    _ ≤ ‖B.toE w‖ * ((m.divisors.card : ℝ) * Real.sqrt m * ‖B.toE w‖) := by gcongr
    _ ≤ ‖B.toE w‖ * (((p ^ k * m).divisors.card : ℝ) * Real.sqrt ((p ^ k * m : ℕ) : ℝ) * ‖B.toE w‖) := by
        gcongr
    _ = _ := by ring

end BrandtTower

end

end RH
