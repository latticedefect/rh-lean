-- GENERATED from new-physics/brandt_bridge/BrandtBridge/BrandtTower.lean @ 677706748 :: BrandtBridge.Bridge.BrandtTower.cusp_norm_bound
-- by skeleton subtraction (Stage 1/2 spans): the node's declaration verbatim with its proof, renamed `solution`, plus its
-- inline helpers ['ip_def', 'ip_photon_mulVec', 'ip_photon_mulVec_cusp', 'ip_smul_left', 'sqrt_natCast_pow'] (each module's skeleton kept: namespaces, variables, opens),
-- declared `private` in their real namespaces (so dot notation finds them and files cannot clash); the node is `_root_.P2MW.S_RH_BrandtTower_cusp_norm_bound.solution`;
-- node dependencies imported as their Theorems/ stubs: ['RH_BrandtTower_ip_mulVec_left', 'RH_BrandtTower_prime_pow_norm_bound'].
-- `import Mathlib` -> the Mathlib modules of the kept constants (translated to 0df444a) + tactic front doors. Do not edit; regenerate.
import Definitions.Def_RH_BrandtTower_Tower
import Definitions.Def_RH_BrandtTower_Metric
import Definitions.Def_RH_BrandtTower_Euclid
import Theorems.Thm_RH_BrandtTower_ip_mulVec_left
import Theorems.Thm_RH_BrandtTower_prime_pow_norm_bound
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.CharZero.Defs
import Mathlib.Algebra.Divisibility.Basic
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
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Basic
import Mathlib.Algebra.Star.Basic
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.Normed.Lp.WithLp
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Complex.Basic
import Mathlib.Data.ENNReal.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Diagonal
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Real.Basic
import Mathlib.Data.SetLike.Basic
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.NumberTheory.ArithmeticFunction.Defs
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.Divisors
import Mathlib.Order.RelClasses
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

/-! ### Transport to Mathlib's Euclidean space -/

/-- The cusp space is invariant under every `T n`, `n` coprime to the level. -/
private lemma ip_photon_mulVec_cusp (n : ℕ) (hn : Nat.Coprime n p) (w : Fin B.H → ℂ)
    (hw : B.ip (photon B.H) w = 0) : B.ip (photon B.H) (B.T n *ᵥ w) = 0 := by
  rw [ip_photon_mulVec B n hn, hw, mul_zero]

private lemma sqrt_natCast_pow (ℓ k : ℕ) : Real.sqrt ((ℓ ^ k : ℕ) : ℝ) = Real.sqrt ℓ ^ k := by
  rw [Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity), ← mul_pow,
    Real.mul_self_sqrt (by positivity)]
  push_cast
  rfl

/-- **Operator-norm Deligne bound on the cusp space, every positive index prime to the level**:
`‖T n w‖ ≤ d(n) √n ‖w‖` in the Eichler norm. Prime powers by `prime_pow_norm_bound`; general `n` by `T_mul` and
the multiplicativity of `d` and `√·`. -/
theorem _root_.P2MW.S_RH_BrandtTower_cusp_norm_bound.solution (n : ℕ) (hn0 : 0 < n) (hn : Nat.Coprime n p) (w : Fin B.H → ℂ)
    (hw : B.ip (photon B.H) w = 0) :
    ‖B.toE (B.T n *ᵥ w)‖ ≤ (n.divisors.card : ℝ) * Real.sqrt n * ‖B.toE w‖ := by
  induction n using Nat.recOnPosPrimePosCoprime generalizing w with
  | prime_pow ℓ k hℓ hk =>
    have hℓp : Nat.Coprime ℓ p := Nat.Coprime.coprime_dvd_left (dvd_pow_self ℓ hk.ne') hn
    have := B.prime_pow_norm_bound hℓ hℓp w hw k
    have hd : (ℓ ^ k).divisors.card = k + 1 := by
      rw [← ArithmeticFunction.sigma_zero_apply, ArithmeticFunction.sigma_zero_apply_prime_pow hℓ]
    rw [hd, sqrt_natCast_pow]
    exact_mod_cast this
  | zero => exact absurd hn0 (lt_irrefl 0)
  | one =>
    simp [B.T_one]
  | coprime a b ha hb hab iha ihb =>
    have hap : Nat.Coprime a p := Nat.Coprime.coprime_mul_right hn
    have hbp : Nat.Coprime b p := Nat.Coprime.coprime_mul_left hn
    have h1 := ihb (by omega) hbp w hw
    have hw' : B.ip (photon B.H) (B.T b *ᵥ w) = 0 := B.ip_photon_mulVec_cusp b hbp w hw
    have h2 := iha (by omega) hap (B.T b *ᵥ w) hw'
    rw [B.T_mul a b hab, ← Matrix.mulVec_mulVec]
    rw [Nat.Coprime.card_divisors_mul hab, Nat.cast_mul, Nat.cast_mul, Real.sqrt_mul (by positivity)]
    calc ‖B.toE (B.T a *ᵥ (B.T b *ᵥ w))‖
        ≤ (a.divisors.card : ℝ) * Real.sqrt a * ‖B.toE (B.T b *ᵥ w)‖ := h2
      _ ≤ (a.divisors.card : ℝ) * Real.sqrt a * ((b.divisors.card : ℝ) * Real.sqrt b * ‖B.toE w‖) := by
          gcongr
      _ = _ := by ring

end BrandtTower

end

end RH
