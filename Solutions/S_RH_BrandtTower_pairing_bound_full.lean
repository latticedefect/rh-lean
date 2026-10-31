-- GENERATED from new-physics/brandt_bridge/BrandtBridge/LevelFull.lean @ 406163015 :: BrandtBridge.Bridge.BrandtTower.pairing_bound_full
-- by skeleton subtraction (Stage 1/2 spans): the node's declaration verbatim with its proof, renamed `solution`, plus its
-- inline helpers ['ip_photon_cusp', 'level_pow_photon', 'photon_eigen_full'] (each module's skeleton kept: namespaces, variables, opens),
-- declared `private` in their real namespaces (so dot notation finds them and files cannot clash); the node is `_root_.P2MW.S_RH_BrandtTower_pairing_bound_full.solution`;
-- node dependencies imported as their Theorems/ stubs: ['RH_BrandtTower_T_level_pow_mul', 'RH_BrandtTower_cusp_bound_full', 'RH_BrandtTower_exists_level_decomp', 'RH_BrandtTower_ip_mulVec_split_of_eigen', 'RH_BrandtTower_ip_photon_photon', 'RH_BrandtTower_ip_smul_right', 'RH_BrandtTower_ip_sub_right', 'RH_BrandtTower_mass_pos'].
-- Generator: scripts/pipeline/gen.py; config scripts/pipeline/units/unit8.json, wave <= 1 (gen.py --units unit2,unit3,unit8 --wave 1).
-- `import Mathlib` -> the Mathlib modules of the kept constants (translated to 0df444a) + tactic front doors. Do not edit; regenerate.
import Definitions.Def_RH_CMWindow_Level
import Definitions.Def_RH_BrandtTower_Tower
import Definitions.Def_RH_BrandtTower_Metric
import Definitions.Def_RH_BrandtTower_Euclid
import Theorems.Thm_RH_BrandtTower_T_level_pow_mul
import Theorems.Thm_RH_BrandtTower_cusp_bound_full
import Theorems.Thm_RH_BrandtTower_exists_level_decomp
import Theorems.Thm_RH_BrandtTower_ip_mulVec_split_of_eigen
import Theorems.Thm_RH_BrandtTower_ip_photon_photon
import Theorems.Thm_RH_BrandtTower_ip_smul_right
import Theorems.Thm_RH_BrandtTower_ip_sub_right
import Theorems.Thm_RH_BrandtTower_mass_pos
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Algebra.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.CharZero.Defs
import Mathlib.Algebra.Divisibility.Basic
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.GroupWithZero.Action.Defs
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.GroupWithZero.Nat
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Algebra.Notation.Pi.Defs
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Algebra.Order.Group.Nat
import Mathlib.Algebra.Order.Group.Unbundled.Abs
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Algebra.Order.GroupWithZero.Defs
import Mathlib.Algebra.Order.Monoid.Defs
import Mathlib.Algebra.Order.Monoid.Unbundled.Basic
import Mathlib.Algebra.Order.Monoid.Unbundled.Defs
import Mathlib.Algebra.Order.Monoid.Unbundled.ExistsOfLE
import Mathlib.Algebra.Order.Ring.Basic
import Mathlib.Algebra.Order.Ring.Defs
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Real.Basic
import Mathlib.GroupTheory.GroupAction.Ring
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.NumberTheory.ArithmeticFunction.Defs
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.Divisors
import Mathlib.Order.Lattice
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

private lemma ip_photon_cusp (hH : 0 < B.H) (v : Fin B.H → ℂ) : B.ip (photon B.H) (B.cusp v) = 0 := by
  have hm : (B.mass : ℂ) ≠ 0 := by exact_mod_cast (B.mass_pos hH).ne'
  simp only [cusp, ip_sub_right, ip_smul_right, ip_photon_photon, photonCoeff]
  rw [div_mul_cancel₀ _ hm, sub_self]

/-! ### The Chebyshev bound for a symmetric operator (real-variable and spectral parts) -/

/-! ### Transport to Mathlib's Euclidean space -/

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

private lemma level_pow_photon (k : ℕ) : B.T p ^ k *ᵥ photon B.H = photon B.H := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', ← Matrix.mulVec_mulVec, ih, B.photon_level]

/-- **O0.7a** The photon is an eigenvector of every `T n`, `n ≥ 1`, with a real eigenvalue in `[0, σ₁(n)]`
(`σ₁` of the `p`-free part of `n`). -/
private theorem photon_eigen_full (n : ℕ) (hn0 : 0 < n) :
    ∃ c : ℝ, 0 ≤ c ∧ c ≤ sigma n ∧ B.T n *ᵥ photon B.H = ((c : ℝ) : ℂ) • photon B.H := by
  obtain ⟨k, m, hm0, hmp, rfl⟩ := exists_level_decomp B.level_prime n hn0
  have hdvd : m ∣ p ^ k * m := dvd_mul_left m _
  refine ⟨sigma m, by unfold sigma; positivity, ?_, ?_⟩
  · unfold sigma
    rw [ArithmeticFunction.sigma_one_apply, ArithmeticFunction.sigma_one_apply]
    exact_mod_cast Finset.sum_le_sum_of_subset (Nat.divisors_subset_of_dvd hn0.ne' hdvd)
  · rw [B.T_level_pow_mul, ← Matrix.mulVec_mulVec, B.photon_eigen m hmp, Matrix.mulVec_smul,
      B.level_pow_photon]
    rfl

/-- **O0.7b** The pairing bound at every `n ≥ 1`: photon term at most `σ₁(n)‖⟪𝟙, v⟫‖²/mass`, plus `d(n)√n` × cusp mass. -/
theorem _root_.P2MW.S_RH_BrandtTower_pairing_bound_full.solution (hH : 0 < B.H) (n : ℕ) (hn0 : 0 < n) (v : Fin B.H → ℂ) :
    ‖B.ip v (B.T n *ᵥ v)‖ ≤
      sigma n * ‖B.ip (photon B.H) v‖ ^ 2 / B.mass
        + (n.divisors.card : ℝ) * Real.sqrt n * (B.ip (B.cusp v) (B.cusp v)).re := by
  obtain ⟨c, hc0, hcs, hc⟩ := B.photon_eigen_full n hn0
  rw [B.ip_mulVec_split_of_eigen hH n c hc v]
  have hmass := B.mass_pos hH
  refine (norm_add_le _ _).trans (add_le_add ?_ (B.cusp_bound_full n hn0 _ (B.ip_photon_cusp hH v)))
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  gcongr

end BrandtTower

end

end RH
