-- GENERATED from new-physics/brandt_bridge/BrandtBridge/Spectral.lean @ 406163015 :: BrandtBridge.Bridge.BrandtTower.exists_cusp_spectral_data
-- by skeleton subtraction (Stage 1/2 spans): the node's declaration verbatim with its proof, renamed `solution`, plus its
-- inline helpers [] (each module's skeleton kept: namespaces, variables, opens),
-- declared `private` in their real namespaces (so dot notation finds them and files cannot clash); the node is `_root_.P2MW.S_RH_BrandtTower_exists_cusp_spectral_data.solution`;
-- node dependencies imported as their Theorems/ stubs: ['RH_BrandtTower_Op_isSymmetric', 'RH_BrandtTower_Op_mapsTo_K', 'RH_BrandtTower_Op_mul', 'RH_BrandtTower_Op_one', 'RH_BrandtTower_Op_toE', 'RH_BrandtTower_cusp_norm_bound', 'RH_BrandtTower_eigen_all', 'RH_BrandtTower_ip_eq_inner', 'RH_BrandtTower_ip_self_re_eq', 'RH_BrandtTower_mem_K', 'RH_BrandtTower_mem_K_toE', 'RH_BrandtTower_toE_fromE', 'RH_exists_joint_basis'].
-- Generator: scripts/pipeline/gen.py; config scripts/pipeline/units/unit8.json, wave <= 1 (gen.py --units unit2,unit3,unit8 --wave 1).
-- `import Mathlib` -> the Mathlib modules of the kept constants (translated to 0df444a) + tactic front doors. Do not edit; regenerate.
import Definitions.Def_RH_CMWindow_Level
import Definitions.Def_RH_BrandtTower_Tower
import Definitions.Def_RH_BrandtTower_Metric
import Definitions.Def_RH_BrandtTower_Euclid
import Theorems.Thm_RH_BrandtTower_Op_isSymmetric
import Theorems.Thm_RH_BrandtTower_Op_mapsTo_K
import Theorems.Thm_RH_BrandtTower_Op_mul
import Theorems.Thm_RH_BrandtTower_Op_one
import Theorems.Thm_RH_BrandtTower_Op_toE
import Theorems.Thm_RH_BrandtTower_cusp_norm_bound
import Theorems.Thm_RH_BrandtTower_eigen_all
import Theorems.Thm_RH_BrandtTower_ip_eq_inner
import Theorems.Thm_RH_BrandtTower_ip_self_re_eq
import Theorems.Thm_RH_BrandtTower_mem_K
import Theorems.Thm_RH_BrandtTower_mem_K_toE
import Theorems.Thm_RH_BrandtTower_toE_fromE
import Theorems.Thm_RH_exists_joint_basis
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.GroupWithZero.Action.Defs
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Module.Submodule.Defs
import Mathlib.Algebra.Module.Submodule.LinearMap
import Mathlib.Algebra.Order.Group.Unbundled.Abs
import Mathlib.Algebra.Order.Monoid.Defs
import Mathlib.Algebra.Order.Ring.Defs
import Mathlib.Algebra.Order.Ring.Unbundled.Basic
import Mathlib.Algebra.Order.Star.Basic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.Star.Basic
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.CStarAlgebra.Module.Constructions
import Mathlib.Analysis.CStarAlgebra.Module.Defs
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Complex.Order
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Subspace
import Mathlib.Analysis.InnerProductSpace.Symmetric
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.Normed.Group.Submodule
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.Normed.Lp.WithLp
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Normed.MulAction
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Complex.BigOperators
import Mathlib.Data.ENNReal.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Real.Basic
import Mathlib.Data.Real.Star
import Mathlib.Data.SetLike.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.NumberTheory.Divisors
import Mathlib.RingTheory.PicardGroup
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

-- ---- from Spectral.lean
namespace RH

noncomputable section
open scoped BigOperators
open Complex Matrix

namespace BrandtTower

variable {p : ℕ} (B : BrandtTower p)

/-- **O2.1** The joint spectral data of the cusp space, for one cusp vector `P`. -/
theorem _root_.P2MW.S_RH_BrandtTower_exists_cusp_spectral_data.solution (hH : 0 < B.H) (P : Fin B.H → ℂ) (hP : B.ip (photon B.H) P = 0) :
    ∃ (m : ℕ) (w : Fin m → ℝ) (lam : Fin m → ℕ → ℝ),
      (∀ f, 0 ≤ w f) ∧
      (∑ f, w f = (B.ip P P).re) ∧
      (∀ f, lam f 1 = 1) ∧
      (∀ f n, 0 < n → Nat.Coprime n p → |lam f n| ≤ (n.divisors.card : ℝ) * Real.sqrt n) ∧
      (∀ n, 0 < n → Nat.Coprime n p → B.ip P (B.T n *ᵥ P) = ((∑ f, w f * lam f n : ℝ) : ℂ)) := by
  classical
  -- the commuting symmetric family on the cusp space, indexed by the primes prime to the level
  let A : {ℓ : ℕ // ℓ.Prime ∧ Nat.Coprime ℓ p} → B.K →ₗ[ℂ] B.K :=
    fun ℓ => (B.Op ℓ.1).restrict (B.Op_mapsTo_K ℓ.1 ℓ.2.2)
  have hAcoe : ∀ ℓ (y : B.K), ((A ℓ y : B.K) : EuclideanSpace ℂ (Fin B.H)) = B.Op ℓ.1 y :=
    fun ℓ y => rfl
  have hAs := fun ℓ : {ℓ : ℕ // ℓ.Prime ∧ Nat.Coprime ℓ p} =>
    (B.Op_isSymmetric ℓ.1).restrict_invariant (B.Op_mapsTo_K ℓ.1 ℓ.2.2)
  have hAc : Pairwise (Function.onFun Commute A) := by
    intro ℓ ℓ' hne
    have hcop : Nat.Coprime ℓ.1 ℓ'.1 :=
      (Nat.coprime_primes ℓ.2.1 ℓ'.2.1).2 (fun h => hne (Subtype.ext h))
    show A ℓ * A ℓ' = A ℓ' * A ℓ
    refine LinearMap.ext fun y => Subtype.ext ?_
    show B.Op ℓ.1 (B.Op ℓ'.1 y) = B.Op ℓ'.1 (B.Op ℓ.1 y)
    rw [← Op_mul B hcop, ← Op_mul B hcop.symm, mul_comm]
  obtain ⟨b, hb⟩ := exists_joint_basis (V := B.K) A hAs hAc
  have hnorm : ∀ a, ‖(b a : EuclideanSpace ℂ (Fin B.H))‖ = 1 := fun a => by
    have h : ‖b a‖ = 1 := b.orthonormal.1 a
    exact h
  have hprime : ∀ a ℓ, ℓ.Prime → Nat.Coprime ℓ p →
      ∃ c : ℂ, B.Op ℓ (b a : EuclideanSpace ℂ (Fin B.H)) = c • (b a : EuclideanSpace ℂ (Fin B.H)) := by
    intro a ℓ hℓ hℓp
    obtain ⟨c, hc⟩ := hb a ⟨ℓ, hℓ, hℓp⟩
    refine ⟨c, ?_⟩
    have h := congrArg Subtype.val hc
    rw [hAcoe] at h
    simpa using h
  have hall := fun a => B.eigen_all (b a : EuclideanSpace ℂ (Fin B.H)) (hprime a)
  -- the eigenvalue, defined for all `n` as the real part of the Rayleigh quotient
  let lam : Fin (Module.finrank ℂ B.K) → ℕ → ℝ := fun a n =>
    (inner ℂ (b a : EuclideanSpace ℂ (Fin B.H)) (B.Op n (b a : EuclideanSpace ℂ (Fin B.H)))).re
  have hlam : ∀ a n, 0 < n → Nat.Coprime n p →
      B.Op n (b a : EuclideanSpace ℂ (Fin B.H)) = (lam a n : ℂ) • (b a : EuclideanSpace ℂ (Fin B.H)) := by
    intro a n hn0 hn
    obtain ⟨c, hc⟩ := hall a n hn0 hn
    set e : EuclideanSpace ℂ (Fin B.H) := (b a : EuclideanSpace ℂ (Fin B.H)) with he
    have hee : inner ℂ e e = (1 : ℂ) := by
      rw [inner_self_eq_norm_sq_to_K, hnorm a]; simp
    have h1 : inner ℂ e (B.Op n e) = c := by rw [hc, inner_smul_right, hee, mul_one]
    have h2 : inner ℂ (B.Op n e) e = (starRingEnd ℂ) c := by rw [hc, inner_smul_left, hee, mul_one]
    have h3 : inner ℂ (B.Op n e) e = inner ℂ e (B.Op n e) := (B.Op_isSymmetric n) e e
    rw [h1, h2] at h3
    have hr : (c.re : ℂ) = c := by
      have := Complex.conj_eq_iff_re.1 h3
      exact this
    show B.Op n e = ((inner ℂ e (B.Op n e)).re : ℂ) • e
    rw [h1, hr, hc]
  -- the weights
  have hPK : B.toE P ∈ B.K := (B.mem_K_toE).2 hP
  let y : B.K := ⟨B.toE P, hPK⟩
  refine ⟨Module.finrank ℂ B.K, fun a => ‖inner ℂ (b a) y‖ ^ 2, lam, fun a => sq_nonneg _, ?_, ?_, ?_, ?_⟩
  · -- Parseval
    rw [b.sum_sq_norm_inner_right y, ip_self_re_eq]
    rfl
  · intro a
    show (inner ℂ (b a : EuclideanSpace ℂ (Fin B.H)) (B.Op 1 (b a : EuclideanSpace ℂ (Fin B.H)))).re = 1
    rw [Op_one, inner_self_eq_norm_sq_to_K, hnorm a]
    simp
  · intro a n hn0 hn
    have h := hlam a n hn0 hn
    have hw : B.ip (photon B.H) (B.fromE (b a : EuclideanSpace ℂ (Fin B.H))) = 0 :=
      (B.mem_K).1 (b a).2
    have hb := B.cusp_norm_bound n hn0 hn _ hw
    have e1 : B.toE (B.T n *ᵥ B.fromE (b a : EuclideanSpace ℂ (Fin B.H))) =
        B.Op n (b a : EuclideanSpace ℂ (Fin B.H)) := by
      rfl
    rw [e1, toE_fromE, h, norm_smul, hnorm a, mul_one, Complex.norm_real, Real.norm_eq_abs] at hb
    simpa using hb
  · intro n hn0 hn
    have hz : B.Op n (B.toE P) ∈ B.K := B.Op_mapsTo_K n hn hPK
    let z : B.K := ⟨B.Op n (B.toE P), hz⟩
    have e0 : B.ip P (B.T n *ᵥ P) = inner ℂ y z := by
      rw [ip_eq_inner, ← Op_toE]; rfl
    rw [e0, ← b.sum_inner_mul_inner y z]
    push_cast
    refine Finset.sum_congr rfl fun a _ => ?_
    have hbz : inner ℂ (b a) z = (lam a n : ℂ) * inner ℂ (b a) y := by
      show inner ℂ (b a : EuclideanSpace ℂ (Fin B.H)) (B.Op n (B.toE P)) =
        (lam a n : ℂ) * inner ℂ (b a : EuclideanSpace ℂ (Fin B.H)) (B.toE P)
      rw [← (B.Op_isSymmetric n) _ _, hlam a n hn0 hn, inner_smul_left, Complex.conj_ofReal]
    have hyb : inner ℂ y (b a) = (starRingEnd ℂ) (inner ℂ (b a) y) := (inner_conj_symm (𝕜 := ℂ) y (b a)).symm
    have hsq : ((‖inner ℂ (b a) y‖ : ℝ) : ℂ) ^ 2 =
        (starRingEnd ℂ) (inner ℂ (b a) y) * inner ℂ (b a) y := by
      rw [Complex.conj_mul']
    rw [hbz, hyb, hsq]
    ring

end BrandtTower

end

end RH
