-- GENERATED from new-physics/brandt_bridge/BrandtBridge/LevelFull.lean @ 677706748 :: BrandtBridge.Bridge.BrandtTower.exists_cusp_spectral_data_full
-- by skeleton subtraction (Stage 1/2 spans): the node's declaration verbatim with its proof, renamed `solution`, plus its
-- inline helpers ['Op_isSymmetric', 'Op_level_mul', 'Op_mapsTo_K', 'Op_mapsTo_K_pos', 'Op_mapsTo_K_prime', 'Op_mul', 'Op_one', 'Op_toE', 'T_level_pow_mul', 'eigen_all_full', 'exists_level_decomp', 'fromE_apply', 'fromE_toE', 'ip_def', 'ip_photon_level_mulVec', 'ip_photon_mulVec', 'ip_photon_mulVec_cusp', 'ip_self_re_eq', 'ip_smul_left', 'level_pow_photon', 'mem_K', 'mem_K_toE', 'photon_eigen_full', 'sq_pos', 'toE_apply', 'toE_fromE'] (each module's skeleton kept: namespaces, variables, opens),
-- declared `private` in their real namespaces (so dot notation finds them and files cannot clash); the node is `_root_.P2MW.S_RH_BrandtTower_exists_cusp_spectral_data_full.solution`;
-- node dependencies imported as their Theorems/ stubs: ['RH_BrandtTower_cusp_bound_full', 'RH_BrandtTower_eigen_all', 'RH_BrandtTower_ip_eq_inner', 'RH_BrandtTower_ip_mulVec_left', 'RH_exists_joint_basis'].
-- `import Mathlib` -> the Mathlib modules of the kept constants (translated to 0df444a) + tactic front doors. Do not edit; regenerate.
import Definitions.Def_RH_CMWindow_Level
import Definitions.Def_RH_BrandtTower_Tower
import Definitions.Def_RH_BrandtTower_Metric
import Definitions.Def_RH_BrandtTower_Euclid
import Theorems.Thm_RH_BrandtTower_cusp_bound_full
import Theorems.Thm_RH_BrandtTower_eigen_all
import Theorems.Thm_RH_BrandtTower_ip_eq_inner
import Theorems.Thm_RH_BrandtTower_ip_mulVec_left
import Theorems.Thm_RH_exists_joint_basis
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Algebra.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.CharZero.Defs
import Mathlib.Algebra.Divisibility.Basic
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.GroupWithZero.Action.Defs
import Mathlib.Algebra.GroupWithZero.Basic
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.GroupWithZero.Nat
import Mathlib.Algebra.GroupWithZero.NeZero
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Module.Submodule.Defs
import Mathlib.Algebra.Module.Submodule.LinearMap
import Mathlib.Algebra.NeZero
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Algebra.Order.Group.Nat
import Mathlib.Algebra.Order.Group.Unbundled.Abs
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Algebra.Order.GroupWithZero.Canonical
import Mathlib.Algebra.Order.Monoid.Defs
import Mathlib.Algebra.Order.Ring.Defs
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Algebra.Order.Ring.Unbundled.Basic
import Mathlib.Algebra.Order.Star.Basic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.Order.ZeroLEOne
import Mathlib.Algebra.Star.Basic
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.CStarAlgebra.Module.Constructions
import Mathlib.Analysis.CStarAlgebra.Module.Defs
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Complex.Order
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.InnerProductSpace.Orthogonal
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Subspace
import Mathlib.Analysis.InnerProductSpace.Symmetric
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Group.Submodule
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.Normed.Lp.WithLp
import Mathlib.Analysis.Normed.Module.Basic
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
import Mathlib.NumberTheory.Divisors
import Mathlib.RingTheory.PicardGroup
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

end BrandtTower

end

end RH


-- ---- from Spectral.lean
namespace RH

noncomputable section
open scoped BigOperators
open Complex Matrix

namespace BrandtTower

variable {p : ℕ} (B : BrandtTower p)

private lemma Op_one (x : EuclideanSpace ℂ (Fin B.H)) : B.Op 1 x = x := by
  simp [Op, B.T_one, toE_fromE]

private lemma Op_mul {m n : ℕ} (h : Nat.Coprime m n) (x : EuclideanSpace ℂ (Fin B.H)) :
    B.Op (m * n) x = B.Op m (B.Op n x) := by
  have e : B.Op n x = B.toE (B.T n *ᵥ B.fromE x) := rfl
  have e2 : B.Op (m * n) x = B.toE (B.T (m * n) *ᵥ B.fromE x) := rfl
  rw [e, Op_toE, e2, B.T_mul m n h, Matrix.mulVec_mulVec]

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

/-- The level involution preserves the cusp space. -/
private theorem ip_photon_level_mulVec (w : Fin B.H → ℂ) (hw : B.ip (photon B.H) w = 0) :
    B.ip (photon B.H) (B.T p *ᵥ w) = 0 := by
  rw [← ip_mulVec_left, B.photon_level, hw]

private lemma T_level_pow_mul (k m : ℕ) : B.T (p ^ k * m) = B.T p ^ k * B.T m := by
  induction k with
  | zero => simp
  | succ k ih =>
    have : p ^ (k + 1) * m = p * (p ^ k * m) := by ring
    rw [this, B.T_level_mul, ih, pow_succ', mul_assoc]

private lemma level_pow_photon (k : ℕ) : B.T p ^ k *ᵥ photon B.H = photon B.H := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', ← Matrix.mulVec_mulVec, ih, B.photon_level]

private lemma exists_level_decomp (hp : p.Prime) (n : ℕ) (hn0 : 0 < n) :
    ∃ k m, 0 < m ∧ Nat.Coprime m p ∧ n = p ^ k * m := by
  obtain ⟨k, m, hm, h⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn0.ne' p hp.ne_one
  refine ⟨k, m, ?_, ((Nat.Prime.coprime_iff_not_dvd hp).2 hm).symm, h⟩
  rcases Nat.eq_zero_or_pos m with rfl | h'
  · simp at h; omega
  · exact h'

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

private lemma Op_level_mul (m : ℕ) (x : EuclideanSpace ℂ (Fin B.H)) :
    B.Op (p * m) x = B.Op p (B.Op m x) := by
  have e : B.Op m x = B.toE (B.T m *ᵥ B.fromE x) := rfl
  have e2 : B.Op (p * m) x = B.toE (B.T (p * m) *ᵥ B.fromE x) := rfl
  rw [e, Op_toE, e2, B.T_level_mul, Matrix.mulVec_mulVec]

/-- Every `Op ℓ`, `ℓ` prime (prime to the level, or the level itself), preserves the cusp space. -/
private lemma Op_mapsTo_K_prime {ℓ : ℕ} (hℓ : ℓ.Prime) : Set.MapsTo (B.Op ℓ) B.K B.K := by
  by_cases h : ℓ = p
  · intro x hx
    rw [SetLike.mem_coe, mem_K] at hx ⊢
    have : B.Op ℓ x = B.toE (B.T ℓ *ᵥ B.fromE x) := rfl
    rw [this, fromE_toE, h]
    exact B.ip_photon_level_mulVec _ hx
  · exact B.Op_mapsTo_K ℓ ((Nat.coprime_primes hℓ B.level_prime).2 h)

/-- The cusp space is invariant under every `T n`, `n ≥ 1` (the photon is an eigenvector, `photon_eigen_full`). -/
private lemma Op_mapsTo_K_pos (n : ℕ) (hn0 : 0 < n) : Set.MapsTo (B.Op n) B.K B.K := by
  obtain ⟨c, -, -, hc⟩ := B.photon_eigen_full n hn0
  intro x hx
  rw [SetLike.mem_coe, mem_K] at hx ⊢
  have : B.Op n x = B.toE (B.T n *ᵥ B.fromE x) := rfl
  rw [this, fromE_toE, ← ip_mulVec_left, hc, ip_smul_left, hx, mul_zero]

/-- A joint eigenvector of the `Op ℓ` at **all** primes `ℓ` (those prime to the level and the level `p` itself) is an
eigenvector of every `Op n`, `n ≥ 1` (`n = p^k m`: `Op_level_mul` and `eigen_all` for the `p`-free part). -/
private lemma eigen_all_full (x : EuclideanSpace ℂ (Fin B.H))
    (hx : ∀ ℓ, ℓ.Prime → ∃ c : ℂ, B.Op ℓ x = c • x) :
    ∀ n, 0 < n → ∃ c : ℂ, B.Op n x = c • x := by
  intro n hn0
  obtain ⟨k, m, hm0, hmp, rfl⟩ := exists_level_decomp B.level_prime n hn0
  have hm : ∃ c : ℂ, B.Op m x = c • x :=
    B.eigen_all x (fun ℓ hℓ hℓp => hx ℓ hℓ) m hm0 hmp
  obtain ⟨cp, hcp⟩ := hx p B.level_prime
  induction k with
  | zero => simpa using hm
  | succ k ih =>
    obtain ⟨c0, h0⟩ := ih (Nat.mul_pos (pow_pos B.level_prime.pos k) hm0)
    refine ⟨cp * c0, ?_⟩
    have : p ^ (k + 1) * m = p * (p ^ k * m) := by ring
    rw [this, Op_level_mul, h0, map_smul, hcp, smul_smul, mul_comm]

/-- **O0.8, spectral form.** As `exists_cusp_spectral_data`, but with the commuting family indexed by **all primes**
(the primes prime to the level, together with the level `p` itself; this is `{ℓ // ℓ.Prime ∧ Coprime ℓ p} ⊕ Unit`
re-indexed), the Deligne bound from `cusp_bound_full`, and the expansion valid at every `n ≥ 1`. -/
theorem _root_.P2MW.S_RH_BrandtTower_exists_cusp_spectral_data_full.solution (hH : 0 < B.H) (P : Fin B.H → ℂ)
    (hP : B.ip (photon B.H) P = 0) :
    ∃ (m : ℕ) (w : Fin m → ℝ) (lam : Fin m → ℕ → ℝ),
      (∀ f, 0 ≤ w f) ∧
      (∑ f, w f = (B.ip P P).re) ∧
      (∀ f, lam f 1 = 1) ∧
      (∀ f n, 0 < n → |lam f n| ≤ (n.divisors.card : ℝ) * Real.sqrt n) ∧
      (∀ n, 0 < n → B.ip P (B.T n *ᵥ P) = ((∑ f, w f * lam f n : ℝ) : ℂ)) := by
  classical
  let A : {ℓ : ℕ // ℓ.Prime} → B.K →ₗ[ℂ] B.K :=
    fun ℓ => (B.Op ℓ.1).restrict (B.Op_mapsTo_K_prime ℓ.2)
  have hAcoe : ∀ ℓ (y : B.K), ((A ℓ y : B.K) : EuclideanSpace ℂ (Fin B.H)) = B.Op ℓ.1 y :=
    fun ℓ y => rfl
  have hAs := fun ℓ : {ℓ : ℕ // ℓ.Prime} =>
    (B.Op_isSymmetric ℓ.1).restrict_invariant (B.Op_mapsTo_K_prime ℓ.2)
  have hAc : Pairwise (Function.onFun Commute A) := by
    intro ℓ ℓ' hne
    have hcop : Nat.Coprime ℓ.1 ℓ'.1 :=
      (Nat.coprime_primes ℓ.2 ℓ'.2).2 (fun h => hne (Subtype.ext h))
    show A ℓ * A ℓ' = A ℓ' * A ℓ
    refine LinearMap.ext fun y => Subtype.ext ?_
    show B.Op ℓ.1 (B.Op ℓ'.1 y) = B.Op ℓ'.1 (B.Op ℓ.1 y)
    rw [← Op_mul B hcop, ← Op_mul B hcop.symm, mul_comm]
  obtain ⟨b, hb⟩ := exists_joint_basis (V := B.K) A hAs hAc
  have hnorm : ∀ a, ‖(b a : EuclideanSpace ℂ (Fin B.H))‖ = 1 := fun a => by
    have h : ‖b a‖ = 1 := b.orthonormal.1 a
    exact h
  have hprime : ∀ a ℓ, ℓ.Prime →
      ∃ c : ℂ, B.Op ℓ (b a : EuclideanSpace ℂ (Fin B.H)) = c • (b a : EuclideanSpace ℂ (Fin B.H)) := by
    intro a ℓ hℓ
    obtain ⟨c, hc⟩ := hb a ⟨ℓ, hℓ⟩
    refine ⟨c, ?_⟩
    have h := congrArg Subtype.val hc
    rw [hAcoe] at h
    simpa using h
  have hall := fun a => B.eigen_all_full (b a : EuclideanSpace ℂ (Fin B.H)) (hprime a)
  let lam : Fin (Module.finrank ℂ B.K) → ℕ → ℝ := fun a n =>
    (inner ℂ (b a : EuclideanSpace ℂ (Fin B.H)) (B.Op n (b a : EuclideanSpace ℂ (Fin B.H)))).re
  have hlam : ∀ a n, 0 < n →
      B.Op n (b a : EuclideanSpace ℂ (Fin B.H)) = (lam a n : ℂ) • (b a : EuclideanSpace ℂ (Fin B.H)) := by
    intro a n hn0
    obtain ⟨c, hc⟩ := hall a n hn0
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
  have hPK : B.toE P ∈ B.K := (B.mem_K_toE).2 hP
  let y : B.K := ⟨B.toE P, hPK⟩
  refine ⟨Module.finrank ℂ B.K, fun a => ‖inner ℂ (b a) y‖ ^ 2, lam, fun a => sq_nonneg _, ?_, ?_, ?_, ?_⟩
  · rw [b.sum_sq_norm_inner_right y, ip_self_re_eq]
    rfl
  · intro a
    show (inner ℂ (b a : EuclideanSpace ℂ (Fin B.H)) (B.Op 1 (b a : EuclideanSpace ℂ (Fin B.H)))).re = 1
    rw [Op_one, inner_self_eq_norm_sq_to_K, hnorm a]
    simp
  · intro a n hn0
    have hw : B.ip (photon B.H) (B.fromE (b a : EuclideanSpace ℂ (Fin B.H))) = 0 :=
      (B.mem_K).1 (b a).2
    have h := B.cusp_bound_full n hn0 _ hw
    have e1 : B.ip (B.fromE (b a : EuclideanSpace ℂ (Fin B.H)))
        (B.T n *ᵥ B.fromE (b a : EuclideanSpace ℂ (Fin B.H))) =
        inner ℂ (b a : EuclideanSpace ℂ (Fin B.H)) (B.Op n (b a : EuclideanSpace ℂ (Fin B.H))) := by
      rw [ip_eq_inner, toE_fromE]; rfl
    have e2 : (B.ip (B.fromE (b a : EuclideanSpace ℂ (Fin B.H)))
        (B.fromE (b a : EuclideanSpace ℂ (Fin B.H)))).re = 1 := by
      rw [ip_self_re_eq, toE_fromE, hnorm a]; simp
    rw [e1, e2, mul_one] at h
    exact (abs_re_le_norm _).trans h
  · intro n hn0
    have hz : B.Op n (B.toE P) ∈ B.K := B.Op_mapsTo_K_pos n hn0 hPK
    let z : B.K := ⟨B.Op n (B.toE P), hz⟩
    have e0 : B.ip P (B.T n *ᵥ P) = inner ℂ y z := by
      rw [ip_eq_inner, ← Op_toE]; rfl
    rw [e0, ← b.sum_inner_mul_inner y z]
    push_cast
    refine Finset.sum_congr rfl fun a _ => ?_
    have hbz : inner ℂ (b a) z = (lam a n : ℂ) * inner ℂ (b a) y := by
      show inner ℂ (b a : EuclideanSpace ℂ (Fin B.H)) (B.Op n (B.toE P)) =
        (lam a n : ℂ) * inner ℂ (b a : EuclideanSpace ℂ (Fin B.H)) (B.toE P)
      rw [← (B.Op_isSymmetric n) _ _, hlam a n hn0, inner_smul_left, Complex.conj_ofReal]
    have hyb : inner ℂ y (b a) = (starRingEnd ℂ) (inner ℂ (b a) y) :=
      (inner_conj_symm (𝕜 := ℂ) y (b a)).symm
    have hsq : ((‖inner ℂ (b a) y‖ : ℝ) : ℂ) ^ 2 =
        (starRingEnd ℂ) (inner ℂ (b a) y) * inner ℂ (b a) y := by
      rw [Complex.conj_mul']
    rw [hbz, hyb, hsq]
    ring

end BrandtTower

end

end RH
