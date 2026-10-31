-- GENERATED from intake/raw/plans_2026-10-31/six/SpectralSigned.lean@3833caa (namespace RH.BrandtTower) :: RH.BrandtTower.exists_cusp_spectral_data_signed
-- (intake copy intake/raw/plans_2026-10-31/six/SpectralSigned.lean: the plan's code block verbatim; compiled at the pin as module Plans.Oct31.SpectralSigned = the
-- config preamble + the copy).
-- by skeleton subtraction (Stage 1/2 spans): the node's declaration verbatim with its proof, renamed `_root_.P2MW.S_RH_BrandtTower_exists_cusp_spectral_data_signed.solution`;
-- 8 inline helper(s) kept `private` in their source namespaces: ['ip_photon_level_mulVec', 'level_pow_photon', 'photon_eigen_full', 'Op_level_mul', 'Op_mapsTo_K_prime', 'Op_mapsTo_K_pos', 'eigen_all_full', 'Op_level_level'];
-- node dependencies imported as their Theorems/ stubs: []; bundles: [].
-- Generator: scripts/pipeline/gen.py (source_kind plan); config scripts/pipeline/units/unit15.json (gen.py --units unit15).
-- Renaming: references to node declarations -> their statement names;
-- imports = the rh-lean modules and the Mathlib modules (filtered to 0df444a) of the kept constants + tactic front doors.
-- Each source module in its own section; `#print axioms` lines dropped. Do not edit; regenerate.
import Definitions.Def_RH_BrandtTower_Euclid
import Definitions.Def_RH_BrandtTower_Metric
import Definitions.Def_RH_BrandtTower_Tower
import Theorems.Thm_RH_BrandtTower_Op_isSymmetric
import Theorems.Thm_RH_BrandtTower_Op_mapsTo_K
import Theorems.Thm_RH_BrandtTower_Op_mul
import Theorems.Thm_RH_BrandtTower_Op_one
import Theorems.Thm_RH_BrandtTower_Op_toE
import Theorems.Thm_RH_BrandtTower_T_level_pow_mul
import Theorems.Thm_RH_BrandtTower_cusp_bound_full
import Theorems.Thm_RH_BrandtTower_eigen_all
import Theorems.Thm_RH_BrandtTower_exists_level_decomp
import Theorems.Thm_RH_BrandtTower_fromE_toE
import Theorems.Thm_RH_BrandtTower_ip_eq_inner
import Theorems.Thm_RH_BrandtTower_ip_mulVec_left
import Theorems.Thm_RH_BrandtTower_ip_self_re_eq
import Theorems.Thm_RH_BrandtTower_ip_smul_left
import Theorems.Thm_RH_BrandtTower_mem_K
import Theorems.Thm_RH_BrandtTower_mem_K_toE
import Theorems.Thm_RH_BrandtTower_toE_fromE
import Theorems.Thm_RH_exists_joint_basis
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Algebra.Defs
import Mathlib.Algebra.Azumaya.Basic
import Mathlib.Algebra.Azumaya.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.CharZero.Defs
import Mathlib.Algebra.Divisibility.Basic
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.GroupWithZero.Action.Defs
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.GroupWithZero.Nat
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Module.Submodule.Defs
import Mathlib.Algebra.Module.Submodule.LinearMap
import Mathlib.Algebra.Module.Torsion.Free
import Mathlib.Algebra.NeZero
import Mathlib.Algebra.NoZeroSMulDivisors.Basic
import Mathlib.Algebra.NoZeroSMulDivisors.Defs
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
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Subspace
import Mathlib.Analysis.InnerProductSpace.Symmetric
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Group.Basic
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
import Mathlib.NumberTheory.ArithmeticFunction.Defs
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.Divisors
import Mathlib.Order.Lattice
import Mathlib.RingTheory.DedekindDomain.Basic
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.SimpleRing.Basic
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Convert
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Set
import Mathlib.Tactic.SimpRw

section

/-!
The proof of `exists_cusp_spectral_data_full` (new-physics/brandt_bridge/BrandtBridge/LevelFull.lean, its helpers copied
here verbatim), extended: `ε_f = λ_f(p)` is `±1` because `T p · T p = 1`, and `D(n) = ⟨P, T n T p P⟩ = ⟨P, T(p n) P⟩`
with `λ_f(p n) = λ_f(p) λ_f(n)` (`Op_level_mul`). Intake (not built).
-/

namespace RH

noncomputable section
open scoped BigOperators
open Complex Matrix

namespace BrandtTower

variable {p : ℕ} (B : BrandtTower p)

private theorem ip_photon_level_mulVec (w : Fin B.H → ℂ) (hw : B.ip (photon B.H) w = 0) :
    B.ip (photon B.H) (B.T p *ᵥ w) = 0 := by
  rw [← ip_mulVec_left, B.photon_level, hw]

private lemma level_pow_photon (k : ℕ) : B.T p ^ k *ᵥ photon B.H = photon B.H := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', ← Matrix.mulVec_mulVec, ih, B.photon_level]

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

private lemma Op_mapsTo_K_prime {ℓ : ℕ} (hℓ : ℓ.Prime) : Set.MapsTo (B.Op ℓ) B.K B.K := by
  by_cases h : ℓ = p
  · intro x hx
    rw [SetLike.mem_coe, mem_K] at hx ⊢
    have : B.Op ℓ x = B.toE (B.T ℓ *ᵥ B.fromE x) := rfl
    rw [this, fromE_toE, h]
    exact B.ip_photon_level_mulVec _ hx
  · exact B.Op_mapsTo_K ℓ ((Nat.coprime_primes hℓ B.level_prime).2 h)

private lemma Op_mapsTo_K_pos (n : ℕ) (hn0 : 0 < n) : Set.MapsTo (B.Op n) B.K B.K := by
  obtain ⟨c, -, -, hc⟩ := B.photon_eigen_full n hn0
  intro x hx
  rw [SetLike.mem_coe, mem_K] at hx ⊢
  have : B.Op n x = B.toE (B.T n *ᵥ B.fromE x) := rfl
  rw [this, fromE_toE, ← ip_mulVec_left, hc, ip_smul_left, hx, mul_zero]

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

/-- `Op p ∘ Op p = id` (`T p · T p = 1`). -/
private lemma Op_level_level (x : EuclideanSpace ℂ (Fin B.H)) : B.Op p (B.Op p x) = x := by
  rw [← Op_level_mul]
  have e : B.Op (p * p) x = B.toE (B.T (p * p) *ᵥ B.fromE x) := rfl
  rw [e, B.T_level_mul, B.T_level_sq, Matrix.one_mulVec, toE_fromE]

/-- **Spectral data with the Fricke sign.** -/
theorem _root_.P2MW.S_RH_BrandtTower_exists_cusp_spectral_data_signed.solution (hH : 0 < B.H) (P : Fin B.H → ℂ)
    (hP : B.ip (photon B.H) P = 0) :
    ∃ (m : ℕ) (w : Fin m → ℝ) (lam : Fin m → ℕ → ℝ) (ε : Fin m → ℝ),
      (∀ f, 0 ≤ w f) ∧
      (∑ f, w f = (B.ip P P).re) ∧
      (∀ f, lam f 1 = 1) ∧
      (∀ f n, 0 < n → |lam f n| ≤ (n.divisors.card : ℝ) * Real.sqrt n) ∧
      (∀ n, 0 < n → B.ip P (B.T n *ᵥ P) = ((∑ f, w f * lam f n : ℝ) : ℂ)) ∧
      (∀ f, ε f = 1 ∨ ε f = -1) ∧
      (∀ f, lam f p = ε f) ∧
      (∀ n, 0 < n → B.ip P (B.T n *ᵥ (B.T p *ᵥ P)) = ((∑ f, w f * ε f * lam f n : ℝ) : ℂ)) := by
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
  -- a unit vector is cancelled from `c • e = d • e`
  have hcancel : ∀ a (c d : ℂ), c • (b a : EuclideanSpace ℂ (Fin B.H)) = d • (b a : EuclideanSpace ℂ (Fin B.H)) →
      c = d := by
    intro a c d h
    have hne : (b a : EuclideanSpace ℂ (Fin B.H)) ≠ 0 := by
      intro h0; have := hnorm a; rw [h0, norm_zero] at this; exact zero_ne_one this
    exact smul_left_injective ℂ hne h
  -- the sign
  have hsign : ∀ a, lam a p = 1 ∨ lam a p = -1 := by
    intro a
    have h := B.Op_level_level (b a : EuclideanSpace ℂ (Fin B.H))
    rw [hlam a p B.level_prime.pos, map_smul, hlam a p B.level_prime.pos, smul_smul] at h
    have h' : ((lam a p : ℂ) * (lam a p : ℂ)) = 1 := hcancel a _ _ (by rw [h, one_smul])
    have hr : lam a p * lam a p = 1 := by exact_mod_cast h'
    have : (lam a p - 1) * (lam a p + 1) = 0 := by ring_nf; linarith
    rcases mul_eq_zero.1 this with h1 | h1
    · left; linarith
    · right; linarith
  -- multiplicativity at the level
  have hmul : ∀ a n, 0 < n → lam a (p * n) = lam a p * lam a n := by
    intro a n hn0
    have h := B.Op_level_mul n (b a : EuclideanSpace ℂ (Fin B.H))
    rw [hlam a (p * n) (Nat.mul_pos B.level_prime.pos hn0), hlam a n hn0, map_smul,
      hlam a p B.level_prime.pos, smul_smul] at h
    have h2 : ((lam a (p * n) : ℝ) : ℂ) = ((lam a p * lam a n : ℝ) : ℂ) := by
      rw [hcancel a _ _ h]; push_cast; ring
    exact_mod_cast h2
  have hPK : B.toE P ∈ B.K := (B.mem_K_toE).2 hP
  let y : B.K := ⟨B.toE P, hPK⟩
  have hexp : ∀ n, 0 < n → B.ip P (B.T n *ᵥ P)
      = ((∑ a, ‖inner ℂ (b a) y‖ ^ 2 * lam a n : ℝ) : ℂ) := by
    intro n hn0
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
  refine ⟨Module.finrank ℂ B.K, fun a => ‖inner ℂ (b a) y‖ ^ 2, lam, fun a => lam a p,
    fun a => sq_nonneg _, ?_, ?_, ?_, hexp, hsign, fun a => rfl, ?_⟩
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
    have hTT : B.T n *ᵥ (B.T p *ᵥ P) = B.T (p * n) *ᵥ P := by
      rw [Matrix.mulVec_mulVec, ← B.T_level_comm, ← B.T_level_mul]
    rw [hTT, hexp (p * n) (Nat.mul_pos B.level_prime.pos hn0)]
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hmul a n hn0]; ring

end BrandtTower

end

end RH

end
