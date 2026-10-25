import BrandtBridge.BrandtTower
import BrandtBridge.Level
import Mathlib.Analysis.InnerProductSpace.JointEigenspace

/-!
# Work package O2: the spectral form of a Brandt tower (statements fixed; proofs to fill)

The Bridge's level data (`CMWindow.Level`: weights `w_f ≥ 0`, eigenvalues `λ_f(n)`, Deligne) is the spectral form of a
`BrandtTower` on the cusp space. The commuting self-adjoint family `T n` (n coprime to `p`) has a joint orthonormal
eigenbasis of the cusp space (Mathlib: `Mathlib/Analysis/InnerProductSpace/JointEigenspace.lean`,
`LinearMap.IsSymmetric.directSum_isInternal_of_pairwise_commute`, `iSup_iInf_eq_top_of_commute`); the eigenvalues are
real and bounded by `d(n)√n` (`BrandtTower.cusp_norm_bound` on an eigenvector); the pairing of any cusp vector `P` is
`Σ_f |⟪f, P⟫|² λ_f(n)`. The transport of the Eichler metric to a Euclidean space is already in `BrandtTower`
(`toE`, `Op`, `Op_isSymmetric`, `Op_mapsTo_K`).

Items (LIVE_PROOF §7.10, O2.1–O2.2):
* `exists_cusp_spectral_data`: weights, eigenvalues, Deligne, and the spectral expansion of the pairing.
* `exists_level`: packaging as a `CMWindow.Level` when the cusp mass is `6`.
-/

namespace BrandtBridge

noncomputable section
open scoped BigOperators
open Complex Matrix

open Module in
/-- **Joint orthonormal eigenbasis** of a commuting family of symmetric operators on a finite-dimensional complex
inner product space, for an arbitrary index type of operators. (Mathlib's
`directSum_isInternal_of_pairwise_commute` indexes by all of `I → ℂ`, which is not a `Fintype`; the joint eigenspaces
that are nonzero are finitely many, `iSupIndep.fintypeNeBotOfFiniteDimensional`, and the subordinate basis is built
on those.) -/
theorem exists_joint_basis {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [FiniteDimensional ℂ V] {I : Type*} (T : I → V →ₗ[ℂ] V) (hs : ∀ i, (T i).IsSymmetric)
    (hc : Pairwise (Function.onFun Commute T)) :
    ∃ b : OrthonormalBasis (Fin (finrank ℂ V)) ℂ V, ∀ a i, ∃ c : ℂ, T i (b a) = c • b a := by
  classical
  set W : (I → ℂ) → Submodule ℂ V := fun α => ⨅ j, Module.End.eigenspace (T j) (α j) with hW
  have hint := LinearMap.IsSymmetric.directSum_isInternal_of_pairwise_commute hs hc
  have hV' := LinearMap.IsSymmetric.orthogonalFamily_iInf_eigenspaces hs
  have hint' : DirectSum.IsInternal (fun α : {α : I → ℂ // W α ≠ ⊥} => W α) :=
    DirectSum.isInternal_ne_bot_iff.mpr hint
  have hV'' : OrthogonalFamily ℂ (fun α : {α : I → ℂ // W α ≠ ⊥} => W α)
      (fun α => (W α).subtypeₗᵢ) := hV'.comp Subtype.val_injective
  have : Fintype {α : I → ℂ // W α ≠ ⊥} := hV'.independent.fintypeNeBotOfFiniteDimensional
  refine ⟨hint'.subordinateOrthonormalBasis rfl hV'', fun a i => ?_⟩
  have h1 := hint'.subordinateOrthonormalBasis_subordinate rfl a hV''
  have h := (Submodule.mem_iInf _).1 h1 i
  rw [Module.End.mem_eigenspace_iff] at h
  exact ⟨_, h⟩

namespace Bridge.BrandtTower

variable {p : ℕ} (B : BrandtTower p)

lemma Op_one (x : EuclideanSpace ℂ (Fin B.H)) : B.Op 1 x = x := by
  simp [Op, B.T_one, toE_fromE]

lemma Op_mul {m n : ℕ} (h : Nat.Coprime m n) (x : EuclideanSpace ℂ (Fin B.H)) :
    B.Op (m * n) x = B.Op m (B.Op n x) := by
  have e : B.Op n x = B.toE (B.T n *ᵥ B.fromE x) := rfl
  have e2 : B.Op (m * n) x = B.toE (B.T (m * n) *ᵥ B.fromE x) := rfl
  rw [e, Op_toE, e2, B.T_mul m n h, Matrix.mulVec_mulVec]

lemma Op_rec {ℓ : ℕ} (k : ℕ) (hℓ : ℓ.Prime) (hℓp : Nat.Coprime ℓ p) (x : EuclideanSpace ℂ (Fin B.H)) :
    B.Op (ℓ ^ (k + 2)) x = B.Op ℓ (B.Op (ℓ ^ (k + 1)) x) - ((ℓ : ℝ) : ℂ) • B.Op (ℓ ^ k) x := by
  have e : B.Op (ℓ ^ (k + 1)) x = B.toE (B.T (ℓ ^ (k + 1)) *ᵥ B.fromE x) := rfl
  have e2 : B.Op (ℓ ^ (k + 2)) x = B.toE (B.T (ℓ ^ (k + 2)) *ᵥ B.fromE x) := rfl
  have e3 : B.Op (ℓ ^ k) x = B.toE (B.T (ℓ ^ k) *ᵥ B.fromE x) := rfl
  rw [e, Op_toE, e2, e3, B.T_rec ℓ k hℓ hℓp, Matrix.sub_mulVec, Matrix.mulVec_mulVec,
    Matrix.smul_mulVec, map_sub, map_smul]

/-- A joint eigenvector of the `T ℓ` at the primes `ℓ` prime to the level is an eigenvector of every `T n`,
`n ≥ 1` prime to the level (`T_mul` and the recursion `T_rec`). -/
lemma eigen_all (x : EuclideanSpace ℂ (Fin B.H))
    (hx : ∀ ℓ, ℓ.Prime → Nat.Coprime ℓ p → ∃ c : ℂ, B.Op ℓ x = c • x) :
    ∀ n, 0 < n → Nat.Coprime n p → ∃ c : ℂ, B.Op n x = c • x := by
  have hpow : ∀ ℓ, ℓ.Prime → Nat.Coprime ℓ p → ∀ k, (∃ c : ℂ, B.Op (ℓ ^ k) x = c • x) ∧
      (∃ c : ℂ, B.Op (ℓ ^ (k + 1)) x = c • x) := by
    intro ℓ hℓ hℓp k
    induction k with
    | zero =>
      refine ⟨⟨1, by simp [Op_one]⟩, ?_⟩
      simpa using hx ℓ hℓ hℓp
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      obtain ⟨c0, h0⟩ := ih.1
      obtain ⟨c1, h1⟩ := ih.2
      obtain ⟨c, hc⟩ := hx ℓ hℓ hℓp
      refine ⟨c * c1 - ((ℓ : ℝ) : ℂ) * c0, ?_⟩
      rw [Op_rec B k hℓ hℓp, h1, h0, map_smul, hc]
      simp only [smul_smul, sub_smul]
      rw [mul_comm c1 c]
  intro n hn0 hn
  induction n using Nat.recOnPosPrimePosCoprime with
  | prime_pow ℓ k hℓ hk =>
    have hℓp : Nat.Coprime ℓ p := Nat.Coprime.coprime_dvd_left (dvd_pow_self ℓ hk.ne') hn
    exact (hpow ℓ hℓ hℓp k).1
  | zero => exact absurd hn0 (lt_irrefl 0)
  | one => exact ⟨1, by simp [Op_one]⟩
  | coprime a b ha hb hab iha ihb =>
    have hap : Nat.Coprime a p := Nat.Coprime.coprime_mul_right hn
    have hbp : Nat.Coprime b p := Nat.Coprime.coprime_mul_left hn
    obtain ⟨ca, hca⟩ := iha (by omega) hap
    obtain ⟨cb, hcb⟩ := ihb (by omega) hbp
    refine ⟨ca * cb, ?_⟩
    rw [Op_mul B hab, hcb, map_smul, hca, smul_smul, mul_comm]

end Bridge.BrandtTower

namespace Bridge.BrandtTower

variable {p : ℕ} (B : BrandtTower p)

/-- **O2.1** The joint spectral data of the cusp space, for one cusp vector `P`. -/
theorem exists_cusp_spectral_data (hH : 0 < B.H) (P : Fin B.H → ℂ) (hP : B.ip (photon B.H) P = 0) :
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

/-- **O2.2** A `CMWindow.Level` whose coefficients are the pairings of `P`, when the cusp mass is `6`. The eigenvalues at
indices not coprime to `p` (and at `0`) may be set to anything satisfying `Level.deligne`, e.g. `0`. -/
theorem exists_level (hH : 0 < B.H) (P : Fin B.H → ℂ) (hP : B.ip (photon B.H) P = 0)
    (hmass : (B.ip P P).re = 6) :
    ∃ L : Bridge.CMWindow.Level, ∀ n, 0 < n → Nat.Coprime n p → L.coeff n = B.ip P (B.T n *ᵥ P) := by
  classical
  obtain ⟨m, w, lam, hw0, hsum, hl1, hdel, hpair⟩ := B.exists_cusp_spectral_data hH P hP
  let lam' : Fin m → ℕ → ℝ := fun f n => if 0 < n ∧ Nat.Coprime n p then lam f n else 0
  refine ⟨{ ι := Fin m
            w := w
            w_nonneg := hw0
            mass := by rw [hsum, hmass]
            lam := lam'
            lam_one := fun f => by
              have h1 : 0 < 1 ∧ Nat.Coprime 1 p := ⟨Nat.one_pos, Nat.coprime_one_left p⟩
              simp only [lam', if_pos h1]
              exact hl1 f
            deligne := fun f n => by
              by_cases h : 0 < n ∧ Nat.Coprime n p
              · simp only [lam', if_pos h]
                exact hdel f n h.1 h.2
              · simp only [lam', if_neg h, abs_zero]
                positivity }, ?_⟩
  intro n hn0 hn
  have h : 0 < n ∧ Nat.Coprime n p := ⟨hn0, hn⟩
  rw [hpair n hn0 hn]
  show ∑ f, ((w f : ℝ) : ℂ) * ((lam' f n : ℝ) : ℂ) = _
  simp only [lam', if_pos h]
  push_cast
  rfl

end Bridge.BrandtTower

end

end BrandtBridge

#print axioms BrandtBridge.exists_joint_basis
#print axioms BrandtBridge.Bridge.BrandtTower.eigen_all
#print axioms BrandtBridge.Bridge.BrandtTower.exists_cusp_spectral_data
#print axioms BrandtBridge.Bridge.BrandtTower.exists_level
#print axioms BrandtBridge.Bridge.BrandtTower.Op_one
#print axioms BrandtBridge.Bridge.BrandtTower.Op_mul
#print axioms BrandtBridge.Bridge.BrandtTower.Op_rec
