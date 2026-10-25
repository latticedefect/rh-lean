import BrandtBridge.Spectral

/-!
# Work package O0.5–O0.8: the level operator, and the tower at every index (statements fixed; proofs to fill)

With the level fields (`level_prime`, `T_level_sq`, `T_level_comm`, `T_level_mul`, `photon_level`, Tom 2026-10-24) the
tower is determined at every `n ≥ 1`: `T n = T p ^ k · T m` for `n = p^k m`, `(m, p) = 1`. The level involution is
self-adjoint (Eichler) and squares to `1`, so it preserves the Eichler norm; hence Deligne's bound extends from the
`p`-free part to every index, the photon eigenvalue at `n` is `σ₁` of the `p`-free part (at most `σ₁(n)`), and the
spectral form of `Spectral.lean` extends to all `n ≥ 1` with the family `{T ℓ : ℓ prime, (ℓ, p) = 1} ∪ {T p}`
(all commuting: `T_mul`, `T_level_comm`).

Items (LIVE_PROOF §7.10):
* O0.5 `ip_level_self`: `⟪T p w, T p w⟫ = ⟪w, w⟫`.
* O0.6 `cusp_bound_full`: `‖⟪w, T n w⟫‖ ≤ d(n)√n ⟪w, w⟫` on the cusp space for every `n ≥ 1`.
* O0.7 `photon_eigen_full`, `pairing_bound_full`: the photon is an eigenvector of every `T n` with eigenvalue in
  `[0, σ₁(n)]`; the pairing bound at every `n ≥ 1`.
* O0.8 `exists_level_full`: a `CMWindow.Level` from a cusp vector of mass `6` whose coefficients are the pairings at
  every `n ≥ 1`, and `0` at `n = 0`.
-/

namespace BrandtBridge

noncomputable section
open scoped BigOperators
open Complex Matrix

namespace Bridge.BrandtTower

variable {p : ℕ} (B : BrandtTower p)

/-- **O0.5** The level involution preserves the Eichler norm. -/
theorem ip_level_self (w : Fin B.H → ℂ) : B.ip (B.T p *ᵥ w) (B.T p *ᵥ w) = B.ip w w := by
  rw [ip_mulVec_left, Matrix.mulVec_mulVec, B.T_level_sq, Matrix.one_mulVec]

/-- The level involution preserves the cusp space. -/
theorem ip_photon_level_mulVec (w : Fin B.H → ℂ) (hw : B.ip (photon B.H) w = 0) :
    B.ip (photon B.H) (B.T p *ᵥ w) = 0 := by
  rw [← ip_mulVec_left, B.photon_level, hw]

lemma T_level_pow_mul (k m : ℕ) : B.T (p ^ k * m) = B.T p ^ k * B.T m := by
  induction k with
  | zero => simp
  | succ k ih =>
    have : p ^ (k + 1) * m = p * (p ^ k * m) := by ring
    rw [this, B.T_level_mul, ih, pow_succ', mul_assoc]

lemma ip_level_pow_self (k : ℕ) (z : Fin B.H → ℂ) :
    B.ip (B.T p ^ k *ᵥ z) (B.T p ^ k *ᵥ z) = B.ip z z := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', ← Matrix.mulVec_mulVec, ip_level_self, ih]

lemma level_pow_photon (k : ℕ) : B.T p ^ k *ᵥ photon B.H = photon B.H := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', ← Matrix.mulVec_mulVec, ih, B.photon_level]

lemma exists_level_decomp (hp : p.Prime) (n : ℕ) (hn0 : 0 < n) :
    ∃ k m, 0 < m ∧ Nat.Coprime m p ∧ n = p ^ k * m := by
  obtain ⟨k, m, hm, h⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn0.ne' p hp.ne_one
  refine ⟨k, m, ?_, ((Nat.Prime.coprime_iff_not_dvd hp).2 hm).symm, h⟩
  rcases Nat.eq_zero_or_pos m with rfl | h'
  · simp at h; omega
  · exact h'

/-- **O0.6** Deligne at every index `n ≥ 1` on the cusp space. -/
theorem cusp_bound_full (n : ℕ) (hn0 : 0 < n) (w : Fin B.H → ℂ) (hw : B.ip (photon B.H) w = 0) :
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

/-- **O0.7a** The photon is an eigenvector of every `T n`, `n ≥ 1`, with a real eigenvalue in `[0, σ₁(n)]`
(`σ₁` of the `p`-free part of `n`). -/
theorem photon_eigen_full (n : ℕ) (hn0 : 0 < n) :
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

/-- The exact split with an arbitrary real photon eigenvalue `c` in place of `σ₁(n)`. -/
theorem ip_mulVec_split_of_eigen (hH : 0 < B.H) (n : ℕ) (c : ℝ)
    (hc : B.T n *ᵥ photon B.H = ((c : ℝ) : ℂ) • photon B.H) (v : Fin B.H → ℂ) :
    B.ip v (B.T n *ᵥ v) =
      ((c * ‖B.ip (photon B.H) v‖ ^ 2 / B.mass : ℝ) : ℂ) +
        B.ip (B.cusp v) (B.T n *ᵥ B.cusp v) := by
  have hm : (B.mass : ℂ) ≠ 0 := by exact_mod_cast (B.mass_pos hH).ne'
  have hPT : ∀ u : Fin B.H → ℂ, B.ip (photon B.H) (B.T n *ᵥ u) = (c : ℂ) * B.ip (photon B.H) u := by
    intro u
    rw [← ip_mulVec_left, hc, ip_smul_left, Complex.conj_ofReal]
  have hTP : ∀ u : Fin B.H → ℂ, B.ip u (B.T n *ᵥ photon B.H) = (c : ℂ) * B.ip u (photon B.H) := by
    intro u
    rw [hc, ip_smul_right]
  set a := B.photonCoeff v with ha
  set c' := B.cusp v with hc'
  have hv : v = c' + a • photon B.H := B.cusp_add_photon v
  have hTv : B.T n *ᵥ v = B.T n *ᵥ c' + a • (B.T n *ᵥ photon B.H) := by
    rw [hv, Matrix.mulVec_add, Matrix.mulVec_smul]
  have h1 : B.ip c' (photon B.H) = 0 := B.ip_cusp_photon hH v
  have h2 : B.ip (photon B.H) c' = 0 := B.ip_photon_cusp hH v
  calc B.ip v (B.T n *ᵥ v)
      = B.ip (c' + a • photon B.H) (B.T n *ᵥ c' + a • (B.T n *ᵥ photon B.H)) := by rw [← hTv, ← hv]
    _ = B.ip c' (B.T n *ᵥ c') + a * B.ip c' (B.T n *ᵥ photon B.H)
          + (starRingEnd ℂ) a * B.ip (photon B.H) (B.T n *ᵥ c')
          + (starRingEnd ℂ) a * (a * B.ip (photon B.H) (B.T n *ᵥ photon B.H)) := by
        simp only [ip_add_left, ip_add_right, ip_smul_left, ip_smul_right]
        ring
    _ = B.ip c' (B.T n *ᵥ c') + (starRingEnd ℂ) a * a * (c : ℂ) * (B.mass : ℂ) := by
        rw [hTP, hPT, hPT, h1, h2, ip_photon_photon]
        ring
    _ = ((c * ‖B.ip (photon B.H) v‖ ^ 2 / B.mass : ℝ) : ℂ) + B.ip c' (B.T n *ᵥ c') := by
        have : (starRingEnd ℂ) a * a = ((‖B.ip (photon B.H) v‖ ^ 2 / B.mass ^ 2 : ℝ) : ℂ) := by
          rw [ha, photonCoeff, Complex.conj_mul']
          push_cast
          rw [Complex.norm_div, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos (B.mass_pos hH)]
          push_cast
          ring
        rw [this]
        push_cast
        field_simp
        ring

/-- **O0.7b** The pairing bound at every `n ≥ 1`: photon term at most `σ₁(n)‖⟪𝟙, v⟫‖²/mass`, plus `d(n)√n` × cusp mass. -/
theorem pairing_bound_full (hH : 0 < B.H) (n : ℕ) (hn0 : 0 < n) (v : Fin B.H → ℂ) :
    ‖B.ip v (B.T n *ᵥ v)‖ ≤
      sigma n * ‖B.ip (photon B.H) v‖ ^ 2 / B.mass
        + (n.divisors.card : ℝ) * Real.sqrt n * (B.ip (B.cusp v) (B.cusp v)).re := by
  obtain ⟨c, hc0, hcs, hc⟩ := B.photon_eigen_full n hn0
  rw [B.ip_mulVec_split_of_eigen hH n c hc v]
  have hmass := B.mass_pos hH
  refine (norm_add_le _ _).trans (add_le_add ?_ (B.cusp_bound_full n hn0 _ (B.ip_photon_cusp hH v)))
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  gcongr

lemma Op_level_mul (m : ℕ) (x : EuclideanSpace ℂ (Fin B.H)) :
    B.Op (p * m) x = B.Op p (B.Op m x) := by
  have e : B.Op m x = B.toE (B.T m *ᵥ B.fromE x) := rfl
  have e2 : B.Op (p * m) x = B.toE (B.T (p * m) *ᵥ B.fromE x) := rfl
  rw [e, Op_toE, e2, B.T_level_mul, Matrix.mulVec_mulVec]

/-- Every `Op ℓ`, `ℓ` prime (prime to the level, or the level itself), preserves the cusp space. -/
lemma Op_mapsTo_K_prime {ℓ : ℕ} (hℓ : ℓ.Prime) : Set.MapsTo (B.Op ℓ) B.K B.K := by
  by_cases h : ℓ = p
  · intro x hx
    rw [SetLike.mem_coe, mem_K] at hx ⊢
    have : B.Op ℓ x = B.toE (B.T ℓ *ᵥ B.fromE x) := rfl
    rw [this, fromE_toE, h]
    exact B.ip_photon_level_mulVec _ hx
  · exact B.Op_mapsTo_K ℓ ((Nat.coprime_primes hℓ B.level_prime).2 h)

/-- The cusp space is invariant under every `T n`, `n ≥ 1` (the photon is an eigenvector, `photon_eigen_full`). -/
lemma Op_mapsTo_K_pos (n : ℕ) (hn0 : 0 < n) : Set.MapsTo (B.Op n) B.K B.K := by
  obtain ⟨c, -, -, hc⟩ := B.photon_eigen_full n hn0
  intro x hx
  rw [SetLike.mem_coe, mem_K] at hx ⊢
  have : B.Op n x = B.toE (B.T n *ᵥ B.fromE x) := rfl
  rw [this, fromE_toE, ← ip_mulVec_left, hc, ip_smul_left, hx, mul_zero]

/-- A joint eigenvector of the `Op ℓ` at **all** primes `ℓ` (those prime to the level and the level `p` itself) is an
eigenvector of every `Op n`, `n ≥ 1` (`n = p^k m`: `Op_level_mul` and `eigen_all` for the `p`-free part). -/
lemma eigen_all_full (x : EuclideanSpace ℂ (Fin B.H))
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
theorem exists_cusp_spectral_data_full (hH : 0 < B.H) (P : Fin B.H → ℂ)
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

/-- **O0.8** A `CMWindow.Level` whose coefficients are the pairings of a cusp vector `P` of mass `6` at every `n ≥ 1`,
with coefficient `0` at `n = 0` (`Level.deligne` forces `lam f 0 = 0`). -/
theorem exists_level_full (hH : 0 < B.H) (P : Fin B.H → ℂ) (hP : B.ip (photon B.H) P = 0)
    (hmass : (B.ip P P).re = 6) :
    ∃ L : Bridge.CMWindow.Level, L.coeff 0 = 0 ∧ ∀ n, 0 < n → L.coeff n = B.ip P (B.T n *ᵥ P) := by
  classical
  obtain ⟨m, w, lam, hw0, hsum, hl1, hdel, hpair⟩ := B.exists_cusp_spectral_data_full hH P hP
  let lam' : Fin m → ℕ → ℝ := fun f n => if 0 < n then lam f n else 0
  refine ⟨{ ι := Fin m
            w := w
            w_nonneg := hw0
            mass := by rw [hsum, hmass]
            lam := lam'
            lam_one := fun f => by
              simp only [lam', if_pos Nat.one_pos]
              exact hl1 f
            deligne := fun f n => by
              by_cases h : 0 < n
              · simp only [lam', if_pos h]
                exact hdel f n h
              · simp only [lam', if_neg h, abs_zero]
                positivity }, ?_, ?_⟩
  · show ∑ f, ((w f : ℝ) : ℂ) * ((lam' f 0 : ℝ) : ℂ) = 0
    simp [lam']
  · intro n hn0
    rw [hpair n hn0]
    show ∑ f, ((w f : ℝ) : ℂ) * ((lam' f n : ℝ) : ℂ) = _
    simp only [lam', if_pos hn0]
    push_cast
    rfl

end Bridge.BrandtTower

end

end BrandtBridge

#print axioms BrandtBridge.Bridge.BrandtTower.ip_level_self
#print axioms BrandtBridge.Bridge.BrandtTower.ip_photon_level_mulVec
#print axioms BrandtBridge.Bridge.BrandtTower.cusp_bound_full
#print axioms BrandtBridge.Bridge.BrandtTower.photon_eigen_full
#print axioms BrandtBridge.Bridge.BrandtTower.pairing_bound_full
#print axioms BrandtBridge.Bridge.BrandtTower.exists_cusp_spectral_data_full
#print axioms BrandtBridge.Bridge.BrandtTower.exists_level_full
#print axioms BrandtBridge.Bridge.BrandtTower.T_level_pow_mul
#print axioms BrandtBridge.Bridge.BrandtTower.ip_level_pow_self
#print axioms BrandtBridge.Bridge.BrandtTower.level_pow_photon
#print axioms BrandtBridge.Bridge.BrandtTower.exists_level_decomp
#print axioms BrandtBridge.Bridge.BrandtTower.ip_mulVec_split_of_eigen
#print axioms BrandtBridge.Bridge.BrandtTower.Op_level_mul
#print axioms BrandtBridge.Bridge.BrandtTower.Op_mapsTo_K_prime
#print axioms BrandtBridge.Bridge.BrandtTower.Op_mapsTo_K_pos
#print axioms BrandtBridge.Bridge.BrandtTower.eigen_all_full
