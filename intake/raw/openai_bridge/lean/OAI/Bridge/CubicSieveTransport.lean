import OAI.Bridge.MotiveHecke
import OAI.Bridge.CrossBlockPhoton
import OAI.NumberTheory.CubicGram.SieveImprovement
import OAI.NumberTheory.CubicGram.GaussCharacters

/-!
# OpenAI's cubic large sieve, moved to `O` (2026-10-23)

`CrossBlockPhoton` left the cross-block photon sum open. It needs the `j ≠ 0` sextic rows to cancel for free rows
`u ≠ 1` as the block modulus `c_s` varies. It named the tool: OpenAI's `cubicLargeSieve` (CubicGram), stated on the
separate `Eisenstein = ℤ[ω] ⊂ ℂ` with `cubicSymbol`. It also noted that the transport to `O`/`canonicalSextic` was not
written. This file writes it, through `MotiveHecke.eisEquiv : O ≃+* Eisenstein`.

* `cubicChar_eq_cubicSymbolAtPrime` (**proved**): for `e π` a primary prime,
  `eisEmbedding (cubicChar (π) x) = (e x / e π)₃`. Both sides are fixed by Euler's criterion
  `v^{(N𝔭−1)/3} ≡ ωʲ`. The proof uses OpenAI's `cubicChar_reduce` on `O` and `cubicSymbol_euler_value` on
  `Eisenstein`, and `eisEquiv ω = ω_E` (`eisEquiv_omega`).
* `cubicSymbolO M x` is the product over the prime factors `𝔭` of `M` of `cubicChar 𝔭 x`, in `ℂ`.
  `cubicSymbol_eq_cubicSymbolO` (**proved**): for `a` primary, `(e x / a)₃ = cubicSymbolO (e⁻¹ a) x`. The factorizations
  match (`normalizedFactors_span`), and OpenAI's `primaryNormalize` is absorbed by association.
* `ballO X`: OpenAI's primary squarefree ball pulled back to `O` (`mem_ballO`: `e a` primary, squarefree,
  `N(a) ≤ X`). **`cubicLargeSieveO`** (**proved**): OpenAI's cubic large sieve on `O`,
  `Σ_{a ∈ ballO A} |Σ_{b ∈ ballO B} u_b · cubicSymbolO (a) b|² ≤ C (AB)^ε (A + B + (AB)^{2/3}) Σ |u_b|²`.
  **`cubicLargeSieveO_dual`** (**proved**, by OpenAI's `cubic_reciprocity`): the same with the moduli inside, which is the
  cross-block shape.
* `finiteSexticRow_two_eq_cubicSymbolO` (**proved**): for `(c) = ∏ P_i` the `j ≡ 2` sextic row is
  `cubicSymbolO (c) u`. `canonicalSextic² = cubicChar` (`canonicalSextic_sq`, from OpenAI's `sexticChar_powers`).
  `finiteSexticRow_four`: the `j ≡ 4` row is its conjugate.
* **`cross_block_cubic_rows`, `cross_block_cubic_rows_four`** (**proved**): for blocks `c ∈ T ⊆ ballO A` with
  `(c) = ∏ P_{c,i}` and any weights `w`,
  `Σ_{u ∈ ballO B} |Σ_{c ∈ T} w_c · row_c(j; u)|² ≤ C (AB)^ε (A + B + (AB)^{2/3}) Σ_c |w_c|²` for `j ≡ 2` and `j ≡ 4`.

**What this covers and what it does not.** It covers the two constant cubic rows `j ≡ 2, 4` of
`cross_block_sexticRows`, in mean square over **primary squarefree** free rows `u` of norm `≤ B`, with primary
squarefree block moduli of norm `≤ A`. Not covered:
* the mixed cubic rows (`j_i ∈ {0,2,4}` not constant): their moduli `∏ P_i^{j_i/2}` are not squarefree, while OpenAI's
  ball is;
* the rows with odd `j_i` (the quadratic and sextic parts);
* free rows that are not primary squarefree;
* the passage from this mean square to the pointwise cancellation `CrossBlockPhoton` asks for at a fixed `u`.
-/

namespace OAI

noncomputable section
open scoped Classical BigOperators

namespace Bridge.CubicSieveTransport
open Bridge.MotiveHecke
open CubicFirstMoment (Eisenstein Residues)
local notation "O" => ActualEisensteinCubic.O

/-! ## 1. The cubic residue characters agree prime by prime -/

lemma pb_gen_eq_omega : EisensteinEmbedding.pb.gen = ActualEisensteinCubic.omega := by
  exact (IsCyclotomicExtension.zeta_spec 3 ℚ ActualEisensteinCubic.K).integralPowerBasis_gen

lemma eisEmbedding_omega : ConcreteTraceCRT.eisEmbedding ActualEisensteinCubic.omega = CubicFirstMoment.omega := by
  rw [← pb_gen_eq_omega, omega_eq_omega3]
  exact EisensteinEmbedding.embedding_gen _ EisensteinEmbedding.omega3_sq

lemma eisEquiv_omega : eisEquiv ActualEisensteinCubic.omega = CubicFirstMoment.omegaE :=
  Subtype.ext eisEmbedding_omega

/-- `O/(π) ≃+* Residues (e π)`. -/
def quotEquiv (π : O) : O ⧸ Ideal.span {π} ≃+* Residues (eisEquiv π) :=
  Ideal.quotientEquiv _ _ eisEquiv (by
    unfold CubicFirstMoment.modulus
    rw [Ideal.map_span, Set.image_singleton]
    rfl)

@[simp] lemma quotEquiv_mk (π x : O) :
    quotEquiv π (Ideal.Quotient.mk _ x) = Ideal.Quotient.mk _ (eisEquiv x) := rfl

/-- **Prime by prime, the O-side cubic character is OpenAI's cubic symbol.** For `π ∈ O` with `e π` primary prime,
`eisEmbedding (cubicChar (π) x) = (e x / e π)₃`. -/
theorem cubicChar_eq_cubicSymbolAtPrime (π : O) (hp : CubicFirstMoment.primaryPrime (eisEquiv π))
    [(Ideal.span {π}).IsMaximal] (hgood : ActualEisensteinCubic.lambda ∉ Ideal.span {π}) (x : O) :
    ConcreteTraceCRT.eisEmbedding (ActualEisensteinCubic.cubicChar (Ideal.span {π}) hgood (Ideal.Quotient.mk _ x)) =
      CubicFirstMoment.cubicSymbolAtPrime (eisEquiv π) (eisEquiv x) := by
  by_cases hu : IsUnit (Ideal.Quotient.mk (Ideal.span {π}) x)
  · set c := ActualEisensteinCubic.cubicChar (Ideal.span {π}) hgood (Ideal.Quotient.mk _ x) with hcdef
    have hc3 : c ^ 3 = 1 := by
      rw [hcdef, ← MulChar.pow_apply' _ (by norm_num), ActualEisensteinCubic.cubicChar_pow_three,
        MulChar.one_apply hu]
    obtain ⟨k, hk3, hk⟩ := ActualEisensteinCubic.omega_primitive.eq_pow_of_pow_eq_one hc3
    have hred := ActualEisensteinCubic.cubicChar_reduce (Ideal.span {π}) hgood (Ideal.Quotient.mk _ x)
    have hcard : Nat.card (O ⧸ Ideal.span {π}) = CubicFirstMoment.normNat (eisEquiv π) := by
      rw [Nat.card_congr (quotEquiv π).toEquiv]
      exact CubicFirstMoment.residues_card hp.2.ne_zero
    rw [hcard, ← hcdef, ← hk, ← map_pow] at hred
    have hj := congrArg (quotEquiv π) hred
    simp only [quotEquiv_mk, map_pow, eisEquiv_omega] at hj
    have hv : IsUnit (Ideal.Quotient.mk (CubicFirstMoment.modulus (eisEquiv π)) (eisEquiv x)) := by
      simpa using hu.map (quotEquiv π)
    rw [CubicFirstMoment.cubicSymbol_euler_value hp hv ⟨k, hk3⟩ (by simpa only [map_pow] using hj.symm),
      ← hk, map_pow, eisEmbedding_omega]
  · rw [MulChar.map_nonunit _ hu, map_zero]
    have hv : ¬ IsUnit (Ideal.Quotient.mk (CubicFirstMoment.modulus (eisEquiv π)) (eisEquiv x)) := by
      intro h
      apply hu
      have h' := h.map (quotEquiv π).symm
      rwa [show (quotEquiv π).symm (Ideal.Quotient.mk _ (eisEquiv x)) = Ideal.Quotient.mk _ x from
        (quotEquiv π).symm_apply_eq.mpr rfl] at h'
    unfold CubicFirstMoment.cubicSymbolAtPrime
    rw [ite_eq_right hv]

/-! ## 2. The cubic symbol of any primary modulus, on `O` -/

/-- **The cubic symbol mod an ideal `M` of `O`**: the product over the prime factors `𝔭` of `M` of OpenAI's O-side
`cubicChar 𝔭`, read in `ℂ` through `eisEmbedding`. -/
def cubicSymbolO (M : Ideal O) (x : O) : ℂ :=
  ((UniqueFactorizationMonoid.normalizedFactors M).map (fun P =>
    if h : P.IsMaximal ∧ ActualEisensteinCubic.lambda ∉ P then
      ConcreteTraceCRT.eisEmbedding (@ActualEisensteinCubic.cubicChar P h.1 h.2 (Ideal.Quotient.mk P x))
    else 0)).prod

lemma factorValue_eq (π : O) (hp : CubicFirstMoment.primaryPrime (eisEquiv π)) (x : O) :
    ∀ P : Ideal O, P = Ideal.span {π} →
      (if h : P.IsMaximal ∧ ActualEisensteinCubic.lambda ∉ P then
        ConcreteTraceCRT.eisEmbedding (@ActualEisensteinCubic.cubicChar P h.1 h.2 (Ideal.Quotient.mk P x))
      else 0) = CubicFirstMoment.cubicSymbolAtPrime (eisEquiv π) (eisEquiv x) := by
  rintro P rfl
  have hπ0 : π ≠ 0 := fun h => hp.2.ne_zero (by rw [h, map_zero])
  have hπ : Prime π := (MulEquiv.prime_iff eisEquiv).mp hp.2
  have hmax : (Ideal.span {π}).IsMaximal :=
    ((Ideal.span_singleton_prime hπ0).mpr hπ).isMaximal (Ideal.span_singleton_eq_bot.not.mpr hπ0)
  have hgood : ActualEisensteinCubic.lambda ∉ Ideal.span {π} := by
    intro hl
    have hd : eisEquiv π ∣ eisEquiv ActualEisensteinCubic.lambda :=
      map_dvd eisEquiv (Ideal.mem_span_singleton.mp hl)
    have hl' : eisEquiv ActualEisensteinCubic.lambda = CubicFirstMoment.omegaE - 1 := by
      rw [ActualEisensteinCubic.lambda, map_sub, map_one, eisEquiv_omega]
    rw [hl'] at hd
    apply CubicFirstMoment.primaryPrime_not_dvd_three hp
    rw [← CubicFirstMoment.omegaE_difference_product]
    exact dvd_mul_of_dvd_left hd _
  rw [dite_eq_left ⟨hmax, hgood⟩]
  exact cubicChar_eq_cubicSymbolAtPrime π hp hgood x

/-- The prime factors of `(e⁻¹ a)` in `O` are the images of OpenAI's prime factors of `a`. -/
lemma normalizedFactors_span (a : Eisenstein) (ha : a ≠ 0) :
    UniqueFactorizationMonoid.normalizedFactors (Ideal.span {eisEquiv.symm a}) =
      (UniqueFactorizationMonoid.normalizedFactors a).map (fun p => Ideal.span {eisEquiv.symm p}) := by
  have hprod := UniqueFactorizationMonoid.prod_normalizedFactors ha
  have hspan : Ideal.span {eisEquiv.symm a} =
      ((UniqueFactorizationMonoid.normalizedFactors a).map (fun p => Ideal.span {eisEquiv.symm p})).prod := by
    rw [← Ideal.span_singleton_eq_span_singleton.mpr (hprod.map eisEquiv.symm), map_multiset_prod,
      CompletedGauss.span_multiset_prod, Multiset.map_map]
    rfl
  rw [hspan, UniqueFactorizationMonoid.normalizedFactors_prod_of_prime]
  intro P hP
  obtain ⟨p, hp, rfl⟩ := Multiset.mem_map.mp hP
  have hpp := UniqueFactorizationMonoid.prime_of_normalized_factor p hp
  have hq : Prime (eisEquiv.symm p) := (MulEquiv.prime_iff eisEquiv.symm).mpr hpp
  exact Ideal.prime_of_isPrime (Ideal.span_singleton_eq_bot.not.mpr hq.ne_zero)
    ((Ideal.span_singleton_prime hq.ne_zero).mpr hq)

/-- **OpenAI's cubic symbol of a primary modulus is the O-side symbol.** For `a` primary (`3 ∣ a − 1`) and `x ∈ O`,
`(e x / a)₃ = cubicSymbolO (e⁻¹ a) x`. -/
theorem cubicSymbol_eq_cubicSymbolO {a : Eisenstein} (ha : CubicFirstMoment.primary a) (x : O) :
    CubicFirstMoment.cubicSymbol a (eisEquiv x) = cubicSymbolO (Ideal.span {eisEquiv.symm a}) x := by
  unfold CubicFirstMoment.cubicSymbol cubicSymbolO
  rw [normalizedFactors_span a (CubicFirstMoment.primary_ne_zero ha), Multiset.map_map]
  congr 1
  apply Multiset.map_congr rfl
  intro p hp
  have hpp := UniqueFactorizationMonoid.prime_of_normalized_factor p hp
  have hu := CubicFirstMoment.unit_residue_of_dvd_primary ha (UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hp)
  have hprim : CubicFirstMoment.primaryPrime (CubicFirstMoment.primaryNormalize p) :=
    ⟨CubicFirstMoment.primaryNormalize_primary hu, CubicFirstMoment.prime_primaryNormalize hpp⟩
  set π := eisEquiv.symm (CubicFirstMoment.primaryNormalize p) with hπ
  have hπe : eisEquiv π = CubicFirstMoment.primaryNormalize p := by rw [hπ, RingEquiv.apply_symm_apply]
  have hP : Ideal.span {eisEquiv.symm p} = Ideal.span {π} :=
    Ideal.span_singleton_eq_span_singleton.mpr ((CubicFirstMoment.primaryNormalize_associated p).map eisEquiv.symm)
  rw [Function.comp_apply, factorValue_eq π (hπe ▸ hprim) x _ hP, hπe]

/-! ## 3. OpenAI's cubic large sieve on `O` -/

/-- OpenAI's ball of primary squarefree Eisenstein integers of norm `≤ X`, pulled back to `O`. -/
def ballO (X : ℝ) : Finset O :=
  (CubicFirstMoment.squarefreePrimaryBall X).map eisEquiv.symm.toEquiv.toEmbedding

lemma mem_ballO {X : ℝ} {a : O} :
    a ∈ ballO X ↔ CubicFirstMoment.primary (eisEquiv a) ∧ Squarefree (eisEquiv a) ∧
      (Ideal.absNorm (Ideal.span {a}) : ℝ) ≤ X := by
  unfold ballO
  rw [Finset.mem_map_equiv]
  change eisEquiv a ∈ _ ↔ _
  rw [CubicFirstMoment.mem_squarefreePrimaryBall]
  unfold CubicFirstMoment.norm
  rw [eisEquiv_coe, ← Complex.sq_norm, ActualEisensteinCubic.eisEmbedding_norm_sq_eq_absNorm_span]

lemma sum_ballO {X : ℝ} (f : O → ℂ) :
    ∑ a ∈ ballO X, f a = ∑ a ∈ CubicFirstMoment.squarefreePrimaryBall X, f (eisEquiv.symm a) := by
  unfold ballO
  rw [Finset.sum_map]
  rfl

lemma sum_ballO_real {X : ℝ} (f : O → ℝ) :
    ∑ a ∈ ballO X, f a = ∑ a ∈ CubicFirstMoment.squarefreePrimaryBall X, f (eisEquiv.symm a) := by
  unfold ballO
  rw [Finset.sum_map]
  rfl

lemma cubicSymbolO_ball {A : ℝ} {a : O} (ha : a ∈ ballO A) (x : O) :
    cubicSymbolO (Ideal.span {a}) x = CubicFirstMoment.cubicSymbol (eisEquiv a) (eisEquiv x) := by
  rw [cubicSymbol_eq_cubicSymbolO (mem_ballO.mp ha).1, RingEquiv.symm_apply_apply]

/-- **OpenAI's cubic large sieve, on `O`.** Moduli `a` and arguments `b` run over the primary squarefree elements of
`O` of norm `≤ A`, `≤ B`. The symbol is the O-side `cubicSymbolO (a) b`. -/
theorem cubicLargeSieveO : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ (A B : ℝ) (u : O → ℂ), 1 ≤ A → 1 ≤ B →
    ∑ a ∈ ballO A, ‖∑ b ∈ ballO B, u b * cubicSymbolO (Ideal.span {a}) b‖ ^ 2 ≤
      C * (A * B) ^ ε * (A + B + (A * B) ^ (2 / 3 : ℝ)) * ∑ b ∈ ballO B, ‖u b‖ ^ 2 := by
  intro ε hε
  obtain ⟨C, hC, hsieve⟩ := CubicFirstMoment.cubicLargeSieve ε hε
  refine ⟨C, hC, fun A B u hA hB => ?_⟩
  have h := hsieve A B (fun b => u (eisEquiv.symm b)) hA hB
  unfold CubicFirstMoment.cubicSieveMass at h
  rw [sum_ballO_real, sum_ballO_real]
  convert h using 3 with a ha
  rw [sum_ballO]
  apply congrArg
  apply Finset.sum_congr rfl
  intro b _
  have ha' : eisEquiv.symm a ∈ ballO A := Finset.mem_map_of_mem _ ha
  rw [cubicSymbolO_ball ha', RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply]

/-- **The dual orientation** (moduli inside, arguments outside), by OpenAI's cubic reciprocity. This is the shape of
the cross-block sum: a fixed free row `b`, the modulus varying over blocks. -/
theorem cubicLargeSieveO_dual : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ (A B : ℝ) (w : O → ℂ), 1 ≤ A → 1 ≤ B →
    ∑ b ∈ ballO B, ‖∑ a ∈ ballO A, w a * cubicSymbolO (Ideal.span {a}) b‖ ^ 2 ≤
      C * (A * B) ^ ε * (A + B + (A * B) ^ (2 / 3 : ℝ)) * ∑ a ∈ ballO A, ‖w a‖ ^ 2 := by
  intro ε hε
  obtain ⟨C, hC, hsieve⟩ := cubicLargeSieveO ε hε
  refine ⟨C, hC, fun A B w hA hB => ?_⟩
  have h := hsieve B A w hB hA
  rw [mul_comm B A, add_comm B A] at h
  refine le_of_eq_of_le ?_ h
  apply Finset.sum_congr rfl
  intro b hb
  congr 2
  apply Finset.sum_congr rfl
  intro a ha
  rw [cubicSymbolO_ball ha, cubicSymbolO_ball hb,
    CubicFirstMoment.cubic_reciprocity (mem_ballO.mp ha).1 (mem_ballO.mp hb).1]

/-! ## 4. The cubic rows of the cross-block photon sum -/

section Rows
open ActualEisensteinCubic

lemma canonicalSextic_sq (P : Ideal O) [P.IsMaximal] (hg : lambda ∉ P) :
    canonicalSextic P hg ^ 2 = (cubicChar P hg).ringHomComp ConcreteTraceCRT.eisEmbedding := by
  rw [canonicalSextic, MulChar.ringHomComp_pow, (sexticChar_powers P hg).1]

lemma maximal_ne_bot (P : Ideal O) [hP : P.IsMaximal] : P ≠ ⊥ :=
  Ring.ne_bot_of_isMaximal_of_not_isField hP (NumberField.RingOfIntegers.not_isField ActualEisensteinCubic.K)

lemma finiteSexticRow_two {ι : Type*} [Fintype ι] (P : ι → Ideal O) [∀ i, (P i).IsMaximal]
    (hg : ∀ i, lambda ∉ P i) (u : O) :
    finiteSexticRow P hg (fun _ => 2) u =
      ∏ i, ConcreteTraceCRT.eisEmbedding (cubicChar (P i) (hg i) (Ideal.Quotient.mk (P i) u)) := by
  unfold finiteSexticRow
  apply Finset.prod_congr rfl
  intro i _
  rw [canonicalSextic_sq]
  rfl

/-- **The `j ≡ 2` sextic row of a squarefree block is the cubic symbol of its modulus.** For `(c) = ∏ P_i`, OpenAI's
`finiteSexticRow P (2,…,2) u = cubicSymbolO (c) u`. -/
theorem finiteSexticRow_two_eq_cubicSymbolO {ι : Type*} [Fintype ι] (P : ι → Ideal O) [∀ i, (P i).IsMaximal]
    (hg : ∀ i, lambda ∉ P i) (c : O) (hc : Ideal.span {c} = ∏ i, P i) (u : O) :
    finiteSexticRow P hg (fun _ => 2) u = cubicSymbolO (Ideal.span {c}) u := by
  have hm : (∏ i, P i) = (Finset.univ.val.map P).prod := Finset.prod_eq_multiset_prod _ _
  rw [finiteSexticRow_two, cubicSymbolO, hc, hm,
    UniqueFactorizationMonoid.normalizedFactors_prod_of_prime, Multiset.map_map, Finset.prod_eq_multiset_prod]
  · congr 1
    apply Multiset.map_congr rfl
    intro i _
    rw [Function.comp_apply, dite_eq_left ⟨inferInstance, hg i⟩]
  · intro Q hQ
    obtain ⟨i, -, rfl⟩ := Multiset.mem_map.mp hQ
    exact Ideal.prime_of_isPrime (maximal_ne_bot (P i)) (Ideal.IsMaximal.isPrime' (P i))

/-- The `j ≡ 4` row is the complex conjugate of the `j ≡ 2` row. -/
theorem finiteSexticRow_four {ι : Type*} [Fintype ι] (P : ι → Ideal O) [∀ i, (P i).IsMaximal]
    (hg : ∀ i, lambda ∉ P i) (u : O) :
    finiteSexticRow P hg (fun _ => 4) u = star (finiteSexticRow P hg (fun _ => 2) u) := by
  unfold finiteSexticRow
  rw [star_prod]
  apply Finset.prod_congr rfl
  intro i _
  rw [show canonicalSextic (P i) (hg i) ^ 4 = (canonicalSextic (P i) (hg i) ^ 2) ^ 2 by rw [← pow_mul],
    MulChar.pow_apply' _ (by norm_num)]
  set z := (canonicalSextic (P i) (hg i) ^ 2) (Ideal.Quotient.mk (P i) u) with hz
  by_cases hu : IsUnit (Ideal.Quotient.mk (P i) u)
  · have h3 : z ^ 3 = 1 := by
      rw [hz, ← MulChar.pow_apply' _ (by norm_num), ← pow_mul, show 2 * 3 = 6 by norm_num,
        canonicalSextic_pow_six, MulChar.one_apply hu]
    have hn : ‖z‖ = 1 := by
      have := congrArg norm h3
      rw [norm_pow, norm_one] at this
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg z) (by norm_num)).mp this
    have hz0 : z ≠ 0 := by
      intro h; rw [h, norm_zero] at hn; norm_num at hn
    change z ^ 2 = (starRingEnd ℂ) z
    rw [← Complex.inv_eq_conj hn]
    exact eq_inv_of_mul_eq_one_left (by rw [← pow_succ, h3])
  · rw [hz, MulChar.map_nonunit _ hu]
    simp

/-- **The cubic rows of the cross-block photon sum, in mean square over primary squarefree free rows.** For blocks
`c ∈ T` (primary squarefree moduli of norm `≤ A`, `(c) = ∏ P_{c,i}`) and any weights `w`:

`Σ_{u ∈ ballO B} |Σ_{c ∈ T} w_c · row_c(2,…,2; u)|² ≤ C (AB)^ε (A + B + (AB)^{2/3}) Σ_c |w_c|²`.

OpenAI's cubic large sieve, through `cubicLargeSieveO_dual` and `finiteSexticRow_two_eq_cubicSymbolO`. -/
theorem cross_block_cubic_rows (ε : ℝ) (hε : 0 < ε) : ∃ C : ℝ, 0 < C ∧
    ∀ (A B : ℝ) (T : Finset O) (ι : O → Type) [∀ c, Fintype (ι c)] (P : ∀ c, ι c → Ideal O)
      [∀ c i, (P c i).IsMaximal] (hg : ∀ c i, lambda ∉ P c i), T ⊆ ballO A →
      (∀ c ∈ T, Ideal.span {c} = ∏ i, P c i) → ∀ w : O → ℂ, 1 ≤ A → 1 ≤ B →
      ∑ u ∈ ballO B, ‖∑ c ∈ T, w c * finiteSexticRow (P c) (hg c) (fun _ => 2) u‖ ^ 2 ≤
        C * (A * B) ^ ε * (A + B + (A * B) ^ (2 / 3 : ℝ)) * ∑ c ∈ T, ‖w c‖ ^ 2 := by
  obtain ⟨C, hC, hdual⟩ := cubicLargeSieveO_dual ε hε
  refine ⟨C, hC, ?_⟩
  intro A B T ι _ P _ hg hT hc w hA hB
  set w' : O → ℂ := fun c => if c ∈ T then w c else 0 with hw'
  have hrow : ∀ u, ∑ c ∈ T, w c * finiteSexticRow (P c) (hg c) (fun _ => 2) u =
      ∑ c ∈ ballO A, w' c * cubicSymbolO (Ideal.span {c}) u := by
    intro u
    rw [← Finset.sum_subset hT (fun c _ hcT => by simp [hw', hcT])]
    apply Finset.sum_congr rfl
    intro c hcT
    rw [finiteSexticRow_two_eq_cubicSymbolO (P c) (hg c) c (hc c hcT) u]
    simp [hw', hcT]
  have hw : ∑ c ∈ ballO A, ‖w' c‖ ^ 2 = ∑ c ∈ T, ‖w c‖ ^ 2 := by
    rw [← Finset.sum_subset hT (fun c _ hcT => by simp [hw', hcT])]
    apply Finset.sum_congr rfl
    intro c hcT
    simp [hw', hcT]
  simp_rw [hrow]
  rw [← hw]
  exact hdual A B w' hA hB

/-- **The same for the `j ≡ 4` rows**, which are the conjugates. -/
theorem cross_block_cubic_rows_four (ε : ℝ) (hε : 0 < ε) : ∃ C : ℝ, 0 < C ∧
    ∀ (A B : ℝ) (T : Finset O) (ι : O → Type) [∀ c, Fintype (ι c)] (P : ∀ c, ι c → Ideal O)
      [∀ c i, (P c i).IsMaximal] (hg : ∀ c i, lambda ∉ P c i), T ⊆ ballO A →
      (∀ c ∈ T, Ideal.span {c} = ∏ i, P c i) → ∀ w : O → ℂ, 1 ≤ A → 1 ≤ B →
      ∑ u ∈ ballO B, ‖∑ c ∈ T, w c * finiteSexticRow (P c) (hg c) (fun _ => 4) u‖ ^ 2 ≤
        C * (A * B) ^ ε * (A + B + (A * B) ^ (2 / 3 : ℝ)) * ∑ c ∈ T, ‖w c‖ ^ 2 := by
  obtain ⟨C, hC, h2⟩ := cross_block_cubic_rows ε hε
  refine ⟨C, hC, ?_⟩
  intro A B T ι _ P _ hg hT hc w hA hB
  have h := h2 A B T ι P hg hT hc (fun c => star (w c)) hA hB
  have hs : ∀ u, ‖∑ c ∈ T, w c * finiteSexticRow (P c) (hg c) (fun _ => 4) u‖ =
      ‖∑ c ∈ T, star (w c) * finiteSexticRow (P c) (hg c) (fun _ => 2) u‖ := by
    intro u
    rw [← norm_star, star_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro c _
    rw [star_mul', finiteSexticRow_four, star_star, mul_comm]
  simp only [norm_star] at h
  simp_rw [hs]
  exact h

end Rows

end Bridge.CubicSieveTransport

end

end OAI

#print axioms OAI.Bridge.CubicSieveTransport.cubicChar_eq_cubicSymbolAtPrime
#print axioms OAI.Bridge.CubicSieveTransport.cubicSymbol_eq_cubicSymbolO
#print axioms OAI.Bridge.CubicSieveTransport.cubicLargeSieveO
#print axioms OAI.Bridge.CubicSieveTransport.cubicLargeSieveO_dual
#print axioms OAI.Bridge.CubicSieveTransport.finiteSexticRow_two_eq_cubicSymbolO
#print axioms OAI.Bridge.CubicSieveTransport.finiteSexticRow_four
#print axioms OAI.Bridge.CubicSieveTransport.cross_block_cubic_rows
#print axioms OAI.Bridge.CubicSieveTransport.cross_block_cubic_rows_four
