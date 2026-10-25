import OAI.Bridge.MotiveSpine
import OAI.NumberTheory.CubicMoment.Estimates.PrimitiveHeckeProof
import OAI.NumberTheory.CubicMoment.Estimates.IdealThetaLattice
import OAI.NumberTheory.CubicMoment.Theta.CubicThetaUnitCount
import OAI.NumberTheory.CubicMoment.Angular.AngularHeatFactor
import OAI.NumberTheory.DirichletL.GaussSum.SexticRadialPoisson
import OAI.NumberTheory.DirichletL.GaussSum.ReflectionBrackets

/-!
# Hecke's continuation of the motive factor, from OpenAI's angular Hecke theorem (2026-10-23)

Clause 1′ (`MotiveSpine.MotiveClauseAt θ S`) had two parts: (i) the motive's Euler product
`M_S(s) = ∏_{𝔭∉S} (1 − A_𝔭 N𝔭^{3−6s})⁻¹` continues to `Re s > θ`, and (ii) the continuation does not vanish at a zero of
`L(η, s)` in `θ < Re s ≤ 2/3`. This file **proves (i)**, so clause 1′ is exactly (ii).

The analytic input is OpenAI's own `CubicFirstMoment.primitiveAngularHeckeInput_proved` (CubicMoment, standard axioms):
for a primitive residue character `ψ` mod `d` on OpenAI's `Eisenstein = ℤ[ω] ⊂ ℂ` and infinity type `ℓ ≠ 0`, the
series `Σ_ν ψ(ν) θ_ℓ(ν) N(ν)^{−w}` over ideal exponent vectors has an entire continuation (weight-`|ℓ|` theta series,
harmonic Poisson, Mellin). It was stated on a different ring and was not connected to `HeckeFamily`. Here it is.

* `eisEquiv : O ≃+* Eisenstein` (**proved**), compatible with `eisEmbedding`. This is also the transport
  `CrossBlockPhoton` needs for OpenAI's cubic large sieve.
* `chiOf η = η⁶` moved to `Residues q_η` (`resEquiv`, `chiOf_mk`). `chiOf_unitCompatible` (**proved**): `η⁶ θ_{−6}` is
  trivial on units. `primData η` is its primitive inducing character `ψ` mod `d` (OpenAI's
  `primitive_residue_conductor_exists`). `primL η` is OpenAI's entire `L` for `ψ θ_{−6}` (`PrimData.entire`).
* `psiO D : Ideal O →*₀ ℂ`, `I ↦ ψ(g_I) θ_{−6}(g_I)`. `series_psiO_eq` (**proved**, term by term through
  `expOf : {I ≠ ⊥} → exponents`, a bijection preserving norm and coefficient): OpenAI's `IdealEuler.series` of `ψ_O`
  equals OpenAI's angular series.
* `aph_eq_psiO`, `aph_eq_zero` (**proved**): off the finite set `exceptional S η` (`S`, the ramified prime `(λ)`, and the
  primes dividing `𝔪_η`), `A_𝔭 = ψ_O(𝔭)`. On it, outside `S`, `A_𝔭 = 0`. `angularFactor_star_pow_six`:
  `conj(angular p)⁶ = θ_{−6}(p)`.
* `motiveProduct_eq_series_mul` (**proved**, `Re s > 2/3`): `M_S(s) = L(ψ_O, 6s − 3) · ∏_{𝔭 exceptional}(1 − ψ_O(𝔭)N𝔭^{3−6s})`.
* **`motiveContinuation`** (**proved**): `motiveL S η = primL η (6s − 3) · excFactor S η s` is entire and equals `M_S` on
  `Re s > 2/3`. `motiveL_ne_zero_iff`: on `Re s > ½` it vanishes exactly where `primL η (6s − 3)` does. The exceptional
  Euler polynomial is zero-free there (`excFactor_ne_zero`).
* **`motiveClauseAt_iff`** (**proved**, `θ ≥ ½`, every `S`): `MotiveClauseAt θ S ↔ NoCommonZeroAt θ`, where
  `NoCommonZeroAt θ` says `primL η (6s − 3) ≠ 0` at every zero of `L(η, s)` with `θ < Re s ≤ 2/3`, for every primitive `η`.
  The condition does not depend on `S`. The continuation is unique (`continuationAt_unique`).
* **The spine** `PhotonSplitZeroAt θ c := NoCommonZeroAt θ ∧ PhotonSplitThreeAt θ c`. `beta_le_of_photonSplitZeroAt`
  holds for `½ ≤ θ ≤ 41999/48000`. `rh_of_photonSplitZero_half` and `riemannHypothesis_of_photonSplitZero_half` give RH
  from the no-common-zero condition at `½` plus the three probe clauses (low, photon principal rows against OpenAI's own
  signal, free rows).

**Open:** `NoCommonZeroAt (1/2)`, which is a statement about two named L-functions, `L(η, s)` and OpenAI's
`L(ψ_η θ_{−6}, 6s − 3)`. Also open: the three probe clauses at `½`. For `η₀` the motive is `L(3.7.b.a, 6s)`, and the
condition was checked at its 328 critical zeros up to `t = 300` (`EulerHalf`).
-/

namespace OAI

noncomputable section
open scoped Classical BigOperators

namespace Bridge.MotiveHecke
open SevenEighths SevenEighths.HeckeFamily
open Bridge.EulerHalf Bridge.MotiveSpine
open CubicFirstMoment (Eisenstein eisensteinRing theta Residues)
open SevenEighths.ProbePhysical (PrimeIdeal)
local notation "O" => ActualEisensteinCubic.O

/-! ## 1. `O ≃+* Eisenstein` -/

lemma omega_eq_omega3 : CubicFirstMoment.omega = EisensteinEmbedding.omega3 := by
  unfold CubicFirstMoment.omega EisensteinEmbedding.omega3
  have h1 : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]
    norm_num
  have h2 : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub, Real.sin_pi_div_three]
  rw [show 2 * (Real.pi : ℂ) * Complex.I / 3 = ((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, h1, h2]
  push_cast
  ring

lemma eisEmbedding_mem (x : O) : ConcreteTraceCRT.eisEmbedding x ∈ eisensteinRing := by
  obtain ⟨a, b, rfl⟩ := EisensteinEmbedding.exists_ab x
  have h : ConcreteTraceCRT.eisEmbedding (a + b * EisensteinEmbedding.pb.gen : O) =
      (a : ℂ) + (b : ℂ) * EisensteinEmbedding.omega3 :=
    EisensteinEmbedding.embedding_apply_ab _ _ a b
  rw [h, ← omega_eq_omega3]
  exact Subalgebra.add_mem _ (Subalgebra.intCast_mem _ a)
    (Subalgebra.mul_mem _ (Subalgebra.intCast_mem _ b) (Algebra.subset_adjoin (Set.mem_singleton _)))

/-- The embedding, as a ring hom into OpenAI's `Eisenstein = ℤ[ω] ⊂ ℂ`. -/
def toEis : O →+* Eisenstein := ConcreteTraceCRT.eisEmbedding.codRestrict eisensteinRing eisEmbedding_mem

@[simp] lemma toEis_coe (x : O) : ((toEis x : Eisenstein) : ℂ) = ConcreteTraceCRT.eisEmbedding x := rfl

lemma toEis_surjective : Function.Surjective toEis := by
  intro y
  have hle : eisensteinRing ≤ (ConcreteTraceCRT.eisEmbedding.toIntAlgHom).range := by
    apply Algebra.adjoin_le
    intro z hz
    rw [Set.mem_singleton_iff.mp hz]
    exact ⟨EisensteinEmbedding.pb.gen, by
      rw [omega_eq_omega3]
      exact EisensteinEmbedding.embedding_gen _ EisensteinEmbedding.omega3_sq⟩
  obtain ⟨x, hx⟩ := hle y.property
  exact ⟨x, Subtype.ext hx⟩

/-- **`O ≃+* Eisenstein`**, compatible with OpenAI's embedding into `ℂ`. -/
def eisEquiv : O ≃+* Eisenstein :=
  RingEquiv.ofBijective toEis
    ⟨fun _ _ h => ConcreteTraceCRT.eisEmbedding_injective (congrArg Subtype.val h), toEis_surjective⟩

@[simp] lemma eisEquiv_coe (x : O) : ((eisEquiv x : Eisenstein) : ℂ) = ConcreteTraceCRT.eisEmbedding x := rfl

/-! ## 2. Moving `η⁶` to OpenAI's residue characters on `Eisenstein` -/

/-- A multiplicative character moved along a multiplicative equivalence. -/
def mulCharMap {A B : Type*} [CommMonoid A] [CommMonoid B] (φ : A ≃* B) (χ : MulChar A ℂ) : MulChar B ℂ where
  toFun b := χ (φ.symm b)
  map_one' := by simp
  map_mul' a b := by simp
  map_nonunit' b hb := χ.map_nonunit (fun h => hb (by simpa using h.map φ))

local instance : IsPrincipalIdealRing O := IsCyclotomicExtension.Rat.three_pid ActualEisensteinCubic.K

/-- The modulus of `η`, as an Eisenstein integer. -/
def qOf (η : Character) : Eisenstein := eisEquiv (Submodule.IsPrincipal.generator η.modulus)

lemma qOf_ne_zero (η : Character) : qOf η ≠ 0 := by
  unfold qOf
  intro h
  have h0 : Submodule.IsPrincipal.generator η.modulus = 0 :=
    eisEquiv.injective (h.trans (map_zero eisEquiv).symm)
  exact η.modulus_ne_bot ((Submodule.IsPrincipal.eq_bot_iff_generator_eq_zero η.modulus).mpr h0)

lemma modulus_qOf (η : Character) :
    CubicFirstMoment.modulus (qOf η) = η.modulus.map (eisEquiv : O →+* Eisenstein) := by
  unfold CubicFirstMoment.modulus qOf
  conv_rhs => rw [← Ideal.span_singleton_generator η.modulus]
  rw [Ideal.map_span, Set.image_singleton]
  rfl

/-- `O/𝔪_η ≃+* Residues q_η`. -/
def resEquiv (η : Character) : O ⧸ η.modulus ≃+* Residues (qOf η) :=
  Ideal.quotientEquiv η.modulus (CubicFirstMoment.modulus (qOf η)) eisEquiv (modulus_qOf η)

lemma resEquiv_symm_mk (η : Character) (x : O) :
    (resEquiv η).symm (Ideal.Quotient.mk _ (eisEquiv x)) = Ideal.Quotient.mk η.modulus x := by
  rw [RingEquiv.symm_apply_eq]
  rfl

/-- `η⁶` on `Residues q_η`. -/
def chiOf (η : Character) : MulChar (Residues (qOf η)) ℂ :=
  (mulCharMap (resEquiv η).toMulEquiv η.residue) ^ 6

lemma chiOf_mk (η : Character) (x : O) :
    chiOf η (Ideal.Quotient.mk _ (eisEquiv x)) = elementCoeff η x ^ 6 := by
  rw [chiOf, MulChar.pow_apply' _ (by norm_num)]
  change η.residue ((resEquiv η).symm (Ideal.Quotient.mk _ (eisEquiv x))) ^ 6 = _
  rw [resEquiv_symm_mk]
  rfl

/-- `η⁶ · θ_{−6}` is trivial on units: units are sixth roots of unity and `η` kills them. -/
theorem chiOf_unitCompatible (η : Character) : CubicFirstMoment.AngularUnitCompatible (qOf η) (chiOf η) (-6) := by
  intro u
  have hu : (u : Eisenstein) = eisEquiv ((Units.map (eisEquiv.symm : Eisenstein →* O) u : Oˣ) : O) := by
    simp
  have hc : chiOf η (Ideal.Quotient.mk _ (u : Eisenstein)) = 1 := by
    rw [hu, chiOf_mk, elementCoeff, η.unit_trivial, one_pow]
  have ht : theta (-6) (u : Eisenstein) = 1 := by
    have h := CubicFirstMoment.theta_neg_nat_radial_all (u : Eisenstein) 6
    rw [CubicFirstMoment.norm_of_isUnit u.isUnit, Real.one_rpow, Complex.ofReal_one, mul_one] at h
    push_cast at h
    rw [h, ← star_pow]
    have h6 : ((u : Eisenstein) : ℂ) ^ 6 = 1 := by
      have := congrArg (fun v : Eisensteinˣ => ((v : Eisenstein) : ℂ)) (CubicFirstMoment.eisenstein_unit_pow_six u)
      simpa using this
    rw [h6, star_one]
  rw [hc, ht, one_mul]

/-! ## 3. The primitive character, and OpenAI's entire L-function -/

/-- A primitive character inducing `η⁶` (OpenAI's `primitive_residue_conductor_exists`). -/
structure PrimData (η : Character) where
  d : Eisenstein
  ψ : MulChar (Residues d) ℂ
  d_ne : d ≠ 0
  induces : CubicFirstMoment.ResidueCharacterInduces (qOf η) d (chiOf η) ψ
  prim : CubicFirstMoment.PrimitiveResidueCharacter d ψ

lemma primData_nonempty (η : Character) : Nonempty (PrimData η) := by
  obtain ⟨d, ψ, hd, hind, -, hp⟩ :=
    CubicFirstMoment.primitive_residue_conductor_exists (qOf_ne_zero η) (chiOf η)
  exact ⟨⟨d, ψ, hd, hind, hp⟩⟩

/-- The chosen primitive data of `η⁶`. -/
def primData (η : Character) : PrimData η := Classical.choice (primData_nonempty η)

lemma PrimData.unitCompatible {η : Character} (D : PrimData η) :
    CubicFirstMoment.AngularUnitCompatible D.d D.ψ (-6) :=
  D.induces.angular_units (chiOf_unitCompatible η)

/-- **OpenAI's angular Hecke theorem** (`primitiveAngularHeckeInput_proved`) for `ψ θ_{−6}`: an entire `L` equal to the
ideal series on `Re w > 1`. -/
lemma PrimData.entire {η : Character} (D : PrimData η) :
    ∃ L : ℂ → ℂ, Differentiable ℂ L ∧ ∀ w : ℂ, 1 < w.re → L w =
      CubicFirstMoment.normDirichletSeries (CubicFirstMoment.angularResidueIdealChar D.d D.ψ (-6))
        CubicFirstMoment.idealExponentNorm w := by
  obtain ⟨_, L, _, _, hL, hs, _⟩ :=
    CubicFirstMoment.primitiveAngularHeckeInput_proved (-6) D.d D.d_ne D.ψ D.prim D.unitCompatible
      (Or.inl (by norm_num))
  exact ⟨L, hL, hs⟩

/-- The value `ψ(a) θ_{−6}(a)`. -/
def angVal {η : Character} (D : PrimData η) (a : Eisenstein) : ℂ :=
  D.ψ (Ideal.Quotient.mk (CubicFirstMoment.modulus D.d) a) * theta (-6) a

lemma angVal_assoc {η : Character} (D : PrimData η) {x y : Eisenstein} (h : Associated x y) :
    angVal D x = angVal D y :=
  CubicFirstMoment.angular_character_associated D.ψ D.unitCompatible h

lemma angVal_mul {η : Character} (D : PrimData η) (x y : Eisenstein) :
    angVal D (x * y) = angVal D x * angVal D y := by
  unfold angVal
  rw [map_mul, map_mul, CubicFirstMoment.theta_mul]
  ring

lemma angVal_zero {η : Character} (D : PrimData η) : angVal D 0 = 0 := by
  unfold angVal
  simp [theta]

lemma angVal_one {η : Character} (D : PrimData η) : angVal D 1 = 1 := by
  unfold angVal
  rw [map_one, map_one, CubicFirstMoment.theta_one, one_mul]

lemma angVal_norm_le {η : Character} (D : PrimData η) (a : Eisenstein) : ‖angVal D a‖ ≤ 1 := by
  unfold angVal
  rw [norm_mul]
  have h1 := CubicFirstMoment.residueChar_norm_le_one D.d_ne D.ψ (Ideal.Quotient.mk _ a)
  have h2 : ‖theta (-6) a‖ ≤ 1 := by
    by_cases ha : a = 0
    · subst ha; simp [theta]
    · rw [CubicFirstMoment.norm_theta ha]
  calc ‖D.ψ (Ideal.Quotient.mk _ a)‖ * ‖theta (-6) a‖ ≤ 1 * 1 :=
        mul_le_mul h1 h2 (norm_nonneg _) zero_le_one
    _ = 1 := one_mul 1

lemma generator_assoc (I : Ideal O) (x : O) (h : I = Ideal.span {x}) :
    Associated (Submodule.IsPrincipal.generator I) x :=
  Ideal.span_singleton_eq_span_singleton.mp ((Ideal.span_singleton_generator I).trans h)

/-- **The primitive character on ideals of `O`**: `I ↦ ψ(gI) θ_{−6}(gI)` for any generator `gI`. -/
def psiO {η : Character} (D : PrimData η) : Ideal O →*₀ ℂ where
  toFun I := angVal D (eisEquiv (Submodule.IsPrincipal.generator I))
  map_zero' := by
    have : Submodule.IsPrincipal.generator (⊥ : Ideal O) = 0 :=
      (Submodule.IsPrincipal.eq_bot_iff_generator_eq_zero ⊥).mp rfl
    change angVal D (eisEquiv (Submodule.IsPrincipal.generator (⊥ : Ideal O))) = 0
    rw [this, map_zero, angVal_zero]
  map_one' := by
    have h := generator_assoc (1 : Ideal O) 1 (by rw [Ideal.one_eq_top, Ideal.span_singleton_one])
    change angVal D (eisEquiv (Submodule.IsPrincipal.generator (1 : Ideal O))) = 1
    rw [angVal_assoc D (h.map eisEquiv), map_one, angVal_one]
  map_mul' I J := by
    have h := generator_assoc (I * J) (Submodule.IsPrincipal.generator I * Submodule.IsPrincipal.generator J)
      (by rw [← Ideal.span_singleton_mul_span_singleton, Ideal.span_singleton_generator,
        Ideal.span_singleton_generator])
    change angVal D (eisEquiv (Submodule.IsPrincipal.generator (I * J))) =
      angVal D (eisEquiv (Submodule.IsPrincipal.generator I)) * angVal D (eisEquiv (Submodule.IsPrincipal.generator J))
    rw [angVal_assoc D (h.map eisEquiv), map_mul, angVal_mul]

lemma psiO_apply {η : Character} (D : PrimData η) (I : Ideal O) :
    psiO D I = angVal D (eisEquiv (Submodule.IsPrincipal.generator I)) := rfl

lemma psiO_span {η : Character} (D : PrimData η) (x : O) : psiO D (Ideal.span {x}) = angVal D (eisEquiv x) := by
  rw [psiO_apply]
  exact angVal_assoc D ((generator_assoc _ x rfl).map eisEquiv)

lemma psiO_norm_le {η : Character} (D : PrimData η) (I : Ideal O) : ‖psiO D I‖ ≤ 1 := angVal_norm_le D _

/-! ## 4. The ideal series of `ψ_O` is OpenAI's angular series -/

lemma generator_ne_zero {I : Ideal O} (hI : I ≠ ⊥) : Submodule.IsPrincipal.generator I ≠ 0 :=
  fun h => hI ((Submodule.IsPrincipal.eq_bot_iff_generator_eq_zero I).mpr h)

lemma eisEquiv_generator_ne_zero {I : Ideal O} (hI : I ≠ ⊥) : eisEquiv (Submodule.IsPrincipal.generator I) ≠ 0 :=
  fun h => generator_ne_zero hI (eisEquiv.injective (h.trans (map_zero eisEquiv).symm))

/-- Nonzero ideals of `O` to OpenAI's exponent vectors. -/
def expOf (I : {I : Ideal O // I ≠ ⊥}) : CubicFirstMoment.EisensteinIdealExponent :=
  CubicFirstMoment.idealExponentOf (eisEquiv (Submodule.IsPrincipal.generator I.val))

lemma expOf_assoc (I : {I : Ideal O // I ≠ ⊥}) :
    Associated (CubicFirstMoment.idealExponentGenerator (expOf I)) (eisEquiv (Submodule.IsPrincipal.generator I.val)) :=
  CubicFirstMoment.idealExponentOf_associated (eisEquiv_generator_ne_zero I.property)

lemma expOf_injective : Function.Injective expOf := by
  intro I J h
  have hI := expOf_assoc I
  have hJ := expOf_assoc J
  rw [h] at hI
  have hIJ : Associated (eisEquiv (Submodule.IsPrincipal.generator I.val))
      (eisEquiv (Submodule.IsPrincipal.generator J.val)) := hI.symm.trans hJ
  have hg : Associated (Submodule.IsPrincipal.generator I.val) (Submodule.IsPrincipal.generator J.val) := by
    simpa using hIJ.map eisEquiv.symm
  apply Subtype.ext
  rw [← Ideal.span_singleton_generator I.val, ← Ideal.span_singleton_generator J.val]
  exact Ideal.span_singleton_eq_span_singleton.mpr hg

lemma expOf_surjective : Function.Surjective expOf := by
  intro ν
  have hg := CubicFirstMoment.idealExponentGenerator_ne_zero ν
  set x : O := eisEquiv.symm (CubicFirstMoment.idealExponentGenerator ν) with hx
  have hx0 : x ≠ 0 := by
    intro h
    apply hg
    have := congrArg eisEquiv h
    simpa [hx] using this
  refine ⟨⟨Ideal.span {x}, Ideal.span_singleton_eq_bot.not.mpr hx0⟩, ?_⟩
  have ha : Associated (eisEquiv (Submodule.IsPrincipal.generator (Ideal.span {x})))
      (CubicFirstMoment.idealExponentGenerator ν) := by
    have := (generator_assoc (Ideal.span {x}) x rfl).map eisEquiv
    simpa [hx] using this
  unfold expOf
  rw [CubicFirstMoment.idealExponentOf_eq_of_associated
    (eisEquiv_generator_ne_zero (Ideal.span_singleton_eq_bot.not.mpr hx0)) hg ha,
    CubicFirstMoment.idealExponentOf_generator]

lemma expOf_norm (I : {I : Ideal O // I ≠ ⊥}) :
    CubicFirstMoment.idealExponentNorm (expOf I) = (Ideal.absNorm I.val : ℝ) := by
  unfold expOf
  rw [CubicFirstMoment.idealExponentOf_norm (eisEquiv_generator_ne_zero I.property)]
  unfold CubicFirstMoment.norm
  rw [eisEquiv_coe, ← Complex.sq_norm, ActualEisensteinCubic.eisEmbedding_norm_sq_eq_absNorm_span,
    Ideal.span_singleton_generator]

lemma expOf_coeff {η : Character} (D : PrimData η) (I : {I : Ideal O // I ≠ ⊥}) :
    CubicFirstMoment.angularResidueIdealChar D.d D.ψ (-6) (expOf I) = psiO D I.val := by
  rw [psiO_apply, ← angVal_assoc D (expOf_assoc I)]
  rfl

/-- **The two series agree, term by term.** OpenAI's angular series over exponent vectors equals OpenAI's ideal series
of `ψ_O` over ideals of `O`. -/
theorem series_psiO_eq {η : Character} (D : PrimData η) (w : ℂ) :
    IdealEuler.series (psiO D) w = CubicFirstMoment.normDirichletSeries
      (CubicFirstMoment.angularResidueIdealChar D.d D.ψ (-6)) CubicFirstMoment.idealExponentNorm w := by
  unfold IdealEuler.series CubicFirstMoment.normDirichletSeries
  rw [← expOf_injective.tsum_eq (by rw [expOf_surjective.range_eq]; exact Set.subset_univ _)]
  rw [← tsum_subtype_eq_of_support_subset (s := {I : Ideal O | I ≠ ⊥})]
  · apply tsum_congr
    intro I
    rw [expOf_coeff, expOf_norm]
    change psiO D I.val * CubicEisenstein.fullIdealWeight w I.val = _
    unfold CubicEisenstein.fullIdealWeight
    have hI0 : (I.val : Ideal O) ≠ 0 := by
      rw [Ideal.zero_eq_bot]; exact I.property
    rw [ite_eq_right hI0, Complex.ofReal_natCast]
  · intro I hI
    by_contra h
    apply hI
    have h0 : I = ⊥ := not_not.mp h
    change psiO D I * CubicEisenstein.fullIdealWeight w I = 0
    rw [h0, ← Ideal.zero_eq_bot, map_zero, zero_mul]

/-! ## 5. Off a finite set the motive's prime values are `ψ_O`'s -/

/-- The exceptional primes: `S`, the ramified prime `(λ)`, and the primes dividing `𝔪_η`. -/
def exceptional (S : Finset (Ideal O)) (η : Character) : Finset (Ideal O) :=
  S ∪ {Ideal.span {ActualEisensteinCubic.lambda}} ∪
    (UniqueFactorizationMonoid.normalizedFactors η.modulus).toFinset

lemma prime_maximal (P : PrimeIdeal) : P.val.IsMaximal :=
  (Ideal.isPrime_of_prime P.property).isMaximal P.property.ne_zero

lemma modulus_ne_zero (η : Character) : η.modulus ≠ 0 := by
  rw [Ideal.zero_eq_bot]; exact η.modulus_ne_bot

lemma not_modulus_le {S : Finset (Ideal O)} {η : Character} {P : PrimeIdeal}
    (hP : P.val ∉ exceptional S η) : ¬ η.modulus ≤ P.val := by
  intro hle
  obtain ⟨Q, hQ, hPQ⟩ := UniqueFactorizationMonoid.exists_mem_normalizedFactors_of_dvd (modulus_ne_zero η)
    P.property.irreducible (Ideal.dvd_iff_le.mpr hle)
  rw [associated_iff_eq] at hPQ
  exact hP (Finset.mem_union_right _ (Multiset.mem_toFinset.mpr (hPQ ▸ hQ)))

lemma lambda_not_mem {S : Finset (Ideal O)} {η : Character} {P : PrimeIdeal}
    (hP : P.val ∉ exceptional S η) : ActualEisensteinCubic.lambda ∉ P.val := by
  intro hl
  have hle : Ideal.span {ActualEisensteinCubic.lambda} ≤ P.val := (Ideal.span_singleton_le_iff_mem _).mpr hl
  have hl0 : ActualEisensteinCubic.lambda ≠ 0 := PrimaryIdealUnitReindex.lambda_prime_actual.ne_zero
  have hmax : (Ideal.span {ActualEisensteinCubic.lambda}).IsMaximal :=
    ((Ideal.span_singleton_prime hl0).mpr PrimaryIdealUnitReindex.lambda_prime_actual).isMaximal
      (Ideal.span_singleton_eq_bot.not.mpr hl0)
  have heq := hmax.eq_of_le (prime_maximal P).ne_top hle
  exact hP (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_singleton.mpr heq.symm)))

lemma pgen_ne_zero {S : Finset (Ideal O)} {η : Character} {P : PrimeIdeal}
    (hP : P.val ∉ exceptional S η) : CompletedGauss.primaryGenerator P.val ≠ 0 := by
  apply PrimaryIdealUnitReindex.primaryGenerator_ne_zero_of_good_factors P.val P.property.ne_zero
  intro Q hQ
  rw [UniqueFactorizationMonoid.normalizedFactors_irreducible P.property.irreducible, normalize_eq,
    Multiset.mem_singleton] at hQ
  rw [hQ]
  exact lambda_not_mem hP

lemma angularFactor_star_pow_six {p : O} (hp : p ≠ 0) :
    star (FiniteGaussPhase.angularFactor p) ^ 6 = theta (-6) (eisEquiv p) := by
  unfold FiniteGaussPhase.angularFactor theta
  rw [eisEquiv_coe]
  set z : ℂ := ConcreteTraceCRT.eisEmbedding p / (‖ConcreteTraceCRT.eisEmbedding p‖ : ℂ) with hz
  have hne : ConcreteTraceCRT.eisEmbedding p ≠ 0 := ConcreteTraceCRT.eisEmbedding_ne_zero hp
  have hn : ‖z‖ = 1 := by
    rw [hz, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_norm, div_self (norm_ne_zero_iff.mpr hne)]
  change (starRingEnd ℂ) z ^ 6 = z ^ (-6 : ℤ)
  rw [← Complex.inv_eq_conj hn, inv_pow, zpow_neg, zpow_ofNat]

lemma actualAPhase_zero (η : Character) : ProbeEuler.actualAPhase η 0 = 0 := by
  unfold ProbeEuler.actualAPhase FiniteGaussPhase.angularFactor
  simp

/-- **Off the exceptional set, the motive's prime value is `ψ_O(𝔭)`.** -/
theorem aph_eq_psiO {S : Finset (Ideal O)} {η : Character} (D : PrimData η) {P : PrimeIdeal}
    (hP : P.val ∉ exceptional S η) : aph η P = psiO D P.val := by
  set p := CompletedGauss.primaryGenerator P.val with hpdef
  have hp0 : p ≠ 0 := pgen_ne_zero hP
  have hspan : Ideal.span {p} = P.val := (CompletedGauss.primaryGenerator_spec P.val hp0).1
  have hcop : IsCoprime (qOf η) (eisEquiv p) := by
    have h1 : IsCoprime η.modulus P.val := by
      rw [Ideal.isCoprime_iff_sup_eq]
      by_contra hne
      have := (prime_maximal P).eq_of_le hne le_sup_right
      exact not_modulus_le hP (le_sup_left.trans this.symm.le)
    rw [← Ideal.span_singleton_generator η.modulus, ← hspan, Ideal.isCoprime_span_singleton_iff] at h1
    exact h1.map (eisEquiv : O →+* Eisenstein)
  have hchi : elementCoeff η p ^ 6 = D.ψ (Ideal.Quotient.mk _ (eisEquiv p)) := by
    rw [← chiOf_mk]
    exact (D.induces.2 _ hcop).symm
  calc aph η P = star (FiniteGaussPhase.angularFactor p) ^ 6 * elementCoeff η p ^ 6 := rfl
    _ = theta (-6) (eisEquiv p) * D.ψ (Ideal.Quotient.mk _ (eisEquiv p)) := by
        rw [angularFactor_star_pow_six hp0, hchi]
    _ = angVal D (eisEquiv p) := mul_comm _ _
    _ = psiO D P.val := by rw [← psiO_span D p, hspan]

/-- **At an exceptional prime outside `S` the motive's prime value is `0`.** -/
theorem aph_eq_zero {S : Finset (Ideal O)} {η : Character} {P : PrimeIdeal}
    (hS : P.val ∉ S) (hT : P.val ∈ exceptional S η) : aph η P = 0 := by
  unfold aph
  rcases Finset.mem_union.mp hT with h | h
  · rcases Finset.mem_union.mp h with h | h
    · exact absurd h hS
    · rw [Finset.mem_singleton.mp h]
      have : CompletedGauss.primaryGenerator (Ideal.span {ActualEisensteinCubic.lambda}) = 0 := by
        by_contra hne
        exact (PrimaryIdealUnitReindex.primaryGenerator_span_ne_zero_iff _).mp hne (dvd_refl _)
      rw [this, actualAPhase_zero]
  · have hle : η.modulus ≤ P.val :=
      ((Ideal.mem_normalizedFactors_iff (modulus_ne_zero η)).mp (Multiset.mem_toFinset.mp h)).2
    by_cases hp0 : CompletedGauss.primaryGenerator P.val = 0
    · rw [hp0, actualAPhase_zero]
    have hspan := (CompletedGauss.primaryGenerator_spec P.val hp0).1
    have hmem : CompletedGauss.primaryGenerator P.val ∈ P.val := by
      have h := Ideal.mem_span_singleton_self (CompletedGauss.primaryGenerator P.val)
      rwa [hspan] at h
    have hnu : ¬ IsUnit (Ideal.Quotient.mk η.modulus (CompletedGauss.primaryGenerator P.val)) := by
      intro hu
      have hu' := hu.map (Ideal.Quotient.factor hle)
      rw [Ideal.Quotient.factor_mk, (Ideal.Quotient.eq_zero_iff_mem).mpr hmem, isUnit_zero_iff,
        Ideal.Quotient.zero_eq_one_iff] at hu'
      exact (prime_maximal P).ne_top hu'
    unfold ProbeEuler.actualAPhase
    rw [show HeckeFamily.elementCoeff η (CompletedGauss.primaryGenerator P.val) = 0 from
      η.residue.map_nonunit hnu]
    simp

/-! ## 6. `M_S = L(ψ_O, 6s − 3) · (finite Euler polynomial)` -/

/-- The exceptional primes, as prime ideals. -/
def excPrimes (S : Finset (Ideal O)) (η : Character) : Finset PrimeIdeal :=
  (exceptional S η).subtype (fun I => Prime I)

lemma mem_excPrimes {S : Finset (Ideal O)} {η : Character} {P : PrimeIdeal} :
    P ∈ excPrimes S η ↔ P.val ∈ exceptional S η := Finset.mem_subtype

/-- **The motive's Euler product is OpenAI's ideal series of `ψ_O` times a finite Euler polynomial**, on `Re s > 2/3`. -/
theorem motiveProduct_eq_series_mul {S : Finset (Ideal O)} {η : Character} (D : PrimData η) {s : ℂ}
    (hs : 2 / 3 < s.re) :
    motiveProduct S η s = IdealEuler.series (psiO D) (6 * s - 3) *
      ∏ P ∈ excPrimes S η, (1 - IdealEuler.weighted (psiO D) (6 * s - 3) P.val) := by
  have hw : 1 < (6 * s - 3).re := by simp; linarith
  set w := 6 * s - 3 with hwdef
  set f : PrimeIdeal → ℂ := fun P => (1 - IdealEuler.weighted (psiO D) w P.val)⁻¹ with hf
  have hfne : ∀ P, f P ≠ 0 := fun P =>
    inv_ne_zero (IdealEuler.local_factor_ne_zero _ (psiO_norm_le D) w (by linarith) P)
  set h : PrimeIdeal → ℂ := fun P => if P ∈ excPrimes S η then f P else 1 with hh
  set g : PrimeIdeal → ℂ := fun P => if P ∈ excPrimes S η then 1 else f P with hg
  have hfgh : ∀ P, f P = g P * h P := by
    intro P
    simp only [hg, hh]
    split_ifs <;> simp
  have hhm : Multipliable h := multipliable_of_ne_finset_one (s := excPrimes S η)
    (fun P hP => by simp only [hh]; rw [ite_eq_right hP])
  have hhinv : Multipliable (fun P => (h P)⁻¹) := multipliable_of_ne_finset_one (s := excPrimes S η)
    (fun P hP => by simp only [hh]; rw [ite_eq_right hP, inv_one])
  have hfm : Multipliable f := (IdealEuler.euler_hasProd _ (psiO_norm_le D) w hw).multipliable
  have hgm : Multipliable g := by
    refine (hfm.mul hhinv).congr (fun P => ?_)
    simp only [hg, hh]
    split_ifs
    · exact mul_inv_cancel₀ (hfne P)
    · rw [inv_one, mul_one]
  have hhprod : ∏' P, h P = ∏ P ∈ excPrimes S η, f P := by
    rw [tprod_eq_prod (s := excPrimes S η) (fun P hP => by simp only [hh]; rw [ite_eq_right hP])]
    exact Finset.prod_congr rfl (fun P hP => by simp only [hh]; rw [ite_eq_left hP])
  have hseries : IdealEuler.series (psiO D) w = (∏' P, g P) * ∏ P ∈ excPrimes S η, f P := by
    rw [IdealEuler.series_euler _ (psiO_norm_le D) w hw, ← hhprod, ← hgm.tprod_mul hhm]
    exact tprod_congr hfgh
  have hmot : motiveProduct S η s = ∏' P, g P := by
    unfold motiveProduct
    rw [← tprod_subtype_eq_of_mulSupport_subset (f := g) (s := {P : PrimeIdeal | P.val ∉ S})]
    · apply tprod_congr
      intro P
      have hPS : P.val.val ∉ S := P.property
      simp only [hg]
      by_cases hT : P.val ∈ excPrimes S η
      · rw [ite_eq_left hT, motiveFactor, aph_eq_zero hPS (mem_excPrimes.mp hT), zero_mul, sub_zero, inv_one]
      · rw [ite_eq_right hT, motiveFactor, aph_eq_psiO D (mem_excPrimes.not.mp hT), hf]
        simp only
        change (1 - psiO D P.val.val * (nrm P.val : ℂ) ^ (3 - 6 * s))⁻¹ =
          (1 - psiO D P.val.val * CubicEisenstein.fullIdealWeight w P.val.val)⁻¹
        unfold CubicEisenstein.fullIdealWeight
        rw [ite_eq_right P.val.property.ne_zero, hwdef, show -(6 * s - 3) = 3 - 6 * s by ring]
        simp only [nrm, Complex.ofReal_natCast]
    · intro P hP
      by_contra hPS
      apply hP
      have hPS' : P.val ∈ S := not_not.mp hPS
      simp only [hg]
      rw [ite_eq_left (mem_excPrimes.mpr (Finset.mem_union_left _ (Finset.mem_union_left _ hPS')))]
  have hone : ∀ Q ∈ excPrimes S η, f Q * (1 - IdealEuler.weighted (psiO D) w Q.val) = 1 := fun Q _ =>
    inv_mul_cancel₀ (IdealEuler.local_factor_ne_zero _ (psiO_norm_le D) w (by linarith) Q)
  rw [hmot, hseries, mul_assoc, ← Finset.prod_mul_distrib, Finset.prod_congr rfl hone, Finset.prod_const_one,
    mul_one]

/-! ## 7. The continuation -/

/-- OpenAI's entire `L` for the primitive angular character `ψ θ_{−6}` of `η`. -/
def primL (η : Character) : ℂ → ℂ := Classical.choose (primData η).entire

lemma primL_differentiable (η : Character) : Differentiable ℂ (primL η) :=
  (Classical.choose_spec (primData η).entire).1

lemma primL_eq (η : Character) {w : ℂ} (hw : 1 < w.re) :
    primL η w = IdealEuler.series (psiO (primData η)) w := by
  rw [series_psiO_eq]
  exact (Classical.choose_spec (primData η).entire).2 w hw

/-- The finite Euler polynomial at the exceptional primes. -/
def excFactor (S : Finset (Ideal O)) (η : Character) (s : ℂ) : ℂ :=
  ∏ P ∈ excPrimes S η, (1 - psiO (primData η) P.val * (Ideal.absNorm P.val : ℂ) ^ (-(6 * s - 3)))

/-- **The continued motive factor**: `L(ψ θ_{−6}, 6s − 3)` times the exceptional Euler polynomial. Entire. -/
def motiveL (S : Finset (Ideal O)) (η : Character) (s : ℂ) : ℂ :=
  primL η (6 * s - 3) * excFactor S η s

lemma excFactor_differentiable (S : Finset (Ideal O)) (η : Character) : Differentiable ℂ (excFactor S η) := by
  unfold excFactor
  apply Differentiable.fun_finsetProd
  intro P _
  have hN : (Ideal.absNorm P.val : ℂ) ≠ 0 := by
    exact_mod_cast (Ideal.absNorm_eq_zero_iff.not.mpr P.property.ne_zero)
  fun_prop (disch := exact Or.inl hN)

theorem motiveL_differentiable (S : Finset (Ideal O)) (η : Character) : Differentiable ℂ (motiveL S η) := by
  unfold motiveL
  exact ((primL_differentiable η).comp ((differentiable_id.const_mul 6).sub_const 3)).mul
    (excFactor_differentiable S η)

/-- **`motiveL = M_S` on `Re s > 2/3`.** -/
theorem motiveL_eq (S : Finset (Ideal O)) (η : Character) {s : ℂ} (hs : 2 / 3 < s.re) :
    motiveL S η s = motiveProduct S η s := by
  have hw : 1 < (6 * s - 3).re := by simp; linarith
  rw [motiveProduct_eq_series_mul (primData η) hs, motiveL, primL_eq η hw, excFactor]
  congr 1
  apply Finset.prod_congr rfl
  intro P _
  change _ = 1 - psiO (primData η) P.val * CubicEisenstein.fullIdealWeight (6 * s - 3) P.val
  unfold CubicEisenstein.fullIdealWeight
  rw [ite_eq_right P.property.ne_zero]

/-- **Hecke's continuation, proved:** `motiveL` continues `M_S` to all of `ℂ`, so to `Re s > θ` for every `θ`. -/
theorem motiveContinuation (S : Finset (Ideal O)) (η : Character) (θ : ℝ) :
    MotiveContinuationAt θ S η (motiveL S η) :=
  ⟨(motiveL_differentiable S η).differentiableOn.analyticOnNhd (Complex.isOpen_re_gt θ),
    fun _ hs => motiveL_eq S η hs⟩

/-- The exceptional Euler polynomial has no zero on `Re s > ½`. -/
theorem excFactor_ne_zero (S : Finset (Ideal O)) (η : Character) {s : ℂ} (hs : 1 / 2 < s.re) :
    excFactor S η s ≠ 0 := by
  unfold excFactor
  rw [Finset.prod_ne_zero_iff]
  intro P _
  have hw : 0 < (6 * s - 3).re := by simp; linarith
  have h := IdealEuler.local_factor_ne_zero _ (psiO_norm_le (primData η)) (6 * s - 3) hw P
  change 1 - psiO (primData η) P.val * CubicEisenstein.fullIdealWeight (6 * s - 3) P.val ≠ 0 at h
  unfold CubicEisenstein.fullIdealWeight at h
  rwa [ite_eq_right P.property.ne_zero] at h

/-- **On `Re s > ½` the continued motive vanishes exactly where OpenAI's `L(ψ θ_{−6}, 6s − 3)` does.** -/
theorem motiveL_ne_zero_iff (S : Finset (Ideal O)) (η : Character) {s : ℂ} (hs : 1 / 2 < s.re) :
    motiveL S η s ≠ 0 ↔ primL η (6 * s - 3) ≠ 0 := by
  unfold motiveL
  constructor
  · intro h h0
    exact h (by rw [h0, zero_mul])
  · intro h
    exact mul_ne_zero h (excFactor_ne_zero S η hs)

/-! ## 8. Clause 1′ is exactly the no-common-zero condition -/

/-- **The no-common-zero condition at `θ`:** for every primitive `η`, OpenAI's `L(ψ_η θ_{−6}, 6s − 3)` does not vanish
at a zero of `L(η, s)` with `θ < Re s ≤ 2/3`. -/
def NoCommonZeroAt (θ : ℝ) : Prop :=
  ∀ η : Character, FiniteFourier.IsPrimitiveOnIdeals η.residue →
    ∀ s : ℂ, θ < s.re → s.re ≤ 2 / 3 → LFunction η s = 0 → primL η (6 * s - 3) ≠ 0

/-- Any two continuations of `M_S` to `Re s > θ` agree there (identity theorem). -/
theorem continuationAt_unique {θ : ℝ} {S : Finset (Ideal O)} {η : Character} {L₁ L₂ : ℂ → ℂ}
    (h₁ : MotiveContinuationAt θ S η L₁) (h₂ : MotiveContinuationAt θ S η L₂) :
    Set.EqOn L₁ L₂ {s : ℂ | θ < s.re} := by
  set z₀ : ℂ := ((max θ (2 / 3) + 1 : ℝ) : ℂ) with hz₀
  have hz : max θ (2 / 3) < z₀.re := by simp [hz₀]
  apply h₁.1.eqOn_of_preconnected_of_eventuallyEq h₂.1 (convex_halfSpace_re_gt θ).isPreconnected
    (z₀ := z₀) (lt_of_le_of_lt (le_max_left _ _) hz)
  filter_upwards [(Complex.isOpen_re_gt (2 / 3)).mem_nhds (lt_of_le_of_lt (le_max_right _ _) hz)] with s hs
  exact (h₁.2 s hs).trans (h₂.2 s hs).symm

/-- **Clause 1′ at `θ ≥ ½` is equivalent to the no-common-zero condition**, for every exclusion set `S`. The motive's
continuation is no longer an input. -/
theorem motiveClauseAt_iff {θ : ℝ} (hθ : 1 / 2 ≤ θ) (S : Finset (Ideal O)) :
    MotiveClauseAt θ S ↔ NoCommonZeroAt θ := by
  constructor
  · intro h η hp s hs h23 hz
    obtain ⟨L, hL, hLz⟩ := h η hp
    have heq := continuationAt_unique hL (motiveContinuation S η θ) hs
    rw [← motiveL_ne_zero_iff S η (lt_of_le_of_lt hθ hs), ← heq]
    exact hLz s hs h23 hz
  · intro h η hp
    refine ⟨motiveL S η, motiveContinuation S η θ, fun s hs h23 hz => ?_⟩
    rw [motiveL_ne_zero_iff S η (lt_of_le_of_lt hθ hs)]
    exact h η hp s hs h23 hz

/-! ## 9. The spine -/

/-- **The photon split at `θ` with clause 1 reduced to the no-common-zero condition.** -/
def PhotonSplitZeroAt (θ c : ℝ) : Prop :=
  NoCommonZeroAt θ ∧ PhotonSplitThreeAt θ c

theorem photonSplitMotiveAt_of_zero {θ c : ℝ} (hθ : 1 / 2 ≤ θ) (h : PhotonSplitZeroAt θ c) :
    PhotonSplitMotiveAt θ c := by
  intro hβ
  obtain ⟨ω, σ, hω, hωβ, hσ, Δ, D, F, hlow, hprin, hfree⟩ := h.2 hβ
  exact ⟨ω, σ, hω, hωβ, hσ, Δ, D, F, (motiveClauseAt_iff hθ F.S).mpr h.1, hlow, hprin, hfree⟩

/-- **`β ≤ θ` from the no-common-zero condition and the three probe clauses**, `½ ≤ θ ≤ 41999/48000`. -/
theorem beta_le_of_photonSplitZeroAt {θ c : ℝ} (hθ0 : 1 / 2 ≤ θ) (hθ : θ ≤ 41999 / 48000)
    (h : PhotonSplitZeroAt θ c) : HeckeZeroSupremum.beta ≤ θ :=
  beta_le_of_photonSplitMotiveAt hθ0 hθ (photonSplitMotiveAt_of_zero hθ0 h)

/-- **RH for `ζ` from the no-common-zero condition at `½` and the three probe clauses at `½`.** -/
theorem rh_of_photonSplitZero_half {c : ℝ} (h : PhotonSplitZeroAt (1 / 2) c) (s : ℂ) (hs : 1 / 2 < s.re) :
    riemannZeta s ≠ 0 :=
  zeta_ne_zero_of_photonSplitMotiveAt le_rfl (by norm_num) (photonSplitMotiveAt_of_zero le_rfl h) s hs

theorem riemannHypothesis_of_photonSplitZero_half {c : ℝ} (h : PhotonSplitZeroAt (1 / 2) c) :
    RiemannHypothesis :=
  CMTower.riemannHypothesis_of_zeta_ne_zero (rh_of_photonSplitZero_half h)

/-- The no-common-zero condition holds vacuously above `2/3`. -/
theorem noCommonZeroAt_of_two_thirds_le {θ : ℝ} (hθ : 2 / 3 ≤ θ) : NoCommonZeroAt θ :=
  fun _ _ _ hs h23 => absurd (lt_of_le_of_lt hθ hs) (not_lt.mpr h23)

end Bridge.MotiveHecke

end

end OAI

#print axioms OAI.Bridge.MotiveHecke.eisEquiv
#print axioms OAI.Bridge.MotiveHecke.chiOf_unitCompatible
#print axioms OAI.Bridge.MotiveHecke.series_psiO_eq
#print axioms OAI.Bridge.MotiveHecke.aph_eq_psiO
#print axioms OAI.Bridge.MotiveHecke.aph_eq_zero
#print axioms OAI.Bridge.MotiveHecke.motiveProduct_eq_series_mul
#print axioms OAI.Bridge.MotiveHecke.motiveContinuation
#print axioms OAI.Bridge.MotiveHecke.motiveL_ne_zero_iff
#print axioms OAI.Bridge.MotiveHecke.motiveClauseAt_iff
#print axioms OAI.Bridge.MotiveHecke.beta_le_of_photonSplitZeroAt
#print axioms OAI.Bridge.MotiveHecke.rh_of_photonSplitZero_half
#print axioms OAI.Bridge.MotiveHecke.riemannHypothesis_of_photonSplitZero_half
