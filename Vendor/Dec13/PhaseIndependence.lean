-- VENDORED from intake/raw/plans_2026-12-13/phase_independence/PhaseIndependence.lean@6ce172894 (whole file; commit 6ce172894, plans 2026-12-13/phase independence: PhaseIndependence): the module laid out at Gate A as Plans.Dec13.PhaseIndependence, minus the
-- declarations frozen in ['Def_U64_PhaseIndependence'], namespaces {} applied, node theorems renamed `_vendored`.
-- Generator: scripts/pipeline/vendor.py unit64. Do not edit; regenerate.
import Mathlib
import Vendor.Dec13.OAIStatements
import Vendor.Whole.Nov07.KerrComplexTime
import Definitions.Def_U64_OAIStatements
import Definitions.Def_U64_PhaseIndependence

/-!
# PhaseIndependence: the golden twist, `e`, `π`, `φ^e` and the Hecke angles under OpenAI's transcendence statements

Tom, 2026-12-13: "what if it is phi that connects them phi^e using the old diophantine work and euler's identities".

Unconditional (Mathlib and the record only):
* `algebraicIndependent_mul_const`, `algebraicIndependent_rat_mul`: algebraic independence survives nonzero algebraic
  scalings of the members; `algebraicIndependent_of_le_trdeg`: a transcendence-degree bound on `ℚ(T)` and generators of `T`
  algebraic over `ℚ[x]` give algebraic independence of `x` (the bookkeeping that turns Schanuel into independence).
* `euler_bridge`: `φ = 2 cos(π/5) = e^{iπ/5} + e^{−iπ/5}`, `sinh(log φ) = ½`, `cosh(log φ) = √5/2`, `e^{log φ} = φ`,
  `e^{iπ} = −1`, and both `φ` and `e^{iπ/5}` are algebraic: `φ` is where the circle angle `π/5` and the hyperbolic angle
  `log φ` meet. `golden_kerr_touch_sinh`: the golden Kerr hole's touch angle (`RH.KerrComplexTime.golden_touch`) has
  `sinh = ½`.
* `exp_angle_mem_qbar`, `hecke_angle`: a Hecke value `λ = 2√q cos θ` with `λ`, `q` algebraic has `e^{iθ}` algebraic (a root of
  `z² − (λ/√q) z + 1`); `golden_matter_angles`: the five eigenvalues of the golden-twist matter give such angles.
* `relation_iff_multiplicative`: an integer relation `Σ nⱼ θⱼ ∈ πℤ` holds exactly when `Π (e^{iθⱼ})^{nⱼ} = ±1`.

Doors (OpenAI's statements, `OAIStatements.lean`, as hypotheses):
* `golden_twist_of_logIndependence`: `log φ` and `π` are algebraically independent over `ℚ`; `golden_kerr_touch_pi`: so are
  the golden Kerr touch and `π`.
* `transcendental_e_add_pi_of_ePi`: `e + π` is transcendental.
* `phi_rpow_e_of_schanuel`: `log φ`, `e`, `φ^e`, `π` are algebraically independent over `ℚ`; `transcendental_phi_rpow_e`:
  `φ^e` is transcendental. The `ℚ`-linear independence of `(1, log φ, e log φ, iπ)` that Schanuel needs is proved from
  Schanuel itself (`transcendental_log_goldenRatio_of_schanuel`, `log_pi_e_of_schanuel`), not assumed.
* `holonomy_of_logIndependence`: `ℚ`-linearly independent Hecke angles `θⱼ` together with `π` are algebraically independent.
-/

set_option autoImplicit false

noncomputable section

namespace RH.PhaseIndependence

open scoped Real Complex
open Complex Polynomial IntermediateField

local notation "ℚ̄" => algebraicClosure ℚ ℂ

/-! ## 1. Algebraic independence under substitution and scaling -/

/-- Composing an algebraically independent family with an injective substitution `Xᵢ ↦ σ(Xᵢ)` gives an algebraically
independent family. On the phase route: the scalings and shifts below are such substitutions. -/
theorem algebraicIndependent_subst_vendored {ι R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    {x : ι → A} (hx : AlgebraicIndependent R x)
    (σ : MvPolynomial ι R →ₐ[R] MvPolynomial ι R) (hσ : Function.Injective σ) :
    AlgebraicIndependent R (fun i => MvPolynomial.aeval x (σ (MvPolynomial.X i))) := by
  have h : (MvPolynomial.aeval (fun i => MvPolynomial.aeval x (σ (MvPolynomial.X i))) :
      MvPolynomial ι R →ₐ[R] A) = (MvPolynomial.aeval x).comp σ :=
    MvPolynomial.algHom_ext fun i => by simp
  show Function.Injective _
  rw [h]
  exact (show Function.Injective (MvPolynomial.aeval x : MvPolynomial ι R →ₐ[R] A) from hx).comp hσ

/-- Multiplying each member of an algebraically independent family by a nonzero scalar of the base field keeps it
algebraically independent. On the phase route: `touch (p + 1) = ½ log p` and `iπ/5 ↦ π` are such scalings. -/
theorem algebraicIndependent_mul_const_vendored {ι K A : Type*} [Field K] [CommRing A] [Algebra K A]
    {x : ι → A} (hx : AlgebraicIndependent K x) (c : ι → K) (hc : ∀ i, c i ≠ 0) :
    AlgebraicIndependent K (fun i => algebraMap K A (c i) * x i) := by
  let σ : MvPolynomial ι K →ₐ[K] MvPolynomial ι K :=
    MvPolynomial.aeval fun i => MvPolynomial.C (c i) * MvPolynomial.X i
  let τ : MvPolynomial ι K →ₐ[K] MvPolynomial ι K :=
    MvPolynomial.aeval fun i => MvPolynomial.C (c i)⁻¹ * MvPolynomial.X i
  have hτσ : τ.comp σ = AlgHom.id K _ := MvPolynomial.algHom_ext fun i => by
    simp only [σ, τ, AlgHom.comp_apply, MvPolynomial.aeval_X, map_mul, MvPolynomial.aeval_C,
      AlgHom.id_apply, MvPolynomial.algebraMap_eq, ← mul_assoc, ← MvPolynomial.C_mul,
      mul_inv_cancel₀ (hc i), MvPolynomial.C_1, one_mul]
  have hσ : Function.Injective σ := by
    intro p q hpq
    have := congrArg τ hpq
    rwa [← AlgHom.comp_apply, ← AlgHom.comp_apply, hτσ] at this
  have := algebraicIndependent_subst_vendored hx σ hσ
  convert this using 2 with i
  simp [σ]

/-- Algebraic independence over `ℚ` of complex numbers is algebraic independence over the algebraic numbers `ℚ̄`. -/
theorem qbar_of_rat_vendored {ι : Type*} {x : ι → ℂ} (h : AlgebraicIndependent ℚ x) : AlgebraicIndependent ℚ̄ x :=
  @AlgebraicIndependent.extendScalars _ _ _ _ ℚ̄ _ _ _ _ _ _ _ _ h (algebraicClosure.isAlgebraic ℚ ℂ)

/-- Algebraic independence over `ℚ̄` implies algebraic independence over `ℚ`. -/
theorem rat_of_qbar_vendored {ι : Type*} {x : ι → ℂ} (h : AlgebraicIndependent ℚ̄ x) : AlgebraicIndependent ℚ x :=
  h.restrictScalars (algebraMap ℚ ℚ̄).injective

/-- Multiplying each member of a family of complex numbers algebraically independent over `ℚ` by a nonzero algebraic number
keeps it algebraically independent over `ℚ`. On the phase route: it moves `iπ` to `π`. -/
theorem algebraicIndependent_rat_mul_vendored {ι : Type*} {x : ι → ℂ} (h : AlgebraicIndependent ℚ x) (c : ι → ℚ̄)
    (hc : ∀ i, c i ≠ 0) : AlgebraicIndependent ℚ (fun i => (c i : ℂ) * x i) :=
  rat_of_qbar_vendored (algebraicIndependent_mul_const_vendored (qbar_of_rat_vendored h) c hc)

/-- A family of real numbers whose complex images are algebraically independent over `ℚ` is algebraically independent over
`ℚ`. -/
theorem algebraicIndependent_real_of_complex_vendored {ι : Type*} {x : ι → ℝ}
    (h : AlgebraicIndependent ℚ (fun i => (x i : ℂ))) : AlgebraicIndependent ℚ x :=
  AlgebraicIndependent.of_comp ((Complex.ofRealHom : ℝ →+* ℂ).toRatAlgHom) h

/-- A real number is transcendental over `ℚ` exactly when it is transcendental as a complex number. -/
theorem transcendental_ofReal_iff_vendored (r : ℝ) : Transcendental ℚ (r : ℂ) ↔ Transcendental ℚ r := by
  unfold Transcendental
  rw [show (r : ℂ) = ((Complex.ofRealHom : ℝ →+* ℂ).toRatAlgHom : ℝ →ₐ[ℚ] ℂ) r from rfl,
    isAlgebraic_algHom_iff _ Complex.ofReal_injective]

/-- **Transcendence degree to independence.** Let `x₁, …, x_m` lie in `ℚ(T)` and let every element of `T` lie in `ℚ[x]` or be
algebraic over `ℚ`. If `ℚ(T)` has transcendence degree at least `m`, then `x` is algebraically independent over `ℚ`. On the
phase route: it reads Schanuel's bound as independence of `log φ`, `e`, `φ^e`, `iπ`. -/
theorem algebraicIndependent_of_le_trdeg_vendored {m : ℕ} (T : Set ℂ) (x : Fin m → ℂ)
    (hx : ∀ j, x j ∈ IntermediateField.adjoin ℚ T)
    (hT : ∀ t ∈ T, t ∈ Algebra.adjoin ℚ (Set.range x) ∨ IsAlgebraic ℚ t)
    (hdeg : (m : Cardinal) ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ T)) :
    AlgebraicIndependent ℚ x := by
  set K := IntermediateField.adjoin ℚ T with hK
  let f : K →ₐ[ℚ] ℂ := (K.val : K →+* ℂ).toRatAlgHom
  have hf : Function.Injective f := Subtype.val_injective
  let xK : Fin m → K := fun j => ⟨x j, hx j⟩
  set S := Algebra.adjoin ℚ (Set.range xK) with hS
  have hmap : S.map f = Algebra.adjoin ℚ (Set.range x) := by
    rw [hS, AlgHom.map_adjoin, ← Set.range_comp]
    rfl
  have hgen : ∀ t (ht : t ∈ T), IsAlgebraic S (⟨t, IntermediateField.subset_adjoin ℚ T ht⟩ : K) := by
    intro t ht
    rcases hT t ht with h | h
    · rw [← hmap] at h
      obtain ⟨b, hb, hbt⟩ := Subalgebra.mem_map.mp h
      have hbe : b = ⟨t, IntermediateField.subset_adjoin ℚ T ht⟩ := Subtype.ext hbt
      subst hbe
      exact isAlgebraic_algebraMap (⟨_, hb⟩ : S)
    · have h1 : IsAlgebraic ℚ (⟨t, IntermediateField.subset_adjoin ℚ T ht⟩ : K) :=
        (isAlgebraic_algHom_iff f hf).mp h
      exact h1.extendScalars (algebraMap ℚ S).injective
  have halg : Algebra.IsAlgebraic S K := by
    constructor
    intro a
    have key : ∀ (y : ℂ) (hy : y ∈ IntermediateField.adjoin ℚ T), IsAlgebraic S (⟨y, hy⟩ : K) := by
      intro y hy
      induction hy using IntermediateField.adjoin_induction with
      | mem t ht => exact hgen t ht
      | algebraMap q =>
        have h1 : IsAlgebraic ℚ (⟨algebraMap ℚ ℂ q, IntermediateField.algebraMap_mem _ q⟩ : K) :=
          (isAlgebraic_algHom_iff f hf).mp (isAlgebraic_algebraMap q)
        exact h1.extendScalars (algebraMap ℚ S).injective
      | add y z hy hz ihy ihz => exact ihy.add ihz
      | inv y hy ih => exact ih.inv
      | mul y z hy hz ihy ihz => exact ihy.mul ihz
    exact key a.1 a.2
  have hb := Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite ℚ xK
    (by simpa using hdeg)
  exact hb.1.map' (f := f) hf

/-! ## 2. Algebraic numbers on the circle and the hyperbola -/

/-- A complex number killed by a monic quadratic with algebraic coefficients is algebraic over `ℚ`. -/
theorem isAlgebraic_of_quadratic_vendored (b c : ℚ̄) (y : ℂ) (h : y ^ 2 + (b : ℂ) * y + c = 0) :
    IsAlgebraic ℚ y := by
  have hi : IsIntegral ℚ̄ y := ⟨X ^ 2 + C b * X + C c, by monicity!, by simpa [eval₂_add] using h⟩
  exact @IsAlgebraic.restrictScalars ℚ ℚ̄ ℂ _ _ _ _ _ _ _ _ (algebraicClosure.isAlgebraic ℚ ℂ) y
    hi.isAlgebraic

/-- The golden ratio is algebraic: `φ² − φ − 1 = 0`. -/
theorem isAlgebraic_goldenRatio_vendored : IsAlgebraic ℚ (Real.goldenRatio : ℂ) := by
  refine (?_ : IsIntegral ℚ (Real.goldenRatio : ℂ)).isAlgebraic
  refine ⟨X ^ 2 - X - 1, by monicity!, ?_⟩
  have h' : ((Real.goldenRatio : ℂ)) ^ 2 = Real.goldenRatio + 1 := by exact_mod_cast Real.goldenRatio_sq
  rw [eval₂_sub, eval₂_sub, eval₂_X_pow, eval₂_X, eval₂_one]
  linear_combination h'







theorem negI_ne_zero_vendored : negI ≠ 0 := by
  intro h
  have := congrArg (fun z : ℚ̄ => (z : ℂ)) h
  simp [negI] at this

theorem coe_negI_vendored : ((negI : ℚ̄) : ℂ) = -I := rfl

theorem goldenRatio_eq_two_cos_vendored : Real.goldenRatio = 2 * Real.cos (π / 5) := by
  rw [Real.cos_pi_div_five, Real.goldenRatio]; ring

theorem exp_pi_div_five_pow_ten_vendored : cexp (((π / 5 : ℝ) : ℂ) * I) ^ 10 = 1 := by
  rw [← Complex.exp_nat_mul]
  have : ((10 : ℕ) : ℂ) * (((π / 5 : ℝ) : ℂ) * I) = 2 * π * I := by push_cast; ring
  rw [this, Complex.exp_two_pi_mul_I]

theorem log_goldenRatio_pos_vendored : 0 < Real.log Real.goldenRatio := Real.log_pos Real.one_lt_goldenRatio

theorem exp_log_goldenRatio_complex_vendored : cexp ((Real.log Real.goldenRatio : ℝ) : ℂ) = Real.goldenRatio := by
  rw [← Complex.ofReal_exp, Real.exp_log Real.goldenRatio_pos]

/-- **Euler's bridge for `φ`**: `φ = 2 cos(π/5) = e^{iπ/5} + e^{−iπ/5}`; `sinh(log φ) = ½`, `cosh(log φ) = √5/2`;
`e^{log φ} = φ`, `e^{iπ} = −1`; `(e^{iπ/5})¹⁰ = 1`; `φ` and `e^{iπ/5}` are algebraic. On the phase route: `φ` is the value at
which the real (matter) angle `π/5` and the hyperbolic (touch) angle `log φ` meet, and both exponentials are algebraic, which is
what the golden-twist door needs. -/
theorem euler_bridge_vendored :
    Real.goldenRatio = 2 * Real.cos (π / 5) ∧
    (Real.goldenRatio : ℂ) = cexp (((π / 5 : ℝ) : ℂ) * I) + cexp (-(((π / 5 : ℝ) : ℂ) * I)) ∧
    Real.sinh (Real.log Real.goldenRatio) = 1 / 2 ∧
    Real.cosh (Real.log Real.goldenRatio) = Real.sqrt 5 / 2 ∧
    cexp ((Real.log Real.goldenRatio : ℝ) : ℂ) = Real.goldenRatio ∧
    cexp (π * I) = -1 ∧
    cexp (((π / 5 : ℝ) : ℂ) * I) ^ 10 = 1 ∧
    IsAlgebraic ℚ (Real.goldenRatio : ℂ) ∧ IsAlgebraic ℚ (cexp (((π / 5 : ℝ) : ℂ) * I)) := by
  refine ⟨goldenRatio_eq_two_cos_vendored, ?_, ?_, ?_, exp_log_goldenRatio_complex_vendored, Complex.exp_pi_mul_I,
    exp_pi_div_five_pow_ten_vendored, isAlgebraic_goldenRatio_vendored, ?_⟩
  · rw [goldenRatio_eq_two_cos_vendored, Complex.ofReal_mul, Complex.ofReal_cos, Complex.cos]
    push_cast; ring_nf
  · rw [Real.sinh_eq, Real.exp_neg, Real.exp_log Real.goldenRatio_pos, Real.inv_goldenRatio]
    linear_combination (1 / 2 : ℝ) * Real.goldenRatio_add_goldenConj
  · rw [Real.cosh_eq, Real.exp_neg, Real.exp_log Real.goldenRatio_pos, Real.inv_goldenRatio]
    linear_combination (1 / 2 : ℝ) * Real.goldenRatio_sub_goldenConj
  · refine (?_ : IsIntegral ℚ _).isAlgebraic
    refine ⟨X ^ 10 - 1, by monicity!, ?_⟩
    rw [eval₂_sub, eval₂_X_pow, eval₂_one, exp_pi_div_five_pow_ten_vendored, sub_self]

/-- **The golden Kerr touch has `sinh = ½`**: for the Kerr hole of mass `M > 0` and spin `2M/√5`, the touch angle
`½ log(r₊/r₋)` satisfies `sinh = ½` and `cosh = √5/2`. On the phase route: the record's golden rung read through Euler's
bridge. -/
theorem golden_kerr_touch_sinh {M : ℝ} (hM : 0 < M) :
    Real.sinh (Real.log (RH.KerrComplexTime.rp M (2 * M / Real.sqrt 5) /
        RH.KerrComplexTime.rm M (2 * M / Real.sqrt 5)) / 2) = 1 / 2 ∧
    Real.cosh (Real.log (RH.KerrComplexTime.rp M (2 * M / Real.sqrt 5) /
        RH.KerrComplexTime.rm M (2 * M / Real.sqrt 5)) / 2) = Real.sqrt 5 / 2 := by
  rw [RH.KerrComplexTime.golden_touch hM]
  exact ⟨euler_bridge_vendored.2.2.1, euler_bridge_vendored.2.2.2.1⟩

/-! ## 3. The golden twist never closes (door from OpenAI's logarithm statement) -/

/-- A rational combination of a real number and an imaginary number vanishes only when both terms do. -/
theorem real_add_imag_eq_zero_vendored {q r : ℚ} {a b : ℝ} (h : q • (a : ℂ) + r • ((b : ℂ) * I) = 0) :
    (q : ℝ) * a = 0 ∧ (r : ℝ) * b = 0 := by
  have e : q • (a : ℂ) + r • ((b : ℂ) * I) = (((q : ℝ) * a : ℝ) : ℂ) + (((r : ℝ) * b : ℝ) : ℂ) * I := by
    rw [Rat.smul_def, Rat.smul_def]; push_cast; ring
  rw [e] at h
  have h1 := congrArg Complex.re h
  have h2 := congrArg Complex.im h
  simp only [add_re, add_im, ofReal_re, ofReal_im, mul_re, mul_im, I_re, I_im, zero_re, zero_im] at h1 h2
  constructor <;> linarith

/-- `log φ` and `iπ/5` are linearly independent over `ℚ` (one is real and nonzero, the other imaginary and nonzero). -/
theorem golden_twist_linearIndependent_vendored :
    LinearIndependent ℚ ![((Real.log Real.goldenRatio : ℝ) : ℂ), ((π / 5 : ℝ) : ℂ) * I] := by
  rw [LinearIndependent.pair_iff]
  intro s t hst
  obtain ⟨h1, h2⟩ := real_add_imag_eq_zero_vendored hst
  constructor
  · exact_mod_cast (mul_eq_zero.mp h1).resolve_right log_goldenRatio_pos_vendored.ne'
  · exact_mod_cast (mul_eq_zero.mp h2).resolve_right (by positivity)

/-- **The golden twist never closes** (door): under `OAILogIndependence`, `log φ` and `π` are algebraically independent over
`ℚ`. The logarithms used are `log φ` (with `e^{log φ} = φ`) and `iπ/5` (with `e^{iπ/5}` a tenth root of unity). On the phase
route: the touch angle of the golden rung and the circle's half-turn satisfy no polynomial relation. -/
theorem golden_twist_of_logIndependence_vendored (h : OAILogIndependence.{0}) :
    AlgebraicIndependent ℚ ![Real.log Real.goldenRatio, π] := by
  have hexp : ∀ i, cexp (![((Real.log Real.goldenRatio : ℝ) : ℂ), ((π / 5 : ℝ) : ℂ) * I] i) ∈ ℚ̄ := by
    intro i
    rw [mem_algebraicClosure_iff]
    fin_cases i
    · simpa [exp_log_goldenRatio_complex_vendored] using isAlgebraic_goldenRatio_vendored
    · simpa using euler_bridge_vendored.2.2.2.2.2.2.2.2
  have hA := h (Fin 2) _ hexp golden_twist_linearIndependent_vendored
  have hB := rat_of_qbar_vendored (algebraicIndependent_mul_const_vendored hA ![1, negI]
    (by intro i; fin_cases i <;> simp [negI_ne_zero_vendored]))
  have hC : AlgebraicIndependent ℚ ![Real.log Real.goldenRatio, π / 5] := by
    refine algebraicIndependent_real_of_complex_vendored ?_
    convert hB using 1
    funext i
    fin_cases i
    · simp
    · show ((π / 5 : ℝ) : ℂ) = algebraMap ℚ̄ ℂ negI * (((π / 5 : ℝ) : ℂ) * I)
      rw [show algebraMap ℚ̄ ℂ negI = -I from rfl]
      ring_nf
      rw [I_sq]
      ring
  have hD := algebraicIndependent_mul_const_vendored hC ![1, 5] (by intro i; fin_cases i <;> norm_num)
  convert hD using 1
  · funext i
    fin_cases i
    · simp
    · show π = algebraMap ℚ ℝ 5 * (π / 5)
      rw [map_ofNat]
      ring
  · rfl

/-- The golden Kerr hole's touch angle and `π` are algebraically independent over `ℚ` (door from `OAILogIndependence`). -/
theorem golden_kerr_touch_pi (h : OAILogIndependence.{0}) {M : ℝ} (hM : 0 < M) :
    AlgebraicIndependent ℚ ![Real.log (RH.KerrComplexTime.rp M (2 * M / Real.sqrt 5) /
        RH.KerrComplexTime.rm M (2 * M / Real.sqrt 5)) / 2, π] := by
  rw [RH.KerrComplexTime.golden_touch hM]
  exact golden_twist_of_logIndependence_vendored h

/-! ## 4. `e` and `π` (door from OpenAI's `e`, `π` statement) -/

/-- If `x, y` are algebraically independent over `ℚ`, so are `x + y, y`. -/
theorem algebraicIndependent_add_pair_vendored {A : Type*} [CommRing A] [Algebra ℚ A] {x y : A}
    (h : AlgebraicIndependent ℚ ![x, y]) : AlgebraicIndependent ℚ ![x + y, y] := by
  let σ : MvPolynomial (Fin 2) ℚ →ₐ[ℚ] MvPolynomial (Fin 2) ℚ :=
    MvPolynomial.aeval ![MvPolynomial.X 0 + MvPolynomial.X 1, MvPolynomial.X 1]
  let τ : MvPolynomial (Fin 2) ℚ →ₐ[ℚ] MvPolynomial (Fin 2) ℚ :=
    MvPolynomial.aeval ![MvPolynomial.X 0 - MvPolynomial.X 1, MvPolynomial.X 1]
  have hτσ : τ.comp σ = AlgHom.id ℚ _ := MvPolynomial.algHom_ext fun i => by
    fin_cases i <;> simp [σ, τ]
  have hσ : Function.Injective σ := by
    intro p q hpq
    have := congrArg τ hpq
    rwa [← AlgHom.comp_apply, ← AlgHom.comp_apply, hτσ] at this
  have := algebraicIndependent_subst_vendored h σ hσ
  convert this using 1
  funext i
  fin_cases i <;> simp [σ]

/-- Under `OAIEPi`, `e`, `π` and `e + π` are transcendental. -/
theorem transcendental_e_add_pi_of_ePi_vendored (h : OAIEPi) :
    Transcendental ℚ (Real.exp 1) ∧ Transcendental ℚ π ∧ Transcendental ℚ (Real.exp 1 + π) :=
  ⟨h.transcendental 0, h.transcendental 1, (algebraicIndependent_add_pair_vendored h).transcendental 0⟩

/-! ## 5. `φ^e` (door from Schanuel) -/

/-- Under Schanuel (`n = 1`, `z = log φ`), `log φ` is transcendental. -/
theorem transcendental_log_goldenRatio_of_schanuel_vendored (hS : OAISchanuel) :
    Transcendental ℚ (Real.log Real.goldenRatio) := by
  set L : ℂ := ((Real.log Real.goldenRatio : ℝ) : ℂ) with hL
  have hlin : LinearIndependent ℚ ![L] := by
    rw [linearIndependent_unique_iff]
    simp [hL, log_goldenRatio_pos_vendored.ne']
  have hind : AlgebraicIndependent ℚ ![L] := by
    refine algebraicIndependent_of_le_trdeg_vendored _ ![L] (fun j => subset_adjoin ℚ _ (Or.inl ⟨j, rfl⟩)) ?_
      (hS 1 ![L] hlin)
    rintro t (⟨j, rfl⟩ | ⟨j, rfl⟩)
    · exact Or.inl (Algebra.subset_adjoin ⟨j, rfl⟩)
    · right
      fin_cases j
      simpa [hL, exp_log_goldenRatio_complex_vendored] using isAlgebraic_goldenRatio_vendored
  rw [← transcendental_ofReal_iff_vendored]
  exact hind.transcendental 0

/-- Under Schanuel, `1`, `log φ`, `iπ` are linearly independent over `ℚ`. -/
theorem one_log_pi_linearIndependent_vendored (hS : OAISchanuel) :
    LinearIndependent ℚ ![(1 : ℂ), ((Real.log Real.goldenRatio : ℝ) : ℂ), (π : ℂ) * I] := by
  have htr := transcendental_log_goldenRatio_of_schanuel_vendored hS
  rw [Fintype.linearIndependent_iff]
  intro g hg
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, Rat.smul_def] at hg
  have hre := congrArg Complex.re hg
  have him := congrArg Complex.im hg
  simp only [add_re, add_im, mul_re, mul_im, ratCast_re, ratCast_im, one_re, one_im, ofReal_re, ofReal_im,
    I_re, I_im, zero_re, zero_im] at hre him
  have h2 : g 2 = 0 := by
    have : (g 2 : ℝ) * π = 0 := by linarith
    exact_mod_cast (mul_eq_zero.mp this).resolve_right Real.pi_ne_zero
  have h1 : g 1 = 0 := by
    by_contra hne
    apply htr
    have : Real.log Real.goldenRatio = ((-(g 0 / g 1) : ℚ) : ℝ) := by
      push_cast
      field_simp
      linarith
    rw [this]
    exact isAlgebraic_algebraMap (R := ℚ) (A := ℝ) _
  have h0 : g 0 = 0 := by
    rw [h1] at hre
    have : (g 0 : ℝ) = 0 := by simpa using hre
    exact_mod_cast this
  intro i
  fin_cases i <;> assumption

/-- Under Schanuel (`n = 3`, `z = (1, log φ, iπ)`), `log φ`, `iπ`, `e` are algebraically independent over `ℚ`. -/
theorem log_pi_e_of_schanuel_vendored (hS : OAISchanuel) :
    AlgebraicIndependent ℚ ![((Real.log Real.goldenRatio : ℝ) : ℂ), (π : ℂ) * I, cexp 1] := by
  set L : ℂ := ((Real.log Real.goldenRatio : ℝ) : ℂ) with hL
  set z : Fin 3 → ℂ := ![1, L, (π : ℂ) * I] with hz
  have hdeg := hS 3 z (one_log_pi_linearIndependent_vendored hS)
  refine algebraicIndependent_of_le_trdeg_vendored _ _ ?_ ?_ hdeg
  · intro j
    fin_cases j
    · exact subset_adjoin ℚ _ (Or.inl ⟨1, rfl⟩)
    · exact subset_adjoin ℚ _ (Or.inl ⟨2, rfl⟩)
    · exact subset_adjoin ℚ _ (Or.inr ⟨0, by simp [hz]⟩)
  · rintro t (⟨j, rfl⟩ | ⟨j, rfl⟩)
    · fin_cases j
      · exact Or.inl (by simp [hz])
      · exact Or.inl (Algebra.subset_adjoin ⟨0, by simp [hz]⟩)
      · exact Or.inl (Algebra.subset_adjoin ⟨1, by simp [hz]⟩)
    · fin_cases j
      · exact Or.inl (Algebra.subset_adjoin ⟨2, by simp [hz]⟩)
      · right
        simpa [hz, hL, exp_log_goldenRatio_complex_vendored] using isAlgebraic_goldenRatio_vendored
      · right
        simpa [hz, Complex.exp_pi_mul_I] using isAlgebraic_algebraMap (R := ℚ) (A := ℂ) (-1 : ℚ)

/-- Under Schanuel, `1`, `log φ`, `e log φ`, `iπ` are linearly independent over `ℚ`. -/
theorem golden_e_linearIndependent_vendored (hS : OAISchanuel) :
    LinearIndependent ℚ ![(1 : ℂ), ((Real.log Real.goldenRatio : ℝ) : ℂ),
      cexp 1 * ((Real.log Real.goldenRatio : ℝ) : ℂ), (π : ℂ) * I] := by
  have hind := log_pi_e_of_schanuel_vendored hS
  rw [Fintype.linearIndependent_iff]
  intro g hg
  simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, Rat.smul_def] at hg
  have hE : cexp 1 = ((Real.exp 1 : ℝ) : ℂ) := by rw [Complex.ofReal_exp]; simp
  have hg' := hg
  rw [hE] at hg'
  have him := congrArg Complex.im hg'
  simp only [add_im, mul_re, mul_im, ratCast_re, ratCast_im, one_re, one_im, ofReal_re, ofReal_im,
    I_re, I_im, zero_im] at him
  have h3 : g 3 = 0 := by
    have : (g 3 : ℝ) * π = 0 := by linarith
    exact_mod_cast (mul_eq_zero.mp this).resolve_right Real.pi_ne_zero
  rw [h3] at hg
  set P : MvPolynomial (Fin 3) ℚ := MvPolynomial.C (g 0) + MvPolynomial.C (g 1) * MvPolynomial.X 0 +
    MvPolynomial.C (g 2) * (MvPolynomial.X 2 * MvPolynomial.X 0) with hP
  have hPx : MvPolynomial.aeval ![((Real.log Real.goldenRatio : ℝ) : ℂ), (π : ℂ) * I, cexp 1] P = 0 := by
    simp only [hP, map_add, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X, Matrix.cons_val_zero,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, eq_ratCast]
    push_cast at hg
    linear_combination hg
  have hP0 : P = 0 := hind (by rw [hPx, map_zero])
  have e0 := congrArg (MvPolynomial.eval ![(0 : ℚ), 0, 0]) hP0
  have e1 := congrArg (MvPolynomial.eval ![(1 : ℚ), 0, 0]) hP0
  have e2 := congrArg (MvPolynomial.eval ![(1 : ℚ), 0, 1]) hP0
  simp [hP] at e0 e1 e2
  have h0 : g 0 = 0 := e0
  have h1 : g 1 = 0 := by simpa [h0] using e1
  have h2 : g 2 = 0 := by simpa [h0, h1] using e2
  intro i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3

/-- Under Schanuel (`n = 4`, `z = (1, log φ, e log φ, iπ)`, `e^z = (e, φ, φ^e, −1)`), `log φ`, `e`, `e^{e log φ}`, `iπ` are
algebraically independent over `ℚ`. -/
theorem golden_e_of_schanuel_vendored (hS : OAISchanuel) :
    AlgebraicIndependent ℚ ![((Real.log Real.goldenRatio : ℝ) : ℂ), cexp 1,
      cexp (cexp 1 * ((Real.log Real.goldenRatio : ℝ) : ℂ)), (π : ℂ) * I] := by
  set L : ℂ := ((Real.log Real.goldenRatio : ℝ) : ℂ) with hL
  set z : Fin 4 → ℂ := ![1, L, cexp 1 * L, (π : ℂ) * I] with hz
  have hdeg := hS 4 z (golden_e_linearIndependent_vendored hS)
  refine algebraicIndependent_of_le_trdeg_vendored _ _ ?_ ?_ hdeg
  · intro j
    fin_cases j
    · exact subset_adjoin ℚ _ (Or.inl ⟨1, rfl⟩)
    · exact subset_adjoin ℚ _ (Or.inr ⟨0, by simp [hz]⟩)
    · exact subset_adjoin ℚ _ (Or.inr ⟨2, by simp [hz]⟩)
    · exact subset_adjoin ℚ _ (Or.inl ⟨3, rfl⟩)
  · rintro t (⟨j, rfl⟩ | ⟨j, rfl⟩)
    · fin_cases j
      · exact Or.inl (by simp [hz])
      · exact Or.inl (Algebra.subset_adjoin ⟨0, by simp [hz]⟩)
      · left
        simp only [hz]
        exact Subalgebra.mul_mem _ (Algebra.subset_adjoin ⟨1, by simp⟩) (Algebra.subset_adjoin ⟨0, by simp⟩)
      · exact Or.inl (Algebra.subset_adjoin ⟨3, by simp [hz]⟩)
    · fin_cases j
      · exact Or.inl (Algebra.subset_adjoin ⟨1, by simp [hz]⟩)
      · right
        simpa [hz, hL, exp_log_goldenRatio_complex_vendored] using isAlgebraic_goldenRatio_vendored
      · exact Or.inl (Algebra.subset_adjoin ⟨2, by simp [hz]⟩)
      · right
        simpa [hz, Complex.exp_pi_mul_I] using isAlgebraic_algebraMap (R := ℚ) (A := ℂ) (-1 : ℚ)

/-- `φ^e = e^{e log φ}`. -/
theorem goldenRatio_rpow_e_vendored : ((Real.goldenRatio ^ Real.exp 1 : ℝ) : ℂ) =
    cexp (cexp 1 * ((Real.log Real.goldenRatio : ℝ) : ℂ)) := by
  rw [Real.rpow_def_of_pos Real.goldenRatio_pos, Complex.ofReal_exp]
  congr 1
  push_cast
  ring

/-- **`φ^e`** (door from Schanuel): `log φ`, `e`, `φ^e` and `π` are algebraically independent over `ℚ`. On the phase route:
the golden touch `log φ`, the hyperbolic unit `e`, their exponential `φ^e` and the half-turn `π` satisfy no polynomial
relation; in particular no polynomial in `e` and `π` gives `φ^e`. -/
theorem phi_rpow_e_of_schanuel_vendored (hS : OAISchanuel) :
    AlgebraicIndependent ℚ ![Real.log Real.goldenRatio, Real.exp 1, Real.goldenRatio ^ Real.exp 1, π] := by
  have hB := algebraicIndependent_rat_mul_vendored (golden_e_of_schanuel_vendored hS) ![1, 1, 1, negI]
    (by intro i; fin_cases i <;> simp [negI_ne_zero_vendored])
  refine algebraicIndependent_real_of_complex_vendored ?_
  convert hB using 1
  funext i
  fin_cases i
  · simp
  · push_cast; simp
  · simp [goldenRatio_rpow_e_vendored]
  · simp [coe_negI_vendored]
    ring_nf
    rw [I_sq]
    ring

/-- Under Schanuel, `φ^e` is transcendental. -/
theorem transcendental_phi_rpow_e_vendored (hS : OAISchanuel) : Transcendental ℚ (Real.goldenRatio ^ Real.exp 1) :=
  (phi_rpow_e_of_schanuel_vendored hS).transcendental 2

/-! ## 6. Holonomy angles of Hecke values -/

/-- `e^{iθ}` is a root of `z² − 2 cos θ · z + 1`. -/
theorem exp_angle_quadratic_vendored (θ : ℝ) :
    cexp ((θ : ℂ) * I) ^ 2 - ((2 * Real.cos θ : ℝ) : ℂ) * cexp ((θ : ℂ) * I) + 1 = 0 := by
  have hzw : cexp ((θ : ℂ) * I) * cexp (-((θ : ℂ) * I)) = 1 := by
    rw [← Complex.exp_add]; simp
  have hc : ((2 * Real.cos θ : ℝ) : ℂ) = cexp ((θ : ℂ) * I) + cexp (-((θ : ℂ) * I)) := by
    rw [Complex.ofReal_mul, Complex.ofReal_cos, Complex.cos]
    push_cast; ring_nf
  rw [hc]
  linear_combination (-1 : ℂ) * hzw

/-- **The holonomy angle of an algebraic Hecke value is algebraic on the circle**: if `λ = 2√q cos θ` with `q > 0` and `λ`, `q`
algebraic, then `e^{iθ}` is algebraic. On the phase route: it is the input `e^{iθ} ∈ ℚ̄` of the holonomy door, for the real
angles of `RH.HeckeTouch.cusp_real_angle`. -/
theorem exp_angle_mem_qbar_vendored {lam q θ : ℝ} (hq : 0 < q) (hlam : IsAlgebraic ℚ (lam : ℂ))
    (hqa : IsAlgebraic ℚ (q : ℂ)) (h : lam = 2 * Real.sqrt q * Real.cos θ) :
    cexp ((θ : ℂ) * I) ∈ ℚ̄ := by
  have hq' : (q : ℂ) ∈ ℚ̄ := mem_algebraicClosure_iff.mpr hqa
  have hs : ((Real.sqrt q : ℝ) : ℂ) ∈ ℚ̄ := by
    refine mem_algebraicClosure_iff.mpr (isAlgebraic_of_quadratic_vendored 0 (-⟨q, hq'⟩) _ ?_)
    have : ((Real.sqrt q : ℝ) : ℂ) ^ 2 = q := by exact_mod_cast Real.sq_sqrt hq.le
    simp [this]
  have hl : (lam : ℂ) ∈ ℚ̄ := mem_algebraicClosure_iff.mpr hlam
  have hsq : Real.sqrt q ≠ 0 := (Real.sqrt_pos.mpr hq).ne'
  have hc : ((lam / Real.sqrt q : ℝ) : ℂ) ∈ ℚ̄ := by
    rw [Complex.ofReal_div]; exact div_mem hl hs
  have hcos : lam / Real.sqrt q = 2 * Real.cos θ := by rw [h]; field_simp
  refine mem_algebraicClosure_iff.mpr (isAlgebraic_of_quadratic_vendored (-⟨_, hc⟩) 1 _ ?_)
  have := exp_angle_quadratic_vendored θ
  rw [← hcos] at this
  simp only [IntermediateField.coe_neg, OneMemClass.coe_one]
  linear_combination this




/-- **Hecke angles**: for an integer `a` and `q > 0` with `a² ≤ 4q`, `a = 2√q cos θ` at `θ = heckeAngle a q`, and `e^{iθ}` is
algebraic. On the phase route: the real angles of the matter (`RH.HeckeTouch.cusp_real_angle`) with their phases on `ℚ̄`. -/
theorem heckeAngle_spec_vendored {a : ℤ} {q : ℕ} (hq : 0 < q) (hram : (a : ℝ) ^ 2 ≤ 4 * q) :
    (a : ℝ) = 2 * Real.sqrt q * Real.cos (heckeAngle a q) ∧ cexp ((heckeAngle a q : ℂ) * I) ∈ ℚ̄ := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hs : 0 < 2 * Real.sqrt q := by positivity
  have habs : |(a : ℝ)| ≤ 2 * Real.sqrt q := by
    rw [← Real.sqrt_sq_eq_abs, show 2 * Real.sqrt q = Real.sqrt (4 * q) by
      rw [Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]]
    exact Real.sqrt_le_sqrt hram
  have hcos : (a : ℝ) = 2 * Real.sqrt q * Real.cos (heckeAngle a q) := by
    unfold heckeAngle
    rw [Real.cos_arccos]
    · field_simp
    · rw [le_div_iff₀ hs]; linarith [neg_abs_le (a : ℝ)]
    · rw [div_le_iff₀ hs]; linarith [le_abs_self (a : ℝ)]
  refine ⟨hcos, exp_angle_mem_qbar_vendored hq0 ?_ ?_ hcos⟩
  · simpa using isAlgebraic_algebraMap (R := ℚ) (A := ℂ) (a : ℚ)
  · simpa using isAlgebraic_algebraMap (R := ℚ) (A := ℂ) (q : ℚ)

/-- **The golden-twist matter angles**: for the eigenvalues `a = 20, 90, −90, 252, −220` at norms `N = 4, 9, 5, 11, 19` of
weight 6 (`q = N⁵`), the bound `a² ≤ 4N⁵` holds, so each is `2√(N⁵) cos θ` at a real angle `θ` with `e^{iθ}` algebraic. On the
phase route: the instances of the holonomy door. -/
theorem golden_matter_angles_vendored :
    ∀ aN ∈ ([(20, 4), (90, 9), (-90, 5), (252, 11), (-220, 19)] : List (ℤ × ℕ)),
      (aN.1 : ℝ) = 2 * Real.sqrt ((aN.2 ^ 5 : ℕ) : ℝ) * Real.cos (heckeAngle aN.1 (aN.2 ^ 5)) ∧
        cexp ((heckeAngle aN.1 (aN.2 ^ 5) : ℂ) * I) ∈ ℚ̄ := by
  intro aN haN
  simp only [List.mem_cons, List.not_mem_nil, or_false] at haN
  rcases haN with rfl | rfl | rfl | rfl | rfl <;>
    exact heckeAngle_spec_vendored (by norm_num) (by norm_num)

/-- **Holonomy door**: under `OAILogIndependence`, real angles `θⱼ` with `e^{iθⱼ}` algebraic which, together with `π`, are
linearly independent over `ℚ`, are algebraically independent over `ℚ` together with `π`. The linear independence is the
hypothesis; by `relation_iff_multiplicative` it fails exactly through a multiplicative relation `Π (e^{iθⱼ})^{nⱼ} = ±1`
among the unitary Frobenius eigenvalues. On the phase route: the Hecke angles of the matter, read as phases. -/
theorem holonomy_of_logIndependence_vendored (h : OAILogIndependence.{0}) {ι : Type} (θ : ι → ℝ)
    (hθ : ∀ j, cexp ((θ j : ℂ) * I) ∈ ℚ̄)
    (hlin : LinearIndependent ℚ (fun o : Option ι => Option.elim o π θ)) :
    AlgebraicIndependent ℚ (fun o : Option ι => Option.elim o π θ) := by
  let f : ℝ →ₗ[ℚ] ℂ :=
    { toFun := fun r => (r : ℂ) * I
      map_add' := fun a b => by push_cast; ring
      map_smul' := fun q r => by
        simp only [RingHom.id_apply, Rat.smul_def]; push_cast; ring }
  have hf : LinearMap.ker f = ⊥ := LinearMap.ker_eq_bot.mpr fun a b hab => by
    have : (a : ℂ) * I = (b : ℂ) * I := hab
    exact_mod_cast mul_right_cancel₀ I_ne_zero this
  have hlin' := hlin.map' f hf
  have hexp : ∀ o, cexp ((f ∘ fun o : Option ι => Option.elim o π θ) o) ∈ ℚ̄ := by
    rintro (_ | j)
    · rw [mem_algebraicClosure_iff]
      simpa [f, Complex.exp_pi_mul_I] using isAlgebraic_algebraMap (R := ℚ) (A := ℂ) (-1 : ℚ)
    · exact hθ j
  have hA := h (Option ι) _ hexp hlin'
  have hB := rat_of_qbar_vendored (algebraicIndependent_mul_const_vendored hA (fun _ => negI) (fun _ => negI_ne_zero_vendored))
  refine algebraicIndependent_real_of_complex_vendored ?_
  convert hB using 1
  funext o
  simp only [Function.comp_apply, f, LinearMap.coe_mk, AddHom.coe_mk]
  rw [show algebraMap ℚ̄ ℂ negI = -I from rfl]
  ring_nf
  rw [I_sq]
  ring

/-- **Relations are multiplicative**: for integers `nⱼ`, `Σ nⱼ θⱼ ∈ πℤ` exactly when `Π (e^{iθⱼ})^{nⱼ} = ±1`. On the phase
route: the linear independence the holonomy door assumes fails only through such a relation among the phases. -/
theorem relation_iff_multiplicative_vendored {ι : Type*} [Fintype ι] (θ : ι → ℝ) (n : ι → ℤ) :
    (∃ m : ℤ, ∑ j, (n j : ℝ) * θ j = m * π) ↔
      ∃ m : ℤ, ∏ j, cexp ((θ j : ℂ) * I) ^ n j = (-1) ^ m := by
  have hprod : ∏ j, cexp ((θ j : ℂ) * I) ^ n j = cexp (((∑ j, (n j : ℝ) * θ j : ℝ) : ℂ) * I) := by
    rw [Complex.ofReal_sum, Finset.sum_mul, Complex.exp_sum]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [← Complex.exp_int_mul]
    congr 1
    push_cast; ring
  have hneg : ∀ m : ℤ, ((-1 : ℂ)) ^ m = cexp (((m * π : ℝ) : ℂ) * I) := by
    intro m
    rw [← Complex.exp_pi_mul_I, ← Complex.exp_int_mul]
    congr 1
    push_cast; ring
  rw [hprod]
  constructor
  · rintro ⟨m, hm⟩
    exact ⟨m, by rw [hm, hneg]⟩
  · rintro ⟨m, hm⟩
    rw [hneg] at hm
    have h1 : cexp (((∑ j, (n j : ℝ) * θ j - m * π : ℝ) : ℂ) * I) = 1 := by
      rw [Complex.ofReal_sub, sub_mul, Complex.exp_sub, hm, div_self (Complex.exp_ne_zero _)]
    obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp h1
    refine ⟨m + 2 * k, ?_⟩
    have h2 := congrArg Complex.im hk
    simp only [mul_im, ofReal_re, ofReal_im, I_re, I_im, mul_re, intCast_re, intCast_im, re_ofNat,
      im_ofNat] at h2
    push_cast
    nlinarith [h2]

end RH.PhaseIndependence
