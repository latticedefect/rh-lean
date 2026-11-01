-- VENDORED from intake/raw/plans_2026-11-01/thesis_xi/Andreief.lean@01dd1d1 (whole file, lines 1-201: the closing #print axioms lines left out; from new-physics thesis_final/16_riemann_hypothesis/lean_rh_final/RHClose/Andreief.lean @ new-physics d2df593fa; namespaces renamed): the module laid out at Gate A as Plans.Nov01.Andreief, minus the
-- declarations frozen in [], namespaces {'RiemannHypothesis': 'RH.Thesis', 'RHClose': 'RH.Thesis'} applied, node theorems renamed `_vendored`.
-- Generator: scripts/pipeline/vendor.py unit24. Do not edit; regenerate.
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Fintype.Perm

/-!
# Andréief's identity, in measure form and in finite weighted form

Measure form (ported from mo271/Zeta5 `Apery/Andreief.lean` at `f19a1960`, stated there for `μ` on `ℝ`;
here for any measurable space): for `fᵢ gⱼ` with `fᵢ gⱼ` integrable,
`det (∫ fᵢ gⱼ dμ) = (1/n!) ∫ det (fᵢ(xⱼ)) det (gᵢ(xⱼ)) dμⁿ`.

Finite weighted form, over any commutative ring and with no division:
`n! · det (∑ₖ c k fᵢ(k) gⱼ(k)) = ∑_{x : Fin n → κ} (∏ᵢ c (xᵢ)) det (fᵢ(xⱼ)) det (gᵢ(xⱼ))`.
With `fᵢ = gᵢ = (·)ⁱ` this writes a Hankel determinant of weighted power moments as a sum over
`n`-tuples of atoms of the weights times a squared Vandermonde. The Casimir resolvent moments carry
one complex atom per zeta zero, so they need this form rather than a measure.

Shown search (2026-09-26): `Andreief`, `Andréief`, `Cauchy Binet`, `CauchyBinet`, `cauchy_binet`,
`binet` — absent from Mathlib and from RHClose, RiemannHypothesis, ClassicalRH, PrimeNumberTheoremAnd
and SpherePacking. Reduction used: Mathlib `MeasureTheory.integral_fintype_prod_eq_prod`
(`Mathlib/MeasureTheory/Integral/Pi.lean`), `measurePreserving_arrowCongr'`
(`Mathlib/MeasureTheory/Constructions/Pi.lean`), `Matrix.det_apply'`.
-/

open MeasureTheory Finset Equiv

namespace RH.Thesis.Andreief

section Measure

variable {α : Type*} [MeasurableSpace α] {n : ℕ} {μ : Measure α} [SigmaFinite μ]

/-- The coordinate permutation `x ↦ (i ↦ x (τ i))` as a measurable equivalence. -/
noncomputable def permEquiv (τ : Perm (Fin n)) : (Fin n → α) ≃ᵐ (Fin n → α) :=
  MeasurableEquiv.arrowCongr' τ.symm (MeasurableEquiv.refl α)

lemma permEquiv_apply (τ : Perm (Fin n)) (x : Fin n → α) (i : Fin n) :
    permEquiv τ x i = x (τ i) := by
  simp [permEquiv, MeasurableEquiv.arrowCongr', Equiv.arrowCongr']

lemma measurePreserving_permEquiv (τ : Perm (Fin n)) :
    MeasurePreserving (permEquiv τ) (Measure.pi fun _ : Fin n => μ)
      (Measure.pi fun _ : Fin n => μ) :=
  measurePreserving_arrowCongr' (fun _ : Fin n => μ) (fun _ : Fin n => μ) τ.symm
    (MeasurableEquiv.refl α) (fun _ => ⟨(MeasurableEquiv.refl α).measurable, Measure.map_id⟩)

/-- The basic integral `I(ρ) = ∫ ∏ᵢ f (ρ i) (xᵢ) g i (xᵢ)`. -/
noncomputable def andreiefI (f g : Fin n → α → ℝ) (ρ : Perm (Fin n)) : ℝ :=
  ∫ x : Fin n → α, ∏ i, f (ρ i) (x i) * g i (x i) ∂(Measure.pi fun _ : Fin n => μ)

lemma integral_prod_prod_eq (f g : Fin n → α → ℝ) (σ τ : Perm (Fin n)) :
    ∫ x : Fin n → α, (∏ i, f (σ i) (x i)) * (∏ i, g (τ i) (x i))
        ∂(Measure.pi fun _ : Fin n => μ) =
      andreiefI (μ := μ) f g (σ * τ⁻¹) := by
  unfold andreiefI
  have hpt : ∀ x : Fin n → α, (∏ i, f (σ i) (x i)) * (∏ i, g (τ i) (x i)) =
      (fun y : Fin n → α => ∏ k, f ((σ * τ⁻¹) k) (y k) * g k (y k)) (permEquiv τ⁻¹ x) := by
    intro x
    simp only [permEquiv_apply, ← Finset.prod_mul_distrib]
    rw [← Equiv.prod_comp τ (fun k => f ((σ * τ⁻¹) k) (x (τ⁻¹ k)) * g k (x (τ⁻¹ k)))]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp [Perm.mul_apply]
  simp_rw [hpt]
  exact (measurePreserving_permEquiv (μ := μ) τ⁻¹).integral_comp
    (permEquiv τ⁻¹).measurableEmbedding
    (fun y : Fin n → α => ∏ k, f ((σ * τ⁻¹) k) (y k) * g k (y k))

/-- **Andréief's identity** (measure form). -/
theorem andreief_vendored (f g : Fin n → α → ℝ)
    (hfg : ∀ i j, Integrable (fun x => f i x * g j x) μ) :
    (Matrix.of fun i j => ∫ x, f i x * g j x ∂μ).det =
      (1 / (n.factorial : ℝ)) * ∫ x : Fin n → α,
        (Matrix.of fun i j => f i (x j)).det * (Matrix.of fun i j => g i (x j)).det
          ∂(Measure.pi fun _ : Fin n => μ) := by
  have hL : (Matrix.of fun i j => ∫ x, f i x * g j x ∂μ).det =
      ∑ ρ : Perm (Fin n), (Perm.sign ρ : ℝ) * andreiefI (μ := μ) f g ρ := by
    rw [Matrix.det_apply']
    refine Finset.sum_congr rfl fun ρ _ => ?_
    simp only [Matrix.of_apply, andreiefI]
    rw [integral_fintype_prod_eq_prod (fun i x => f (ρ i) x * g i x)]
  have hint : ∀ σ τ : Perm (Fin n), Integrable
      (fun x : Fin n → α => (Perm.sign σ : ℝ) * (Perm.sign τ : ℝ) *
        ((∏ i, f (σ i) (x i)) * (∏ i, g (τ i) (x i)))) (Measure.pi fun _ : Fin n => μ) := by
    intro σ τ
    have : (fun x : Fin n → α => (∏ i, f (σ i) (x i)) * (∏ i, g (τ i) (x i))) =
        fun x => ∏ i, (fun i y => f (σ i) y * g (τ i) y) i (x i) := by
      funext x; simp only [← Finset.prod_mul_distrib]
    refine Integrable.const_mul ?_ _
    rw [this]
    exact Integrable.fintype_prod fun i => hfg (σ i) (τ i)
  have hR : ∫ x : Fin n → α,
      (Matrix.of fun i j => f i (x j)).det * (Matrix.of fun i j => g i (x j)).det
        ∂(Measure.pi fun _ : Fin n => μ) =
      ∑ τ : Perm (Fin n), ∑ σ : Perm (Fin n), (Perm.sign σ : ℝ) * (Perm.sign τ : ℝ) *
        andreiefI (μ := μ) f g (σ * τ⁻¹) := by
    have hpt : ∀ x : Fin n → α,
        (Matrix.of fun i j => f i (x j)).det * (Matrix.of fun i j => g i (x j)).det =
        ∑ τ : Perm (Fin n), ∑ σ : Perm (Fin n), (Perm.sign σ : ℝ) * (Perm.sign τ : ℝ) *
          ((∏ i, f (σ i) (x i)) * (∏ i, g (τ i) (x i))) := by
      intro x
      rw [Matrix.det_apply', Matrix.det_apply', Finset.sum_mul_sum, Finset.sum_comm]
      refine Finset.sum_congr rfl fun τ _ => Finset.sum_congr rfl fun σ _ => ?_
      simp only [Matrix.of_apply]
      ring
    simp_rw [hpt]
    rw [integral_finset_sum _ (fun τ _ => integrable_finset_sum _ (fun σ _ => hint σ τ))]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [integral_finset_sum _ (fun σ _ => hint σ τ)]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [integral_const_mul, integral_prod_prod_eq]
  have hsign : ∀ σ τ : Perm (Fin n),
      (Perm.sign (σ * τ⁻¹) : ℝ) = (Perm.sign σ : ℝ) * (Perm.sign τ : ℝ) := by
    intro σ τ
    rw [Perm.sign_mul, Perm.sign_inv]
    push_cast
    ring
  have hinner : ∀ τ : Perm (Fin n), ∑ σ : Perm (Fin n), (Perm.sign σ : ℝ) * (Perm.sign τ : ℝ) *
      andreiefI (μ := μ) f g (σ * τ⁻¹) =
      ∑ ρ : Perm (Fin n), (Perm.sign ρ : ℝ) * andreiefI (μ := μ) f g ρ := by
    intro τ
    conv_rhs => rw [← Equiv.sum_comp (Equiv.mulRight τ⁻¹)]
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp only [Equiv.coe_mulRight]
    rw [hsign]
  rw [hR]
  simp_rw [hinner]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul, hL]
  have : (n.factorial : ℝ) ≠ 0 := by positivity
  field_simp
  try ring

end Measure

section Finite

variable {R : Type*} [CommRing R] {κ : Type*} [Fintype κ] {n : ℕ}

/-- The basic weighted sum `J(ρ) = ∑_x ∏ᵢ c(xᵢ) f (ρ i) (xᵢ) g i (xᵢ)`. -/
def andreiefJ (c : κ → R) (f g : Fin n → κ → R) (ρ : Perm (Fin n)) : R :=
  ∑ x : Fin n → κ, ∏ i, c (x i) * f (ρ i) (x i) * g i (x i)

lemma sum_prod_prod_eq (c : κ → R) (f g : Fin n → κ → R) (σ τ : Perm (Fin n)) :
    ∑ x : Fin n → κ, (∏ i, c (x i)) * (∏ i, f (σ i) (x i)) * (∏ i, g (τ i) (x i)) =
      andreiefJ c f g (σ * τ⁻¹) := by
  unfold andreiefJ
  conv_rhs => rw [← Equiv.sum_comp (Equiv.arrowCongr τ (Equiv.refl κ))]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [← Finset.prod_mul_distrib]
  conv_rhs => rw [← Equiv.prod_comp τ]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp [Equiv.arrowCongr_apply, Perm.mul_apply]

/-- **Andréief's identity, finite weighted form**, over any commutative ring. -/
theorem andreief_finite_vendored (c : κ → R) (f g : Fin n → κ → R) :
    (n.factorial : R) * (Matrix.of fun i j => ∑ k, c k * f i k * g j k).det =
      ∑ x : Fin n → κ, (∏ i, c (x i)) *
        (Matrix.of fun i j => f i (x j)).det * (Matrix.of fun i j => g i (x j)).det := by
  have hL : (Matrix.of fun i j => ∑ k, c k * f i k * g j k).det =
      ∑ ρ : Perm (Fin n), (Perm.sign ρ : R) * andreiefJ c f g ρ := by
    rw [Matrix.det_apply']
    refine Finset.sum_congr rfl fun ρ _ => ?_
    simp only [Matrix.of_apply, andreiefJ]
    rw [Finset.prod_univ_sum]
    simp only [Fintype.piFinset_univ]
  have hR : ∑ x : Fin n → κ, (∏ i, c (x i)) *
        (Matrix.of fun i j => f i (x j)).det * (Matrix.of fun i j => g i (x j)).det =
      ∑ τ : Perm (Fin n), ∑ σ : Perm (Fin n), (Perm.sign σ : R) * (Perm.sign τ : R) *
        andreiefJ c f g (σ * τ⁻¹) := by
    have hpt : ∀ x : Fin n → κ, (∏ i, c (x i)) *
        (Matrix.of fun i j => f i (x j)).det * (Matrix.of fun i j => g i (x j)).det =
        ∑ τ : Perm (Fin n), ∑ σ : Perm (Fin n), (Perm.sign σ : R) * (Perm.sign τ : R) *
          ((∏ i, c (x i)) * (∏ i, f (σ i) (x i)) * (∏ i, g (τ i) (x i))) := by
      intro x
      rw [Matrix.det_apply', Matrix.det_apply', mul_assoc, Finset.sum_mul_sum, Finset.mul_sum,
        Finset.sum_comm]
      refine Finset.sum_congr rfl fun τ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun σ _ => ?_
      simp only [Matrix.of_apply]
      ring
    simp_rw [hpt]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [← Finset.mul_sum, sum_prod_prod_eq]
  have hinner : ∀ τ : Perm (Fin n), ∑ σ : Perm (Fin n), (Perm.sign σ : R) * (Perm.sign τ : R) *
      andreiefJ c f g (σ * τ⁻¹) =
      ∑ ρ : Perm (Fin n), (Perm.sign ρ : R) * andreiefJ c f g ρ := by
    intro τ
    conv_rhs => rw [← Equiv.sum_comp (Equiv.mulRight τ⁻¹)]
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp only [Equiv.coe_mulRight, Perm.sign_mul, Perm.sign_inv, Units.val_mul, Int.cast_mul]
  rw [hR]
  simp_rw [hinner]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul, hL]

end Finite

end RH.Thesis.Andreief
