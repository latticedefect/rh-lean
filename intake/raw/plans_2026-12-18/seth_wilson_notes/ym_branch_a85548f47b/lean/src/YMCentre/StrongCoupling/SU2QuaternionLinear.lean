import YMIRBasin.ConcreteHaarSU2
import YMCentre.Toy2D.CharExpansion

/-! # `SU(2)` Quaternion-Linearity Polar Decomposition & Single-Link `Toy2D` Bridge
**Status:** `[AUTHOR: Antigravity — pending Claude 3-Lens review]` (`clay_complete = false`, `0` Clay seams `PROVED`).
Method note: Alpöge certificate-first workflow (`[SOURCE-READING ONLY — NOT KERNEL-VERIFIED]`,
`PREREG-T13-QUATERNION-STAPLE-V2`, seam `O-IR`).
Group-generic honesty (`C-8` / `D-6`): `StatementsV3.SUN 1` is subsingleton (`det = 1`), whereas genuine
`AbelianU1` / `AddCircle (2 * Real.pi)` also has polar closure in `ℂ` while deconfining in 4D for `β > β_c`.
Among non-Abelian `StatementsV3.SUN N` (`N ≥ 2`), real-linear closure `ℝ_{≥ 0} · SU(N)` is unique to `N = 2`.
Thus this module is a `Gate K2`/`K3` conditional-measure bridge to `YMCentre.Toy2D`, not a 4D `Gate K1` proof. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
namespace YMCentre.StrongCoupling
open StatementsV3 MeasureTheory

/-! ## 1. Quaternion Matrix `ℝ`-Subspace & Trace Linearity -/

/-- `2 × 2` complex matrix representation `[[α, -β̄], [β, ᾱ]]` of a real quaternion `(α, β) ∈ ℂ²`. -/
def quatMat (α β : ℂ) : Matrix (Fin 2) (Fin 2) ℂ := !![α, -star β; β, star α]

theorem quatMat_eq_suMat (α β : ℂ) : quatMat α β = YMCentre.Compactified.suMat ![α, β] := rfl

theorem coe_sun2_eq_quatMat (U : SUN 2) :
    (U : Matrix (Fin 2) (Fin 2) ℂ) = quatMat (U.1 0 0) (U.1 1 0) := by
  conv_lhs => rw [Matrix.eta_fin_two (U : Matrix (Fin 2) (Fin 2) ℂ)]
  rw [YMIRBasin.ConcreteHaar.entry_zero_one, YMIRBasin.ConcreteHaar.entry_one_one]; rfl

theorem quatMat_mem {α β : ℂ} (h : Complex.normSq α + Complex.normSq β = 1) :
    quatMat α β ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  rw [quatMat_eq_suMat]; exact YMCentre.Compactified.suMat_mem (w := ![α, β]) h

theorem quatMat_zero : quatMat 0 0 = 0 := by ext i j; fin_cases i <;> fin_cases j <;> simp [quatMat]
theorem quatMat_one : quatMat 1 0 = 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [quatMat]
theorem quatMat_add (α₁ β₁ α₂ β₂ : ℂ) : quatMat α₁ β₁ + quatMat α₂ β₂ = quatMat (α₁ + α₂) (β₁ + β₂) := by
  (ext i j; fin_cases i <;> fin_cases j <;> simp [quatMat]); ring
theorem quatMat_smul_ofReal (c : ℝ) (α β : ℂ) :
    (c : ℂ) • quatMat α β = quatMat ((c : ℂ) * α) ((c : ℂ) * β) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [quatMat]
theorem quatMat_smul_real (c : ℝ) (α β : ℂ) : c • quatMat α β = quatMat ((c : ℂ) * α) ((c : ℂ) * β) :=
  quatMat_smul_ofReal c α β
theorem star_quatMat (α β : ℂ) : star (quatMat α β) = quatMat (star α) (-β) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [quatMat, Matrix.star_apply]
theorem det_quatMat (α β : ℂ) :
    (quatMat α β).det = ((Complex.normSq α + Complex.normSq β : ℝ) : ℂ) := by
  rw [quatMat, Matrix.det_fin_two_of]; simp only [Complex.star_def, Complex.ofReal_add, ← Complex.mul_conj]; ring

/-- The `4`-dimensional `ℝ`-subspace of `2 × 2` quaternion matrices inside `M₂(ℂ)`. -/
def quatSubspace : Submodule ℝ (Matrix (Fin 2) (Fin 2) ℂ) where
  carrier := {M | ∃ α β : ℂ, M = quatMat α β}
  zero_mem' := ⟨0, 0, quatMat_zero.symm⟩
  add_mem' := by rintro _ _ ⟨α₁, β₁, rfl⟩ ⟨α₂, β₂, rfl⟩; exact ⟨α₁ + α₂, β₁ + β₂, quatMat_add α₁ β₁ α₂ β₂⟩
  smul_mem' := by rintro c _ ⟨α, β, rfl⟩; exact ⟨(c : ℂ) * α, (c : ℂ) * β, quatMat_smul_real c α β⟩

theorem sun2_coe_mem_quatSubspace (U : SUN 2) : (U : Matrix (Fin 2) (Fin 2) ℂ) ∈ quatSubspace :=
  ⟨U.1 0 0, U.1 1 0, coe_sun2_eq_quatMat U⟩

theorem re_trace_mul_star_quatMat_zero (g : Matrix (Fin 2) (Fin 2) ℂ) :
    (Matrix.trace (g * star (quatMat 0 0))).re = 0 := by
  rw [quatMat_zero, star_zero, mul_zero, Matrix.trace_zero, Complex.zero_re]

theorem re_trace_mul_star_quatMat_add (g : Matrix (Fin 2) (Fin 2) ℂ) (α₁ β₁ α₂ β₂ : ℂ) :
    (Matrix.trace (g * star (quatMat (α₁ + α₂) (β₁ + β₂)))).re =
      (Matrix.trace (g * star (quatMat α₁ β₁))).re + (Matrix.trace (g * star (quatMat α₂ β₂))).re := by
  rw [← quatMat_add, star_add, mul_add, Matrix.trace_add, Complex.add_re]

theorem re_trace_mul_star_quatMat_smul (g : Matrix (Fin 2) (Fin 2) ℂ) (c : ℝ) (α β : ℂ) :
    (Matrix.trace (g * star (quatMat ((c : ℂ) * α) ((c : ℂ) * β)))).re =
      c * (Matrix.trace (g * star (quatMat α β))).re := by
  have hst : star ((c : ℂ) • quatMat α β) = (c : ℂ) • star (quatMat α β) := by
    ext i j; simp [Matrix.star_apply]
  rw [← quatMat_smul_ofReal, hst, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

/-! ## 2. Quaternion Polar Decomposition & Finite `SU(2)` Sum Collapse -/

/-- Exact `SU(2)` quaternion polar decomposition `quatMat α β = (r : ℂ) • V` with `r = √(|α|² + |β|²)`. -/
theorem quatMat_eq_norm_smul_sun2 (α β : ℂ) :
    let r : ℝ := Real.sqrt (Complex.normSq α + Complex.normSq β)
    ∃ V : SUN 2, 0 ≤ r ∧ r ^ 2 = Complex.normSq α + Complex.normSq β ∧
      quatMat α β = (r : ℂ) • (V : Matrix (Fin 2) (Fin 2) ℂ) := by
  dsimp only
  set s : ℝ := Complex.normSq α + Complex.normSq β with hs_def
  have hs : 0 ≤ s := add_nonneg (Complex.normSq_nonneg α) (Complex.normSq_nonneg β)
  set r : ℝ := Real.sqrt s with hr_def
  have hr0 : 0 ≤ r := Real.sqrt_nonneg s
  have hr2 : r ^ 2 = s := Real.sq_sqrt hs
  by_cases hr : r = 0
  · have hs0 : s = 0 := by rw [← hr2, hr, sq, zero_mul]
    have hα : α = 0 := Complex.normSq_eq_zero.mp
      (by linarith [hs0, hs_def, Complex.normSq_nonneg α, Complex.normSq_nonneg β])
    have hβ : β = 0 := Complex.normSq_eq_zero.mp
      (by linarith [hs0, hs_def, Complex.normSq_nonneg α, Complex.normSq_nonneg β])
    refine ⟨1, hr0, hr2, ?_⟩
    rw [hα, hβ, hr, quatMat_zero, Complex.ofReal_zero, zero_smul]
  · have hs_ne : s ≠ 0 := fun h0 => hr (by rw [hr_def, h0, Real.sqrt_zero])
    have hnorm : Complex.normSq (((r⁻¹ : ℝ) : ℂ) * α) + Complex.normSq (((r⁻¹ : ℝ) : ℂ) * β) = 1 := by
      rw [Complex.normSq_mul, Complex.normSq_mul, Complex.normSq_ofReal]
      have hsq : r⁻¹ * r⁻¹ * Complex.normSq α + r⁻¹ * r⁻¹ * Complex.normSq β = (r ^ 2)⁻¹ * s := by
        rw [hs_def]; ring
      rw [hsq, hr2, inv_mul_cancel₀ hs_ne]
    refine ⟨⟨quatMat (((r⁻¹ : ℝ) : ℂ) * α) (((r⁻¹ : ℝ) : ℂ) * β), quatMat_mem hnorm⟩, hr0, hr2, ?_⟩
    change quatMat α β = (r : ℂ) • quatMat (((r⁻¹ : ℝ) : ℂ) * α) (((r⁻¹ : ℝ) : ℂ) * β)
    rw [quatMat_smul_ofReal, ← mul_assoc, ← mul_assoc, ← Complex.ofReal_mul,
      mul_inv_cancel₀ hr, Complex.ofReal_one, one_mul, one_mul]

/-- Any finite sum of `SU(2)` matrices collapses to `r • V` with `0 ≤ r ≤ s.card` and `V ∈ SUN 2`. -/
theorem sum_sun2_eq_smul_sun2 {ι : Type*} (s : Finset ι) (W : ι → SUN 2) :
    ∃ (r : ℝ) (V : SUN 2), 0 ≤ r ∧ r ≤ (s.card : ℝ) ∧
      (∑ i ∈ s, (W i : Matrix (Fin 2) (Fin 2) ℂ)) = (r : ℂ) • (V : Matrix (Fin 2) (Fin 2) ℂ) := by
  classical
  refine Finset.induction_on s ⟨0, 1, le_rfl, by simp, by simp⟩ fun a t ha ih => ?_
  obtain ⟨r₀, V₀, hr₀, hle₀, hsum₀⟩ := ih
  set α₁ : ℂ := (W a).1 0 0; set β₁ : ℂ := (W a).1 1 0
  set α₀ : ℂ := V₀.1 0 0; set β₀ : ℂ := V₀.1 1 0
  have hn₁ : Complex.normSq α₁ + Complex.normSq β₁ = 1 := YMIRBasin.ConcreteHaar.normSq_col (W a)
  have hn₀ : Complex.normSq α₀ + Complex.normSq β₀ = 1 := YMIRBasin.ConcreteHaar.normSq_col V₀
  obtain ⟨V, hr, hr2, hq⟩ := quatMat_eq_norm_smul_sun2 (α₁ + (r₀ : ℂ) * α₀) (β₁ + (r₀ : ℂ) * β₀)
  set r : ℝ := Real.sqrt (Complex.normSq (α₁ + (r₀ : ℂ) * α₀) + Complex.normSq (β₁ + (r₀ : ℂ) * β₀))
  have hsq_le : r ^ 2 ≤ (1 + r₀) ^ 2 := by
    rw [hr2]
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero] at hn₁ hn₀ ⊢
    have hdiff : ((α₁.re + r₀ * α₀.re) * (α₁.re + r₀ * α₀.re) +
          (α₁.im + r₀ * α₀.im) * (α₁.im + r₀ * α₀.im)) +
        ((β₁.re + r₀ * β₀.re) * (β₁.re + r₀ * β₀.re) + (β₁.im + r₀ * β₀.im) * (β₁.im + r₀ * β₀.im)) +
        r₀ * ((α₁.re - α₀.re) ^ 2 + (α₁.im - α₀.im) ^ 2 + (β₁.re - β₀.re) ^ 2 + (β₁.im - β₀.im) ^ 2) =
        (1 + r₀) * (α₁.re * α₁.re + α₁.im * α₁.im + (β₁.re * β₁.re + β₁.im * β₁.im)) +
          (r₀ ^ 2 + r₀) * (α₀.re * α₀.re + α₀.im * α₀.im + (β₀.re * β₀.re + β₀.im * β₀.im)) := by ring
    rw [hn₁, hn₀] at hdiff
    have hnn : 0 ≤ r₀ * ((α₁.re - α₀.re) ^ 2 + (α₁.im - α₀.im) ^ 2 +
        (β₁.re - β₀.re) ^ 2 + (β₁.im - β₀.im) ^ 2) := by positivity
    nlinarith
  have hr_le : r ≤ ((insert a t).card : ℝ) := by
    rw [Finset.card_insert_of_notMem ha, Nat.cast_add, Nat.cast_one]; nlinarith
  refine ⟨r, V, hr, hr_le, ?_⟩
  rw [Finset.sum_insert ha, hsum₀, coe_sun2_eq_quatMat (W a), coe_sun2_eq_quatMat V₀,
    quatMat_smul_ofReal, quatMat_add, hq]

/-! ## 3. Single-Link `sunHaar 2` Integral Identities to `YMCentre.Toy2D` -/

theorem sum_re_trace_mul_eq {ι : Type*} (s : Finset ι) (W : ι → SUN 2) (r : ℝ) (V : SUN 2)
    (hsum : (∑ i ∈ s, (W i : Matrix (Fin 2) (Fin 2) ℂ)) = (r : ℂ) • (V : Matrix (Fin 2) (Fin 2) ℂ))
    (g : SUN 2) :
    (∑ i ∈ s, (Matrix.trace (g.1 * (W i).1)).re) =
      r * (Matrix.trace ((g * V : SUN 2) : Matrix (Fin 2) (Fin 2) ℂ)).re := by
  rw [← Complex.re_sum, ← Matrix.trace_sum, ← Finset.mul_sum, hsum, Matrix.mul_smul,
    Matrix.trace_smul, ← coe_mul_SUN, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero]

theorem exp_sum_staples_eq_plaqWeight {ι : Type*} (s : Finset ι) (W : ι → SUN 2) (β r : ℝ) (V : SUN 2)
    (hsum : (∑ i ∈ s, (W i : Matrix (Fin 2) (Fin 2) ℂ)) = (r : ℂ) • (V : Matrix (Fin 2) (Fin 2) ℂ))
    (g : SUN 2) :
    Real.exp ((β / 2) * ∑ i ∈ s, (Matrix.trace (g.1 * (W i).1)).re) =
      YMCentre.Toy2D.plaqWeight (β * r) (g * V) := by
  rw [sum_re_trace_mul_eq s W r V hsum g, YMCentre.Toy2D.plaqWeight, YMCentre.Compactified.halfReTr]
  congr 1; ring

/-- Right-invariance of `sunHaar 2` collapses single-link staple integral to `YMCentre.Toy2D.Zβ (β * r)`. -/
theorem integral_exp_sum_staples_eq_Zβ {ι : Type*} (s : Finset ι) (W : ι → SUN 2) (β r : ℝ) (V : SUN 2)
    (hsum : (∑ i ∈ s, (W i : Matrix (Fin 2) (Fin 2) ℂ)) = (r : ℂ) • (V : Matrix (Fin 2) (Fin 2) ℂ)) :
    (∫ g : SUN 2, Real.exp ((β / 2) * ∑ i ∈ s, (Matrix.trace (g.1 * (W i).1)).re) ∂(sunHaar 2)) =
      YMCentre.Toy2D.Zβ (β * r) := by
  simp_rw [exp_sum_staples_eq_plaqWeight s W β r V hsum]
  rw [YMCentre.Toy2D.Zβ]
  exact integral_mul_right_eq_self (μ := sunHaar 2) (YMCentre.Toy2D.plaqWeight (β * r)) V

/-- Single-link Chebyshev character integral identity via `YMCentre.Toy2D.aW_eq`. -/
theorem integral_exp_sum_staples_mul_chiK_eq {ι : Type*} (s : Finset ι) (W : ι → SUN 2)
    (β r : ℝ) (V : SUN 2)
    (hsum : (∑ i ∈ s, (W i : Matrix (Fin 2) (Fin 2) ℂ)) = (r : ℂ) • (V : Matrix (Fin 2) (Fin 2) ℂ))
    (k : ℕ) :
    (∫ g : SUN 2, Real.exp ((β / 2) * ∑ i ∈ s, (Matrix.trace (g.1 * (W i).1)).re) *
        YMCentre.Toy2D.chiK k (g * V) ∂(sunHaar 2)) =
      ((k : ℝ) + 1) * YMCentre.Toy2D.Zβ (β * r) * YMCentre.Toy2D.cHat (β * r) k := by
  simp_rw [exp_sum_staples_eq_plaqWeight s W β r V hsum]
  rw [← YMCentre.Toy2D.aW_eq (β * r) k, YMCentre.Toy2D.aW]
  exact integral_mul_right_eq_self (μ := sunHaar 2)
    (fun U => YMCentre.Toy2D.plaqWeight (β * r) U * YMCentre.Toy2D.chiK k U) V

/-- Conditional expectation of `½ Re Tr(g * V)` (`k = 1` doubled spin) equals `cHat (β * r) 1`. -/
theorem conditional_halfReTr_eq_cHat_one {ι : Type*} (s : Finset ι) (W : ι → SUN 2)
    (β r : ℝ) (V : SUN 2)
    (hsum : (∑ i ∈ s, (W i : Matrix (Fin 2) (Fin 2) ℂ)) = (r : ℂ) • (V : Matrix (Fin 2) (Fin 2) ℂ)) :
    (∫ g : SUN 2, Real.exp ((β / 2) * ∑ i ∈ s, (Matrix.trace (g.1 * (W i).1)).re) *
        YMCentre.Compactified.halfReTr (g * V) ∂(sunHaar 2)) /
      (∫ g : SUN 2, Real.exp ((β / 2) * ∑ i ∈ s, (Matrix.trace (g.1 * (W i).1)).re) ∂(sunHaar 2)) =
      YMCentre.Toy2D.cHat (β * r) 1 := by
  have hchi : ∀ U : SUN 2, YMCentre.Compactified.halfReTr U =
      (1 / 2 : ℝ) * YMCentre.Toy2D.chiK 1 U := fun U => by
    have h := YMCentre.Toy2D.two_halfReTr_mul_chiK_zero U
    rw [YMCentre.Toy2D.chiK_zero, mul_one] at h; linarith
  have hnum : (∫ g : SUN 2, Real.exp ((β / 2) * ∑ i ∈ s, (Matrix.trace (g.1 * (W i).1)).re) *
      YMCentre.Compactified.halfReTr (g * V) ∂(sunHaar 2)) =
      YMCentre.Toy2D.Zβ (β * r) * YMCentre.Toy2D.cHat (β * r) 1 := by
    have heq : ∀ g : SUN 2,
        Real.exp ((β / 2) * ∑ i ∈ s, (Matrix.trace (g.1 * (W i).1)).re) *
          YMCentre.Compactified.halfReTr (g * V) =
        (1 / 2 : ℝ) * (Real.exp ((β / 2) * ∑ i ∈ s, (Matrix.trace (g.1 * (W i).1)).re) *
          YMCentre.Toy2D.chiK 1 (g * V)) := fun g => by rw [hchi]; ring
    simp_rw [heq]
    rw [integral_const_mul, integral_exp_sum_staples_mul_chiK_eq s W β r V hsum 1]; push_cast; ring
  rw [hnum, integral_exp_sum_staples_eq_Zβ s W β r V hsum,
    mul_div_cancel_left₀ _ (YMCentre.Toy2D.Zβ_pos (β * r)).ne']

/-- General probe Schur junction identity for single-link staple integration. -/
theorem integral_exp_sum_staples_mul_chiK_probe {ι : Type*} (s : Finset ι) (W : ι → SUN 2)
    (β r : ℝ) (V Q : SUN 2)
    (hsum : (∑ i ∈ s, (W i : Matrix (Fin 2) (Fin 2) ℂ)) = (r : ℂ) • (V : Matrix (Fin 2) (Fin 2) ℂ))
    (k : ℕ) :
    (∫ g : SUN 2, Real.exp ((β / 2) * ∑ i ∈ s, (Matrix.trace (g.1 * (W i).1)).re) *
        YMCentre.Toy2D.chiK k (g * Q) ∂(sunHaar 2)) =
      YMCentre.Toy2D.cHat (β * r) k * YMCentre.Toy2D.Zβ (β * r) * YMCentre.Toy2D.chiK k (V⁻¹ * Q) := by
  have hint : (fun g : SUN 2 => Real.exp ((β / 2) * ∑ i ∈ s, (Matrix.trace (g.1 * (W i).1)).re) *
      YMCentre.Toy2D.chiK k (g * Q)) =
      fun g => YMCentre.Toy2D.plaqWeight (β * r) (g * V) *
        YMCentre.Toy2D.chiK k ((g * V) * (V⁻¹ * Q)) := funext fun g => by
    rw [exp_sum_staples_eq_plaqWeight s W β r V hsum g, show g * Q = (g * V) * (V⁻¹ * Q) by group]
  rw [hint, integral_mul_right_eq_self (μ := sunHaar 2)
    (fun Z => YMCentre.Toy2D.plaqWeight (β * r) Z * YMCentre.Toy2D.chiK k (Z * (V⁻¹ * Q))) V,
    YMCentre.Toy2D.step_eigen YMCentre.Toy2D.openSU2CharacterStatements (β * r) k (V⁻¹ * Q),
    YMCentre.Toy2D.kappa_eq_cHat YMCentre.Toy2D.openSU2CharacterStatements (β * r) k]

end YMCentre.StrongCoupling
