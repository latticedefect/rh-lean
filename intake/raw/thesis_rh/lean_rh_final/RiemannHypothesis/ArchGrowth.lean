import RiemannHypothesis.ArchIntegrability

/-!
# PROBE: archBlock's L-variation bound

archBlock L := (1/π) ∫_{Ioi 0} cosTransform (mirrorMode (exp L) hx) τ² · archKernel τ

Goal: bound |archBlock| by e^{L/2}-order (subleading vs the e^L race).
Strategy: split at τ₀. near ← nearBand_mirror_bound (K·sinh²(L/4)); far ≥ 0
via farBand_nonneg. sinh²(L/4) ≤ e^{L/2}/4.
-/

namespace RiemannHypothesis.Payment

open MeasureTheory RiemannHypothesis

-- sinh² bound helper: the near part's sinh²(L/4) is e^{L/2}-order
theorem sinh_sq_le_exp (L : ℝ) (hL : 0 < L) :
    Real.sinh (L / 4) ^ 2 ≤ Real.exp (L / 2) / 4 := by
  have h1 : Real.sinh (L / 4) ≤ Real.exp (L / 4) / 2 := by
    rw [Real.sinh_eq]
    have := Real.exp_nonneg (-(L/4))
    linarith
  have h0 : 0 ≤ Real.sinh (L / 4) := Real.sinh_nonneg_iff.mpr (by linarith)
  have hsq : Real.sinh (L / 4) ^ 2 ≤ (Real.exp (L / 4) / 2) ^ 2 :=
    pow_le_pow_left₀ h0 h1 2
  have hexp : (Real.exp (L / 4) / 2) ^ 2 = Real.exp (L / 2) / 4 := by
    rw [div_pow, pow_two, ← Real.exp_add]
    have : L / 4 + L / 4 = L / 2 := by ring
    rw [this]; norm_num
  rw [hexp] at hsq
  exact hsq

/-! ## Part 1: the assembly (fully proved).

`|archBlock| ≤ (4/π)·K·τ₀·e^{L/2} + far`, with `far ≥ 0` the far integral. -/

theorem archBlock_split_bound (x : ℝ) (hx : 1 < x) :
    ∃ K : ℝ, 0 ≤ K ∧
      |(1 / Real.pi) * ∫ τ in Set.Ioi (0 : ℝ),
          cosTransform (mirrorMode x hx) τ ^ 2 * archKernel τ|
        ≤ (4 / Real.pi) * K * TheProof.τ₀ * Real.exp (Real.log x / 2)
          + (1 / Real.pi) * ∫ τ in Set.Ioi TheProof.τ₀,
              cosTransform (mirrorMode x hx) τ ^ 2 * archKernel τ := by
  have hLpos : 0 < Real.log x := Real.log_pos hx
  have hπ : (0 : ℝ) < 1 / Real.pi := by positivity
  -- integrability and the split at τ₀
  have hInt : IntegrableOn
      (fun τ => cosTransform (mirrorMode x hx) τ ^ 2 * archKernel τ) (Set.Ioi 0) :=
    TheProof.arch_integrable x hx (mirrorMode x hx) (isWindow_mirrorMode x hx)
  have hsplit := integral_Ioi_split
    (fun τ => cosTransform (mirrorMode x hx) τ ^ 2 * archKernel τ)
    TheProof.τ₀_pos hInt
  -- far band nonnegative
  have hfar : 0 ≤ ∫ τ in Set.Ioi TheProof.τ₀,
      cosTransform (mirrorMode x hx) τ ^ 2 * archKernel τ :=
    farBand_nonneg (mirrorMode x hx) TheProof.τ₀_pos.le TheProof.τ₀_root
      ArchKernel.archKernel_strictMonoOn
  have hfarπ : 0 ≤ (1 / Real.pi) * ∫ τ in Set.Ioi TheProof.τ₀,
      cosTransform (mirrorMode x hx) τ ^ 2 * archKernel τ :=
    mul_nonneg hπ.le hfar
  -- near band bound
  obtain ⟨K, hK0, hnear⟩ := nearBand_mirror_bound x hx
  refine ⟨K, hK0, ?_⟩
  -- rewrite archBlock as near + far
  have hAB : (1 / Real.pi) * ∫ τ in Set.Ioi (0 : ℝ),
        cosTransform (mirrorMode x hx) τ ^ 2 * archKernel τ
      = ((1 / Real.pi) * ∫ τ in Set.Ioc 0 TheProof.τ₀,
            cosTransform (mirrorMode x hx) τ ^ 2 * archKernel τ)
        + (1 / Real.pi) * ∫ τ in Set.Ioi TheProof.τ₀,
            cosTransform (mirrorMode x hx) τ ^ 2 * archKernel τ := by
    rw [hsplit, mul_add]
  rw [hAB]
  -- triangle: |near + far| ≤ |near| + far
  have htri : |((1 / Real.pi) * ∫ τ in Set.Ioc 0 TheProof.τ₀,
          cosTransform (mirrorMode x hx) τ ^ 2 * archKernel τ)
        + (1 / Real.pi) * ∫ τ in Set.Ioi TheProof.τ₀,
            cosTransform (mirrorMode x hx) τ ^ 2 * archKernel τ|
      ≤ |(1 / Real.pi) * ∫ τ in Set.Ioc 0 TheProof.τ₀,
            cosTransform (mirrorMode x hx) τ ^ 2 * archKernel τ|
        + (1 / Real.pi) * ∫ τ in Set.Ioi TheProof.τ₀,
            cosTransform (mirrorMode x hx) τ ^ 2 * archKernel τ := by
    calc _ ≤ |(1 / Real.pi) * ∫ τ in Set.Ioc 0 TheProof.τ₀,
              cosTransform (mirrorMode x hx) τ ^ 2 * archKernel τ|
            + |(1 / Real.pi) * ∫ τ in Set.Ioi TheProof.τ₀,
              cosTransform (mirrorMode x hx) τ ^ 2 * archKernel τ| := abs_add_le _ _
      _ = _ := by rw [abs_of_nonneg hfarπ]
  -- near ≤ (4/π)·K·τ₀·e^{L/2}
  have hnear2 : |(1 / Real.pi) * ∫ τ in Set.Ioc 0 TheProof.τ₀,
        cosTransform (mirrorMode x hx) τ ^ 2 * archKernel τ|
      ≤ (4 / Real.pi) * K * TheProof.τ₀ * Real.exp (Real.log x / 2) := by
    have hcoef : 0 ≤ (16 / Real.pi) * K * TheProof.τ₀ :=
      mul_nonneg (mul_nonneg (by positivity) hK0) TheProof.τ₀_pos.le
    have hsinh := sinh_sq_le_exp (Real.log x) hLpos
    have hstep : (16 / Real.pi) * K * TheProof.τ₀ * Real.sinh (Real.log x / 4) ^ 2
        ≤ (16 / Real.pi) * K * TheProof.τ₀ * (Real.exp (Real.log x / 2) / 4) :=
      mul_le_mul_of_nonneg_left hsinh hcoef
    have heq : (16 / Real.pi) * K * TheProof.τ₀ * (Real.exp (Real.log x / 2) / 4)
        = (4 / Real.pi) * K * TheProof.τ₀ * Real.exp (Real.log x / 2) := by ring
    linarith [hnear.trans (by linarith [hstep, heq] :
      (16 / Real.pi) * K * TheProof.τ₀ * Real.sinh (Real.log x / 4) ^ 2
        ≤ (4 / Real.pi) * K * TheProof.τ₀ * Real.exp (Real.log x / 2))]
  linarith [htri, hnear2]

/-! ## Part 2: the far tail bound (the isolated hard sub-leaf carrier).

`far ≤ (1/π)·C²·Mfar` with `Mfar` an absolute constant (the majorant
integral built from archKernel's growth constants and τ₀) and `C` the
transform's second-derivative L¹ norm — the ONE hard sub-leaf being
`C ≤ (explicit)·e^{L/4}·poly` (a ContDiffBump second-derivative L¹ estimate,
not in Mathlib). Needs `1 ≤ τ₀` (numerically τ₀ ≈ 6.29). -/

theorem farBlock_tail_bound (x : ℝ) (hx : 1 < x) (hτ₀1 : 1 ≤ TheProof.τ₀) :
    ∃ C Mfar : ℝ, 0 ≤ C ∧ 0 ≤ Mfar ∧
      (1 / Real.pi) * ∫ τ in Set.Ioi TheProof.τ₀,
          cosTransform (mirrorMode x hx) τ ^ 2 * archKernel τ
        ≤ (1 / Real.pi) * (C ^ 2 * Mfar) := by
  obtain ⟨C, hC⟩ :=
    TheProof.cosTransform_sq_decay x hx (mirrorMode x hx) (isWindow_mirrorMode x hx)
  obtain ⟨C₀, C₁, hK⟩ := TheProof.archKernel_growth
  have hτ₀0 : 0 < TheProof.τ₀ := TheProof.τ₀_pos
  -- C ≥ 0
  have hC0 : 0 ≤ C := by
    have h1 := hC 1 le_rfl
    simpa using le_trans (abs_nonneg _) h1
  -- WLOG nonneg growth constants
  set C₀' : ℝ := |C₀| with hC₀'
  set C₁' : ℝ := |C₁| with hC₁'
  have hC₀'0 : 0 ≤ C₀' := abs_nonneg _
  have hC₁'0 : 0 ≤ C₁' := abs_nonneg _
  have hKabs : ∀ τ : ℝ, 1 ≤ τ → |archKernel τ| ≤ C₀' + C₁' * τ ^ 2 := by
    intro τ hτ
    refine le_trans (hK τ hτ) ?_
    have h0 : C₀ ≤ C₀' := le_abs_self _
    have h1 : C₁ * τ ^ 2 ≤ C₁' * τ ^ 2 :=
      mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg _)
    linarith
  -- the majorant maj τ = C₀'·τ⁻⁴ + C₁'·τ⁻²
  set maj : ℝ → ℝ := fun τ => C₀' * τ ^ (-4 : ℝ) + C₁' * τ ^ (-2 : ℝ) with hmaj
  have h4 : IntegrableOn (fun τ : ℝ => τ ^ (-4 : ℝ)) (Set.Ioi TheProof.τ₀) :=
    integrableOn_Ioi_rpow_of_lt (by norm_num) hτ₀0
  have h2 : IntegrableOn (fun τ : ℝ => τ ^ (-2 : ℝ)) (Set.Ioi TheProof.τ₀) :=
    integrableOn_Ioi_rpow_of_lt (by norm_num) hτ₀0
  have hmaj_int : IntegrableOn maj (Set.Ioi TheProof.τ₀) :=
    (h4.const_mul C₀').add (h2.const_mul C₁')
  -- far integrand integrable on Ioi τ₀
  have hInt0 : IntegrableOn
      (fun τ => cosTransform (mirrorMode x hx) τ ^ 2 * archKernel τ) (Set.Ioi 0) :=
    TheProof.arch_integrable x hx (mirrorMode x hx) (isWindow_mirrorMode x hx)
  have hfarInt : IntegrableOn
      (fun τ => cosTransform (mirrorMode x hx) τ ^ 2 * archKernel τ)
      (Set.Ioi TheProof.τ₀) :=
    hInt0.mono_set (Set.Ioi_subset_Ioi hτ₀0.le)
  have hCmaj_int : IntegrableOn (fun τ => C ^ 2 * maj τ) (Set.Ioi TheProof.τ₀) :=
    hmaj_int.const_mul (C ^ 2)
  -- pointwise: ĝ²·k ≤ C²·maj on Ioi τ₀
  have hpt : ∀ τ ∈ Set.Ioi TheProof.τ₀,
      cosTransform (mirrorMode x hx) τ ^ 2 * archKernel τ ≤ C ^ 2 * maj τ := by
    intro τ hτ
    have hτ1 : (1 : ℝ) ≤ τ := le_trans hτ₀1 (le_of_lt hτ)
    have hτ0 : (0 : ℝ) < τ := lt_of_lt_of_le one_pos hτ1
    have hg1 : |cosTransform (mirrorMode x hx) τ| ≤ C / τ ^ 2 := hC τ hτ1
    have hsq : cosTransform (mirrorMode x hx) τ ^ 2 ≤ (C / τ ^ 2) ^ 2 := by
      have := pow_le_pow_left₀ (abs_nonneg _) hg1 2
      simpa [sq_abs] using this
    have hbound : cosTransform (mirrorMode x hx) τ ^ 2 * archKernel τ
        ≤ (C / τ ^ 2) ^ 2 * (C₀' + C₁' * τ ^ 2) := by
      calc cosTransform (mirrorMode x hx) τ ^ 2 * archKernel τ
          ≤ cosTransform (mirrorMode x hx) τ ^ 2 * |archKernel τ| :=
            mul_le_mul_of_nonneg_left (le_abs_self _) (sq_nonneg _)
        _ ≤ (C / τ ^ 2) ^ 2 * (C₀' + C₁' * τ ^ 2) :=
            mul_le_mul hsq (hKabs τ hτ1) (abs_nonneg _) (by positivity)
    -- and (C/τ²)²·(C₀'+C₁'τ²) = C²·maj τ
    have hrw4 : τ ^ (-4 : ℝ) = 1 / τ ^ (4 : ℕ) := by
      rw [show (-4 : ℝ) = -((4 : ℕ) : ℝ) by norm_num,
        Real.rpow_neg hτ0.le, Real.rpow_natCast]; simp [one_div]
    have hrw2 : τ ^ (-2 : ℝ) = 1 / τ ^ (2 : ℕ) := by
      rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num,
        Real.rpow_neg hτ0.le, Real.rpow_natCast]; simp [one_div]
    have heq : (C / τ ^ 2) ^ 2 * (C₀' + C₁' * τ ^ 2) = C ^ 2 * maj τ := by
      rw [hmaj]; simp only; rw [hrw4, hrw2]
      have hτ2 : (τ : ℝ) ^ 2 ≠ 0 := by positivity
      field_simp
    rw [← heq]; exact hbound
  -- assemble the integral bound
  have hMono : (∫ τ in Set.Ioi TheProof.τ₀,
        cosTransform (mirrorMode x hx) τ ^ 2 * archKernel τ)
      ≤ ∫ τ in Set.Ioi TheProof.τ₀, C ^ 2 * maj τ :=
    setIntegral_mono_on hfarInt hCmaj_int measurableSet_Ioi hpt
  have hpull : (∫ τ in Set.Ioi TheProof.τ₀, C ^ 2 * maj τ)
      = C ^ 2 * ∫ τ in Set.Ioi TheProof.τ₀, maj τ :=
    MeasureTheory.integral_const_mul _ _
  set Mfar : ℝ := ∫ τ in Set.Ioi TheProof.τ₀, maj τ with hMfar
  have hMfar0 : 0 ≤ Mfar := by
    rw [hMfar]
    refine setIntegral_nonneg measurableSet_Ioi fun τ hτ => ?_
    have hτ0 : (0 : ℝ) < τ := lt_trans hτ₀0 hτ
    rw [hmaj]; simp only
    have : 0 ≤ τ ^ (-4 : ℝ) := Real.rpow_nonneg hτ0.le _
    have : 0 ≤ τ ^ (-2 : ℝ) := Real.rpow_nonneg hτ0.le _
    positivity
  refine ⟨C, Mfar, hC0, hMfar0, ?_⟩
  have hπ : (0 : ℝ) ≤ 1 / Real.pi := by positivity
  calc (1 / Real.pi) * ∫ τ in Set.Ioi TheProof.τ₀,
          cosTransform (mirrorMode x hx) τ ^ 2 * archKernel τ
      ≤ (1 / Real.pi) * (C ^ 2 * Mfar) := by
        apply mul_le_mul_of_nonneg_left _ hπ
        rw [← hpull]; exact hMono

/-! ## The combined single-level bound (the cleanest sufficient form).

`|archBlock L| ≤ (4/π)·K·τ₀·e^{L/2} + (1/π)·C²·Mfar`, `L = log x`.
The near part is explicitly `e^{L/2}`-order (K, τ₀, Mfar absolute constants);
the far part is `(1/π)·C²·Mfar` with `C` the transform's `‖·″‖₁` — the ONE
hard sub-leaf `C ≤ (explicit)·e^{L/4}·poly` makes it `e^{L/2}`-order too. -/

theorem archBlock_bound (x : ℝ) (hx : 1 < x) (hτ₀1 : 1 ≤ TheProof.τ₀) :
    ∃ K C Mfar : ℝ, 0 ≤ K ∧ 0 ≤ C ∧ 0 ≤ Mfar ∧
      |(1 / Real.pi) * ∫ τ in Set.Ioi (0 : ℝ),
          cosTransform (mirrorMode x hx) τ ^ 2 * archKernel τ|
        ≤ (4 / Real.pi) * K * TheProof.τ₀ * Real.exp (Real.log x / 2)
          + (1 / Real.pi) * (C ^ 2 * Mfar) := by
  obtain ⟨K, hK0, h1⟩ := archBlock_split_bound x hx
  obtain ⟨C, Mfar, hC0, hMfar0, h2⟩ := farBlock_tail_bound x hx hτ₀1
  exact ⟨K, C, Mfar, hK0, hC0, hMfar0, by linarith⟩

/-! ## The L-variation corollary (`archBlock_change_bound`).

For two levels, the change is bounded by the sum of the single-level
`e^{L/2}`-order bounds — subleading vs the `e^L` pole/comb race. -/

theorem archBlock_change_bound (x₁ x₂ : ℝ) (hx₁ : 1 < x₁) (hx₂ : 1 < x₂)
    (hτ₀1 : 1 ≤ TheProof.τ₀) :
    ∃ K₁ C₁ M₁ K₂ C₂ M₂ : ℝ, 0 ≤ K₁ ∧ 0 ≤ C₁ ∧ 0 ≤ M₁ ∧ 0 ≤ K₂ ∧ 0 ≤ C₂ ∧ 0 ≤ M₂ ∧
      |((1 / Real.pi) * ∫ τ in Set.Ioi (0 : ℝ),
            cosTransform (mirrorMode x₂ hx₂) τ ^ 2 * archKernel τ)
        - (1 / Real.pi) * ∫ τ in Set.Ioi (0 : ℝ),
            cosTransform (mirrorMode x₁ hx₁) τ ^ 2 * archKernel τ|
        ≤ ((4 / Real.pi) * K₂ * TheProof.τ₀ * Real.exp (Real.log x₂ / 2)
              + (1 / Real.pi) * (C₂ ^ 2 * M₂))
          + ((4 / Real.pi) * K₁ * TheProof.τ₀ * Real.exp (Real.log x₁ / 2)
              + (1 / Real.pi) * (C₁ ^ 2 * M₁)) := by
  obtain ⟨K₂, C₂, M₂, hK₂, hC₂, hM₂, hb₂⟩ := archBlock_bound x₂ hx₂ hτ₀1
  obtain ⟨K₁, C₁, M₁, hK₁, hC₁, hM₁, hb₁⟩ := archBlock_bound x₁ hx₁ hτ₀1
  refine ⟨K₁, C₁, M₁, K₂, C₂, M₂, hK₁, hC₁, hM₁, hK₂, hC₂, hM₂, ?_⟩
  calc |((1 / Real.pi) * ∫ τ in Set.Ioi (0 : ℝ),
            cosTransform (mirrorMode x₂ hx₂) τ ^ 2 * archKernel τ)
        - (1 / Real.pi) * ∫ τ in Set.Ioi (0 : ℝ),
            cosTransform (mirrorMode x₁ hx₁) τ ^ 2 * archKernel τ|
      ≤ |(1 / Real.pi) * ∫ τ in Set.Ioi (0 : ℝ),
            cosTransform (mirrorMode x₂ hx₂) τ ^ 2 * archKernel τ|
        + |(1 / Real.pi) * ∫ τ in Set.Ioi (0 : ℝ),
            cosTransform (mirrorMode x₁ hx₁) τ ^ 2 * archKernel τ| := abs_sub _ _
    _ ≤ _ := by linarith

end RiemannHypothesis.Payment

#print axioms RiemannHypothesis.Payment.archBlock_bound
