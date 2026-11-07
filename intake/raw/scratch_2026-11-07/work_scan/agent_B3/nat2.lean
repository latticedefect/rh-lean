import Scan.plans_2026_11_05.hammer.NaturalOfMeasure
open RH.Thesis MeasureTheory RH.Plans.Hammer.NaturalOfMeasure

example (ρ : ℝ → ℝ) (hρ0 : ∀ τ, 0 < τ → 0 ≤ ρ τ) (hρm : AEStronglyMeasurable ρ (volume.restrict (Set.Ioi 0)))
    (hint : ∀ x, 1 < x → ∀ g, IsWindow x g → IntegrableOn (fun τ => cosTransform g τ ^ 2 * ρ τ) (Set.Ioi 0))
    (hW : ∀ x, 1 < x → ∀ g, IsWindow x g → poleMoment g = 0 →
      weilForm x g = (1 / Real.pi) * ∫ τ in Set.Ioi (0:ℝ), cosTransform g τ ^ 2 * ρ τ) :
    Nonempty RH.NaturalHodge.NaturalHodgeRealisation := by
  set ν : Measure ℝ := volume.restrict (Set.Ioi (0:ℝ)) with hν
  set r : ℝ → ℝ := hρm.mk ρ with hr
  have hrm : Measurable r := hρm.stronglyMeasurable_mk.measurable
  have hrr : ρ =ᵐ[ν] r := hρm.ae_eq_mk
  have hf : Measurable (fun τ => ENNReal.ofReal (r τ)) := hrm.ennreal_ofReal
  have hlt : ∀ᵐ τ ∂ν, ENNReal.ofReal (r τ) < ⊤ := Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have h0 : ∀ᵐ τ ∂ν, 0 ≤ r τ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi, hrr] with τ hτ h
    rw [← h]; exact hρ0 τ hτ
  have e1 : ∀ᵐ τ ∂ν, (ENNReal.ofReal (r τ)).toReal = ρ τ := by
    filter_upwards [h0, hrr] with τ h h'
    rw [ENNReal.toReal_ofReal h, h']
  refine naturalHodge_of_measure (ν.withDensity fun τ => ENNReal.ofReal (r τ)) ?_ ?_
  · intro x hx g hg
    rw [integrable_withDensity_iff_integrable_smul' hf hlt]
    refine (hint x hx g hg).congr ?_
    filter_upwards [e1] with τ h
    simp only [smul_eq_mul, h]; ring
  · intro x hx g hg hM
    rw [hW x hx g hg hM, integral_withDensity_eq_integral_toReal_smul hf hlt]
    congr 1
    refine integral_congr_ae (μ := ν) ?_
    filter_upwards [e1] with τ h
    simp only [smul_eq_mul, h]; ring
