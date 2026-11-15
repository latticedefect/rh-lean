-- rh-lean's own (2026-11-15; Tom: "keep working on it"). Smooth-kernel readers as averages of the sharp error over
-- dilations: `dilAvg k w x = ∫₁^w err0(x u) k(u) du`, `1 < w < 2`. This file: the Mellin transform of one dilate,
-- `∫₁^∞ x^(−(s+1)) err0(x u) dx = u^s ∫₁^∞ v^(−(s+1)) err0(v) dv + (u^s − 1)/s` (`dilate_transform`), the step that turns
-- the transform of a dilation average into the kernel's transform times the sharp reader's. Intake only: not built.
import RieszDoor

set_option autoImplicit false
noncomputable section

namespace RH.OneSided

open MeasureTheory Set Filter Topology
open RH.Collab.Mellin DesertTargetAudit.V305
open scoped ArithmeticFunction

/-- On `[1, 2)` the sharp error is `Λ(1) − 1 = −1`. -/
lemma err0_eq_neg_one {v : ℝ} (h1 : 1 ≤ v) (h2 : v < 2) : err0 v = -1 := by
  have hf : ⌊v⌋₊ = 1 := (Nat.floor_eq_iff (by linarith)).mpr ⟨by simpa using h1, by norm_num; linarith⟩
  simp [err0, hf, ArithmeticFunction.vonMangoldt_apply_one]

/-- The integrand of the sharp reader's transform. -/
def gfun (s : ℂ) (v : ℝ) : ℂ := (v : ℂ) ^ (-(s + 1)) * ((err0 v : ℝ) : ℂ)

lemma tailFun_reader_zero (s : ℂ) {x : ℝ} (hx : 0 < x) : tailFun (reader 0) s x = gfun s x := by
  have h := tailFun_reader 0 s hx
  simp only [Nat.cast_zero, add_zero] at h
  rw [h]
  rfl

lemma integrableOn_gfun {s : ℂ} (hs : 3 < s.re) : IntegrableOn (gfun s) (Ioi 1) := by
  have hmeas : AEStronglyMeasurable (reader 0) (volume.restrict (Ioi (1 : ℝ))) :=
    (locallyIntegrableOn_reader 0).aestronglyMeasurable
  have h := integrableOn_tailFun_mono (reader 0) hmeas (integrableOn_tailFun_reader 0)
    (s' := s) (by simpa using hs.le)
  exact h.congr_fun (fun x hx => tailFun_reader_zero s (lt_trans one_pos hx)) measurableSet_Ioi

lemma tailMellin_reader_zero (s : ℂ) : tailMellin (reader 0) s = ∫ v in Ioi (1 : ℝ), gfun s v := by
  unfold tailMellin
  refine setIntegral_congr_fun measurableSet_Ioi (fun x hx => ?_)
  exact tailFun_reader_zero s (lt_trans one_pos hx)

/-- **The transform of one dilate of the sharp error.** For `1 < u < 2` and `Re s > 3`:
`∫₁^∞ x^(−(s+1)) err0(x u) dx = u^s ∫₁^∞ v^(−(s+1)) err0(v) dv + (u^s − 1)/s`.
Proof path: the Mellin transform of a dilation average of the sharp error, one dilate at a time. -/
theorem dilate_transform {u : ℝ} (hu1 : 1 < u) (hu2 : u < 2) {s : ℂ} (hs : 3 < s.re) :
    ∫ x in Ioi (1 : ℝ), (x : ℂ) ^ (-(s + 1)) * ((err0 (x * u) : ℝ) : ℂ)
      = (u : ℂ) ^ s * (∫ v in Ioi (1 : ℝ), gfun s v) + ((u : ℂ) ^ s - 1) / s := by
  have hu0 : (0 : ℝ) < u := by linarith
  have huc : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu0.ne'
  have hs0 : s ≠ 0 := fun h => by rw [h] at hs; simp at hs; linarith
  -- the integrand as a dilate of `gfun`
  have hpt : ∀ x ∈ Ioi (1 : ℝ), (x : ℂ) ^ (-(s + 1)) * ((err0 (x * u) : ℝ) : ℂ)
      = (u : ℂ) ^ (s + 1) * gfun s (u * x) := by
    intro x hx
    have hx0 : (0 : ℝ) < x := lt_trans one_pos hx
    simp only [gfun]
    rw [Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg hu0.le hx0.le, mul_comm u x, ← mul_assoc,
      ← mul_assoc, ← Complex.cpow_add _ _ huc]
    simp
  rw [setIntegral_congr_fun measurableSet_Ioi hpt, integral_const_mul,
    integral_comp_mul_left_Ioi (gfun s) 1 hu0, mul_one]
  -- split `(u, ∞) = (1, ∞) \ (1, u]`
  have hI := integrableOn_gfun hs
  have hI1 : IntegrableOn (gfun s) (Ioc 1 u) := hI.mono_set Ioc_subset_Ioi_self
  have hI2 : IntegrableOn (gfun s) (Ioi u) := hI.mono_set (Ioi_subset_Ioi hu1.le)
  have hunion : ∫ v in Ioi (1 : ℝ), gfun s v = (∫ v in Ioc 1 u, gfun s v) + ∫ v in Ioi u, gfun s v := by
    rw [← Ioc_union_Ioi_eq_Ioi hu1.le]
    exact MeasureTheory.setIntegral_union (Set.disjoint_left.mpr fun v hv hv' => not_lt.mpr hv.2 hv')
      measurableSet_Ioi hI1 hI2
  -- on `(1, u]` the sharp error is `−1`
  have hlow : ∫ v in Ioc 1 u, gfun s v = ((u : ℂ) ^ (-s) - 1) / s := by
    have hc : ∫ v in Ioc 1 u, gfun s v = ∫ v in Ioc 1 u, -((v : ℂ) ^ (-(s + 1))) := by
      refine setIntegral_congr_fun measurableSet_Ioc (fun v hv => ?_)
      simp only [gfun]
      rw [err0_eq_neg_one hv.1.le (lt_of_le_of_lt hv.2 hu2)]
      push_cast
      ring
    rw [hc, integral_neg, ← intervalIntegral.integral_of_le hu1.le,
      integral_cpow (Or.inr ⟨by
        intro h
        apply hs0
        linear_combination -h, by
        rw [Set.uIcc_of_le hu1.le]
        intro h0
        have := h0.1
        linarith⟩)]
    have h1 : -(s + 1) + 1 = -s := by ring
    rw [h1]
    simp only [Complex.ofReal_one, Complex.one_cpow]
    field_simp
  have hinv : (u : ℂ) ^ s * (u : ℂ) ^ (-s) = 1 := by
    rw [← Complex.cpow_add _ _ huc, add_neg_cancel, Complex.cpow_zero]
  have hpow : (u : ℂ) ^ (s + 1) = (u : ℂ) ^ s * (u : ℂ) := by
    rw [Complex.cpow_add _ _ huc, Complex.cpow_one]
  have htail : ∫ v in Ioi u, gfun s v = (∫ v in Ioi (1 : ℝ), gfun s v) - ((u : ℂ) ^ (-s) - 1) / s := by
    rw [hunion, hlow]
    ring
  rw [htail, hpow]
  simp only [Complex.real_smul, Complex.ofReal_inv]
  set I : ℂ := ∫ v in Ioi (1 : ℝ), gfun s v with hIdef
  have h1 : (u : ℂ) ^ s * (u : ℂ) * ((u : ℂ)⁻¹ * (I - ((u : ℂ) ^ (-s) - 1) / s))
      = (u : ℂ) ^ s * I - ((u : ℂ) ^ s * (u : ℂ) ^ (-s) - (u : ℂ) ^ s) / s := by
    field_simp
  rw [h1, hinv]
  ring

end RH.OneSided

#print axioms RH.OneSided.dilate_transform
