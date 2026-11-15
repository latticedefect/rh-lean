-- rh-lean's own (2026-11-15; Tom: "can you try it here", "Yes, Riesz door"). A one-sided bound on a reader gives a
-- zero-free half-plane (Landau's method), from a Mellin relation.
-- Applies Seth Schultz's Landau lemma `DesertTargetAudit.V305.nonnegative_mellin_integrable_of_entire_relation` and
-- `differentiableOn_tailMellin_of_integrable` (seth-schultz/lattice-collab @ 0d9c598d,
-- research/candidates/v305-one-sided-projected-rh-bridge/NonnegativeMellinBoundary.lean, Mathlib only, compiled unchanged
-- at the pin), and the sealed `RH.Collab.Mellin` statements (`zetaReg`, `zetaSing`, `eventually_eq_zero_of_deriv_eq_mul`)
-- and `RH.Shot.riemannZeta_ne_zero_of_real`. Intake only: not built, not in the DAG.
import NonnegativeMellinBoundary
import Theorems.Thm_RH_Collab_Mellin_differentiable_zetaReg
import Theorems.Thm_RH_Collab_Mellin_differentiable_zetaSing
import Theorems.Thm_RH_Collab_Mellin_eventually_eq_zero_of_deriv_eq_mul
import Theorems.Thm_RH_Collab_Mellin_zetaReg_ne_zero_of_one_le_re
import Theorems.Thm_RH_Collab_Mellin_zetaReg_of_ne
import Theorems.Thm_RH_Shot_riemannZeta_ne_zero_of_real

set_option autoImplicit false
noncomputable section

namespace RH.OneSided

open MeasureTheory Set Filter Topology
open RH.Collab.Mellin DesertTargetAudit.V305

/-! ### The power term -/

/-- `x^(−s−½) · x^ε = x^(−s−½+ε)` for `x > 0`. -/
lemma cpow_mul_rpow (s : ℂ) (ε : ℝ) {x : ℝ} (hx : 0 < x) :
    (x : ℂ) ^ (-s - (1 / 2 : ℂ)) * ((x ^ ε : ℝ) : ℂ) = (x : ℂ) ^ (-s - (1 / 2 : ℂ) + (ε : ℂ)) := by
  rw [Complex.ofReal_cpow hx.le, ← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hx.ne')]

lemma re_pow_exp (s : ℂ) (ε : ℝ) : (-s - (1 / 2 : ℂ) + (ε : ℂ)).re = -s.re - 1 / 2 + ε := by
  simp

/-- The power term is integrable against the Mellin weight when `½ + ε < Re s`. -/
lemma integrableOn_pow (s : ℂ) (ε : ℝ) (hs : 1 / 2 + ε < s.re) :
    IntegrableOn (fun x : ℝ => (x : ℂ) ^ (-s - (1 / 2 : ℂ)) * ((x ^ ε : ℝ) : ℂ)) (Ioi 1) := by
  have h := integrableOn_Ioi_cpow_of_lt (a := -s - (1 / 2 : ℂ) + (ε : ℂ))
    (by rw [re_pow_exp]; linarith) (c := 1) one_pos
  refine h.congr_fun (fun x hx => ?_) measurableSet_Ioi
  exact (cpow_mul_rpow s ε (lt_trans one_pos hx)).symm

/-- `∫₁^∞ x^(−s−½) x^ε dx = 1/(s − (½ + ε))` when `½ + ε < Re s`. -/
lemma integral_pow (s : ℂ) (ε : ℝ) (hs : 1 / 2 + ε < s.re) :
    ∫ x in Ioi (1 : ℝ), (x : ℂ) ^ (-s - (1 / 2 : ℂ)) * ((x ^ ε : ℝ) : ℂ) = 1 / (s - ((1 / 2 + ε : ℝ) : ℂ)) := by
  have h := integral_Ioi_cpow_of_lt (a := -s - (1 / 2 : ℂ) + (ε : ℂ))
    (by rw [re_pow_exp]; linarith) (c := 1) one_pos
  have hc : ∫ x in Ioi (1 : ℝ), (x : ℂ) ^ (-s - (1 / 2 : ℂ)) * ((x ^ ε : ℝ) : ℂ)
      = ∫ x in Ioi (1 : ℝ), (x : ℂ) ^ (-s - (1 / 2 : ℂ) + (ε : ℂ)) :=
    setIntegral_congr_fun measurableSet_Ioi (fun x hx => cpow_mul_rpow s ε (lt_trans one_pos hx))
  rw [hc, h]
  have hne : s - ((1 / 2 + ε : ℝ) : ℂ) ≠ 0 := by
    intro h0
    have := congrArg Complex.re h0
    simp at this
    linarith
  have hne' : -s - (1 / 2 : ℂ) + (ε : ℂ) + 1 ≠ 0 := by
    intro h0
    apply hne
    push_cast
    linear_combination -h0
  simp only [Complex.ofReal_one, Complex.one_cpow]
  rw [div_eq_div_iff hne' hne]
  push_cast
  ring

/-! ### `zetaReg` on the real axis -/

/-- `zetaReg` does not vanish at real points right of `½`. -/
lemma zetaReg_ne_zero_of_real {t : ℝ} (ht : 1 / 2 < t) : zetaReg (t : ℂ) ≠ 0 := by
  rcases lt_or_ge t 1 with h1 | h1
  · have hne : (t : ℂ) ≠ 1 := by
      intro h
      have := congrArg Complex.re h
      simp at this
      linarith
    rw [zetaReg_of_ne hne]
    exact mul_ne_zero (sub_ne_zero.mpr hne) (RH.Shot.riemannZeta_ne_zero_of_real t (by linarith) h1)
  · exact zetaReg_ne_zero_of_one_le_re (by simpa using h1)

/-! ### The door -/

/-- **A one-sided bound gives a zero-free half-plane.** Let `r` be a reader with the Mellin relation
`D(s) · zetaReg(s) · ∫₁^∞ x^(−s−½) r(x) dx = −zetaReg′(s) − zetaSing(s) · zetaReg(s)` on `Re s > r1`, `D` entire and
nonzero at real points right of `½`. If for one sign `σ` and some `ε > 0`, `σ · r(x) ≤ C · x^ε` for every `x > 1`, then
`zetaReg` has no zero on `Re s > ½ + ε`. Proof path: the smooth form of Seth Schultz's V305 (one fixed sign suffices), by
Landau's theorem on Mellin transforms of nonnegative functions; the Riesz readers are its instances. -/
theorem zetaReg_ne_zero_of_oneSided (r : ℝ → ℝ) (D : ℂ → ℂ) (hD : Differentiable ℂ D)
    (hDreal : ∀ t : ℝ, 1 / 2 < t → D (t : ℂ) ≠ 0)
    (hloc : LocallyIntegrableOn r (Ioi 1)) (r1 : ℝ)
    (hinit : IntegrableOn (tailFun r (r1 : ℂ)) (Ioi 1))
    (hrel : ∀ s : ℂ, r1 < s.re →
      D s * zetaReg s * tailMellin r s = -deriv zetaReg s - zetaSing s * zetaReg s)
    (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) (ε C : ℝ) (hε : 0 < ε)
    (hone : ∀ x : ℝ, 1 < x → σ * r x ≤ C * x ^ ε)
    (s₀ : ℂ) (hs₀ : 1 / 2 + ε < s₀.re) : zetaReg s₀ ≠ 0 := by
  have hσ0 : (σ : ℂ) ≠ 0 := by
    rcases hσ with h | h <;> simp [h]
  set b : ℝ := 1 / 2 + ε with hb
  set h : ℝ → ℝ := fun x => C * x ^ ε - σ * r x with hh
  have hmeas : AEStronglyMeasurable r (volume.restrict (Ioi (1 : ℝ))) := hloc.aestronglyMeasurable
  -- nonnegativity and local integrability of `h`
  have hpos : ∀ x : ℝ, 1 < x → 0 ≤ h x := fun x hx => by
    have := hone x hx
    simp only [hh]
    linarith
  have hloc_h : LocallyIntegrableOn h (Ioi 1) := by
    have h1 : LocallyIntegrableOn (fun x : ℝ => C * x ^ ε) (Ioi 1) :=
      ((continuous_const.mul (Real.continuous_rpow_const hε.le)).locallyIntegrable).locallyIntegrableOn _
    have h2 : LocallyIntegrableOn (fun x : ℝ => σ * r x) (Ioi 1) := fun x hx => by
      obtain ⟨u, hu, hi⟩ := hloc x hx
      exact ⟨u, hu, hi.const_mul σ⟩
    exact h1.sub h2
  -- the reader's Mellin integrand is integrable right of `r1`
  have hr_int : ∀ s : ℂ, r1 ≤ s.re → IntegrableOn (tailFun r s) (Ioi 1) := fun s hs =>
    integrableOn_tailFun_mono r hmeas hinit (by simpa using hs)
  -- the transform of `h`, right of `max b r1`
  have hsplit : ∀ s : ℂ, b < s.re → r1 ≤ s.re →
      (fun x : ℝ => (x : ℂ) ^ (-s - (1 / 2 : ℂ)) * ((h x : ℝ) : ℂ))
        = fun x : ℝ => (C : ℂ) * ((x : ℂ) ^ (-s - (1 / 2 : ℂ)) * ((x ^ ε : ℝ) : ℂ))
            - (σ : ℂ) * tailFun r s x := by
    intro s _ _
    funext x
    simp only [hh, tailFun]
    push_cast
    ring
  have hh_int : ∀ s : ℂ, b < s.re → r1 ≤ s.re →
      IntegrableOn (fun x : ℝ => (x : ℂ) ^ (-s - (1 / 2 : ℂ)) * ((h x : ℝ) : ℂ)) (Ioi 1) := by
    intro s hs1 hs2
    rw [hsplit s hs1 hs2]
    exact ((integrableOn_pow s ε hs1).const_mul _).sub ((hr_int s hs2).const_mul _)
  have hT : ∀ s : ℂ, b < s.re → r1 ≤ s.re →
      tailMellin h s = (C : ℂ) * (1 / (s - (b : ℂ))) - (σ : ℂ) * tailMellin r s := by
    intro s hs1 hs2
    unfold tailMellin
    rw [hsplit s hs1 hs2, integral_sub ((integrableOn_pow s ε hs1).const_mul _) ((hr_int s hs2).const_mul _),
      integral_const_mul, integral_const_mul, integral_pow s ε hs1]
  -- the entire relation
  set P : ℂ → ℂ := fun s => (s - (b : ℂ)) * (D s * zetaReg s) with hP
  set Q : ℂ → ℂ := fun s => (C : ℂ) * (D s * zetaReg s)
    + (σ : ℂ) * ((s - (b : ℂ)) * (deriv zetaReg s + zetaSing s * zetaReg s)) with hQ
  have hdz : Differentiable ℂ (deriv zetaReg) :=
    (differentiable_zetaReg.contDiff (n := 2)).differentiable_deriv_two
  have hPd : Differentiable ℂ P :=
    ((differentiable_id.sub_const _).mul (hD.mul differentiable_zetaReg))
  have hQd : Differentiable ℂ Q :=
    ((differentiable_const _).mul (hD.mul differentiable_zetaReg)).add
      ((differentiable_const _).mul ((differentiable_id.sub_const _).mul
        (hdz.add (differentiable_zetaSing.mul differentiable_zetaReg))))
  have hnz : ∀ t : ℝ, b < t → P (t : ℂ) ≠ 0 := by
    intro t ht
    have ht2 : 1 / 2 < t := by rw [hb] at ht; linarith
    have h1 : (t : ℂ) - (b : ℂ) ≠ 0 := by
      rw [← Complex.ofReal_sub]
      exact Complex.ofReal_ne_zero.mpr (by linarith)
    exact mul_ne_zero h1 (mul_ne_zero (hDreal t ht2) (zetaReg_ne_zero_of_real ht2))
  set r0 : ℝ := max b r1 + 1 with hr0
  have hr0b : b < r0 := by rw [hr0]; linarith [le_max_left b r1]
  have hr0r : r1 ≤ r0 := by rw [hr0]; linarith [le_max_right b r1]
  have hinit_h : IntegrableOn
      (fun x : ℝ => (x : ℂ) ^ (-(r0 : ℂ) - (1 / 2 : ℂ)) * ((h x : ℝ) : ℂ)) (Ioi 1) :=
    hh_int (r0 : ℂ) (by simpa using hr0b) (by simpa using hr0r)
  have hrel_h : ∀ s : ℂ, max b r0 < s.re → P s * tailMellin h s = Q s := by
    intro s hs
    have hsb : b < s.re := lt_of_le_of_lt (le_max_left _ _) hs
    have hsr0 : r0 < s.re := lt_of_le_of_lt (le_max_right _ _) hs
    have hsr1 : r1 < s.re := lt_of_le_of_lt hr0r hsr0
    have hne : s - (b : ℂ) ≠ 0 := by
      intro h0
      have := congrArg Complex.re h0
      simp at this
      linarith
    have hr := hrel s hsr1
    rw [hT s hsb hsr1.le]
    simp only [hP, hQ]
    have : (s - (b : ℂ)) * (D s * zetaReg s) * ((C : ℂ) * (1 / (s - (b : ℂ))) - (σ : ℂ) * tailMellin r s)
        = (C : ℂ) * (D s * zetaReg s) - (σ : ℂ) * ((s - (b : ℂ)) * (D s * zetaReg s * tailMellin r s)) := by
      field_simp
    rw [this, hr]
    ring
  -- Landau: integrability down to `b`, holomorphy, and the relation on `Re s > b`
  have hLandau := nonnegative_mellin_integrable_of_entire_relation h P Q b r0 hloc_h hpos hPd hQd hnz
    hinit_h hrel_h
  have hholo : DifferentiableOn ℂ (tailMellin h) {z : ℂ | b < z.re} :=
    differentiableOn_tailMellin_of_integrable h b hloc_h hLandau
  have hUo : IsOpen {z : ℂ | b < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hUc : IsPreconnected {z : ℂ | b < z.re} := (convex_halfSpace_re_gt b).isPreconnected
  have ha1 : AnalyticOnNhd ℂ (fun z => P z * tailMellin h z) {z : ℂ | b < z.re} :=
    (hPd.differentiableOn.mul hholo).analyticOnNhd hUo
  have ha2 : AnalyticOnNhd ℂ Q {z : ℂ | b < z.re} := hQd.differentiableOn.analyticOnNhd hUo
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = max b r0 + 1 := ⟨_, rfl⟩
  have hmU : (m : ℂ) ∈ {z : ℂ | b < z.re} := by
    show b < (m : ℂ).re
    rw [Complex.ofReal_re, hm]
    linarith [le_max_left b r0]
  have hWo : IsOpen {z : ℂ | max b r0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hmW : (m : ℂ) ∈ {z : ℂ | max b r0 < z.re} := by
    show max b r0 < (m : ℂ).re
    rw [Complex.ofReal_re, hm]
    linarith
  have hev : (fun z => P z * tailMellin h z) =ᶠ[𝓝 (m : ℂ)] Q := by
    filter_upwards [hWo.mem_nhds hmW] with z hz using hrel_h z hz
  have hEqU : Set.EqOn (fun z => P z * tailMellin h z) Q {z : ℂ | b < z.re} :=
    ha1.eqOn_of_preconnected_of_eventuallyEq ha2 hUc hmU hev
  -- a zero of `zetaReg` at `s₀` would make `zetaReg` vanish identically
  intro hzero
  have hs₀U : s₀ ∈ {z : ℂ | b < z.re} := hs₀
  set q : ℂ → ℂ := fun z =>
    ((z - (b : ℂ)) * D z * tailMellin h z - (C : ℂ) * D z - (σ : ℂ) * (z - (b : ℂ)) * zetaSing z)
      / ((σ : ℂ) * (z - (b : ℂ))) with hq
  have hne₀ : (σ : ℂ) * (s₀ - (b : ℂ)) ≠ 0 := by
    refine mul_ne_zero hσ0 ?_
    intro h0
    have := congrArg Complex.re h0
    simp at this
    have h2 : b < s₀.re := hs₀
    linarith
  have hTc : ContinuousAt (tailMellin h) s₀ :=
    (hholo.differentiableAt (hUo.mem_nhds hs₀U)).continuousAt
  have hqc : ContinuousAt q s₀ := by
    refine ContinuousAt.div ?_ ?_ hne₀
    · exact (((continuousAt_id.sub continuousAt_const).mul hD.continuous.continuousAt).mul hTc).sub
        (continuousAt_const.mul hD.continuous.continuousAt) |>.sub
        ((continuousAt_const.mul (continuousAt_id.sub continuousAt_const)).mul
          differentiable_zetaSing.continuous.continuousAt)
    · exact continuousAt_const.mul (continuousAt_id.sub continuousAt_const)
  have hode : ∀ᶠ z in 𝓝 s₀, deriv zetaReg z = q z * zetaReg z := by
    filter_upwards [hUo.mem_nhds hs₀U] with z hz
    have hzb : (σ : ℂ) * (z - (b : ℂ)) ≠ 0 := by
      refine mul_ne_zero hσ0 ?_
      intro h0
      have := congrArg Complex.re h0
      simp at this
      have h2 : b < z.re := hz
      linarith
    have he : P z * tailMellin h z = Q z := hEqU hz
    simp only [hP, hQ] at he
    simp only [hq]
    rw [div_mul_eq_mul_div, eq_div_iff hzb]
    linear_combination -he
  have hloc0 := eventually_eq_zero_of_deriv_eq_mul
    (differentiable_zetaReg.analyticAt s₀) hqc hode hzero
  have hall : Set.EqOn zetaReg 0 (Set.univ : Set ℂ) :=
    (differentiable_zetaReg.differentiableOn.analyticOnNhd isOpen_univ).eqOn_zero_of_preconnected_of_eventuallyEq_zero
      isPreconnected_univ (Set.mem_univ s₀) hloc0
  exact zetaReg_ne_zero_of_one_le_re (s := 2) (by norm_num) (hall (Set.mem_univ 2))

end RH.OneSided

#print axioms RH.OneSided.zetaReg_ne_zero_of_oneSided
