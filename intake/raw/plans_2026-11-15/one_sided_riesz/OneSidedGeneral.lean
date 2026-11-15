-- rh-lean's own (2026-11-15; Tom: "keep working on it"). The one-sided door for a general Mellin relation: the Landau step
-- factored out (`landau_core`), then two forms. `zetaReg_ne_zero_of_oneSided_general`: the relation
-- `D · zetaReg · (transform of r) = −N · zetaReg′ + E · zetaReg` gives no zero of `zetaReg` on `Re s > ½ + ε` where the
-- multiplier's numerator `N` does not vanish (readers of `Λ`: the logarithmic derivative; smooth kernels have `N ≠ 1`).
-- `zetaReg_ne_zero_of_oneSided_inverse`: the relation `D · zetaReg · (transform of r) = G` gives no zero where `G ≠ 0`
-- (readers of `μ`: the inverse of `ζ`; no differential equation is needed). Intake only: not built, not in the DAG.
import OneSidedDoor

set_option autoImplicit false
noncomputable section

namespace RH.OneSided

open MeasureTheory Set Filter Topology
open RH.Collab.Mellin DesertTargetAudit.V305

/-- **The Landau step.** Let the reader `r` satisfy `D(s) · zetaReg(s) · ∫₁^∞ x^(−s−½) r(x) dx = R(s)` on `Re s > r1`, with
`D`, `R` entire and `D` nonzero at real points right of `½`. If `σ · r(x) ≤ C · x^ε` for one sign and all `x > 1`, there is
`T`, holomorphic on `Re s > ½ + ε`, with `(s − b) · D · zetaReg · T = C · D · zetaReg − σ (s − b) R` there, `b = ½ + ε`.
Proof path: Landau's theorem applied to `C x^ε − σ r ≥ 0`; the common part of every one-sided door. -/
theorem landau_core (r : ℝ → ℝ) (D R : ℂ → ℂ) (hD : Differentiable ℂ D) (hR : Differentiable ℂ R)
    (hDreal : ∀ t : ℝ, 1 / 2 < t → D (t : ℂ) ≠ 0)
    (hloc : LocallyIntegrableOn r (Ioi 1)) (r1 : ℝ)
    (hinit : IntegrableOn (tailFun r (r1 : ℂ)) (Ioi 1))
    (hrel : ∀ s : ℂ, r1 < s.re → D s * zetaReg s * tailMellin r s = R s)
    (σ : ℝ) (ε C : ℝ) (hε : 0 < ε)
    (hone : ∀ x : ℝ, 1 < x → σ * r x ≤ C * x ^ ε) :
    ∃ T : ℂ → ℂ, DifferentiableOn ℂ T {z : ℂ | 1 / 2 + ε < z.re} ∧
      ∀ z : ℂ, 1 / 2 + ε < z.re →
        (z - ((1 / 2 + ε : ℝ) : ℂ)) * (D z * zetaReg z) * T z
          = (C : ℂ) * (D z * zetaReg z) - (σ : ℂ) * ((z - ((1 / 2 + ε : ℝ) : ℂ)) * R z) := by
  set b : ℝ := 1 / 2 + ε with hb
  set h : ℝ → ℝ := fun x => C * x ^ ε - σ * r x with hh
  have hmeas : AEStronglyMeasurable r (volume.restrict (Ioi (1 : ℝ))) := hloc.aestronglyMeasurable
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
  have hr_int : ∀ s : ℂ, r1 ≤ s.re → IntegrableOn (tailFun r s) (Ioi 1) := fun s hs =>
    integrableOn_tailFun_mono r hmeas hinit (by simpa using hs)
  have hsplit : ∀ s : ℂ,
      (fun x : ℝ => (x : ℂ) ^ (-s - (1 / 2 : ℂ)) * ((h x : ℝ) : ℂ))
        = fun x : ℝ => (C : ℂ) * ((x : ℂ) ^ (-s - (1 / 2 : ℂ)) * ((x ^ ε : ℝ) : ℂ))
            - (σ : ℂ) * tailFun r s x := by
    intro s
    funext x
    simp only [hh, tailFun]
    push_cast
    ring
  have hh_int : ∀ s : ℂ, b < s.re → r1 ≤ s.re →
      IntegrableOn (fun x : ℝ => (x : ℂ) ^ (-s - (1 / 2 : ℂ)) * ((h x : ℝ) : ℂ)) (Ioi 1) := by
    intro s hs1 hs2
    rw [hsplit s]
    exact ((integrableOn_pow s ε hs1).const_mul _).sub ((hr_int s hs2).const_mul _)
  have hT : ∀ s : ℂ, b < s.re → r1 ≤ s.re →
      tailMellin h s = (C : ℂ) * (1 / (s - (b : ℂ))) - (σ : ℂ) * tailMellin r s := by
    intro s hs1 hs2
    unfold tailMellin
    rw [hsplit s, integral_sub ((integrableOn_pow s ε hs1).const_mul _) ((hr_int s hs2).const_mul _),
      integral_const_mul, integral_const_mul, integral_pow s ε hs1]
  set P : ℂ → ℂ := fun s => (s - (b : ℂ)) * (D s * zetaReg s) with hP
  set Q : ℂ → ℂ := fun s => (C : ℂ) * (D s * zetaReg s) - (σ : ℂ) * ((s - (b : ℂ)) * R s) with hQ
  have hPd : Differentiable ℂ P :=
    ((differentiable_id.sub_const _).mul (hD.mul differentiable_zetaReg))
  have hQd : Differentiable ℂ Q :=
    ((differentiable_const _).mul (hD.mul differentiable_zetaReg)).sub
      ((differentiable_const _).mul ((differentiable_id.sub_const _).mul hR))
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
  exact ⟨tailMellin h, hholo, fun z hz => hEqU hz⟩

/-- **The door for a general multiplier.** With the relation
`D · zetaReg · (transform of r) = −N · zetaReg′ + E · zetaReg` (`D`, `N`, `E` entire) and a one-sided bound
`σ · r(x) ≤ C x^ε`, `zetaReg` has no zero on `Re s > ½ + ε` at points where `N ≠ 0`.
Proof path: the one-sided door for readers of `Λ` against any kernel; `N` is the kernel's transform. -/
theorem zetaReg_ne_zero_of_oneSided_general (r : ℝ → ℝ) (D N E : ℂ → ℂ) (hD : Differentiable ℂ D)
    (hN : Differentiable ℂ N) (hE : Differentiable ℂ E)
    (hDreal : ∀ t : ℝ, 1 / 2 < t → D (t : ℂ) ≠ 0)
    (hloc : LocallyIntegrableOn r (Ioi 1)) (r1 : ℝ)
    (hinit : IntegrableOn (tailFun r (r1 : ℂ)) (Ioi 1))
    (hrel : ∀ s : ℂ, r1 < s.re →
      D s * zetaReg s * tailMellin r s = -(N s * deriv zetaReg s) + E s * zetaReg s)
    (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) (ε C : ℝ) (hε : 0 < ε)
    (hone : ∀ x : ℝ, 1 < x → σ * r x ≤ C * x ^ ε)
    (s₀ : ℂ) (hs₀ : 1 / 2 + ε < s₀.re) (hN₀ : N s₀ ≠ 0) : zetaReg s₀ ≠ 0 := by
  have hσ0 : (σ : ℂ) ≠ 0 := by
    rcases hσ with h | h <;> simp [h]
  have hdz : Differentiable ℂ (deriv zetaReg) :=
    (differentiable_zetaReg.contDiff (n := 2)).differentiable_deriv_two
  have hRd : Differentiable ℂ (fun s => -(N s * deriv zetaReg s) + E s * zetaReg s) :=
    ((hN.mul hdz).neg).add (hE.mul differentiable_zetaReg)
  obtain ⟨T, hTd, hTrel⟩ := landau_core r D (fun s => -(N s * deriv zetaReg s) + E s * zetaReg s) hD hRd hDreal
    hloc r1 hinit hrel σ ε C hε hone
  set b : ℂ := ((1 / 2 + ε : ℝ) : ℂ) with hb
  have hUo : IsOpen {z : ℂ | 1 / 2 + ε < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hs₀U : s₀ ∈ {z : ℂ | 1 / 2 + ε < z.re} := hs₀
  intro hzero
  set q : ℂ → ℂ := fun z =>
    ((z - b) * D z * T z - (C : ℂ) * D z + (σ : ℂ) * (z - b) * E z) / ((σ : ℂ) * (z - b) * N z) with hq
  have hbne : ∀ z : ℂ, 1 / 2 + ε < z.re → z - b ≠ 0 := by
    intro z hz h0
    have := congrArg Complex.re h0
    rw [hb] at this
    simp at this
    linarith
  have hTc : ContinuousAt T s₀ := (hTd.differentiableAt (hUo.mem_nhds hs₀U)).continuousAt
  have hden₀ : (σ : ℂ) * (s₀ - b) * N s₀ ≠ 0 := mul_ne_zero (mul_ne_zero hσ0 (hbne s₀ hs₀)) hN₀
  have hqc : ContinuousAt q s₀ := by
    refine ContinuousAt.div ?_ ?_ hden₀
    · exact ((((continuousAt_id.sub continuousAt_const).mul hD.continuous.continuousAt).mul hTc).sub
        (continuousAt_const.mul hD.continuous.continuousAt)).add
        ((continuousAt_const.mul (continuousAt_id.sub continuousAt_const)).mul hE.continuous.continuousAt)
    · exact (continuousAt_const.mul (continuousAt_id.sub continuousAt_const)).mul hN.continuous.continuousAt
  have hNev : ∀ᶠ z in 𝓝 s₀, N z ≠ 0 := hN.continuous.continuousAt.eventually_ne hN₀
  have hode : ∀ᶠ z in 𝓝 s₀, deriv zetaReg z = q z * zetaReg z := by
    filter_upwards [hUo.mem_nhds hs₀U, hNev] with z hz hNz
    have hden : (σ : ℂ) * (z - b) * N z ≠ 0 := mul_ne_zero (mul_ne_zero hσ0 (hbne z hz)) hNz
    have he := hTrel z hz
    simp only [hq]
    rw [div_mul_eq_mul_div, eq_div_iff hden]
    linear_combination -he
  have hloc0 := eventually_eq_zero_of_deriv_eq_mul
    (differentiable_zetaReg.analyticAt s₀) hqc hode hzero
  have hall : Set.EqOn zetaReg 0 (Set.univ : Set ℂ) :=
    (differentiable_zetaReg.differentiableOn.analyticOnNhd isOpen_univ).eqOn_zero_of_preconnected_of_eventuallyEq_zero
      isPreconnected_univ (Set.mem_univ s₀) hloc0
  exact zetaReg_ne_zero_of_one_le_re (s := 2) (by norm_num) (hall (Set.mem_univ 2))

/-- **The door for an inverse relation.** With the relation `D · zetaReg · (transform of r) = G` (`D`, `G` entire) and a
one-sided bound `σ · r(x) ≤ C x^ε`, `zetaReg` has no zero on `Re s > ½ + ε` at points where `G ≠ 0`.
Proof path: the one-sided door for readers of the Möbius function, whose transform is `1/(s ζ(s))`. -/
theorem zetaReg_ne_zero_of_oneSided_inverse (r : ℝ → ℝ) (D G : ℂ → ℂ) (hD : Differentiable ℂ D)
    (hG : Differentiable ℂ G)
    (hDreal : ∀ t : ℝ, 1 / 2 < t → D (t : ℂ) ≠ 0)
    (hloc : LocallyIntegrableOn r (Ioi 1)) (r1 : ℝ)
    (hinit : IntegrableOn (tailFun r (r1 : ℂ)) (Ioi 1))
    (hrel : ∀ s : ℂ, r1 < s.re → D s * zetaReg s * tailMellin r s = G s)
    (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) (ε C : ℝ) (hε : 0 < ε)
    (hone : ∀ x : ℝ, 1 < x → σ * r x ≤ C * x ^ ε)
    (s₀ : ℂ) (hs₀ : 1 / 2 + ε < s₀.re) (hG₀ : G s₀ ≠ 0) : zetaReg s₀ ≠ 0 := by
  have hσ0 : (σ : ℂ) ≠ 0 := by
    rcases hσ with h | h <;> simp [h]
  obtain ⟨T, _, hTrel⟩ := landau_core r D G hD hG hDreal hloc r1 hinit hrel σ ε C hε hone
  intro hzero
  have he := hTrel s₀ hs₀
  rw [hzero] at he
  have hbne : s₀ - ((1 / 2 + ε : ℝ) : ℂ) ≠ 0 := by
    intro h0
    have := congrArg Complex.re h0
    simp at this
    linarith
  have : (σ : ℂ) * ((s₀ - ((1 / 2 + ε : ℝ) : ℂ)) * G s₀) = 0 := by
    linear_combination he
  exact mul_ne_zero hσ0 (mul_ne_zero hbne hG₀) this

end RH.OneSided

#print axioms RH.OneSided.landau_core
#print axioms RH.OneSided.zetaReg_ne_zero_of_oneSided_general
#print axioms RH.OneSided.zetaReg_ne_zero_of_oneSided_inverse
