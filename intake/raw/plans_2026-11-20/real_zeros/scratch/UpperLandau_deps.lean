import Vendor.Whole.Nov20.GzDoor

/-!
# UpperLandau — the one-sided Landau step with an upper bound needs no real-zero hypothesis

With an upper bound `r(x) ≤ C x^ε`, the function `h = C x^ε − r` is nonnegative and its transform is
`C/(s − b) − R(s)/(s Z(s))`, `b = ½ + ε`. Landau's lemma continues it to the right of the largest real zero `t*` of `Z`
in `(b, 1)`, where it is a nonnegative real; but `−R/(sZ) = (Z′/Z − E)/(s(s − 1))` tends to `−∞` as `s ↓ t*`. So `Z` has
no real zero right of `b`, and then no zero at all on `Re s > b`.
-/

set_option autoImplicit false
noncomputable section

namespace RH.UpperLandau

open MeasureTheory Set Filter Topology
open RH.Collab.Mellin DesertTargetAudit.V305 RH.OneSided

/-- At a real point the transform of a function nonnegative on `x > 1` is a nonnegative real number.
On the proof path it is the sign Landau's step reads at real points right of the largest real zero. -/
theorem tailMellin_real_nonneg (h : ℝ → ℝ) (hpos : ∀ x : ℝ, 1 < x → 0 ≤ h x) (t : ℝ) :
    ∃ v : ℝ, 0 ≤ v ∧ tailMellin h (t : ℂ) = (v : ℂ) := by
  refine ⟨∫ x in Ioi (1 : ℝ), x ^ (-t - 1 / 2) * h x,
    setIntegral_nonneg measurableSet_Ioi (fun x hx => ?_), ?_⟩
  · have hx1 : (1 : ℝ) < x := hx
    exact mul_nonneg (Real.rpow_pos_of_pos (by linarith) _).le (hpos x hx1)
  · have := tailMellin_logPow_real_vendored h 0 t
    rw [logPow_zero_vendored] at this
    simpa using this

/-- **The Landau step, continued to a chosen real point.** Let the reader `r` satisfy
`D(s) · Z(s) · ∫₁^∞ x^(−s−½) r(x) dx = R(s)` on `Re s > r1` (`Z`, `D`, `R` entire) and `σ · r(x) ≤ C · x^ε` for
`x > 1`. If `D · Z` has no zero at real points right of `b₀ ≥ b = ½ + ε`, there is `T`, holomorphic on `Re s > b₀`,
with `(s − b) · D · Z · T = C · D · Z − σ (s − b) R` there and `T(t)` a nonnegative real at every real `t > b₀`.
On the proof path it is Landau's theorem for `C x^ε − σ r ≥ 0`, asked only right of the largest real zero. -/
theorem landau_core_Z_pos (Z : ℂ → ℂ) (hZ : Differentiable ℂ Z)
    (r : ℝ → ℝ) (D R : ℂ → ℂ) (hD : Differentiable ℂ D) (hR : Differentiable ℂ R)
    (hloc : LocallyIntegrableOn r (Ioi 1)) (r1 : ℝ)
    (hinit : IntegrableOn (tailFun r (r1 : ℂ)) (Ioi 1))
    (hrel : ∀ s : ℂ, r1 < s.re → D s * Z s * tailMellin r s = R s)
    (σ : ℝ) (ε C : ℝ) (hε : 0 < ε)
    (hone : ∀ x : ℝ, 1 < x → σ * r x ≤ C * x ^ ε)
    (b₀ : ℝ) (hb₀ : 1 / 2 + ε ≤ b₀) (hreal : ∀ t : ℝ, b₀ < t → D (t : ℂ) * Z (t : ℂ) ≠ 0) :
    ∃ T : ℂ → ℂ, DifferentiableOn ℂ T {z : ℂ | b₀ < z.re} ∧
      (∀ z : ℂ, b₀ < z.re →
        (z - ((1 / 2 + ε : ℝ) : ℂ)) * (D z * Z z) * T z
          = (C : ℂ) * (D z * Z z) - (σ : ℂ) * ((z - ((1 / 2 + ε : ℝ) : ℂ)) * R z)) ∧
      ∀ t : ℝ, b₀ < t → ∃ v : ℝ, 0 ≤ v ∧ T (t : ℂ) = (v : ℂ) := by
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
    integrableOn_tailFun_mono_vendored r hmeas hinit (by simpa using hs)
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
    exact ((integrableOn_pow_vendored s ε hs1).const_mul _).sub ((hr_int s hs2).const_mul _)
  have hT : ∀ s : ℂ, b < s.re → r1 ≤ s.re →
      tailMellin h s = (C : ℂ) * (1 / (s - (b : ℂ))) - (σ : ℂ) * tailMellin r s := by
    intro s hs1 hs2
    unfold tailMellin
    rw [hsplit s, integral_sub ((integrableOn_pow_vendored s ε hs1).const_mul _) ((hr_int s hs2).const_mul _),
      integral_const_mul, integral_const_mul, integral_pow_vendored s ε hs1]
  set P : ℂ → ℂ := fun s => (s - (b : ℂ)) * (D s * Z s) with hP
  set Q : ℂ → ℂ := fun s => (C : ℂ) * (D s * Z s) - (σ : ℂ) * ((s - (b : ℂ)) * R s) with hQ
  have hPd : Differentiable ℂ P :=
    ((differentiable_id.sub_const _).mul (hD.mul hZ))
  have hQd : Differentiable ℂ Q :=
    ((differentiable_const _).mul (hD.mul hZ)).sub
      ((differentiable_const _).mul ((differentiable_id.sub_const _).mul hR))
  have hnz : ∀ t : ℝ, b₀ < t → P (t : ℂ) ≠ 0 := by
    intro t ht
    have h1 : (t : ℂ) - (b : ℂ) ≠ 0 := by
      rw [← Complex.ofReal_sub]
      exact Complex.ofReal_ne_zero.mpr (by linarith)
    exact mul_ne_zero h1 (hreal t ht)
  set r0 : ℝ := max b₀ r1 + 1 with hr0
  have hr0b : b₀ < r0 := by rw [hr0]; linarith [le_max_left b₀ r1]
  have hr0r : r1 ≤ r0 := by rw [hr0]; linarith [le_max_right b₀ r1]
  have hinit_h : IntegrableOn
      (fun x : ℝ => (x : ℂ) ^ (-(r0 : ℂ) - (1 / 2 : ℂ)) * ((h x : ℝ) : ℂ)) (Ioi 1) :=
    hh_int (r0 : ℂ) (by simp; linarith) (by simpa using hr0r)
  have hrel_h : ∀ s : ℂ, max b₀ r0 < s.re → P s * tailMellin h s = Q s := by
    intro s hs
    have hsb : b < s.re := by linarith [le_max_left b₀ r0]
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
    have : (s - (b : ℂ)) * (D s * Z s) * ((C : ℂ) * (1 / (s - (b : ℂ))) - (σ : ℂ) * tailMellin r s)
        = (C : ℂ) * (D s * Z s) - (σ : ℂ) * ((s - (b : ℂ)) * (D s * Z s * tailMellin r s)) := by
      field_simp
    rw [this, hr]
  have hLandau := nonnegative_mellin_integrable_of_entire_relation_vendored h P Q b₀ r0 hloc_h hpos hPd hQd hnz
    hinit_h hrel_h
  have hholo : DifferentiableOn ℂ (tailMellin h) {z : ℂ | b₀ < z.re} :=
    differentiableOn_tailMellin_of_integrable_vendored h b₀ hloc_h hLandau
  have hUo : IsOpen {z : ℂ | b₀ < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hUc : IsPreconnected {z : ℂ | b₀ < z.re} := (convex_halfSpace_re_gt b₀).isPreconnected
  have ha1 : AnalyticOnNhd ℂ (fun z => P z * tailMellin h z) {z : ℂ | b₀ < z.re} :=
    (hPd.differentiableOn.mul hholo).analyticOnNhd hUo
  have ha2 : AnalyticOnNhd ℂ Q {z : ℂ | b₀ < z.re} := hQd.differentiableOn.analyticOnNhd hUo
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = max b₀ r0 + 1 := ⟨_, rfl⟩
  have hmU : (m : ℂ) ∈ {z : ℂ | b₀ < z.re} := by
    show b₀ < (m : ℂ).re
    rw [Complex.ofReal_re, hm]
    linarith [le_max_left b₀ r0]
  have hWo : IsOpen {z : ℂ | max b₀ r0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hmW : (m : ℂ) ∈ {z : ℂ | max b₀ r0 < z.re} := by
    show max b₀ r0 < (m : ℂ).re
    rw [Complex.ofReal_re, hm]
    linarith
  have hev : (fun z => P z * tailMellin h z) =ᶠ[𝓝 (m : ℂ)] Q := by
    filter_upwards [hWo.mem_nhds hmW] with z hz using hrel_h z hz
  have hEqU : Set.EqOn (fun z => P z * tailMellin h z) Q {z : ℂ | b₀ < z.re} :=
    ha1.eqOn_of_preconnected_of_eventuallyEq ha2 hUc hmU hev
  exact ⟨tailMellin h, hholo, fun z hz => hEqU hz, fun t _ => tailMellin_real_nonneg h hpos t⟩

/-- **No real zero right of `½ + ε` from an upper bound.** Let `Z`, `E`, `R` be entire with
`(s − 1) R(s) = −Z′(s) + E(s) Z(s)`, `Z(t) ≠ 0` for real `t ≥ 1`, and a reader `r` with
`s · Z(s) · ∫₁^∞ x^(−s−½) r(x) dx = R(s)` on `Re s > r1`. If `r(x) ≤ C x^ε` for `x > 1`, then `Z(t) ≠ 0` at every real
`t > ½ + ε`. On the proof path it removes the real-zero hypothesis of the one-sided (Landau) doors when the bound is
from above. -/
theorem real_zero_free_of_upper (Z E R : ℂ → ℂ) (hZ : Differentiable ℂ Z) (hE : Differentiable ℂ E)
    (hR : Differentiable ℂ R) (hZ1 : ∀ t : ℝ, 1 ≤ t → Z (t : ℂ) ≠ 0)
    (hRel : ∀ s : ℂ, (s - 1) * R s = -deriv Z s + E s * Z s)
    (r : ℝ → ℝ) (hloc : LocallyIntegrableOn r (Ioi 1)) (r1 : ℝ)
    (hinit : IntegrableOn (tailFun r (r1 : ℂ)) (Ioi 1))
    (hrel : ∀ s : ℂ, r1 < s.re → s * Z s * tailMellin r s = R s)
    (ε C : ℝ) (hε : 0 < ε) (hone : ∀ x : ℝ, 1 < x → r x ≤ C * x ^ ε) :
    ∀ t : ℝ, 1 / 2 + ε < t → Z (t : ℂ) ≠ 0 := by
  intro t₀ ht₀ hz₀
  set b : ℝ := 1 / 2 + ε with hb
  -- the largest real zero in `[t₀, 1]`
  set Zr : ℝ → ℂ := fun t => Z (t : ℂ) with hZr
  have hZrc : Continuous Zr := hZ.continuous.comp Complex.continuous_ofReal
  set S : Set ℝ := Icc t₀ 1 ∩ Zr ⁻¹' {0} with hS
  have hSc : IsCompact S := isCompact_Icc.inter_right (isClosed_singleton.preimage hZrc)
  have ht₀1 : t₀ < 1 := by
    by_contra hc
    exact hZ1 t₀ (not_lt.mp hc) hz₀
  have hSne : S.Nonempty := ⟨t₀, ⟨le_rfl, ht₀1.le⟩, hz₀⟩
  have hbdd : BddAbove S := hSc.bddAbove
  obtain ⟨⟨hts0, hts1⟩, htsZ⟩ := hSc.sSup_mem hSne
  set ts := sSup S with htsdef
  have htsZ' : Z (ts : ℂ) = 0 := htsZ
  have hts1' : ts < 1 := lt_of_le_of_ne hts1 (fun h1 => hZ1 ts h1.ge htsZ')
  have hnz : ∀ t : ℝ, ts < t → Z (t : ℂ) ≠ 0 := by
    intro t ht hzt
    rcases le_or_gt 1 t with h1 | h1
    · exact hZ1 t h1 hzt
    · have := le_csSup hbdd (show t ∈ S from ⟨⟨by linarith, h1.le⟩, hzt⟩)
      linarith
  have hbts : b < ts := lt_of_lt_of_le ht₀ hts0
  have hb0 : 0 < b := by rw [hb]; linarith
  -- Landau's step continued to `ts`
  obtain ⟨T, -, hTrel, hTreal⟩ := landau_core_Z_pos Z hZ r (fun s => s) R differentiable_id hR hloc r1 hinit
    hrel 1 ε C hε (fun x hx => by rw [one_mul]; exact hone x hx) ts hbts.le
    (fun t ht => mul_ne_zero (Complex.ofReal_ne_zero.2 (by linarith)) (hnz t ht))
  -- the zero at `ts` has a finite order `m + 1`
  have hZa : AnalyticAt ℂ Z (ts : ℂ) := hZ.analyticAt _
  have hnev : ¬ ∀ᶠ z in 𝓝 (ts : ℂ), Z z = 0 := by
    intro hev
    have hall : Set.EqOn Z 0 Set.univ :=
      (hZ.differentiableOn.analyticOnNhd isOpen_univ).eqOn_zero_of_preconnected_of_eventuallyEq_zero
        isPreconnected_univ (Set.mem_univ _) hev
    exact hZ1 1 le_rfl (by simpa using hall (Set.mem_univ ((1 : ℝ) : ℂ)))
  obtain ⟨n, g, hga, hg0, hfac⟩ := hZa.exists_eventuallyEq_pow_smul_nonzero_iff.mpr hnev
  have hn : n ≠ 0 := by
    rintro rfl
    have h0 := hfac.self_of_nhds
    simp only [pow_zero, one_smul] at h0
    rw [h0] at htsZ'
    exact hg0 htsZ'
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  have hderiv : ∀ᶠ z in 𝓝 (ts : ℂ),
      deriv Z z = ((m : ℂ) + 1) * (z - ts) ^ m * g z + (z - ts) ^ (m + 1) * deriv g z := by
    filter_upwards [hfac.eventually_nhds, hga.eventually_analyticAt] with z hz hgz
    have hzf : Z =ᶠ[𝓝 z] fun w => (w - ts) ^ (m + 1) * g w := by
      filter_upwards [hz] with w hw
      simpa using hw
    rw [hzf.deriv_eq]
    have h2 : HasDerivAt (fun w : ℂ => (w - ts) ^ (m + 1)) (((m : ℂ) + 1) * (z - ts) ^ m) z := by
      simpa using ((hasDerivAt_id z).sub_const (ts : ℂ)).fun_pow (m + 1)
    exact (h2.mul hgz.differentiableAt.hasDerivAt).deriv
  have hgne : ∀ᶠ z in 𝓝 (ts : ℂ), g z ≠ 0 := hga.continuousAt.eventually_ne hg0
  have hpath : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝[>] ts) (𝓝 (ts : ℂ)) :=
    (Complex.continuous_ofReal.tendsto ts).mono_left nhdsWithin_le_nhds
  -- the two sides of `(t − b)(m + 1 + (t − ts) g′/g) = (t − ts) K(t)`, real parts
  set L : ℝ → ℝ := fun t => (t - b) * ((m : ℝ) + 1 + (t - ts) * (deriv g (t : ℂ) / g (t : ℂ)).re) with hL
  set U : ℝ → ℝ := fun t => (t - ts) * (-(C * (t * (t - 1))) + (t - b) * (E (t : ℂ)).re) with hU
  have hle : ∀ᶠ t in 𝓝[>] ts, L t ≤ U t := by
    filter_upwards [hpath.eventually hfac, hpath.eventually hderiv, hpath.eventually hgne,
      Ioo_mem_nhdsGT hts1'] with t hft hdt hgt ht
    obtain ⟨ht1, ht2⟩ := ht
    obtain ⟨v, hv0, hTv⟩ := hTreal t ht1
    have hTr := hTrel t (by simpa using ht1)
    have hRr := hRel (t : ℂ)
    simp only [smul_eq_mul] at hft
    set w : ℂ := deriv g (t : ℂ) / g (t : ℂ) with hwdef
    have hw : w * g (t : ℂ) = deriv g (t : ℂ) := div_mul_cancel₀ _ hgt
    have hu : ((t : ℂ) - (ts : ℂ)) ≠ 0 := by
      rw [← Complex.ofReal_sub]; exact Complex.ofReal_ne_zero.2 (by linarith)
    have hcan : ((t : ℂ) - (ts : ℂ)) ^ m * g (t : ℂ) ≠ 0 := mul_ne_zero (pow_ne_zero _ hu) hgt
    rw [hTv, ← hb, Complex.ofReal_one, one_mul] at hTr
    have key : ((t - b : ℝ) : ℂ) * (((m : ℝ) + 1 : ℝ) + ((t - ts : ℝ) : ℂ) * w)
        = ((t - ts : ℝ) : ℂ) * ((((t - b) * t * (t - 1) * v - C * (t * (t - 1)) : ℝ) : ℂ)
            + ((t - b : ℝ) : ℂ) * E (t : ℂ)) := by
      apply mul_left_cancel₀ hcan
      push_cast
      rw [pow_succ] at hft hdt
      linear_combination (((t : ℂ) - (b : ℂ)) * ((t : ℂ) - (ts : ℂ)) ^ m * ((t : ℂ) - (ts : ℂ))) * hw
        - ((t : ℂ) - (b : ℂ)) * hdt - ((t : ℂ) - 1) * hTr
        + ((t : ℂ) - (b : ℂ)) * hRr
        + (((t : ℂ) - (b : ℂ)) * (t : ℂ) * ((t : ℂ) - 1) * (v : ℂ) - (C : ℂ) * ((t : ℂ) * ((t : ℂ) - 1))
            + ((t : ℂ) - (b : ℂ)) * E (t : ℂ)) * hft
    have hre := congrArg Complex.re key
    simp only [Complex.re_ofReal_mul, Complex.add_re, Complex.ofReal_re] at hre
    have hneg : (t - ts) * ((t - b) * t * (t - 1) * v) ≤ 0 := by
      have h1 : 0 ≤ t - ts := by linarith
      have h2 : (t - b) * t * (t - 1) * v ≤ 0 := by
        have : 0 ≤ (t - b) * t * (1 - t) * v := by
          apply mul_nonneg (mul_nonneg (mul_nonneg _ _) _) hv0 <;> linarith
        linarith
      exact mul_nonpos_of_nonneg_of_nonpos h1 h2
    simp only [hL, hU]
    nlinarith [hre, hneg]
  have hwc : ContinuousAt (fun t : ℝ => (deriv g (t : ℂ) / g (t : ℂ)).re) ts :=
    Complex.continuous_re.continuousAt.comp
      ((hga.deriv.continuousAt.div hga.continuousAt hg0).comp Complex.continuous_ofReal.continuousAt)
  have hEc : ContinuousAt (fun t : ℝ => (E (t : ℂ)).re) ts :=
    (Complex.continuous_re.comp (hE.continuous.comp Complex.continuous_ofReal)).continuousAt
  have hcont : ContinuousAt (fun t => L t - U t) ts := by
    simp only [hL, hU]
    exact ((continuousAt_id.sub continuousAt_const).mul
      (continuousAt_const.add ((continuousAt_id.sub continuousAt_const).mul hwc))).sub
      ((continuousAt_id.sub continuousAt_const).mul
        ((continuousAt_const.mul (continuousAt_id.mul (continuousAt_id.sub continuousAt_const))).neg.add
          ((continuousAt_id.sub continuousAt_const).mul hEc)))
  have hpos : 0 < (fun t => L t - U t) ts := by
    simp only [hL, hU, sub_self, zero_mul, add_zero, sub_zero]
    have : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    nlinarith
  have hgt0 : ∀ᶠ t in 𝓝 ts, 0 < L t - U t := hcont.tendsto.eventually (lt_mem_nhds hpos)
  obtain ⟨t, h1, h2⟩ := ((hgt0.filter_mono nhdsWithin_le_nhds).and hle).exists
  linarith

/-- **The upper one-sided door for a general entire `Z`.** Under the hypotheses of `real_zero_free_of_upper`, `Z` has
no zero on `Re s > ½ + ε`. On the proof path it is the one-sided (Landau) door whose real-zero hypothesis is discharged
by the sign of the upper bound. -/
theorem ne_zero_of_upper (Z E R : ℂ → ℂ) (hZ : Differentiable ℂ Z) (hE : Differentiable ℂ E)
    (hR : Differentiable ℂ R) (hZ1 : ∀ t : ℝ, 1 ≤ t → Z (t : ℂ) ≠ 0)
    (hRel : ∀ s : ℂ, (s - 1) * R s = -deriv Z s + E s * Z s)
    (r : ℝ → ℝ) (hloc : LocallyIntegrableOn r (Ioi 1)) (r1 : ℝ)
    (hinit : IntegrableOn (tailFun r (r1 : ℂ)) (Ioi 1))
    (hrel : ∀ s : ℂ, r1 < s.re → s * Z s * tailMellin r s = R s)
    (ε C : ℝ) (hε : 0 < ε) (hone : ∀ x : ℝ, 1 < x → r x ≤ C * x ^ ε) :
    ∀ s : ℂ, 1 / 2 + ε < s.re → Z s ≠ 0 := by
  have hreal := real_zero_free_of_upper Z E R hZ hE hR hZ1 hRel r hloc r1 hinit hrel ε C hε hone
  obtain ⟨T, hTd, hTrel, -⟩ := landau_core_Z_pos Z hZ r (fun s => s) R differentiable_id hR hloc r1 hinit
    hrel 1 ε C hε (fun x hx => by rw [one_mul]; exact hone x hx) (1 / 2 + ε) le_rfl
    (fun t ht => mul_ne_zero (Complex.ofReal_ne_zero.2 (by linarith)) (hreal t ht))
  intro s hs hzero
  set b : ℂ := ((1 / 2 + ε : ℝ) : ℂ) with hb
  have hUo : IsOpen {z : ℂ | 1 / 2 + ε < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hsU : s ∈ {z : ℂ | 1 / 2 + ε < z.re} := hs
  have hbne : ∀ z : ℂ, 1 / 2 + ε < z.re → z - b ≠ 0 := by
    intro z hz h0
    have := congrArg Complex.re h0
    rw [hb] at this
    simp at this
    linarith
  set q : ℂ → ℂ := fun z =>
    ((z - b) * z * (z - 1) * T z - (C : ℂ) * (z * (z - 1)) + (z - b) * E z) / (z - b) with hq
  have hTc : ContinuousAt T s := (hTd.differentiableAt (hUo.mem_nhds hsU)).continuousAt
  have hqc : ContinuousAt q s := by
    refine ContinuousAt.div ?_ (continuousAt_id.sub continuousAt_const) (hbne s hs)
    exact (((((continuousAt_id.sub continuousAt_const).mul continuousAt_id).mul
      (continuousAt_id.sub continuousAt_const)).mul hTc).sub
      (continuousAt_const.mul (continuousAt_id.mul (continuousAt_id.sub continuousAt_const)))).add
      ((continuousAt_id.sub continuousAt_const).mul hE.continuous.continuousAt)
  have hode : ∀ᶠ z in 𝓝 s, deriv Z z = q z * Z z := by
    filter_upwards [hUo.mem_nhds hsU] with z hz
    have he := hTrel z hz
    have hR' := hRel z
    have hzb : z - b ≠ 0 := hbne z hz
    simp only [hq]
    rw [div_mul_eq_mul_div, eq_div_iff hzb]
    rw [Complex.ofReal_one, one_mul] at he
    linear_combination -(z - 1) * he + (z - b) * hR'
  have hloc0 := eventually_eq_zero_of_deriv_eq_mul (hZ.analyticAt s) hqc hode hzero
  have hall : Set.EqOn Z 0 (Set.univ : Set ℂ) :=
    (hZ.differentiableOn.analyticOnNhd isOpen_univ).eqOn_zero_of_preconnected_of_eventuallyEq_zero
      isPreconnected_univ (Set.mem_univ s) hloc0
  exact hZ1 1 le_rfl (by simpa using hall (Set.mem_univ ((1 : ℝ) : ℂ)))

open RH.GzDoor in
/-- **Door: an upper bound on the Guinand–Weil sum `Gz` gives the Riemann hypothesis.** If for every `ε > 0` there are
`C, X₀` with `Gz(x) ≤ C · x^{1/2 + ε}` for all `x ≥ X₀`, then RH. On the proof path it is the `σ = 1` case of
`RH.GzDoor.riemannHypothesis_of_Gz_bound`, through `ne_zero_of_upper`: `zetaReg` is asked to be nonzero only at real
points `t ≥ 1`. -/
theorem riemannHypothesis_of_Gz_upper
    (hbound : ∀ ε : ℝ, 0 < ε → ∃ C X0 : ℝ, ∀ x : ℝ, X0 ≤ x → Gz x ≤ C * x ^ (1 / 2 + ε)) :
    _root_.RiemannHypothesis := by
  refine RH.riemann_hypothesis_of_zeta_ne_zero (fun s hs => ?_)
  rcases le_or_gt 1 s.re with h1 | h1
  · exact riemannZeta_ne_zero_of_one_le_re h1
  have hs1 : s ≠ 1 := fun h => by rw [h] at h1; norm_num at h1
  set ε : ℝ := (s.re - 1 / 2) / 2 with hεdef
  have hε : 0 < ε := by rw [hεdef]; linarith
  obtain ⟨C, X0, hC⟩ := hbound ε hε
  set X1 : ℝ := max X0 1 with hX1
  set K : ℝ := 3 * X1 ^ (3 / 2 : ℝ) with hK
  have hK0 : 0 ≤ K := by positivity
  have hone : ∀ x : ℝ, 1 < x → rG x ≤ max C K * x ^ ε := by
    intro x hx
    have hx0 : 0 < x := by linarith
    have hxε : 1 ≤ x ^ ε := Real.one_le_rpow hx.le hε.le
    rcases le_or_gt X0 x with hX | hX
    · have hp : 0 < x ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos hx0 _
      calc rG x = Gz x * x ^ (-(1 / 2 : ℝ)) := by rw [Gz_eq_Gint hx.le]; rfl
        _ ≤ (C * x ^ (1 / 2 + ε)) * x ^ (-(1 / 2 : ℝ)) := mul_le_mul_of_nonneg_right (hC x hX) hp.le
        _ = C * x ^ ε := by rw [mul_assoc, ← Real.rpow_add hx0]; congr 2; ring
        _ ≤ max C K * x ^ ε := mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)
    · have hxX1 : x ≤ X1 := le_trans hX.le (le_max_left _ _)
      calc rG x ≤ |rG x| := le_abs_self _
        _ ≤ 3 * x ^ (3 / 2 : ℝ) := abs_rG_le hx.le
        _ ≤ K := by rw [hK]; gcongr
        _ ≤ K * x ^ ε := le_mul_of_one_le_right hK0 hxε
        _ ≤ max C K * x ^ ε := mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith)
  have hcont : ContinuousOn rG (Ioi 1) := continuous_Gint.continuousOn.mul fun x hx =>
    (Real.continuousAt_rpow_const x _ (Or.inl (lt_trans one_pos hx).ne')).continuousWithinAt
  have hloc : LocallyIntegrableOn rG (Ioi 1) := hcont.locallyIntegrableOn measurableSet_Ioi
  have hinit : IntegrableOn (tailFun rG ((3 : ℝ) : ℂ)) (Ioi 1) := by
    refine integrableOn_of_bound' (a := -2) (K := 3) ?_ (by norm_num) ?_
    · exact ((Complex.measurable_ofReal.pow_const _).mul (Complex.measurable_ofReal.comp
        (continuous_Gint.measurable.mul (measurable_id.pow_const _)))).aestronglyMeasurable
    · intro t ht
      have ht0 : (0 : ℝ) < t := by linarith
      simp only [tailFun]
      rw [norm_mul, norm_cpow_of_pos ht0, Complex.norm_real, Real.norm_eq_abs]
      have hr := abs_rG_le ht.le
      have hp : 0 < t ^ (-((3 : ℝ) : ℂ) - 1 / 2).re := Real.rpow_pos_of_pos ht0 _
      calc t ^ (-((3 : ℝ) : ℂ) - 1 / 2).re * |rG t| ≤ t ^ (-((3 : ℝ) : ℂ) - 1 / 2).re * (3 * t ^ (3 / 2 : ℝ)) :=
            mul_le_mul_of_nonneg_left hr hp.le
        _ = 3 * t ^ (-2 : ℝ) := by
            rw [mul_left_comm, ← Real.rpow_add ht0]; congr 2; norm_num
  have hdz : Differentiable ℂ (deriv zetaReg) :=
    (differentiable_zetaReg.contDiff (n := 2)).differentiable_deriv_two
  set c : ℂ := ((1 + Real.eulerMascheroniConstant : ℝ) : ℂ) with hc
  have hRel : ∀ z : ℂ, (z - 1) * Rg z = -deriv zetaReg z + (c * z - 1) * zetaReg z := by
    intro z
    rcases eq_or_ne z 1 with hz | hz
    · subst hz
      have h0 := R0_one
      simp only [R0, ← hc] at h0
      rw [sub_self, zero_mul, h0]
    · have hz' : z - 1 ≠ 0 := sub_ne_zero.2 hz
      simp only [Rg]
      rw [dslope_of_ne _ hz, slope_def_field, R0_one, sub_zero]
      simp only [R0, ← hc]
      field_simp
  have hne := ne_zero_of_upper zetaReg (fun z => c * z - 1) Rg differentiable_zetaReg
    (((differentiable_const _).mul differentiable_id).sub (differentiable_const _)) differentiable_Rg
    (fun t ht => zetaReg_ne_zero_of_one_le_re (by simpa using ht)) hRel rG hloc 3 hinit
    (fun z hz => rel_rG (by linarith)) ε (max C K) hε hone s (by rw [hεdef]; linarith)
  intro hzero
  exact hne (by rw [zetaReg_of_ne hs1, hzero, mul_zero])

end RH.UpperLandau

open Lean Elab Command in
/-- scratch: does the closure of `root` mention `target`? -/
elab "#uses " root:ident target:ident : command => do
  let env ← getEnv
  let r := root.getId
  let t := target.getId
  let mut seen : NameSet := {}
  let mut stack : List Name := [r]
  let mut found := false
  while !stack.isEmpty do
    match stack with
    | [] => break
    | n :: rest =>
      stack := rest
      if seen.contains n then continue
      seen := seen.insert n
      if n == t then found := true
      match env.find? n with
      | some ci =>
        for c in ci.getUsedConstantsAsSet.toList do
          stack := c :: stack
      | none => pure ()
  logInfo m!"{r} uses {t}: {found}"

#uses RH.UpperLandau.riemannHypothesis_of_Gz_upper RH.OneSided.zetaReg_ne_zero_of_real_vendored
#uses RH.UpperLandau.riemannHypothesis_of_Gz_upper RH.OneSided.landau_core_vendored
#uses RH.UpperLandau.riemannHypothesis_of_Gz_upper RH.Shot.riemannZeta_ne_zero_of_real
#uses RH.UpperLandau.riemannHypothesis_of_Gz_upper DesertTargetAudit.V305.nonnegative_mellin_integrable_of_entire_relation_vendored
