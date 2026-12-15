-- MOVED from intake/raw/plans_2026-11-20/alpo_formalism/TailsLandau.lean@b75b7a677 (whole file, raw).
import Vendor.Whole.Nov20.FamilyDoor.FamilyDoor
import Vendor.Whole.Nov16.ChiL
import Vendor.Whole.Nov16.ChiNeg3
import Theorems.Thm_RH_Thesis_riemannZeta_ne_zero_of_mem_Ioo

/-!
# TailsLandau — Landau's theorem for the tails `Gz − Gchi(χ)` of a real Dirichlet character

For a real character `χ ≠ 1`, `Gz(x) − Gchi(χ, x) = Σ_{n≤x} Λ(n)(1 − χ(n))(x/n − 1) − x log x + (1 + γ − L′/L(1,χ)) x`
has nonnegative coefficients (the tails count of the coin `χ`) and Mellin transform
`(−ζ′/ζ(s) + L′/L(s, χ))/(s(s−1))` plus terms analytic right of `0`. A one-sided bound `−C x^θ ≤ Gz − Gchi(χ)` makes the
transform of the nonnegative function `Gz − Gchi(χ) + C x^θ` continue to `Re s > θ` (Landau), which first rules out real
zeros of `L(χ)` on `(θ, 1)` (at the largest one the transform would tend to `−∞`) and then forces the residues
`ord_s L(χ) − ord_s ζ` of the logarithmic derivatives to vanish. With weights `wᵢ ≥ 0` the same holds for
`Σ wᵢ (Gz − Gchi(χᵢ))`, with `(Σ wᵢ) ord ζ = Σ wᵢ ord L(χᵢ)`.
-/

set_option autoImplicit false
noncomputable section

namespace RH.TailsLandau

open MeasureTheory Set Filter Topology ComplexConjugate DirichletCharacter
open RH.Collab.Mellin DesertTargetAudit.V305 RH.OneSided RH.GzDoor
open RH.FamilyDoor (SC gC rC GintC tailMellin_rC SC_eq_GintC abs_rC_le continuous_GintC LSeries_twist_eq_neg_logDeriv
  LSeries_vonM_eq_neg_logDeriv)
open scoped ArithmeticFunction

/-! ## §1 The tails sum of one character -/

section One

variable {N : ℕ}

/-- `Σ_{n≤x} Λ(n) Re χ(n) (x/n − 1)`. -/
def Schi (χ : DirichletCharacter ℂ N) (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (Λ n : ℝ) * (χ n).re * (x / n - 1)

/-- `Schi χ x + Re(L′(1,χ)/L(1,χ)) · x`, the twisted Riesz sum with its linear term. -/
def Gchi [NeZero N] (χ : DirichletCharacter ℂ N) (x : ℝ) : ℝ :=
  Schi χ x + (deriv (LFunction χ) 1 / LFunction χ 1).re * x

/-- The tails fluctuation `Gz(x) − Gchi(χ, x)`. On the proof path it is the quantity whose one-sided growth Landau's
theorem turns into agreement of the zeros of `ζ` and `L(χ)`. -/
def tailsFluct [NeZero N] (χ : DirichletCharacter ℂ N) (x : ℝ) : ℝ := Gz x - Gchi χ x

/-- The coefficient `Λ(n)(1 − Re χ(n))` of the tails fluctuation. -/
def tailsCoeff (χ : DirichletCharacter ℂ N) (n : ℕ) : ℝ := (Λ n : ℝ) * (1 - (χ n).re)

/-- `Λ(n)(1 − Re χ(n)) ≥ 0`. On the proof path it is the positivity Landau's theorem needs: the tails count of a coin
is nonnegative. -/
theorem tailsCoeff_nonneg (χ : DirichletCharacter ℂ N) (n : ℕ) : 0 ≤ tailsCoeff χ n :=
  mul_nonneg ArithmeticFunction.vonMangoldt_nonneg
    (sub_nonneg.2 ((Complex.re_le_norm _).trans (norm_le_one χ _)))

/-- `Gz(x) − Gchi(χ, x) = Σ_{n≤x} Λ(n)(1 − Re χ(n))(x/n − 1) − x log x + (1 + γ − Re L′/L(1,χ)) x`. On the proof
path it identifies the tails fluctuation with a Riesz sum of the nonnegative coefficients `tailsCoeff`. -/
theorem tailsFluct_eq [NeZero N] (χ : DirichletCharacter ℂ N) (x : ℝ) :
    tailsFluct χ x = ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, tailsCoeff χ n * (x / n - 1) - x * Real.log x
      + (1 + Real.eulerMascheroniConstant - (deriv (LFunction χ) 1 / LFunction χ 1).re) * x := by
  have h : ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, tailsCoeff χ n * (x / n - 1)
      = Sz x - Schi χ x := by
    unfold Sz Schi tailsCoeff
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun n _ => by ring
  rw [h]
  unfold tailsFluct Gz Gchi
  ring

end One

/-! ## §2 Logarithmic derivatives near a zero -/

/-- At a point where the analytic `f` has finite order `n`, `(z − ρ) f′(z)/f(z) → n` on the punctured neighbourhood.
On the proof path it reads the order of a zero of `ζ` or `L(χ)` off the transform of the tails. -/
theorem tendsto_sub_mul_logDeriv {f : ℂ → ℂ} {ρ : ℂ} (hf : AnalyticAt ℂ f ρ) (hfin : analyticOrderAt f ρ ≠ ⊤) :
    Tendsto (fun z => (z - ρ) * logDeriv f z) (𝓝[≠] ρ) (𝓝 (analyticOrderNatAt f ρ : ℂ)) := by
  set n := analyticOrderNatAt f ρ with hn
  have hord : analyticOrderAt f ρ = n := (Nat.cast_analyticOrderNatAt hfin).symm
  obtain ⟨g, hga, hg0, hfac⟩ := (hf.analyticOrderAt_eq_natCast).1 hord
  have hderiv : ∀ᶠ z in 𝓝 ρ,
      deriv f z = (n : ℂ) * (z - ρ) ^ (n - 1) * g z + (z - ρ) ^ n * deriv g z := by
    filter_upwards [hfac.eventually_nhds, hga.eventually_analyticAt] with z hz hgz
    have hzf : f =ᶠ[𝓝 z] fun w => (w - ρ) ^ n * g w := by
      filter_upwards [hz] with w hw
      simpa using hw
    rw [hzf.deriv_eq]
    have h2 : HasDerivAt (fun w : ℂ => (w - ρ) ^ n) ((n : ℂ) * (z - ρ) ^ (n - 1)) z := by
      simpa using ((hasDerivAt_id z).sub_const ρ).fun_pow n
    exact (h2.mul hgz.differentiableAt.hasDerivAt).deriv
  have hgne : ∀ᶠ z in 𝓝 ρ, g z ≠ 0 := hga.continuousAt.eventually_ne hg0
  have hlim : Tendsto (fun z => (n : ℂ) + (z - ρ) * (deriv g z / g z)) (𝓝[≠] ρ) (𝓝 (n : ℂ)) := by
    have hc : ContinuousAt (fun z => (n : ℂ) + (z - ρ) * (deriv g z / g z)) ρ :=
      continuousAt_const.add ((continuousAt_id.sub continuousAt_const).mul
        (hga.deriv.continuousAt.div hga.continuousAt hg0))
    have := hc.tendsto
    simp only [sub_self, zero_mul, add_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine hlim.congr' ?_
  filter_upwards [nhdsWithin_le_nhds hfac, nhdsWithin_le_nhds hderiv, nhdsWithin_le_nhds hgne,
    self_mem_nhdsWithin] with z hfz hdz hgz hzρ
  have hzρ' : z - ρ ≠ 0 := sub_ne_zero.2 hzρ
  rw [logDeriv_apply, hdz, hfz, smul_eq_mul]
  rcases Nat.eq_zero_or_pos n with h0 | hpos
  · rw [h0]; simp only [pow_zero, Nat.cast_zero, zero_mul, one_mul, zero_add]
  · obtain ⟨m, hm⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [hm, Nat.add_sub_cancel, pow_succ]
    push_cast
    field_simp

/-- An entire function with one nonzero value has finite order everywhere. -/
theorem analyticOrderAt_ne_top_of_entire {f : ℂ → ℂ} (hf : Differentiable ℂ f) {z₀ : ℂ} (hz₀ : f z₀ ≠ 0) (ρ : ℂ) :
    analyticOrderAt f ρ ≠ ⊤ := by
  have han : AnalyticOnNhd ℂ f Set.univ := hf.differentiableOn.analyticOnNhd isOpen_univ
  have h0 : analyticOrderAt f z₀ ≠ ⊤ := by
    rw [analyticOrderAt_eq_zero.2 (Or.inr hz₀)]; exact ENat.zero_ne_top
  exact han.analyticOrderAt_ne_top_of_isPreconnected isPreconnected_univ (Set.mem_univ _) (Set.mem_univ _) h0

/-- `zetaReg = (s − 1) ζ` has the order of `ζ` at every `ρ ≠ 1`. On the proof path it converts the orders read off
`zetaReg` into orders of `riemannZeta`. -/
theorem analyticOrderAt_zetaReg {ρ : ℂ} (hρ : ρ ≠ 1) :
    analyticOrderAt zetaReg ρ = analyticOrderAt riemannZeta ρ := by
  have hU : IsOpen ({1}ᶜ : Set ℂ) := isOpen_compl_singleton
  have hd : DifferentiableOn ℂ riemannZeta ({1}ᶜ : Set ℂ) := fun z hz =>
    (differentiableAt_riemannZeta hz).differentiableWithinAt
  have hζ : AnalyticAt ℂ riemannZeta ρ := hd.analyticOnNhd hU ρ hρ
  have hev : zetaReg =ᶠ[𝓝 ρ] (fun s : ℂ => s - 1) * riemannZeta := by
    filter_upwards [hU.mem_nhds hρ] with z hz
    exact zetaReg_of_ne hz
  have hlin : AnalyticAt ℂ (fun s : ℂ => s - 1) ρ := analyticAt_id.sub analyticAt_const
  have h0 : analyticOrderAt (fun s : ℂ => s - 1) ρ = 0 :=
    analyticOrderAt_eq_zero.2 (Or.inr (sub_ne_zero.2 hρ))
  rw [analyticOrderAt_congr hev, analyticOrderAt_mul hlin hζ, h0, zero_add]

/-! ## §3 Landau's step for a nonnegative `C x^θ − σ r` -/

theorem tailMellin_real_nonneg' (h : ℝ → ℝ) (hpos : ∀ x : ℝ, 1 < x → 0 ≤ h x) (t : ℝ) :
    ∃ v : ℝ, 0 ≤ v ∧ tailMellin h (t : ℂ) = (v : ℂ) := by
  refine ⟨∫ x in Ioi (1 : ℝ), x ^ (-t - 1 / 2) * h x,
    setIntegral_nonneg measurableSet_Ioi (fun x hx => ?_), ?_⟩
  · have hx1 : (1 : ℝ) < x := hx
    exact mul_nonneg (Real.rpow_pos_of_pos (by linarith) _).le (hpos x hx1)
  · have := tailMellin_logPow_real_vendored h 0 t
    rw [logPow_zero_vendored] at this
    simpa using this

/-- **Landau's step, continued to a chosen real point.** Let `P₀ · ∫₁^∞ x^(−s−½) r(x) dx = R` on `Re s > r1` (`P₀`, `R`
entire) and `σ · r(x) ≤ C x^(θ−½)` for `x > 1`. If `P₀` has no zero at real points right of `b ≥ θ`, there is `T`,
holomorphic on `Re s > b`, with `(s − θ) P₀ T = C P₀ − σ (s − θ) R` there and `T(t)` a nonnegative real at real `t > b`.
On the proof path it is Landau's theorem for the nonnegative function `C x^θ − σ · (tails fluctuation)`. -/
theorem landau_cont (r : ℝ → ℝ) (P₀ R : ℂ → ℂ) (hP₀ : Differentiable ℂ P₀) (hR : Differentiable ℂ R)
    (hloc : LocallyIntegrableOn r (Ioi 1)) (r1 : ℝ)
    (hinit : IntegrableOn (tailFun r (r1 : ℂ)) (Ioi 1))
    (hrel : ∀ s : ℂ, r1 < s.re → P₀ s * tailMellin r s = R s)
    (σ θ C : ℝ) (hone : ∀ x : ℝ, 1 < x → σ * r x ≤ C * x ^ (θ - 1 / 2))
    (b : ℝ) (hb : θ ≤ b) (hreal : ∀ t : ℝ, b < t → P₀ (t : ℂ) ≠ 0) :
    ∃ T : ℂ → ℂ, DifferentiableOn ℂ T {z : ℂ | b < z.re} ∧
      (∀ z : ℂ, b < z.re → (z - θ) * P₀ z * T z = (C : ℂ) * P₀ z - (σ : ℂ) * ((z - θ) * R z)) ∧
      ∀ t : ℝ, b < t → ∃ v : ℝ, 0 ≤ v ∧ T (t : ℂ) = (v : ℂ) := by
  set ε : ℝ := θ - 1 / 2 with hεdef
  have hθε : ((1 / 2 + ε : ℝ) : ℂ) = (θ : ℂ) := by rw [hεdef]; push_cast; ring
  set h : ℝ → ℝ := fun x => C * x ^ ε - σ * r x with hh
  have hmeas : AEStronglyMeasurable r (volume.restrict (Ioi (1 : ℝ))) := hloc.aestronglyMeasurable
  have hpos : ∀ x : ℝ, 1 < x → 0 ≤ h x := fun x hx => by
    have := hone x hx
    simp only [hh]
    linarith
  have hloc_h : LocallyIntegrableOn h (Ioi 1) := by
    have h1 : LocallyIntegrableOn (fun x : ℝ => C * x ^ ε) (Ioi 1) := by
      refine ContinuousOn.locallyIntegrableOn (fun x hx => ?_) measurableSet_Ioi
      have hx0 : x ≠ 0 := (lt_trans one_pos hx).ne'
      exact (continuousAt_const.mul (Real.continuousAt_rpow_const x ε (Or.inl hx0))).continuousWithinAt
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
  have hh_int : ∀ s : ℂ, θ < s.re → r1 ≤ s.re →
      IntegrableOn (fun x : ℝ => (x : ℂ) ^ (-s - (1 / 2 : ℂ)) * ((h x : ℝ) : ℂ)) (Ioi 1) := by
    intro s hs1 hs2
    rw [hsplit s]
    exact ((integrableOn_pow_vendored s ε (by rw [hεdef]; linarith)).const_mul _).sub ((hr_int s hs2).const_mul _)
  have hT : ∀ s : ℂ, θ < s.re → r1 ≤ s.re →
      tailMellin h s = (C : ℂ) * (1 / (s - (θ : ℂ))) - (σ : ℂ) * tailMellin r s := by
    intro s hs1 hs2
    unfold tailMellin
    rw [hsplit s, integral_sub ((integrableOn_pow_vendored s ε (by rw [hεdef]; linarith)).const_mul _)
      ((hr_int s hs2).const_mul _), integral_const_mul, integral_const_mul,
      integral_pow_vendored s ε (by rw [hεdef]; linarith), hθε]
  set P : ℂ → ℂ := fun s => (s - (θ : ℂ)) * P₀ s with hP
  set Q : ℂ → ℂ := fun s => (C : ℂ) * P₀ s - (σ : ℂ) * ((s - (θ : ℂ)) * R s) with hQ
  have hPd : Differentiable ℂ P := (differentiable_id.sub_const _).mul hP₀
  have hQd : Differentiable ℂ Q :=
    ((differentiable_const _).mul hP₀).sub ((differentiable_const _).mul ((differentiable_id.sub_const _).mul hR))
  have hnz : ∀ t : ℝ, b < t → P (t : ℂ) ≠ 0 := by
    intro t ht
    have h1 : (t : ℂ) - (θ : ℂ) ≠ 0 := by
      rw [← Complex.ofReal_sub]
      exact Complex.ofReal_ne_zero.mpr (by linarith)
    exact mul_ne_zero h1 (hreal t ht)
  set r0 : ℝ := max b r1 + 1 with hr0
  have hr0b : b < r0 := by rw [hr0]; linarith [le_max_left b r1]
  have hr0r : r1 ≤ r0 := by rw [hr0]; linarith [le_max_right b r1]
  have hinit_h : IntegrableOn
      (fun x : ℝ => (x : ℂ) ^ (-(r0 : ℂ) - (1 / 2 : ℂ)) * ((h x : ℝ) : ℂ)) (Ioi 1) :=
    hh_int (r0 : ℂ) (by simp; linarith) (by simpa using hr0r)
  have hrel_h : ∀ s : ℂ, max b r0 < s.re → P s * tailMellin h s = Q s := by
    intro s hs
    have hsb : θ < s.re := by linarith [le_max_left b r0]
    have hsr0 : r0 < s.re := lt_of_le_of_lt (le_max_right _ _) hs
    have hsr1 : r1 < s.re := lt_of_le_of_lt hr0r hsr0
    have hne : s - (θ : ℂ) ≠ 0 := by
      intro h0
      have := congrArg Complex.re h0
      simp at this
      linarith
    have hr := hrel s hsr1
    rw [hT s hsb hsr1.le]
    simp only [hP, hQ]
    have : (s - (θ : ℂ)) * P₀ s * ((C : ℂ) * (1 / (s - (θ : ℂ))) - (σ : ℂ) * tailMellin r s)
        = (C : ℂ) * P₀ s - (σ : ℂ) * ((s - (θ : ℂ)) * (P₀ s * tailMellin r s)) := by
      field_simp
    rw [this, hr]
  have hLandau := nonnegative_mellin_integrable_of_entire_relation_vendored h P Q b r0 hloc_h hpos hPd hQd hnz
    hinit_h hrel_h
  have hholo : DifferentiableOn ℂ (tailMellin h) {z : ℂ | b < z.re} :=
    differentiableOn_tailMellin_of_integrable_vendored h b hloc_h hLandau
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
  exact ⟨tailMellin h, hholo, fun z hz => hEqU hz, fun t _ => tailMellin_real_nonneg' h hpos t⟩

/-! ## §4 Real characters: `L′/L(1, χ)` is real -/

section Real

variable {N : ℕ}

theorem LSeries_conj_of_real (χ : DirichletCharacter ℂ N) (hre : ∀ n : ℕ, (χ n).im = 0) (s : ℂ) :
    LSeries (fun k => χ k) s = conj (LSeries (fun k => χ k) (conj s)) := by
  rw [LSeries, LSeries, Complex.conj_tsum]
  congr 1
  funext k
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  · rw [LSeries.term_of_ne_zero hk, LSeries.term_of_ne_zero hk, map_div₀]
    congr 1
    · exact (Complex.conj_eq_iff_im.2 (hre k)).symm
    · have harg : (k : ℂ).arg ≠ Real.pi := by
        rw [Complex.natCast_arg]; exact Real.pi_ne_zero.symm
      rw [Complex.cpow_conj _ _ harg, Complex.conj_conj, Complex.conj_natCast]

variable [NeZero N]

/-- For a real character `χ ≠ 1`, `L(s, χ) = conj L(conj s, χ)`. -/
theorem LFunction_conj_of_real (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) (hre : ∀ n : ℕ, (χ n).im = 0) (s : ℂ) :
    LFunction χ s = conj (LFunction χ (conj s)) := by
  have hf : Differentiable ℂ (fun z => conj (LFunction χ (conj z))) := fun x => by
    have := (differentiable_LFunction hχ (conj x)).conj_conj
    rw [Complex.conj_conj] at this
    exact this
  have hg : Differentiable ℂ (LFunction χ) := differentiable_LFunction hχ
  have hU : {z : ℂ | 1 < z.re} ∈ 𝓝 (2 : ℂ) :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num)
  have hev : LFunction χ =ᶠ[𝓝 (2 : ℂ)] fun z => conj (LFunction χ (conj z)) := by
    filter_upwards [hU] with z hz
    have hz' : 1 < (conj z).re := by simpa using hz
    rw [LFunction_eq_LSeries _ hz, LFunction_eq_LSeries _ hz', LSeries_conj_of_real χ hre]
  have h := (hg.differentiableOn.analyticOnNhd isOpen_univ).eqOn_of_preconnected_of_eventuallyEq
    (hf.differentiableOn.analyticOnNhd isOpen_univ) isPreconnected_univ (Set.mem_univ 2) hev
  exact h (Set.mem_univ s)

/-- For a real character `χ ≠ 1`, `L′(1,χ)/L(1,χ)` is real. On the proof path it makes the pole at `s = 1` of the
transform of the tails cancel against the linear term `Re(L′/L(1,χ)) · x`. -/
theorem logDeriv_one_im_of_real (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) (hre : ∀ n : ℕ, (χ n).im = 0) :
    (logDeriv (LFunction χ) 1).im = 0 := by
  have hfun : LFunction χ = (conj ∘ LFunction χ ∘ conj) := funext (LFunction_conj_of_real χ hχ hre)
  have hd : deriv (LFunction χ) 1 = conj (deriv (LFunction χ) 1) := by
    conv_lhs => rw [hfun, deriv_conj_conj]
    simp
  have hv : LFunction χ 1 = conj (LFunction χ 1) := by
    conv_lhs => rw [LFunction_conj_of_real χ hχ hre]
    simp
  rw [← Complex.conj_eq_iff_im, logDeriv_apply, map_div₀, ← hd, ← hv]

omit [NeZero N] in
theorem ofReal_re_of_real (χ : DirichletCharacter ℂ N) (hre : ∀ n : ℕ, (χ n).im = 0) (n : ℕ) :
    (((χ n).re : ℝ) : ℂ) = χ n :=
  Complex.ext (by simp) (by simp [hre n])

end Real

/-! ## §5 A weighted family of tails -/

section Family

variable {ι : Type*} {N : ι → ℕ} [∀ i, NeZero (N i)]
  (χ : (i : ι) → DirichletCharacter ℂ (N i)) (S : Finset ι) (w : ι → ℝ)

/-- The coefficient `Σᵢ wᵢ (1 − Re χᵢ(n))`. -/
def famC (n : ℕ) : ℝ := ∑ i ∈ S, w i * (1 - (χ i n).re)

/-- The total weight `Σᵢ wᵢ`. -/
def famW : ℝ := ∑ i ∈ S, w i

/-- The linear coefficient `(Σ wᵢ)(1 + γ) − Σ wᵢ Re L′/L(1, χᵢ)`. -/
def famA : ℝ := famW S w * (1 + Real.eulerMascheroniConstant)
  - ∑ i ∈ S, w i * (deriv (LFunction (χ i)) 1 / LFunction (χ i) 1).re

/-- The weighted tails `Σᵢ wᵢ (Gz(x) − Gchi(χᵢ, x))`. -/
def famFluct (x : ℝ) : ℝ := ∑ i ∈ S, w i * tailsFluct (χ i) x

/-- The bound `Σ |wᵢ| · 2` on the coefficients. -/
def famM : ℝ := ∑ i ∈ S, |w i| * 2

/-- `Π_{i ∈ S} L(s, χᵢ)`. -/
def prodL (s : ℂ) : ℂ := ∏ i ∈ S, LFunction (χ i) s

/-- `Σᵢ wᵢ L′(s, χᵢ) Π_{j ≠ i} L(s, χⱼ)`, which is `Π L · Σ wᵢ L′/L(χᵢ)` off the zeros. -/
def famN [DecidableEq ι] (s : ℂ) : ℂ :=
  ∑ i ∈ S, (w i : ℂ) * (deriv (LFunction (χ i)) s * ∏ j ∈ S.erase i, LFunction (χ j) s)

/-- `F(s) = −W zetaReg′ Π L + zetaReg · famN + (A s − W) zetaReg Π L`. -/
def famF [DecidableEq ι] (s : ℂ) : ℂ :=
  -(famW S w : ℂ) * deriv zetaReg s * prodL χ S s + zetaReg s * famN χ S w s
    + ((famA χ S w : ℂ) * s - famW S w) * zetaReg s * prodL χ S s

/-- `F(s)/(s − 1)`, extended across `s = 1`. -/
def famR [DecidableEq ι] : ℂ → ℂ := dslope (famF χ S w) 1

/-- The multiplier `s · zetaReg(s) · Π L(s, χᵢ)`. -/
def famP (s : ℂ) : ℂ := s * zetaReg s * prodL χ S s

/-- `(−W zetaReg′/zetaReg + Σ wᵢ L′/L(χᵢ) + A s − W)/((s−1)s)`, the transform of the weighted tails reader. -/
def famPhi (s : ℂ) : ℂ :=
  (-(famW S w : ℂ) * logDeriv zetaReg s + ∑ i ∈ S, (w i : ℂ) * logDeriv (LFunction (χ i)) s
    + ((famA χ S w : ℂ) * s - famW S w)) / ((s - 1) * s)

variable {χ S w}

omit [∀ i, NeZero (N i)] in
theorem abs_famC_le (n : ℕ) : |famC χ S w n| ≤ famM S w := by
  unfold famC famM
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  have h1 : |(χ i n).re| ≤ 1 := (Complex.abs_re_le_norm _).trans (norm_le_one _ _)
  calc |1 - (χ i n).re| ≤ |(1 : ℝ)| + |(χ i n).re| := abs_sub _ _
    _ ≤ 2 := by rw [abs_one]; linarith

/-- `Σᵢ wᵢ (Gz − Gchi(χᵢ)) = Σ_{n≤x} Λ(n) famC(n) (x/n − 1) − W x log x + A x`. -/
theorem famFluct_eq (x : ℝ) :
    famFluct χ S w x = SC (famC χ S w) x - famW S w * x * Real.log x + famA χ S w * x := by
  have h1 : SC (famC χ S w) x
      = ∑ i ∈ S, w i * ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, tailsCoeff (χ i) n * (x / n - 1) := by
    unfold SC famC tailsCoeff
    simp only [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun n _ => by ring
  rw [h1]
  unfold famFluct famA famW
  have e : ∀ (f g k : ι → ℝ), (∑ i ∈ S, f i) - (∑ i ∈ S, g i) * x * Real.log x
      + ((∑ i ∈ S, g i) * (1 + Real.eulerMascheroniConstant) - ∑ i ∈ S, k i) * x
      = ∑ i ∈ S, (f i - g i * x * Real.log x + (g i * (1 + Real.eulerMascheroniConstant) - k i) * x) := by
    intro f g k
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul]
  rw [e]
  exact Finset.sum_congr rfl fun i _ => by rw [tailsFluct_eq]; ring

theorem differentiable_prodL (hχ : ∀ i ∈ S, χ i ≠ 1) : Differentiable ℂ (prodL χ S) := by
  have : prodL χ S = ∏ i ∈ S, LFunction (χ i) := by
    funext s; simp [prodL, Finset.prod_apply]
  rw [this]
  exact Differentiable.finsetProd fun i hi => differentiable_LFunction (hχ i hi)

theorem differentiable_deriv_of_entire {f : ℂ → ℂ} (hf : Differentiable ℂ f) : Differentiable ℂ (deriv f) :=
  (hf.contDiff (n := 2)).differentiable_deriv_two

theorem differentiable_famN [DecidableEq ι] (hχ : ∀ i ∈ S, χ i ≠ 1) : Differentiable ℂ (famN χ S w) := by
  unfold famN
  refine Differentiable.fun_sum fun i hi => (differentiable_const _).mul
    ((differentiable_deriv_of_entire (differentiable_LFunction (hχ i hi))).mul ?_)
  exact Differentiable.fun_finsetProd fun j hj => differentiable_LFunction (hχ j (Finset.mem_of_mem_erase hj))

theorem differentiable_famF [DecidableEq ι] (hχ : ∀ i ∈ S, χ i ≠ 1) : Differentiable ℂ (famF χ S w) := by
  unfold famF
  have hz := differentiable_zetaReg
  have hdz := differentiable_deriv_of_entire hz
  have hp := differentiable_prodL hχ
  have hn := differentiable_famN (w := w) hχ
  exact ((((differentiable_const _).mul hdz).mul hp).add (hz.mul hn)).add
    (((((differentiable_const _).mul differentiable_id).sub (differentiable_const _)).mul hz).mul hp)

theorem differentiable_famR [DecidableEq ι] (hχ : ∀ i ∈ S, χ i ≠ 1) : Differentiable ℂ (famR χ S w) :=
  differentiableOn_univ.1 ((Complex.differentiableOn_dslope Filter.univ_mem).2
    (differentiable_famF hχ).differentiableOn)

theorem differentiable_famP (hχ : ∀ i ∈ S, χ i ≠ 1) : Differentiable ℂ (famP χ S) :=
  (differentiable_id.mul differentiable_zetaReg).mul (differentiable_prodL hχ)

theorem famN_eq [DecidableEq ι] {s : ℂ} (hL : ∀ i ∈ S, LFunction (χ i) s ≠ 0) :
    famN χ S w s = prodL χ S s * ∑ i ∈ S, (w i : ℂ) * logDeriv (LFunction (χ i)) s := by
  unfold famN prodL
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [← Finset.mul_prod_erase S (fun j => LFunction (χ j) s) hi, logDeriv_apply]
  field_simp [hL i hi]

theorem famF_one [DecidableEq ι] (hχ : ∀ i ∈ S, χ i ≠ 1) (hre : ∀ i ∈ S, ∀ n : ℕ, (χ i n).im = 0) :
    famF χ S w 1 = 0 := by
  have hL : ∀ i ∈ S, LFunction (χ i) 1 ≠ 0 := fun i hi => LFunction_apply_one_ne_zero (hχ i hi)
  have hz1 : zetaReg 1 = 1 := by simp [zetaReg]
  have hκ : ∀ i ∈ S, logDeriv (LFunction (χ i)) 1
      = (((deriv (LFunction (χ i)) 1 / LFunction (χ i) 1).re : ℝ) : ℂ) := by
    intro i hi
    have him := logDeriv_one_im_of_real (χ i) (hχ i hi) (hre i hi)
    rw [logDeriv_apply] at him ⊢
    exact (Complex.ext (by simp) (by simp [him]))
  unfold famF
  rw [famN_eq hL, hz1, deriv_zetaReg_one, Finset.sum_congr rfl fun i hi => by rw [hκ i hi]]
  unfold famA famW
  push_cast
  ring

theorem sub_mul_famR [DecidableEq ι] (hχ : ∀ i ∈ S, χ i ≠ 1) (hre : ∀ i ∈ S, ∀ n : ℕ, (χ i n).im = 0) (s : ℂ) :
    (s - 1) * famR χ S w s = famF χ S w s := by
  have := sub_smul_dslope (famF χ S w) 1 s
  rw [smul_eq_mul, famF_one hχ hre, sub_zero] at this
  exact this

/-- Off the zeros, `famP · famPhi = famR`. -/
theorem famP_mul_famPhi [DecidableEq ι] (hχ : ∀ i ∈ S, χ i ≠ 1) (hre : ∀ i ∈ S, ∀ n : ℕ, (χ i n).im = 0) {s : ℂ}
    (hz : zetaReg s ≠ 0) (hL : ∀ i ∈ S, LFunction (χ i) s ≠ 0) (hs0 : s ≠ 0) (hs1 : s ≠ 1) :
    famP χ S s * famPhi χ S w s = famR χ S w s := by
  have hs1' : s - 1 ≠ 0 := sub_ne_zero.2 hs1
  have hR := sub_mul_famR (w := w) hχ hre s
  have hR' : famR χ S w s = famF χ S w s / (s - 1) := by rw [← hR]; field_simp
  rw [hR']
  unfold famP famPhi famF
  rw [famN_eq hL, logDeriv_apply]
  field_simp

theorem LSeries_gC_famC (hre : ∀ i ∈ S, ∀ n : ℕ, (χ i n).im = 0) {s : ℂ} (hs : 1 < s.re) :
    LSeries (gC (famC χ S w)) s = (famW S w : ℂ) * (-logDeriv zetaReg s + 1 / (s - 1))
      + ∑ i ∈ S, (w i : ℂ) * logDeriv (LFunction (χ i)) s := by
  have hfun : gC (famC χ S w)
      = ∑ i ∈ S, (w i : ℂ) • (vonM - fun n : ℕ => χ i n * ((Λ n : ℝ) : ℂ)) := by
    funext n
    simp only [gC, famC, Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, vonM]
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [ofReal_re_of_real (χ i) (hre i hi) n]
    ring
  have hv : LSeriesSummable vonM s := ArithmeticFunction.LSeriesSummable_vonMangoldt hs
  have ht : ∀ i, LSeriesSummable (fun n : ℕ => χ i n * ((Λ n : ℝ) : ℂ)) s := fun i =>
    LSeriesSummable_twist_vonMangoldt (χ i) hs
  rw [hfun, LSeries_sum (fun i _ => (hv.sub (ht i)).smul _)]
  simp only [LSeries_smul, LSeries_sub hv (ht _), LSeries_vonM_eq_neg_logDeriv hs, LSeries_twist_eq_neg_logDeriv _ hs]
  unfold famW
  push_cast
  rw [Finset.sum_mul, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- The transform of the weighted tails reader is `famPhi` on `Re s > 2`. -/
theorem tailMellin_famRC (hre : ∀ i ∈ S, ∀ n : ℕ, (χ i n).im = 0) {s : ℂ} (hs : 2 < s.re) :
    tailMellin (rC (famC χ S w) (famW S w) (famA χ S w)) s = famPhi χ S w s := by
  have h1 : 1 < s.re := by linarith
  have hs1 : s ≠ 1 := fun h => by rw [h] at h1; norm_num at h1
  have hs0 : s ≠ 0 := fun h => by rw [h] at h1; norm_num at h1
  have hs1' : s - 1 ≠ 0 := sub_ne_zero.2 hs1
  rw [tailMellin_rC abs_famC_le _ _ hs, LSeries_gC_famC hre h1]
  unfold famPhi
  field_simp
  ring

/-- **The relation**: `s · zetaReg(s) · Π L(s, χᵢ) · (transform of the weighted tails reader) = famR(s)` on
`Re s > 2`. -/
theorem famP_mul_tailMellin [DecidableEq ι] (hχ : ∀ i ∈ S, χ i ≠ 1) (hre : ∀ i ∈ S, ∀ n : ℕ, (χ i n).im = 0)
    {s : ℂ} (hs : 2 < s.re) :
    famP χ S s * tailMellin (rC (famC χ S w) (famW S w) (famA χ S w)) s = famR χ S w s := by
  have h1 : 1 < s.re := by linarith
  have hs1 : s ≠ 1 := fun h => by rw [h] at h1; norm_num at h1
  have hs0 : s ≠ 0 := fun h => by rw [h] at h1; norm_num at h1
  rw [tailMellin_famRC hre hs]
  exact famP_mul_famPhi hχ hre (zetaReg_ne_zero_of_one_le_re h1.le)
    (fun i hi => LFunction_ne_zero_of_one_le_re _ (Or.inl (hχ i hi)) h1.le) hs0 hs1

theorem zetaReg_two_ne_zero : zetaReg 2 ≠ 0 := zetaReg_ne_zero_of_one_le_re (s := 2) (by norm_num)

theorem LFunction_two_ne_zero {M : ℕ} [NeZero M] (ψ : DirichletCharacter ℂ M) (hψ : ψ ≠ 1) :
    LFunction ψ 2 ≠ 0 :=
  LFunction_ne_zero_of_one_le_re _ (Or.inl hψ) (by norm_num)

/-- **The residue of `famPhi`.** At `ρ ≠ 0, 1`, `(z − ρ) famPhi(z) → (−W ord_ρ zetaReg + Σ wᵢ ord_ρ L(χᵢ))/((ρ−1)ρ)`. -/
theorem tendsto_famPhi (hχ : ∀ i ∈ S, χ i ≠ 1) {ρ : ℂ} (hρ0 : ρ ≠ 0) (hρ1 : ρ ≠ 1) :
    Tendsto (fun z => (z - ρ) * famPhi χ S w z) (𝓝[≠] ρ)
      (𝓝 ((-(famW S w : ℂ) * (analyticOrderNatAt zetaReg ρ : ℂ)
        + ∑ i ∈ S, (w i : ℂ) * (analyticOrderNatAt (LFunction (χ i)) ρ : ℂ)) / ((ρ - 1) * ρ))) := by
  have hZ := tendsto_sub_mul_logDeriv (differentiable_zetaReg.analyticAt ρ)
    (analyticOrderAt_ne_top_of_entire differentiable_zetaReg zetaReg_two_ne_zero ρ)
  have hL : ∀ i ∈ S, Tendsto (fun z => (z - ρ) * logDeriv (LFunction (χ i)) z) (𝓝[≠] ρ)
      (𝓝 (analyticOrderNatAt (LFunction (χ i)) ρ : ℂ)) := fun i hi =>
    tendsto_sub_mul_logDeriv ((differentiable_LFunction (hχ i hi)).analyticAt ρ)
      (analyticOrderAt_ne_top_of_entire (differentiable_LFunction (hχ i hi))
        (LFunction_two_ne_zero _ (hχ i hi)) ρ)
  have hsum := tendsto_finsetSum S (fun i hi => (hL i hi).const_mul (w i : ℂ))
  have hlin : Tendsto (fun z => (z - ρ) * ((famA χ S w : ℂ) * z - famW S w)) (𝓝[≠] ρ) (𝓝 0) := by
    have hc : Continuous (fun z : ℂ => (z - ρ) * ((famA χ S w : ℂ) * z - famW S w)) := by fun_prop
    have := hc.tendsto ρ
    simp only [sub_self, zero_mul] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hden : Tendsto (fun z : ℂ => (z - 1) * z) (𝓝[≠] ρ) (𝓝 ((ρ - 1) * ρ)) :=
    (((continuous_id.sub continuous_const).mul continuous_id).tendsto ρ).mono_left nhdsWithin_le_nhds
  have hnum := ((hZ.const_mul (-(famW S w : ℂ))).add hsum).add hlin
  rw [add_zero] at hnum
  refine (hnum.div hden (mul_ne_zero (sub_ne_zero.2 hρ1) hρ0)).congr' (Eventually.of_forall fun z => ?_)
  simp only [Pi.div_apply, famPhi, mul_div_assoc']
  congr 1
  rw [mul_add, mul_add, Finset.mul_sum]
  congr 1
  congr 1
  · ring
  · exact Finset.sum_congr rfl fun i _ => by ring

end Family

/-! ## §6 Landau's step on the weighted tails -/

/-- `zetaReg` does not vanish at real points `t > 0`. -/
theorem zetaReg_real_ne_zero {t : ℝ} (ht : 0 < t) : zetaReg (t : ℂ) ≠ 0 := by
  rcases le_or_gt 1 t with h1 | h1
  · exact zetaReg_ne_zero_of_one_le_re (by simpa using h1)
  · have hne : (t : ℂ) ≠ 1 := by exact_mod_cast h1.ne
    rw [zetaReg_of_ne hne]
    exact mul_ne_zero (sub_ne_zero.2 hne) (RH.Thesis.riemannZeta_ne_zero_of_mem_Ioo ht h1)

/-- An entire function with one nonzero value is nonzero on a punctured neighbourhood of every point. -/
theorem eventually_ne_zero_of_entire {f : ℂ → ℂ} (hf : Differentiable ℂ f) {z₀ : ℂ} (hz₀ : f z₀ ≠ 0) (ρ : ℂ) :
    ∀ᶠ z in 𝓝[≠] ρ, f z ≠ 0 := by
  rcases (hf.analyticAt ρ).eventually_eq_zero_or_eventually_ne_zero with h | h
  · exfalso
    have hall : Set.EqOn f 0 Set.univ :=
      (hf.differentiableOn.analyticOnNhd isOpen_univ).eqOn_zero_of_preconnected_of_eventuallyEq_zero
        isPreconnected_univ (Set.mem_univ ρ) h
    exact hz₀ (hall (Set.mem_univ z₀))
  · exact h

section FamilyLandau

variable {ι : Type*} {N : ι → ℕ} [∀ i, NeZero (N i)]
  {χ : (i : ι) → DirichletCharacter ℂ (N i)} {S : Finset ι} {w : ι → ℝ}

/-- **Landau's step for the weighted tails.** If `σ · Σᵢ wᵢ (Gz − Gchi(χᵢ)) ≤ C x^θ` for `x > 1` and the multiplier
`s · zetaReg(s) · Π L(s, χᵢ)` has no real zero right of `b ≥ θ`, the transform of `C x^θ − σ · (weighted tails)` (read
against `x^(−s−1)`) continues holomorphically to `Re s > b`, with the relation of `landau_cont` and nonnegative real
values on the real axis. -/
theorem landau_fam [DecidableEq ι] (hχ : ∀ i ∈ S, χ i ≠ 1) (hre : ∀ i ∈ S, ∀ n : ℕ, (χ i n).im = 0)
    (σ θ C : ℝ) (hone : ∀ x : ℝ, 1 < x → σ * famFluct χ S w x ≤ C * x ^ θ)
    (b : ℝ) (hb : θ ≤ b) (hreal : ∀ t : ℝ, b < t → famP χ S (t : ℂ) ≠ 0) :
    ∃ T : ℂ → ℂ, DifferentiableOn ℂ T {z : ℂ | b < z.re} ∧
      (∀ z : ℂ, b < z.re →
        (z - θ) * famP χ S z * T z = (C : ℂ) * famP χ S z - (σ : ℂ) * ((z - θ) * famR χ S w z)) ∧
      ∀ t : ℝ, b < t → ∃ v : ℝ, 0 ≤ v ∧ T (t : ℂ) = (v : ℂ) := by
  set r := rC (famC χ S w) (famW S w) (famA χ S w) with hr
  have hc : ∀ n, |famC χ S w n| ≤ famM S w := abs_famC_le
  have hreader : ∀ x : ℝ, 1 ≤ x → r x = famFluct χ S w x * x ^ (-(1 / 2 : ℝ)) := by
    intro x hx
    rw [hr]
    unfold rC
    rw [← SC_eq_GintC hc _ _ hx, famFluct_eq]
  have hone' : ∀ x : ℝ, 1 < x → σ * r x ≤ C * x ^ (θ - 1 / 2) := by
    intro x hx
    have hx0 : 0 < x := by linarith
    have hp : 0 < x ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos hx0 _
    rw [hreader x hx.le]
    calc σ * (famFluct χ S w x * x ^ (-(1 / 2 : ℝ))) = (σ * famFluct χ S w x) * x ^ (-(1 / 2 : ℝ)) := by ring
      _ ≤ (C * x ^ θ) * x ^ (-(1 / 2 : ℝ)) := mul_le_mul_of_nonneg_right (hone x hx) hp.le
      _ = C * x ^ (θ - 1 / 2) := by rw [mul_assoc, ← Real.rpow_add hx0]; congr 2
  have hcont : ContinuousOn r (Ioi 1) := (continuous_GintC hc _ _).continuousOn.mul fun x hx =>
    (Real.continuousAt_rpow_const x _ (Or.inl (lt_trans one_pos hx).ne')).continuousWithinAt
  have hloc : LocallyIntegrableOn r (Ioi 1) := hcont.locallyIntegrableOn measurableSet_Ioi
  set B : ℝ := famM S w + |famW S w| + |famA χ S w| with hB
  have hinit : IntegrableOn (tailFun r ((3 : ℝ) : ℂ)) (Ioi 1) := by
    refine integrableOn_of_bound' (a := -2) (K := B) ?_ (by norm_num) ?_
    · exact ((Complex.measurable_ofReal.pow_const _).mul (Complex.measurable_ofReal.comp
        ((continuous_GintC hc _ _).measurable.mul (measurable_id.pow_const _)))).aestronglyMeasurable
    · intro t ht
      have ht0 : (0 : ℝ) < t := by linarith
      simp only [tailFun]
      rw [norm_mul, norm_cpow_of_pos ht0, Complex.norm_real, Real.norm_eq_abs]
      have hrr := abs_rC_le hc (famW S w) (famA χ S w) ht.le
      have hp : 0 < t ^ (-((3 : ℝ) : ℂ) - 1 / 2).re := Real.rpow_pos_of_pos ht0 _
      calc t ^ (-((3 : ℝ) : ℂ) - 1 / 2).re * |r t|
          ≤ t ^ (-((3 : ℝ) : ℂ) - 1 / 2).re * (B * t ^ (3 / 2 : ℝ)) := mul_le_mul_of_nonneg_left hrr hp.le
        _ = B * t ^ (-2 : ℝ) := by
            rw [mul_left_comm, ← Real.rpow_add ht0]; congr 2; norm_num
  exact landau_cont r (famP χ S) (famR χ S w) (differentiable_famP hχ) (differentiable_famR hχ) hloc 3 hinit
    (fun s hs => famP_mul_tailMellin hχ hre (by linarith)) σ θ C hone' b hb hreal

/-- Off the zeros the continued transform is `C/(s − θ) − σ famPhi(s)`. -/
theorem T_eq_of_rel [DecidableEq ι] (hχ : ∀ i ∈ S, χ i ≠ 1) (hre : ∀ i ∈ S, ∀ n : ℕ, (χ i n).im = 0)
    {σ θ C : ℝ} {T : ℂ → ℂ} {z : ℂ}
    (hrel : (z - θ) * famP χ S z * T z = (C : ℂ) * famP χ S z - (σ : ℂ) * ((z - θ) * famR χ S w z))
    (hz : zetaReg z ≠ 0) (hL : ∀ i ∈ S, LFunction (χ i) z ≠ 0) (hz0 : z ≠ 0) (hz1 : z ≠ 1) (hzθ : z ≠ (θ : ℂ)) :
    T z = (C : ℂ) / (z - θ) - (σ : ℂ) * famPhi χ S w z := by
  have hP : famP χ S z ≠ 0 := mul_ne_zero (mul_ne_zero hz0 hz) (Finset.prod_ne_zero_iff.2 hL)
  have hzθ' : z - θ ≠ 0 := sub_ne_zero.2 hzθ
  rw [← famP_mul_famPhi (w := w) hχ hre hz hL hz0 hz1] at hrel
  apply mul_left_cancel₀ (mul_ne_zero hzθ' hP)
  rw [hrel]
  field_simp

/-- **No real zero from a lower bound.** If `Σᵢ wᵢ (Gz − Gchi(χᵢ)) ≥ −C x^θ` (`θ > 0`, all `wᵢ > 0` on `S`), no
`L(χᵢ)`, `i ∈ S`, vanishes at a real `t > θ`. At the largest real zero `t*` the continued transform, a nonnegative real
right of `t*`, would behave like `(Σ wᵢ ordᵢ)/(t*(t*−1)(t − t*)) → −∞`. On the proof path it is the real-axis half of
Landau's theorem for the tails. -/
theorem real_ne_zero_of_lower [DecidableEq ι] (hχ : ∀ i ∈ S, χ i ≠ 1) (hre : ∀ i ∈ S, ∀ n : ℕ, (χ i n).im = 0)
    (hw : ∀ i ∈ S, 0 < w i) {θ C : ℝ} (hθ : 0 < θ)
    (hlow : ∀ x : ℝ, 1 < x → -famFluct χ S w x ≤ C * x ^ θ) :
    ∀ i ∈ S, ∀ t : ℝ, θ < t → LFunction (χ i) (t : ℂ) ≠ 0 := by
  intro i₀ hi₀ t₀ ht₀ hz₀
  have hprod_ne : ∀ t : ℝ, 1 ≤ t → prodL χ S (t : ℂ) ≠ 0 := fun t ht =>
    Finset.prod_ne_zero_iff.2 fun i hi => LFunction_ne_zero_of_one_le_re _ (Or.inl (hχ i hi)) (by simpa using ht)
  set Zr : ℝ → ℂ := fun t => prodL χ S (t : ℂ) with hZr
  have hZrc : Continuous Zr := (differentiable_prodL hχ).continuous.comp Complex.continuous_ofReal
  have hz₀' : Zr t₀ = 0 := Finset.prod_eq_zero hi₀ hz₀
  set A : Set ℝ := Icc t₀ 1 ∩ Zr ⁻¹' {0} with hA
  have hAc : IsCompact A := isCompact_Icc.inter_right (isClosed_singleton.preimage hZrc)
  have ht₀1 : t₀ < 1 := by
    by_contra hc
    exact hprod_ne t₀ (not_lt.mp hc) hz₀'
  have hAne : A.Nonempty := ⟨t₀, ⟨le_rfl, ht₀1.le⟩, hz₀'⟩
  have hbdd : BddAbove A := hAc.bddAbove
  obtain ⟨⟨hts0, hts1⟩, htsZ⟩ := hAc.sSup_mem hAne
  set ts := sSup A with htsdef
  have htsZ' : prodL χ S (ts : ℂ) = 0 := htsZ
  have hts1' : ts < 1 := lt_of_le_of_ne hts1 (fun h1 => hprod_ne ts h1.ge htsZ')
  have hnz : ∀ t : ℝ, ts < t → prodL χ S (t : ℂ) ≠ 0 := by
    intro t ht hzt
    rcases le_or_gt 1 t with h1 | h1
    · exact hprod_ne t h1 hzt
    · have := le_csSup hbdd (show t ∈ A from ⟨⟨by linarith, h1.le⟩, hzt⟩)
      linarith
  have hθts : θ < ts := lt_of_lt_of_le ht₀ hts0
  have hts0' : 0 < ts := by linarith
  obtain ⟨T, -, hTrel, hTreal⟩ := landau_fam hχ hre (-1) θ C (fun x hx => by simpa using hlow x hx) ts hθts.le
    (fun t ht => mul_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.2 (by linarith))
      (zetaReg_real_ne_zero (by linarith))) (hnz t ht))
  -- the orders at `ts`
  obtain ⟨i₁, hi₁, hLi₁⟩ := Finset.prod_eq_zero_iff.1 htsZ'
  set n : ι → ℕ := fun i => analyticOrderNatAt (LFunction (χ i)) (ts : ℂ) with hndef
  have hn1 : 1 ≤ n i₁ := by
    have hfin := analyticOrderAt_ne_top_of_entire (differentiable_LFunction (hχ i₁ hi₁))
      (LFunction_two_ne_zero _ (hχ i₁ hi₁)) (ts : ℂ)
    have hne : analyticOrderAt (LFunction (χ i₁)) (ts : ℂ) ≠ 0 :=
      analyticOrderAt_ne_zero.2 ⟨(differentiable_LFunction (hχ i₁ hi₁)).analyticAt _, hLi₁⟩
    have h' : ((n i₁ : ℕ) : ℕ∞) ≠ 0 := by
      simp only [hndef]
      rw [Nat.cast_analyticOrderNatAt hfin]
      exact hne
    exact Nat.one_le_iff_ne_zero.2 (by exact_mod_cast h')
  have hpos : 0 < ∑ i ∈ S, w i * (n i : ℝ) :=
    Finset.sum_pos' (fun i hi => mul_nonneg (hw i hi).le (Nat.cast_nonneg _))
      ⟨i₁, hi₁, mul_pos (hw i₁ hi₁) (by exact_mod_cast hn1)⟩
  have hnZ : analyticOrderNatAt zetaReg (ts : ℂ) = 0 := by
    simp [analyticOrderNatAt, analyticOrderAt_eq_zero.2 (Or.inr (zetaReg_real_ne_zero hts0'))]
  -- the limit of `(z − ts) · (continued transform)` at `ts`
  have hts0c : (ts : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hts0'.ne'
  have hts1c : (ts : ℂ) ≠ 1 := by exact_mod_cast hts1'.ne
  have hphi := tendsto_famPhi (w := w) hχ hts0c hts1c
  set c : ℂ := (((∑ i ∈ S, w i * (n i : ℝ)) / ((ts - 1) * ts) : ℝ) : ℂ) with hcdef
  have hc : (-(famW S w : ℂ) * (analyticOrderNatAt zetaReg (ts : ℂ) : ℂ)
      + ∑ i ∈ S, (w i : ℂ) * (analyticOrderNatAt (LFunction (χ i)) (ts : ℂ) : ℂ)) / (((ts : ℂ) - 1) * ts) = c := by
    rw [hnZ, hcdef]
    push_cast
    simp [hndef]
  rw [hc] at hphi
  have hθc : Tendsto (fun z : ℂ => (z - ts) * ((C : ℂ) / (z - θ))) (𝓝[≠] (ts : ℂ)) (𝓝 0) := by
    have hne : (ts : ℂ) - θ ≠ 0 := by
      rw [← Complex.ofReal_sub]; exact Complex.ofReal_ne_zero.2 (by linarith)
    have hcont : ContinuousAt (fun z : ℂ => (z - ts) * ((C : ℂ) / (z - θ))) (ts : ℂ) :=
      (continuousAt_id.sub continuousAt_const).mul
        (continuousAt_const.div (continuousAt_id.sub continuousAt_const) hne)
    have := hcont.tendsto
    simp only [sub_self, zero_mul] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hG := hθc.add hphi
  rw [zero_add] at hG
  have hpath : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝[>] ts) (𝓝[≠] (ts : ℂ)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨(Complex.continuous_ofReal.tendsto ts).mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact fun h => (ne_of_gt ht) (Complex.ofReal_injective h)
  have hre_lim := (Complex.continuous_re.tendsto c).comp (hG.comp hpath)
  have hcre : c.re < 0 := by
    rw [hcdef, Complex.ofReal_re]
    exact div_neg_of_pos_of_neg hpos (by nlinarith)
  have hev1 : ∀ᶠ t : ℝ in 𝓝[>] ts,
      (((t : ℂ) - ts) * ((C : ℂ) / ((t : ℂ) - θ)) + ((t : ℂ) - ts) * famPhi χ S w (t : ℂ)).re < 0 :=
    hre_lim.eventually (gt_mem_nhds hcre)
  have hev2 : ∀ᶠ t : ℝ in 𝓝[>] ts,
      0 ≤ (((t : ℂ) - ts) * ((C : ℂ) / ((t : ℂ) - θ)) + ((t : ℂ) - ts) * famPhi χ S w (t : ℂ)).re := by
    filter_upwards [Ioo_mem_nhdsGT hts1'] with t ht
    obtain ⟨v, hv0, hTv⟩ := hTreal t ht.1
    have hTt := T_eq_of_rel (w := w) hχ hre (hTrel t (by simpa using ht.1)) (zetaReg_real_ne_zero (by linarith [ht.1]))
      (fun i hi => (Finset.prod_ne_zero_iff.1 (hnz t ht.1)) i hi) (Complex.ofReal_ne_zero.2 (by linarith [ht.1]))
      (by exact_mod_cast ht.2.ne) (by exact_mod_cast (show t ≠ θ by linarith [ht.1]))
    have hsum : (C : ℂ) / ((t : ℂ) - θ) + famPhi χ S w (t : ℂ) = (v : ℂ) := by
      rw [← hTv, hTt]; push_cast; ring
    have : ((t : ℂ) - ts) * ((C : ℂ) / ((t : ℂ) - θ)) + ((t : ℂ) - ts) * famPhi χ S w (t : ℂ)
        = (((t - ts) * v : ℝ) : ℂ) := by
      rw [← mul_add, hsum]; push_cast; ring
    rw [this, Complex.ofReal_re]
    exact mul_nonneg (by linarith [ht.1]) hv0
  obtain ⟨t, h1, h2⟩ := (hev1.and hev2).exists
  linarith

/-- **Equal orders from a one-sided bound.** If `σ · Σᵢ wᵢ (Gz − Gchi(χᵢ)) ≤ C x^θ` (`σ ≠ 0`, `θ > 0`) and no
`L(χᵢ)`, `i ∈ S`, vanishes at a real `t > θ`, then at every `ρ ≠ 1` with `Re ρ > θ`,
`(Σ wᵢ) ord_ρ zetaReg = Σ wᵢ ord_ρ L(χᵢ)`. On the proof path it is the complex half of Landau's theorem for the tails:
the continued transform is holomorphic at `ρ`, so the residue of `−W zetaReg′/zetaReg + Σ wᵢ L′/L(χᵢ)` vanishes. -/
theorem orders_of_bound [DecidableEq ι] (hχ : ∀ i ∈ S, χ i ≠ 1) (hre : ∀ i ∈ S, ∀ n : ℕ, (χ i n).im = 0)
    {σ θ C : ℝ} (hσ : σ ≠ 0) (hθ : 0 < θ)
    (hone : ∀ x : ℝ, 1 < x → σ * famFluct χ S w x ≤ C * x ^ θ)
    (hreal : ∀ i ∈ S, ∀ t : ℝ, θ < t → LFunction (χ i) (t : ℂ) ≠ 0)
    {ρ : ℂ} (hρ : θ < ρ.re) (hρ1 : ρ ≠ 1) :
    (famW S w : ℂ) * (analyticOrderNatAt zetaReg ρ : ℂ)
      = ∑ i ∈ S, (w i : ℂ) * (analyticOrderNatAt (LFunction (χ i)) ρ : ℂ) := by
  obtain ⟨T, hTd, hTrel, -⟩ := landau_fam hχ hre σ θ C hone θ le_rfl
    (fun t ht => mul_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.2 (by linarith))
      (zetaReg_real_ne_zero (by linarith))) (Finset.prod_ne_zero_iff.2 fun i hi => hreal i hi t ht))
  have hρ0 : ρ ≠ 0 := fun h => by rw [h] at hρ; simp at hρ; linarith
  have hρθ : ρ ≠ (θ : ℂ) := fun h => by rw [h] at hρ; simp at hρ
  have hUo : IsOpen {z : ℂ | θ < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hρU : ρ ∈ {z : ℂ | θ < z.re} := hρ
  have hTc : ContinuousAt T ρ := (hTd.differentiableAt (hUo.mem_nhds hρU)).continuousAt
  have hH : Tendsto (fun z => (σ : ℂ)⁻¹ * ((z - ρ) * ((C : ℂ) / (z - θ)) - (z - ρ) * T z)) (𝓝[≠] ρ) (𝓝 0) := by
    have hcont : ContinuousAt (fun z => (σ : ℂ)⁻¹ * ((z - ρ) * ((C : ℂ) / (z - θ)) - (z - ρ) * T z)) ρ :=
      continuousAt_const.mul (((continuousAt_id.sub continuousAt_const).mul
        (continuousAt_const.div (continuousAt_id.sub continuousAt_const) (sub_ne_zero.2 hρθ))).sub
        ((continuousAt_id.sub continuousAt_const).mul hTc))
    have := hcont.tendsto
    simp only [sub_self, zero_mul, mul_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hev : (fun z => (σ : ℂ)⁻¹ * ((z - ρ) * ((C : ℂ) / (z - θ)) - (z - ρ) * T z))
      =ᶠ[𝓝[≠] ρ] fun z => (z - ρ) * famPhi χ S w z := by
    have h1 : ∀ᶠ z in 𝓝[≠] ρ, z ∈ {z : ℂ | θ < z.re} := nhdsWithin_le_nhds (hUo.mem_nhds hρU)
    have h2 : ∀ᶠ z in 𝓝[≠] ρ, z ≠ 1 := nhdsWithin_le_nhds (isOpen_ne.mem_nhds hρ1)
    have h3 : ∀ᶠ z in 𝓝[≠] ρ, z ≠ (θ : ℂ) := nhdsWithin_le_nhds (isOpen_ne.mem_nhds hρθ)
    have h4 : ∀ᶠ z in 𝓝[≠] ρ, z ≠ 0 := nhdsWithin_le_nhds (isOpen_ne.mem_nhds hρ0)
    have h5 := eventually_ne_zero_of_entire differentiable_zetaReg zetaReg_two_ne_zero ρ
    have h6 : ∀ᶠ z in 𝓝[≠] ρ, ∀ i ∈ S, LFunction (χ i) z ≠ 0 :=
      (Filter.eventually_all_finset S).2 fun i hi =>
        eventually_ne_zero_of_entire (differentiable_LFunction (hχ i hi)) (LFunction_two_ne_zero _ (hχ i hi)) ρ
    filter_upwards [h1, h2, h3, h4, h5, h6] with z hz1 hz2 hz3 hz4 hz5 hz6
    rw [T_eq_of_rel (w := w) hχ hre (hTrel z hz1) hz5 hz6 hz4 hz2 hz3]
    have hσc : (σ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hσ
    have hzθ : z - θ ≠ 0 := sub_ne_zero.2 hz3
    field_simp
    ring
  have hlim := tendsto_famPhi (w := w) hχ hρ0 hρ1
  have h0 := tendsto_nhds_unique (hH.congr' hev) hlim
  have hden : (ρ - 1) * ρ ≠ 0 := mul_ne_zero (sub_ne_zero.2 hρ1) hρ0
  have := (div_eq_zero_iff.1 h0.symm).resolve_right hden
  linear_combination -this

end FamilyLandau

/-! ## §7 The statements: `OCAvg`, `OCAvgUpper`, `OCStep`, `OCStepUpper` -/

/-- `analyticOrderNatAt` of `zetaReg` and of `ζ` agree at `ρ ≠ 1`. -/
theorem analyticOrderNatAt_zetaReg {ρ : ℂ} (hρ : ρ ≠ 1) :
    analyticOrderNatAt zetaReg ρ = analyticOrderNatAt riemannZeta ρ := by
  simp only [analyticOrderNatAt, analyticOrderAt_zetaReg hρ]

section Avg

variable {ι : Type*} [Fintype ι] {N : ι → ℕ} [∀ i, NeZero (N i)]
  (χ : (i : ι) → DirichletCharacter ℂ (N i)) (w : ι → ℝ)

/-- The common end of `oc_avg` and `oc_avg_upper`: from the equation of `orders_of_bound` on the indices of positive
weight to the statement on all indices. -/
theorem avg_orders_of_fam [DecidableEq ι] (hχ : ∀ i, χ i ≠ 1) (hw : ∀ i, 0 ≤ w i) {s : ℂ} (hs1 : s ≠ 1)
    (h : (famW (Finset.univ.filter fun i => 0 < w i) w : ℂ) * (analyticOrderNatAt zetaReg s : ℂ)
      = ∑ i ∈ Finset.univ.filter (fun i => 0 < w i), (w i : ℂ) * (analyticOrderNatAt (LFunction (χ i)) s : ℂ)) :
    analyticOrderAt riemannZeta s ≠ ⊤ ∧ (∀ i, analyticOrderAt (LFunction (χ i)) s ≠ ⊤) ∧
      (∑ i, w i) * (analyticOrderNatAt riemannZeta s : ℝ)
        = ∑ i, w i * (analyticOrderNatAt (LFunction (χ i)) s : ℝ) := by
  have hsumS : ∀ f : ι → ℝ, ∑ i ∈ Finset.univ.filter (fun i => 0 < w i), w i * f i = ∑ i, w i * f i := fun f =>
    Finset.sum_filter_of_ne fun i _ h => lt_of_le_of_ne (hw i) fun h0 => h (by rw [← h0, zero_mul])
  have hW : famW (Finset.univ.filter fun i => 0 < w i) w = ∑ i, w i := by
    have := hsumS fun _ => 1
    simpa [famW] using this
  refine ⟨?_, fun i => analyticOrderAt_ne_top_of_entire (differentiable_LFunction (hχ i))
    (LFunction_two_ne_zero _ (hχ i)) s, ?_⟩
  · rw [← analyticOrderAt_zetaReg hs1]
    exact analyticOrderAt_ne_top_of_entire differentiable_zetaReg zetaReg_two_ne_zero s
  · have hr : famW (Finset.univ.filter fun i => 0 < w i) w * (analyticOrderNatAt zetaReg s : ℝ)
        = ∑ i ∈ Finset.univ.filter (fun i => 0 < w i), w i * (analyticOrderNatAt (LFunction (χ i)) s : ℝ) := by
      exact_mod_cast h
    rw [hW, hsumS (fun i => (analyticOrderNatAt (LFunction (χ i)) s : ℝ)), analyticOrderNatAt_zetaReg hs1] at hr
    exact hr

/-- **Landau's theorem for a weighted family of tails, lower bound** (their `OCAvg`). For real characters `χᵢ ≠ 1`,
weights `wᵢ ≥ 0` and `θ > 0`, if `Σᵢ wᵢ (Gz(x) − Gchi(χᵢ, x)) ≥ −C x^θ` for `x ≥ 1`, then no `L(χᵢ)` with `wᵢ > 0` has a
real zero `t > θ`, and at every `s ≠ 1` with `Re s > θ` the orders are finite and
`(Σ wᵢ) ord_s ζ = Σ wᵢ ord_s L(χᵢ)`. On the proof path it is the weighted tails door: a lower bound on the tails
fluctuation of a family of coins matches the zeros of `ζ` with those of the `L(χᵢ)` right of `θ`. -/
theorem oc_avg (hχ : ∀ i, χ i ≠ 1) (hre : ∀ i (n : ℕ), (χ i n).im = 0) (hw : ∀ i, 0 ≤ w i)
    {θ : ℝ} (hθ : 0 < θ)
    (hb : ∃ C : ℝ, ∀ x : ℝ, 1 ≤ x → -C * x ^ θ ≤ ∑ i, w i * (Gz x - Gchi (χ i) x)) :
    (∀ i, 0 < w i → ∀ t : ℝ, θ < t → LFunction (χ i) (t : ℂ) ≠ 0) ∧
    ∀ s : ℂ, θ < s.re → s ≠ 1 →
      analyticOrderAt riemannZeta s ≠ ⊤ ∧ (∀ i, analyticOrderAt (LFunction (χ i)) s ≠ ⊤) ∧
      (∑ i, w i) * (analyticOrderNatAt riemannZeta s : ℝ)
        = ∑ i, w i * (analyticOrderNatAt (LFunction (χ i)) s : ℝ) := by
  classical
  obtain ⟨C, hC⟩ := hb
  set S := Finset.univ.filter fun i => 0 < w i with hS
  have hsumS : ∀ f : ι → ℝ, ∑ i ∈ S, w i * f i = ∑ i, w i * f i := fun f =>
    Finset.sum_filter_of_ne fun i _ h => lt_of_le_of_ne (hw i) fun h0 => h (by rw [← h0, zero_mul])
  have hlow : ∀ x : ℝ, 1 < x → -famFluct χ S w x ≤ C * x ^ θ := by
    intro x hx
    have h1 := hC x hx.le
    have h2 : famFluct χ S w x = ∑ i, w i * (Gz x - Gchi (χ i) x) := hsumS fun i => tailsFluct (χ i) x
    rw [h2]
    linarith
  have hχS : ∀ i ∈ S, χ i ≠ 1 := fun i _ => hχ i
  have hreS : ∀ i ∈ S, ∀ n : ℕ, (χ i n).im = 0 := fun i _ => hre i
  have hwS : ∀ i ∈ S, 0 < w i := fun i hi => (Finset.mem_filter.1 hi).2
  have hreal := real_ne_zero_of_lower hχS hreS hwS hθ hlow
  refine ⟨fun i hi t ht => hreal i (Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩) t ht, fun s hs hs1 => ?_⟩
  exact avg_orders_of_fam χ w hχ hw hs1
    (orders_of_bound hχS hreS (σ := -1) (by norm_num) hθ (fun x hx => by simpa using hlow x hx) hreal hs hs1)

/-- **Landau's theorem for a weighted family of tails, upper bound** (their `OCAvgUpper`). As `oc_avg`, from
`Σᵢ wᵢ (Gz − Gchi(χᵢ)) ≤ C x^θ`, given that no `L(χᵢ)` with `wᵢ > 0` vanishes on `(θ, 1)`. On the proof path it is the
upper-bound twin of the weighted tails door. -/
theorem oc_avg_upper (hχ : ∀ i, χ i ≠ 1) (hre : ∀ i (n : ℕ), (χ i n).im = 0) (hw : ∀ i, 0 ≤ w i)
    {θ : ℝ} (hθ : 0 < θ)
    (hreal : ∀ i, 0 < w i → ∀ t : ℝ, θ < t → t < 1 → LFunction (χ i) (t : ℂ) ≠ 0)
    (hb : ∃ C : ℝ, ∀ x : ℝ, 1 ≤ x → ∑ i, w i * (Gz x - Gchi (χ i) x) ≤ C * x ^ θ) :
    ∀ s : ℂ, θ < s.re → s ≠ 1 →
      analyticOrderAt riemannZeta s ≠ ⊤ ∧ (∀ i, analyticOrderAt (LFunction (χ i)) s ≠ ⊤) ∧
      (∑ i, w i) * (analyticOrderNatAt riemannZeta s : ℝ)
        = ∑ i, w i * (analyticOrderNatAt (LFunction (χ i)) s : ℝ) := by
  classical
  obtain ⟨C, hC⟩ := hb
  set S := Finset.univ.filter fun i => 0 < w i with hS
  have hsumS : ∀ f : ι → ℝ, ∑ i ∈ S, w i * f i = ∑ i, w i * f i := fun f =>
    Finset.sum_filter_of_ne fun i _ h => lt_of_le_of_ne (hw i) fun h0 => h (by rw [← h0, zero_mul])
  have hup : ∀ x : ℝ, 1 < x → 1 * famFluct χ S w x ≤ C * x ^ θ := by
    intro x hx
    have h2 : famFluct χ S w x = ∑ i, w i * (Gz x - Gchi (χ i) x) := hsumS fun i => tailsFluct (χ i) x
    rw [h2, one_mul]
    exact hC x hx.le
  have hχS : ∀ i ∈ S, χ i ≠ 1 := fun i _ => hχ i
  have hreS : ∀ i ∈ S, ∀ n : ℕ, (χ i n).im = 0 := fun i _ => hre i
  have hrealS : ∀ i ∈ S, ∀ t : ℝ, θ < t → LFunction (χ i) (t : ℂ) ≠ 0 := by
    intro i hi t ht
    rcases lt_or_ge t 1 with h1 | h1
    · exact hreal i (Finset.mem_filter.1 hi).2 t ht h1
    · exact LFunction_ne_zero_of_one_le_re _ (Or.inl (hχ i)) (by simpa using h1)
  intro s hs hs1
  exact avg_orders_of_fam χ w hχ hw hs1
    (orders_of_bound hχS hreS (σ := 1) one_ne_zero hθ hup hrealS hs hs1)

end Avg

section Step

variable {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)

/-- From the weighted equation with the single weight `1` to equality of orders. -/
theorem order_eq_of_single (hχ : χ ≠ 1) {s : ℂ} (hs1 : s ≠ 1)
    (h : (∑ _i : Unit, (1 : ℝ)) * (analyticOrderNatAt riemannZeta s : ℝ)
      = ∑ _i : Unit, (1 : ℝ) * (analyticOrderNatAt (LFunction χ) s : ℝ)) :
    analyticOrderAt riemannZeta s = analyticOrderAt (LFunction χ) s := by
  simp only [Finset.univ_unique, Finset.sum_singleton, one_mul] at h
  have hn : analyticOrderNatAt riemannZeta s = analyticOrderNatAt (LFunction χ) s := by exact_mod_cast h
  have hfinZ : analyticOrderAt riemannZeta s ≠ ⊤ := by
    rw [← analyticOrderAt_zetaReg hs1]
    exact analyticOrderAt_ne_top_of_entire differentiable_zetaReg zetaReg_two_ne_zero s
  have hfinL := analyticOrderAt_ne_top_of_entire (differentiable_LFunction hχ) (LFunction_two_ne_zero χ hχ) s
  rw [← Nat.cast_analyticOrderNatAt hfinZ, ← Nat.cast_analyticOrderNatAt hfinL, hn]

/-- **Landau's theorem for the tails of one real character, lower bound** (their `OCStep`). For a real character
`χ ≠ 1` and `θ > 0`, if `Gz(x) − Gchi(χ, x) ≥ −C x^θ` for `x ≥ 1`, then `L(χ)` has no real zero `t > θ`, and
`ord_s ζ = ord_s L(χ)` at every `s ≠ 1` with `Re s > θ`. On the proof path it is the one-coin tails door: a lower bound
on the tails fluctuation of a coin makes every zero of `ζ` right of `θ` a zero of `L(χ)` of the same order. -/
theorem oc_step (hχ : χ ≠ 1) (hre : ∀ n : ℕ, (χ n).im = 0) {θ : ℝ} (hθ : 0 < θ)
    (hb : ∃ C : ℝ, ∀ x : ℝ, 1 ≤ x → -C * x ^ θ ≤ Gz x - Gchi χ x) :
    (∀ t : ℝ, θ < t → LFunction χ (t : ℂ) ≠ 0) ∧
    ∀ s : ℂ, θ < s.re → s ≠ 1 → analyticOrderAt riemannZeta s = analyticOrderAt (LFunction χ) s := by
  obtain ⟨C, hC⟩ := hb
  have h := oc_avg (N := fun _ : Unit => N) (fun _ => χ) (fun _ => 1) (fun _ => hχ) (fun _ => hre)
    (fun _ => zero_le_one) hθ ⟨C, fun x hx => by simpa using hC x hx⟩
  exact ⟨fun t ht => h.1 () one_pos t ht, fun s hs hs1 => order_eq_of_single χ hχ hs1 (h.2 s hs hs1).2.2⟩

/-- **Landau's theorem for the tails of one real character, upper bound** (their `OCStepUpper`). If `L(χ)` has no zero
on `(θ, 1)` and `Gz − Gchi(χ) ≤ C x^θ` for `x ≥ 1`, then `ord_s ζ = ord_s L(χ)` at every `s ≠ 1` with `Re s > θ`. On
the proof path it is the upper-bound twin of the one-coin tails door. -/
theorem oc_step_upper (hχ : χ ≠ 1) (hre : ∀ n : ℕ, (χ n).im = 0) {θ : ℝ} (hθ : 0 < θ)
    (hreal : ∀ t : ℝ, θ < t → t < 1 → LFunction χ (t : ℂ) ≠ 0)
    (hb : ∃ C : ℝ, ∀ x : ℝ, 1 ≤ x → Gz x - Gchi χ x ≤ C * x ^ θ) :
    ∀ s : ℂ, θ < s.re → s ≠ 1 → analyticOrderAt riemannZeta s = analyticOrderAt (LFunction χ) s := by
  obtain ⟨C, hC⟩ := hb
  have h := oc_avg_upper (N := fun _ : Unit => N) (fun _ => χ) (fun _ => 1) (fun _ => hχ) (fun _ => hre)
    (fun _ => zero_le_one) hθ (fun _ _ => hreal) ⟨C, fun x hx => by simpa using hC x hx⟩
  exact fun s hs hs1 => order_eq_of_single χ hχ hs1 (h s hs hs1).2.2

/-- **One coin.** If for every `ε > 0` the tails fluctuation of a real character `χ ≠ 1` satisfies
`Gz − Gchi(χ) ≥ −C x^(1/2+ε)` on `x ≥ 1`, then every zero of `ζ` with `Re s > 1/2` is a zero of `L(χ)` of the same
order. On the proof path it is the one-coin form of the tails door. -/
theorem order_eq_of_tails_lower (hχ : χ ≠ 1) (hre : ∀ n : ℕ, (χ n).im = 0)
    (hb : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ x : ℝ, 1 ≤ x → -C * x ^ ((1 : ℝ) / 2 + ε) ≤ Gz x - Gchi χ x)
    {s : ℂ} (hs : 1 / 2 < s.re) (hs1 : s ≠ 1) :
    analyticOrderAt riemannZeta s = analyticOrderAt (LFunction χ) s := by
  set ε : ℝ := (s.re - 1 / 2) / 2 with hεdef
  have hε : 0 < ε := by rw [hεdef]; linarith
  exact (oc_step χ hχ hre (θ := 1 / 2 + ε) (by linarith) (hb ε hε)).2 s (by rw [hεdef]; linarith) hs1

theorem analyticAt_riemannZeta {s : ℂ} (hs1 : s ≠ 1) : AnalyticAt ℂ riemannZeta s := by
  have hd : DifferentiableOn ℂ riemannZeta ({1}ᶜ : Set ℂ) := fun z hz =>
    (differentiableAt_riemannZeta hz).differentiableWithinAt
  exact hd.analyticOnNhd isOpen_compl_singleton s hs1

/-- **One coin, zeros.** Under the hypotheses of `order_eq_of_tails_lower`, a zero of `ζ` with `Re s > 1/2` is a zero of
`L(χ)`. -/
theorem LFunction_eq_zero_of_tails_lower (hχ : χ ≠ 1) (hre : ∀ n : ℕ, (χ n).im = 0)
    (hb : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ x : ℝ, 1 ≤ x → -C * x ^ ((1 : ℝ) / 2 + ε) ≤ Gz x - Gchi χ x)
    {s : ℂ} (hs : 1 / 2 < s.re) (hz : riemannZeta s = 0) : LFunction χ s = 0 := by
  have hs1 : s ≠ 1 := fun h => riemannZeta_one_ne_zero (h ▸ hz)
  have hord := order_eq_of_tails_lower χ hχ hre hb hs hs1
  have hne : analyticOrderAt riemannZeta s ≠ 0 := analyticOrderAt_ne_zero.2 ⟨analyticAt_riemannZeta hs1, hz⟩
  rw [hord] at hne
  exact (analyticOrderAt_ne_zero.1 hne).2

end Step

/-! ## §8 The Riemann hypothesis from lower bounds -/

/-- **The Riemann hypothesis from lower bounds** (their `RiemannHypothesisOfLowerBounds`). Let `χᵢ ≠ 1` be real
Dirichlet characters (any index type) whose tails fluctuations satisfy `Gz − Gchi(χᵢ) ≥ −C x^(1/2+ε)` on `x ≥ 1` for
every `ε > 0`, and suppose that at every `s` with `Re s > 1/2` some `L(χᵢ, s) ≠ 0`. Then the Riemann hypothesis holds.
On the proof path it is the tails door: lower bounds on the coins' tails, with no common zero right of `1/2`. -/
theorem riemannHypothesis_of_tails_lower {ι : Type*} {N : ι → ℕ} [∀ i, NeZero (N i)]
    (χ : (i : ι) → DirichletCharacter ℂ (N i)) (hχ : ∀ i, χ i ≠ 1) (hre : ∀ i (n : ℕ), (χ i n).im = 0)
    (hb : ∀ i, ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ x : ℝ, 1 ≤ x → -C * x ^ ((1 : ℝ) / 2 + ε) ≤ Gz x - Gchi (χ i) x)
    (hcover : ∀ s : ℂ, 1 / 2 < s.re → ∃ i, LFunction (χ i) s ≠ 0) :
    RiemannHypothesis := by
  refine RH.riemann_hypothesis_of_zeta_ne_zero fun s hs hz => ?_
  obtain ⟨i, hi⟩ := hcover s hs
  exact hi (LFunction_eq_zero_of_tails_lower (χ i) (hχ i) (hre i) (hb i) hs hz)

/-! ## §9 The door on the coins `χ₋₄` and `χ₋₃` -/

theorem chiL_im (n : ℕ) : (RH.QiCriterion.chiL n).im = 0 := by
  rw [RH.QiCriterion.chiL_natCast]
  split_ifs <;> simp

theorem chiNeg3_im (n : ℕ) : (RH.PhotonSector.chiNeg3 n).im = 0 := by
  rw [← RH.EisCriterion.chi3_ofReal]
  exact Complex.ofReal_im _

/-- **One coin, `χ₋₄`.** If for every `ε > 0` the `χ₋₄` tails fluctuation is `≥ −C x^(1/2+ε)` on `x ≥ 1`, every zero
of `ζ` right of `1/2` is a zero of `L(χ₋₄)` of the same order. On the proof path it is the tails door at the `ℤ[i]` coin. -/
theorem order_eq_chiL_of_tails_lower
    (hb : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ x : ℝ, 1 ≤ x →
      -C * x ^ ((1 : ℝ) / 2 + ε) ≤ Gz x - Gchi RH.QiCriterion.chiL x)
    {s : ℂ} (hs : 1 / 2 < s.re) (hs1 : s ≠ 1) :
    analyticOrderAt riemannZeta s = analyticOrderAt (LFunction RH.QiCriterion.chiL) s :=
  order_eq_of_tails_lower _ RH.QiCriterion.chiL_ne_one chiL_im hb hs hs1

/-- **One coin, `χ₋₃`.** If for every `ε > 0` the `χ₋₃` tails fluctuation is `≥ −C x^(1/2+ε)` on `x ≥ 1`, every zero
of `ζ` right of `1/2` is a zero of `L(χ₋₃)` of the same order. On the proof path it is the tails door at the `ℤ[ω]` coin. -/
theorem order_eq_chiNeg3_of_tails_lower
    (hb : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ x : ℝ, 1 ≤ x →
      -C * x ^ ((1 : ℝ) / 2 + ε) ≤ Gz x - Gchi RH.PhotonSector.chiNeg3 x)
    {s : ℂ} (hs : 1 / 2 < s.re) (hs1 : s ≠ 1) :
    analyticOrderAt riemannZeta s = analyticOrderAt (LFunction RH.PhotonSector.chiNeg3) s :=
  order_eq_of_tails_lower _ RH.PhotonSector.chiNeg3_ne_one chiNeg3_im hb hs hs1

/-- **The coin door.** If the tails fluctuations of `χ₋₄` and of `χ₋₃` are both `≥ −C x^(1/2+ε)` on `x ≥ 1` for every
`ε > 0`, and `L(χ₋₄)` and `L(χ₋₃)` have no common zero with `Re s > 1/2`, then the Riemann hypothesis holds. On the proof
path it is the tails door on our two coins: a zero of `ζ` right of `1/2` would be a common zero of both. -/
theorem riemannHypothesis_of_coin_tails_lower
    (h4 : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ x : ℝ, 1 ≤ x →
      -C * x ^ ((1 : ℝ) / 2 + ε) ≤ Gz x - Gchi RH.QiCriterion.chiL x)
    (h3 : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ x : ℝ, 1 ≤ x →
      -C * x ^ ((1 : ℝ) / 2 + ε) ≤ Gz x - Gchi RH.PhotonSector.chiNeg3 x)
    (hcommon : ∀ s : ℂ, 1 / 2 < s.re →
      LFunction RH.QiCriterion.chiL s ≠ 0 ∨ LFunction RH.PhotonSector.chiNeg3 s ≠ 0) :
    RiemannHypothesis := by
  refine RH.riemann_hypothesis_of_zeta_ne_zero fun s hs hz => ?_
  rcases hcommon s hs with h | h
  · exact h (LFunction_eq_zero_of_tails_lower _ RH.QiCriterion.chiL_ne_one chiL_im h4 hs hz)
  · exact h (LFunction_eq_zero_of_tails_lower _ RH.PhotonSector.chiNeg3_ne_one chiNeg3_im h3 hs hz)

end RH.TailsLandau

#print axioms RH.TailsLandau.tailsCoeff_nonneg
#print axioms RH.TailsLandau.tailsFluct_eq
#print axioms RH.TailsLandau.real_ne_zero_of_lower
#print axioms RH.TailsLandau.orders_of_bound
#print axioms RH.TailsLandau.oc_step
#print axioms RH.TailsLandau.oc_step_upper
#print axioms RH.TailsLandau.oc_avg
#print axioms RH.TailsLandau.oc_avg_upper
#print axioms RH.TailsLandau.order_eq_of_tails_lower
#print axioms RH.TailsLandau.LFunction_eq_zero_of_tails_lower
#print axioms RH.TailsLandau.riemannHypothesis_of_tails_lower
#print axioms RH.TailsLandau.order_eq_chiL_of_tails_lower
#print axioms RH.TailsLandau.order_eq_chiNeg3_of_tails_lower
#print axioms RH.TailsLandau.riemannHypothesis_of_coin_tails_lower
