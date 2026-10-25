import OAI.Bridge.BrandtProbe.DualConductor
import OAI.Bridge.WeilParity
import OAI.Bridge.EulerClauseTheta
import OAI.NumberTheory.DirichletL.PrimeRows.FirstTail
import OAI.NumberTheory.Ostmann.ZeroDensity.SharpDigammaStrip

/-!
# Three free items of the RH Bridge (2026-10-24)

1. `logDeriv_F_conductor`: the η level's evolution `F` has logarithmic derivative `−log((q/N₀)/4π²) − ψ(2−s) − ψ(s)
   − (log-derivative of the dual tail factor)`: the conductor term of the η level's own explicit formula.
2. `tailTheta_holds`, ...: the `θ`-budget `EulerClauseTheta.TailTheta` is not true of every exclusion set (it needs the
   small primes inside), but is true of every set containing the primes of norm `≤ N` for a computable `N`, and of every
   `FirstTail eps` set for `θ ≥ 67/100`.
3. `archIntegrable_of_isTest`: the archimedean integrand of a test function is integrable.
-/

namespace OAI

noncomputable section

namespace Bridge.FreeItems

/-! ## Item 1: the conductor term of the level's logarithmic derivative -/

section Conductor
open Filter Topology Complex
open scoped Real
open Bridge.CMStrip SevenEighths SevenEighths.HeckeFamily Bridge.CMWindow

variable {η : Character}

/-- **The conductor term of the η level's explicit formula.** On `Re s < −1/2`, with `N₀` the first nonzero dual
index (`q/N₀ ≈ |D|`), the logarithmic derivative of the level's evolution `F` is
`−log((q/N₀)/4π²) − ψ(2−s) − ψ(s) − (log-derivative of 1 + R(·))(2−s)`, `ψ = Γ'/Γ = logDeriv Γ`.
The hypothesis `hRd` (differentiability of the tail factor `1 + R` at `2−s`) holds for `Re s < −1/2` because
`R(w) = Σ_{n>N₀} (D n/D N₀)(n/N₀)^{−w}` is an absolutely convergent Dirichlet series for `Re w > 5/2`
(`summable_dual_LSeries`); it is stated here as a hypothesis rather than proved. -/
theorem logDeriv_F_conductor (L : StripLevel η) (N₀ : ℕ) (hN₀ : L.D N₀ ≠ 0)
    (hD : ∀ n < N₀, L.D n = 0) {s : ℂ} (hs : s.re < -1 / 2)
    (hΓ : Complex.Gamma s ≠ 0) (hΓ2 : Complex.Gamma (2 - s) ≠ 0)
    (hR : 1 + R L N₀ (2 - s) ≠ 0)
    (hRd : DifferentiableAt ℂ (fun w => 1 + R L N₀ w) (2 - s)) :
    logDeriv L.F s =
      -Complex.log (((L.q / N₀) / (4 * π ^ 2) : ℝ) : ℂ) - logDeriv Complex.Gamma (2 - s)
        - logDeriv Complex.Gamma s - logDeriv (fun w => 1 + R L N₀ w) (2 - s) := by
  have hN0 : N₀ ≠ 0 := fun h => hN₀ (h ▸ D_zero L)
  have hNr : (0 : ℝ) < N₀ := by exact_mod_cast Nat.pos_of_ne_zero hN0
  have hNc : (N₀ : ℂ) ≠ 0 := by exact_mod_cast hN0
  have hc := L.c_ne
  set a : ℝ := (L.q / N₀) / (4 * π ^ 2) with ha_def
  have ha : 0 < a := by
    have := L.q_pos
    positivity
  have hac : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  set K : ℂ := -(L.D N₀ / (L.c * N₀)) with hK_def
  have hK : K ≠ 0 := by
    rw [hK_def]
    exact neg_ne_zero.mpr (div_ne_zero hN₀ (mul_ne_zero hc hNc))
  -- gamma facts
  have hΓd : ∀ t : ℂ, Complex.Gamma t ≠ 0 → DifferentiableAt ℂ Complex.Gamma t := by
    intro t ht
    apply Complex.differentiableAt_Gamma
    intro m hm
    exact ht (hm ▸ Complex.Gamma_neg_nat_eq_zero m)
  have hΓs := hΓd s hΓ
  have hΓ2s := hΓd (2 - s) hΓ2
  -- local form
  have hev : L.F =ᶠ[𝓝 s] fun t => K * (((a : ℂ) ^ (1 - t) * Complex.Gamma (2 - t)) *
      (Complex.Gamma t)⁻¹ * (1 + R L N₀ (2 - t))) := by
    have hopen : {t : ℂ | t.re < -1 / 2} ∈ 𝓝 s :=
      (isOpen_lt Complex.continuous_re continuous_const).mem_nhds hs
    have hG : ∀ᶠ t in 𝓝 s, Complex.Gamma t ≠ 0 := hΓs.continuousAt.eventually_ne hΓ
    filter_upwards [hopen, hG] with t ht hGt
    rw [F_eq_conductor_form L N₀ hN₀ hD ht hGt]
    have hcast : (((L.q / N₀) / (4 * π ^ 2) : ℂ)) = (a : ℂ) := by
      rw [ha_def]; push_cast; rfl
    rw [hcast, hK_def]
    ring
  rw [(logDeriv_congr_nhds hev).eq_of_nhds, logDeriv_const_mul s K hK]
  -- the four factors
  have h2s : DifferentiableAt ℂ (fun t : ℂ => 2 - t) s := by fun_prop
  have hdA : HasDerivAt (fun t : ℂ => (a : ℂ) ^ (1 - t)) ((a : ℂ) ^ (1 - s) * Complex.log a * (-1)) s := by
    have h1 : HasDerivAt (fun t : ℂ => 1 - t) (-1) s := by simpa using (hasDerivAt_id s).const_sub 1
    exact h1.const_cpow (Or.inl hac)
  have hA0 : (a : ℂ) ^ (1 - s) ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff, not_and_or]; exact Or.inl hac
  have hlA : logDeriv (fun t : ℂ => (a : ℂ) ^ (1 - t)) s = -Complex.log a := by
    rw [logDeriv_apply, hdA.deriv]
    field_simp
  have hdB : DifferentiableAt ℂ (fun t : ℂ => Complex.Gamma (2 - t)) s :=
    DifferentiableAt.comp s (g := Complex.Gamma) hΓ2s h2s
  have hlB : logDeriv (fun t : ℂ => Complex.Gamma (2 - t)) s = -logDeriv Complex.Gamma (2 - s) := by
    rw [logDeriv_fun_comp hΓ2s h2s]
    have : deriv (fun t : ℂ => 2 - t) s = -1 := by simp
    rw [this]; ring
  have hlC : logDeriv (fun t : ℂ => (Complex.Gamma t)⁻¹) s = -logDeriv Complex.Gamma s := by
    rw [logDeriv_apply, logDeriv_apply, (hΓs.hasDerivAt.fun_inv hΓ).deriv]
    field_simp
  have hdC : DifferentiableAt ℂ (fun t : ℂ => (Complex.Gamma t)⁻¹) s := hΓs.inv hΓ
  have hdD : DifferentiableAt ℂ (fun t : ℂ => 1 + R L N₀ (2 - t)) s :=
    DifferentiableAt.comp s (g := fun w => 1 + R L N₀ w) hRd h2s
  have hlD : logDeriv (fun t : ℂ => 1 + R L N₀ (2 - t)) s =
      -logDeriv (fun w => 1 + R L N₀ w) (2 - s) := by
    rw [logDeriv_fun_comp (f := fun w => 1 + R L N₀ w) hRd h2s]
    have : deriv (fun t : ℂ => 2 - t) s = -1 := by simp
    rw [this]; ring
  have hdA' : DifferentiableAt ℂ (fun t : ℂ => (a : ℂ) ^ (1 - t)) s := hdA.differentiableAt
  have hAB : logDeriv (fun t : ℂ => (a : ℂ) ^ (1 - t) * Complex.Gamma (2 - t)) s =
      -Complex.log a - logDeriv Complex.Gamma (2 - s) := by
    rw [logDeriv_fun_mul s hA0 hΓ2 hdA' hdB, hlA, hlB]; ring
  have hABC : logDeriv (fun t : ℂ => ((a : ℂ) ^ (1 - t) * Complex.Gamma (2 - t)) *
      (Complex.Gamma t)⁻¹) s =
      -Complex.log a - logDeriv Complex.Gamma (2 - s) - logDeriv Complex.Gamma s := by
    rw [logDeriv_fun_mul (f := fun t : ℂ => (a : ℂ) ^ (1 - t) * Complex.Gamma (2 - t))
      (g := fun t : ℂ => (Complex.Gamma t)⁻¹) s (mul_ne_zero hA0 hΓ2) (inv_ne_zero hΓ)
      (hdA'.mul hdB) hdC, hAB, hlC]; ring
  rw [logDeriv_fun_mul (f := fun t : ℂ => (a : ℂ) ^ (1 - t) * Complex.Gamma (2 - t) * (Complex.Gamma t)⁻¹)
    (g := fun t : ℂ => 1 + R L N₀ (2 - t)) s (mul_ne_zero (mul_ne_zero hA0 hΓ2) (inv_ne_zero hΓ)) hR
    ((hdA'.mul hdB).mul hdC) hdD, hABC, hlD]
  ring

end Conductor

/-! ## Item 2: the `θ`-budget `TailTheta` -/

section TailThetaSec
open scoped Classical BigOperators
open SevenEighths SevenEighths.ProbeEuler SevenEighths.ProbePhysical ActualEisensteinCubic CompletedGauss
open Bridge.EulerClauseTheta SevenEighths.ProbeHighRowFamily
local notation "O" => ActualEisensteinCubic.O
local notation "Id" => Ideal O

/-- **`TailTheta` holds for every exclusion set containing the primes of norm `≤ N`** (a finite numerical
cutoff `N`, depending on `θ`), for every `2/3 < θ`. It is *not* true of every `S`: the condition
`∀ P ∉ S, 4 ≤ N(P)` already fails for `S = ∅` if a prime of norm `< 4` exists (the ramified prime above `3`). The
parameters the chain uses are therefore "OpenAI's set `S'` enlarged by the small primes", which is exactly
`euler_clause_theta`'s construction; here it is as a standalone statement. -/
theorem tailTheta_holds {θ : ℝ} (hθ : 2 / 3 < θ) :
    ∃ N : ℕ, 4 ≤ N ∧ ∀ S : Finset Id,
      (∀ P : PrimeIdeal, Ideal.absNorm P.val ≤ N → P.val ∈ S) → TailTheta θ S :=
  exists_theta_cutoff hθ

/-- `TailTheta` follows from OpenAI's `FirstTail eps S` for every `θ ≥ 67/100` (and `eps > 0` is carried by
`FirstTail`): the `θ` defect `240·Q^{−γ(θ)}` is dominated by the first-region defect
`240·Q^{−1−min(eps,1/50)}` since `γ(θ) = min(6θ−3, 1+θ) ≥ 1.02 ≥ 1 + min(eps, 1/50)`. -/
theorem tailTheta_of_firstTail {eps θ : ℝ} {S : Finset Id} (hT : FirstTail eps S) (hθ : 67 / 100 ≤ θ) :
    TailTheta θ S := by
  have hθ' : 2 / 3 < θ := by linarith
  have hm : min eps (1 / 50 : ℝ) ≤ 1 / 50 := min_le_right _ _
  have hgam : 1 + min eps (1 / 50 : ℝ) ≤ gam θ := by
    unfold gam
    apply le_min <;> linarith
  refine ⟨hT.norm_four, ?_⟩
  refine le_trans ?_ hT.small
  refine Summable.tsum_le_tsum (fun P => ?_) ((defectTheta_summable hθ').subtype _) hT.summable
  have hQ : (1 : ℝ) ≤ (Ideal.absNorm P.val.val : ℝ) := by
    have := hT.norm_four P.val P.property
    exact_mod_cast (by omega : 1 ≤ Ideal.absNorm P.val.val)
  unfold defectTheta firstPrimeDefectBound
  gcongr
  linarith

/-- **`TailTheta` set for `OpenAI's` exclusion sets:** every `SourceExclusions S'` extends to a `SourceExclusions`
set that also satisfies `TailTheta θ`, for every `2/3 < θ`. -/
theorem exists_sourceExclusions_tailTheta {θ : ℝ} (hθ : 2 / 3 < θ) {S' : Finset Id}
    (hS' : SourceExclusions S') :
    ∃ S : Finset Id, S' ⊆ S ∧ SourceExclusions S ∧ TailTheta θ S := by
  obtain ⟨N, _hN, hcut⟩ := exists_theta_cutoff hθ
  refine ⟨S' ∪ smallPrimeSet N, Finset.subset_union_left, ?_, ?_⟩
  · refine ⟨?_, hS'.bad.trans Finset.subset_union_left,
      SevenEighths.ProbeHighRowFamily.correctionTail_mono hS'.tail Finset.subset_union_left⟩
    intro P hP
    rcases Finset.mem_union.mp hP with hP | hP
    · exact hS'.prime P hP
    · exact (Finset.mem_filter.mp hP).2
  · apply hcut
    intro P hP
    exact Finset.mem_union_right _ ((mem_smallPrimeSet N P).mpr hP)

end TailThetaSec

/-! ## Item 3: the archimedean integrand of a test function is integrable -/

section Arch
open MeasureTheory Complex
open scoped FourierTransform ContDiff Real
open Bridge.WeilParity

/-- The cosine transform of a real `g` is the real part of the Fourier transform at `r/2π`. -/
lemma cosTransform_eq_fourier {g : ℝ → ℝ} (hg : Continuous g) (hc : HasCompactSupport g) (r : ℝ) :
    cosTransform g r = (𝓕 (fun u : ℝ => (g u : ℂ)) (r / (2 * π))).re := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  simp only [smul_eq_mul]
  have hE : Continuous (fun v : ℝ => Complex.exp (↑(-2 * π * v * (r / (2 * π))) * Complex.I)) := by
    exact Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp (by fun_prop)).mul continuous_const)
  have hg' : Continuous (fun v : ℝ => (g v : ℂ)) := Complex.continuous_ofReal.comp hg
  have hc' : HasCompactSupport (fun v : ℝ => (g v : ℂ)) :=
    hc.comp_left (g := Complex.ofReal) Complex.ofReal_zero
  have hi : Integrable
      (fun v : ℝ => Complex.exp (↑(-2 * π * v * (r / (2 * π))) * Complex.I) * (g v : ℂ)) := by
    apply Continuous.integrable_of_hasCompactSupport
    · exact hE.mul hg'
    · refine hc'.mono ?_
      intro v hv
      simp only [Function.mem_support, ne_eq, mul_eq_zero, not_or] at hv ⊢
      exact hv.2
  have h2 := integral_re hi
  simp only [RCLike.re_to_complex] at h2
  rw [← h2]
  unfold cosTransform
  congr 1
  funext v
  have : -2 * π * v * (r / (2 * π)) = -(r * v) := by field_simp
  rw [this]
  rw [Complex.mul_re, Complex.exp_ofReal_mul_I_re]
  simp only [Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, Real.cos_neg]
  ring

/-- **Decay of the cosine transform of a test function:** it is continuous and `|ĝ(r)| (1+|r|)³` is bounded
(Schwartz decay of the Fourier transform of a smooth compactly supported function). -/
lemma cosTransform_decay {g : ℝ → ℝ} (hs : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) :
    Continuous (cosTransform g) ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ r, |cosTransform g r| * (1 + |r|) ^ 3 ≤ C := by
  have hg : Continuous g := hs.continuous
  let F : SchwartzMap ℝ ℂ := (hc.comp_left (g := Complex.ofReal) Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp hs)
  have hcos : ∀ r, cosTransform g r = ((SchwartzMap.fourierTransformCLM ℂ F) (r / (2 * π))).re := by
    intro r
    rw [cosTransform_eq_fourier hg hc r]
    rfl
  set G := SchwartzMap.fourierTransformCLM ℂ F with hG
  refine ⟨?_, ?_⟩
  · have : cosTransform g = fun r => (G (r / (2 * π))).re := funext hcos
    rw [this]
    exact Complex.continuous_re.comp (G.continuous.comp (by fun_prop))
  · obtain ⟨C0, hC0⟩ := G.decay 0 0
    obtain ⟨C3, hC3⟩ := G.decay 3 0
    refine ⟨343 * 4 * (C0 + C3), ?_, fun r => ?_⟩
    · have := hC0.1
      have := hC3.1
      positivity
    · set x : ℝ := r / (2 * π) with hx
      have h0 := hC0.2 x
      have h3 := hC3.2 x
      simp only [norm_iteratedFDeriv_zero, pow_zero, one_mul, Real.norm_eq_abs] at h0 h3
      have hpi : π < 7 / 2 := by
        have := Real.pi_lt_d2
        norm_num at this ⊢
        linarith
      have hpi0 := Real.pi_pos
      have hr : |r| = 2 * π * |x| := by
        rw [hx, abs_div, abs_of_pos (by positivity : (0:ℝ) < 2 * π)]
        field_simp
      have h1 : 1 + |r| ≤ 7 * (1 + |x|) := by
        rw [hr]; nlinarith [abs_nonneg x]
      have h1' : (1 + |r|) ^ 3 ≤ 343 * (1 + |x|) ^ 3 := by
        calc (1 + |r|) ^ 3 ≤ (7 * (1 + |x|)) ^ 3 := by
              apply pow_le_pow_left₀ (by positivity) h1
          _ = 343 * (1 + |x|) ^ 3 := by ring
      have h2 : (1 + |x|) ^ 3 ≤ 4 * (1 + |x| ^ 3) := by
        nlinarith [mul_nonneg (sq_nonneg (|x| - 1)) (by positivity : (0:ℝ) ≤ 1 + |x|)]
      have hcr : |cosTransform g r| ≤ ‖G x‖ := by
        rw [hcos r]; exact Complex.abs_re_le_norm _
      have hn : 0 ≤ ‖G x‖ := norm_nonneg _
      calc |cosTransform g r| * (1 + |r|) ^ 3 ≤ ‖G x‖ * (343 * (1 + |x|) ^ 3) := by
            apply mul_le_mul hcr h1' (by positivity) hn
        _ ≤ ‖G x‖ * (343 * (4 * (1 + |x| ^ 3))) := by
            gcongr
        _ = 343 * 4 * (‖G x‖ + |x| ^ 3 * ‖G x‖) := by ring
        _ ≤ 343 * 4 * (C0 + C3) := by
            gcongr

/-- The Weil archimedean weight is Mathlib's digamma at `¼ + ir/2`. -/
lemma archWeight_eq_digamma (r : ℝ) :
    archWeight r = (Complex.digamma (1 / 4 + ((r / 2 : ℝ) : ℂ) * I)).re := rfl

/-- **The digamma bound** `|Re ψ(¼ + ir/2)| ≤ (59 + |γ|) + log(|r|/2 + 2)`, from the sharp positive-strip estimate
`Ostmann.sharp_digamma_strip`. -/
theorem archWeight_abs_le (r : ℝ) :
    |archWeight r| ≤ (59 + |Real.eulerMascheroniConstant|) + Real.log (|r| / 2 + 2) := by
  set z : ℂ := 1 / 4 + ((r / 2 : ℝ) : ℂ) * I with hz
  have hre : z.re = 1 / 4 := by simp [hz]
  have him : z.im = r / 2 := by simp [hz]
  have h := Ostmann.sharp_digamma_strip z (by rw [hre]; norm_num) (by rw [hre]; norm_num)
  rw [him, abs_div, abs_two] at h
  have h1 : ‖Complex.digamma z‖ ≤ Real.log (|r| / 2 + 2) + (59 + |Real.eulerMascheroniConstant|) := by
    have hx : (1 : ℝ) ≤ |r| / 2 + 2 := by linarith [abs_nonneg r]
    have hL : ‖((Real.log (|r| / 2 + 2) : ℝ) : ℂ)‖ = Real.log (|r| / 2 + 2) := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hx)]
    calc ‖Complex.digamma z‖ = ‖(Complex.digamma z - ((Real.log (|r| / 2 + 2) : ℝ) : ℂ)) +
          ((Real.log (|r| / 2 + 2) : ℝ) : ℂ)‖ := by rw [sub_add_cancel]
      _ ≤ ‖Complex.digamma z - ((Real.log (|r| / 2 + 2) : ℝ) : ℂ)‖ +
          ‖((Real.log (|r| / 2 + 2) : ℝ) : ℂ)‖ := norm_add_le _ _
      _ ≤ _ := by rw [hL]; linarith
  rw [archWeight_eq_digamma]
  calc |(Complex.digamma z).re| ≤ ‖Complex.digamma z‖ := Complex.abs_re_le_norm _
    _ ≤ _ := by linarith

/-- The archimedean weight is continuous (`Γ` is holomorphic and nonzero on `Re > 0`). -/
lemma continuous_archWeight : Continuous archWeight := by
  have hD : DifferentiableOn ℂ Complex.Gamma {z : ℂ | 0 < z.re} := by
    intro z hz
    apply DifferentiableAt.differentiableWithinAt
    apply Complex.differentiableAt_Gamma
    intro m hm
    have : (0 : ℝ) < z.re := hz
    rw [hm] at this
    simp at this
    linarith [(Nat.cast_nonneg m : (0:ℝ) ≤ m)]
  have hopen : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hA := (hD.analyticOnNhd hopen).deriv
  have hdig : ContinuousOn (fun z => deriv Complex.Gamma z / Complex.Gamma z) {z : ℂ | 0 < z.re} :=
    hA.continuousOn.div (hD.continuousOn) (fun z hz => Complex.Gamma_ne_zero_of_re_pos hz)
  have hline : Continuous (fun r : ℝ => (1 / 4 : ℂ) + ((r / 2 : ℝ) : ℂ) * I) := by fun_prop
  have hmem : ∀ r : ℝ, (1 / 4 : ℂ) + ((r / 2 : ℝ) : ℂ) * I ∈ {z : ℂ | 0 < z.re} := by
    intro r; simp
  have := (hdig.comp_continuous hline hmem)
  exact Complex.continuous_re.comp this

/-- **The linear envelope** `|Re ψ(¼ + ir/2)| ≤ K (1 + |r|)`. -/
lemma archWeight_abs_le_linear (r : ℝ) :
    |archWeight r| ≤ (60 + |Real.eulerMascheroniConstant|) * (1 + |r|) := by
  have h := archWeight_abs_le r
  have hl : Real.log (|r| / 2 + 2) ≤ |r| / 2 + 2 - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  have hγ := abs_nonneg Real.eulerMascheroniConstant
  have hr := abs_nonneg r
  nlinarith

lemma integrable_of_bounds {a b : ℝ → ℝ} (ha : Continuous a) (hb : Continuous b) (C K : ℝ)
    (hC : ∀ r, |a r| * (1 + |r|) ^ 3 ≤ C) (hK : ∀ r, |b r| ≤ K * (1 + |r|)) :
    Integrable (fun r => a r * b r) := by
  have hint : Integrable (fun r : ℝ => (1 + ‖r‖) ^ (-(2:ℝ))) := by
    apply integrable_one_add_norm
    simp
  refine Integrable.mono' (hint.const_mul (C * K)) (ha.aestronglyMeasurable.mul hb.aestronglyMeasurable) ?_
  refine Filter.Eventually.of_forall (fun r => ?_)
  have hpos : 0 < 1 + |r| := by positivity
  have h1 : (1 + ‖r‖) ^ (-(2:ℝ)) = ((1 + |r|) ^ 2)⁻¹ := by
    rw [Real.norm_eq_abs, Real.rpow_neg hpos.le]
    norm_cast
  rw [h1, Real.norm_eq_abs, abs_mul]
  have hC' : |a r| ≤ C / (1 + |r|) ^ 3 := by
    rw [le_div_iff₀ (by positivity)]; exact hC r
  have hCn : 0 ≤ C := le_trans (by positivity) (hC r)
  have hKn : 0 ≤ K := by
    have := hK 0
    simp at this
    linarith [abs_nonneg (b 0)]
  calc |a r| * |b r| ≤ (C / (1 + |r|) ^ 3) * (K * (1 + |r|)) :=
        mul_le_mul hC' (hK r) (abs_nonneg _) (by positivity)
    _ = C * K * ((1 + |r|) ^ 2)⁻¹ := by field_simp

/-- **The archimedean integrand of a test function is integrable.** `IsTest f` gives Schwartz decay of the cosine
transform (`cosTransform_decay`, order 3 suffices), and `Re ψ(¼ + ir/2)` grows like `log |r|`
(`archWeight_abs_le`, from `Ostmann.sharp_digamma_strip`; the linear envelope suffices). No hypothesis on the
digamma bound is needed. -/
theorem archIntegrable_of_isTest (f : ℝ → ℝ) (hf : IsTest f) : ArchIntegrable f := by
  obtain ⟨hcont, C, _, hC⟩ := cosTransform_decay hf.1 hf.2
  exact integrable_of_bounds hcont continuous_archWeight C _ hC archWeight_abs_le_linear

/-- The convolution square of a test function is a test function. -/
theorem isTest_conv {g : ℝ → ℝ} (hg : IsTest g) : IsTest (conv g g) := by
  rw [conv_eq_convolution]
  have hneg : ContDiff ℝ ∞ (fun t : ℝ => g (-t)) := hg.1.comp contDiff_neg
  have hnegc : HasCompactSupport (fun t : ℝ => g (-t)) := hg.2.comp_homeomorph (Homeomorph.neg ℝ)
  refine ⟨?_, hg.2.convolution (ContinuousLinearMap.lsmul ℝ ℝ) hnegc⟩
  exact hnegc.contDiff_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ)
    (hg.1.continuous.locallyIntegrable) hneg

/-- **`ArchIntegrable` of every convolution square**: the `harch` hypothesis of `weilPositive_of_sectors`. -/
theorem archIntegrable_conv {g : ℝ → ℝ} (hg : IsTest g) : ArchIntegrable (conv g g) :=
  archIntegrable_of_isTest _ (isTest_conv hg)

end Arch

end Bridge.FreeItems

end

end OAI

#print axioms OAI.Bridge.FreeItems.logDeriv_F_conductor
#print axioms OAI.Bridge.FreeItems.archWeight_abs_le
#print axioms OAI.Bridge.FreeItems.archIntegrable_of_isTest
#print axioms OAI.Bridge.FreeItems.archIntegrable_conv
#print axioms OAI.Bridge.FreeItems.tailTheta_holds
#print axioms OAI.Bridge.FreeItems.tailTheta_of_firstTail
#print axioms OAI.Bridge.FreeItems.exists_sourceExclusions_tailTheta
