-- MOVED from intake/raw/plans_2026-11-21/windowed_landau/WindowedLandau.lean@b75b7a677 (whole file, raw).
import Vendor.Whole.Nov20.FamilyDoor.FamilyDoor
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Analytic.Order

/-!
# WindowedLandau — Landau's one-sided step with the bound only on windows `[Y, Y^{1+δ}]`

`g(u) = G(e^u)` with Laplace transform `Φ` meromorphic on `Re s > 0`, whose poles `Z` are simple, with a positive real
residue at every real pole (`PoleData`). If `G(y) ≤ C y^θ` on windows `[Y, Y^{1+δ}]` beyond every point, every pole has
`Re ρ ≤ θ` (`re_le_of_window`): the `k`-th Taylor coefficient of `Φ` at a real `σ > 2` is the `k`-th moment of
`g(u) e^{−σu}`, concentrated near `u ≈ k/(σ − θ)`, so inside a window for a suitable `k`; the nearest pole forces it to grow
like `d^{−k}` with `d < σ − θ`. The family sum `RH.FamilyDoor.Gm` has such pole data, with `Z` the zeros of
`RH.FamilyDoor.Zfam` on `Re s > 0` (`poleData_family`), so the bound on windows makes `Zfam` zero-free on `Re s > θ`
(`zfam_ne_zero_of_windows`).
-/

set_option autoImplicit false
noncomputable section

namespace RH.WindowedLandau

open Complex MeasureTheory Set Filter Topology

/-! ## Pole data and the window hypothesis in the logarithmic variable -/

/-- `Φ` is the Laplace transform of `g` on `Re s > 2` (with `|g(u)| ≤ C e^{2u}`), it is differentiable on `Re s > 0` off a
set `Z` of isolated points of `Re > 0`, and at each `ρ ∈ Z` it is `c/(s − ρ) + h(s)` with `c ≠ 0`, `h` analytic at `ρ`,
and `c` real positive when `ρ` is real. On the proof path it is what the windowed step needs of a Riesz sum's transform. -/
structure PoleData (g : ℝ → ℝ) (Φ : ℂ → ℂ) (Z : Set ℂ) : Prop where
  meas : Measurable g
  growth : ∃ C : ℝ, ∀ u : ℝ, 0 ≤ u → |g u| ≤ C * Real.exp (2 * u)
  laplace : ∀ s : ℂ, 2 < s.re → Φ s = ∫ u in Ioi (0 : ℝ), (g u : ℂ) * cexp (-s * u)
  pos : ∀ ρ ∈ Z, 0 < ρ.re
  diff : DifferentiableOn ℂ Φ ({s : ℂ | 0 < s.re} \ Z)
  iso : ∀ z : ℂ, 0 < z.re → ∀ᶠ w in 𝓝[≠] z, w ∉ Z
  pole : ∀ ρ ∈ Z, ∃ c : ℂ, c ≠ 0 ∧ (ρ.im = 0 → 0 < c.re ∧ c.im = 0) ∧
    ∃ h : ℂ → ℂ, AnalyticAt ℂ h ρ ∧ ∀ᶠ s in 𝓝[≠] ρ, Φ s = c / (s - ρ) + h s

/-- For every `η > 0` there are windows `[U, (1+δ)U]` beyond every point carrying a majorant `R ≥ g` with
`∫ R(u) e^{−θu} du ≤ e^{ηU}`. On the proof path it is the bound on windows `[Y, Y^{1+δ}]` in the variable `u = log y`. -/
def WindowHypU (g : ℝ → ℝ) (θ δ : ℝ) : Prop :=
  ∀ η : ℝ, 0 < η → ∀ U₀ : ℝ, ∃ U : ℝ, U₀ ≤ U ∧ ∃ R : ℝ → ℝ,
    IntegrableOn (fun u => R u * Real.exp (-θ * u)) (Icc U ((1 + δ) * U)) ∧
    (∀ u ∈ Icc U ((1 + δ) * U), 0 ≤ R u ∧ g u ≤ R u) ∧
    ∫ u in Icc U ((1 + δ) * U), R u * Real.exp (-θ * u) ≤ Real.exp (η * U)

/-! ## Elementary estimates -/

/-- For `d < e` there is `η > 0` with `C e^{ηU}/e^k < c/d^k` for all large `U` and `k ≥ U`. -/
theorem growth_contra {c d e C : ℝ} (hc : 0 < c) (hd : 0 < d) (hde : d < e) :
    ∃ η : ℝ, 0 < η ∧ ∃ U₀ : ℝ, ∀ U ≥ U₀, ∀ k : ℕ, U ≤ k → C * Real.exp (η * U) / e ^ k < c / d ^ k := by
  have he : 0 < e := hd.trans hde
  have hL : 0 < Real.log (e / d) := Real.log_pos ((one_lt_div hd).mpr hde)
  set L := Real.log (e / d) with hLdef
  refine ⟨L / 2, by positivity, 2 * |C| / (c * L), ?_⟩
  intro U hU k hk
  have hdk : 0 < d ^ k := pow_pos hd k
  have hek : 0 < e ^ k := pow_pos he k
  have hpow : e ^ k = d ^ k * Real.exp (k * L) := by
    rw [Real.exp_nat_mul, hLdef, Real.exp_log (div_pos he hd), div_pow, mul_div_cancel₀ _ hdk.ne']
  rw [div_lt_div_iff₀ hek hdk, hpow]
  set X := Real.exp (L / 2 * U) with hXdef
  have hXpos : 0 < X := Real.exp_pos _
  have hcL : 0 < c * L := mul_pos hc hL
  rw [ge_iff_le, div_le_iff₀ hcL] at hU
  have h1 : L / 2 * U + 1 ≤ X := Real.add_one_le_exp _
  have hX : |C| < c * X := by nlinarith [mul_le_mul_of_nonneg_left h1 hc.le]
  have hY : X * X ≤ Real.exp (k * L) := by
    rw [hXdef, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_left hk hL.le])
  have hCX : C * X * d ^ k ≤ |C| * X * d ^ k := by
    have := le_abs_self C
    have hXd : 0 < X * d ^ k := mul_pos hXpos hdk
    nlinarith
  have h2 : |C| * X < c * (X * X) := by nlinarith
  have h3 : c * (X * X) ≤ c * Real.exp (k * L) := mul_le_mul_of_nonneg_left hY hc.le
  calc C * X * d ^ k ≤ |C| * X * d ^ k := hCX
    _ < c * Real.exp (k * L) * d ^ k := mul_lt_mul_of_pos_right (h2.trans_le h3) hdk
    _ = c * (d ^ k * Real.exp (k * L)) := by ring

/-- `u^k e^{−au}/k! ≤ a^{−k}` for `u ≥ 0`. -/
theorem kernel_max (k : ℕ) {a u : ℝ} (ha : 0 < a) (hu : 0 ≤ u) :
    u ^ k * Real.exp (-a * u) / (k.factorial : ℝ) ≤ 1 / a ^ k := by
  have h := Real.pow_div_factorial_le_exp (a * u) (mul_nonneg ha.le hu) k
  have hak : 0 < a ^ k := pow_pos ha k
  rw [le_div_iff₀ hak]
  calc u ^ k * Real.exp (-a * u) / (k.factorial : ℝ) * a ^ k
      = (a * u) ^ k / (k.factorial : ℝ) * Real.exp (-(a * u)) := by rw [mul_pow, neg_mul]; ring
    _ ≤ Real.exp (a * u) * Real.exp (-(a * u)) := mul_le_mul_of_nonneg_right h (Real.exp_pos _).le
    _ = 1 := by rw [← Real.exp_add]; simp

/-- `∫₀^∞ u^k e^{−au}/k! du = a^{−(k+1)}`. -/
theorem kernel_integral (k : ℕ) (a : ℝ) (ha : 0 < a) :
    ∫ u in Ioi (0 : ℝ), u ^ k * Real.exp (-a * u) / (k.factorial : ℝ) = (a ^ (k + 1))⁻¹ := by
  have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have key := Real.integral_rpow_mul_exp_neg_mul_Ioi hk ha
  have e : ∀ u : ℝ, u ^ k * Real.exp (-a * u) = u ^ (((k : ℝ) + 1) - 1) * Real.exp (-(a * u)) :=
    fun u => by rw [add_sub_cancel_right, Real.rpow_natCast, neg_mul]
  rw [MeasureTheory.integral_div]
  simp_rw [e]
  rw [key, Real.Gamma_nat_eq_factorial]
  have h2 : ((k : ℝ) + 1) = ((k + 1 : ℕ) : ℝ) := by push_cast; ring
  have hf : (k.factorial : ℝ) ≠ 0 := by positivity
  rw [h2, Real.rpow_natCast, one_div, inv_pow, mul_div_assoc, div_self hf, mul_one]

theorem kernel_integrable (k : ℕ) {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun u : ℝ => u ^ k * Real.exp (-a * u) / (k.factorial : ℝ)) (Ioi 0) := by
  by_contra h
  have h1 := kernel_integral k a ha
  rw [integral_undef h] at h1
  have : 0 < (a ^ (k + 1))⁻¹ := by positivity
  linarith

/-- The kernel's mass off `[U, V]` is at most `e^{−lV} (s − l)^{−(k+1)} + e^{lU} (s + l)^{−(k+1)}` (a Chernoff bound). -/
theorem kernel_chernoff (k : ℕ) {s l U V : ℝ} (hl : 0 ≤ l) (hs : l < s) :
    ∫ u in Ioi (0 : ℝ) \ Icc U V, u ^ k * Real.exp (-s * u) / (k.factorial : ℝ) ≤
      Real.exp (-(l * V)) * ((s - l) ^ (k + 1))⁻¹ + Real.exp (l * U) * ((s + l) ^ (k + 1))⁻¹ := by
  have ha : 0 < s - l := by linarith
  have hb : 0 < s + l := by linarith
  have hs0 : 0 < s := by linarith
  have i1 := (kernel_integrable k ha).const_mul (Real.exp (-(l * V)))
  have i2 := (kernel_integrable k hb).const_mul (Real.exp (l * U))
  have i0 := kernel_integrable k hs0
  have i3 := i1.add i2
  rw [← kernel_integral k _ ha, ← kernel_integral k _ hb, ← integral_const_mul, ← integral_const_mul,
    ← integral_add i1 i2]
  have hm : MeasurableSet (Ioi (0 : ℝ) \ Icc U V) := measurableSet_Ioi.diff measurableSet_Icc
  refine le_trans (setIntegral_mono_on (IntegrableOn.mono_set i0 sdiff_subset)
    (IntegrableOn.mono_set i3 sdiff_subset) hm ?_) (setIntegral_mono_set i3 ?_ sdiff_subset.eventuallyLE)
  · intro u hu
    have hp : 0 ≤ u ^ k / (k.factorial : ℝ) := by have : (0 : ℝ) < u := hu.1; positivity
    have e1 : Real.exp (-(l * V)) * Real.exp (-(s - l) * u) = Real.exp (-s * u + l * (u - V)) := by
      rw [← Real.exp_add]; congr 1; ring
    have e2 : Real.exp (l * U) * Real.exp (-(s + l) * u) = Real.exp (-s * u + l * (U - u)) := by
      rw [← Real.exp_add]; congr 1; ring
    have key : Real.exp (-s * u) ≤ Real.exp (-s * u + l * (u - V)) + Real.exp (-s * u + l * (U - u)) := by
      have hn := hu.2
      rw [mem_Icc, not_and_or, not_le, not_le] at hn
      rcases hn with h | h
      · have : Real.exp (-s * u) ≤ Real.exp (-s * u + l * (U - u)) :=
          Real.exp_le_exp.2 (by nlinarith [mul_nonneg hl (sub_nonneg.2 h.le)])
        linarith [Real.exp_pos (-s * u + l * (u - V))]
      · have : Real.exp (-s * u) ≤ Real.exp (-s * u + l * (u - V)) :=
          Real.exp_le_exp.2 (by nlinarith [mul_nonneg hl (sub_nonneg.2 h.le)])
        linarith [Real.exp_pos (-s * u + l * (U - u))]
    rw [← e1, ← e2] at key
    have := mul_le_mul_of_nonneg_left key hp
    simp only [Pi.add_apply]
    calc _ = u ^ k / (k.factorial : ℝ) * Real.exp (-s * u) := by ring
      _ ≤ _ := this
      _ = _ := by ring
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu0 : 0 < u := hu
    simp only [Pi.add_apply, Pi.zero_apply]
    positivity

theorem tails_pow (k : ℕ) {σ a x c : ℝ} (hσ : 0 < σ) (ha : 0 < a) (h : x + k * ((σ - a) / a) ≤ c) :
    Real.exp x * (a ^ (k + 1))⁻¹ ≤ Real.exp c / a / σ ^ k := by
  have h1 : σ / a ≤ Real.exp ((σ - a) / a) := by
    have := Real.add_one_le_exp ((σ - a) / a)
    have e : (σ - a) / a + 1 = σ / a := by field_simp; ring
    linarith
  have h2 : (σ / a) ^ k ≤ Real.exp (k * ((σ - a) / a)) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by positivity) h1 k
  have h3 : Real.exp x * (σ / a) ^ k ≤ Real.exp c := by
    calc _ ≤ Real.exp x * Real.exp (k * ((σ - a) / a)) := by gcongr
      _ = Real.exp (x + k * ((σ - a) / a)) := (Real.exp_add _ _).symm
      _ ≤ _ := Real.exp_le_exp.2 h
  calc _ = Real.exp x * (σ / a) ^ k / a / σ ^ k := by rw [div_pow, pow_succ]; field_simp
    _ ≤ _ := by gcongr

/-- **The tails.** There is `σ > 2` such that for every `U ≥ 1` some `k ≥ U` puts all but `C σ^{−k}` of the mass of
`u^k e^{(2−σ)u}/k!` inside `[U, (1+δ)U]`. On the proof path it is why a bound on windows suffices. -/
theorem tails {δ : ℝ} (hδ : 0 < δ) :
    ∃ σ : ℝ, 2 < σ ∧ ∃ C : ℝ, ∀ U : ℝ, 1 ≤ U → ∃ k : ℕ, U ≤ k ∧
      ∫ u in Ioi (0 : ℝ) \ Icc U ((1 + δ) * U), u ^ k * Real.exp ((2 - σ) * u) / (k.factorial : ℝ) ≤ C / σ ^ k := by
  obtain ⟨l, hl2, hl⟩ : ∃ l : ℝ, 2 < l ∧ l * δ = 6 + 2 * δ :=
    ⟨2 + 6 / δ, by have : 0 < 6 / δ := by positivity
                   linarith, by field_simp; ring⟩
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = l * (1 + δ) := ⟨_, rfl⟩
  have hMl : l < M := by nlinarith
  obtain ⟨σ, hσ⟩ : ∃ σ : ℝ, σ = M * (2 + l) := ⟨_, rfl⟩
  have hσ1 : l * (2 + l) < σ := by rw [hσ]; gcongr
  have hs : l < σ - 2 := by nlinarith
  have ha : 0 < σ - 2 - l := by linarith
  have hb : 0 < σ - 2 + l := by linarith
  have hσ0 : 0 < σ := by linarith
  refine ⟨σ, by linarith, Real.exp 1 / (σ - 2 - l) + Real.exp 0 / (σ - 2 + l), fun U hU => ?_⟩
  have hx : 0 ≤ (1 + δ / 2) * σ * U := by positivity
  have hk1 := Nat.le_ceil ((1 + δ / 2) * σ * U)
  have hk2 := (Nat.ceil_lt_add_one hx).le
  set k := ⌈(1 + δ / 2) * σ * U⌉₊
  have hσU : 0 ≤ σ * U := by positivity
  refine ⟨k, by nlinarith [mul_nonneg hδ.le hσU], ?_⟩
  have e : (2 - σ) = -(σ - 2) := by ring
  rw [e, add_div]
  refine (kernel_chernoff k (by linarith : 0 ≤ l) hs).trans (add_le_add ?_ ?_)
  · apply tails_pow k hσ0 ha
    have e1 : (σ - (σ - 2 - l)) / (σ - 2 - l) = 1 / (M - 1) := by
      have : 0 < M - 1 := by linarith
      rw [div_eq_div_iff ha.ne' this.ne', hσ]; ring
    have e2 : (1 + δ / 2) * σ = M * (M - 1) := by
      have : (1 + δ / 2) * (2 + l) = M - 1 := by rw [hM]; nlinarith
      rw [hσ, ← this]; ring
    have e3 : (k : ℝ) * (1 / (M - 1)) ≤ M * U + 1 := by
      rw [mul_one_div, div_le_iff₀ (by linarith)]
      rw [e2] at hk2
      nlinarith
    have e4 : l * ((1 + δ) * U) = M * U := by rw [hM]; ring
    rw [e1, e4]; linarith
  · apply tails_pow k hσ0 hb
    have e1 : (k : ℝ) * ((σ - (σ - 2 + l)) / (σ - 2 + l)) = -((k : ℝ) * (l - 2) / (σ - 2 + l)) := by ring
    have e2 : (1 + δ / 2) * (l - 2) = l + 1 := by nlinarith
    have e3 : l * U ≤ (k : ℝ) * (l - 2) / (σ - 2 + l) := by
      rw [le_div_iff₀ hb]
      have h1 : (1 + δ / 2) * σ * U * (l - 2) ≤ k * (l - 2) := mul_le_mul_of_nonneg_right hk1 (by linarith)
      have h2 : (1 + δ / 2) * σ * U * (l - 2) = (l + 1) * σ * U := by rw [← e2]; ring
      have h3 : l * (σ - 2 + l) ≤ (l + 1) * σ := by nlinarith
      have h4 := mul_le_mul_of_nonneg_right h3 (by linarith : 0 ≤ U)
      nlinarith
    rw [e1]; linarith

/-! ## Taylor coefficients of a Laplace transform -/

theorem laplace_pow_integrable (n : ℕ) (b : ℝ) (hb : 0 < b) :
    IntegrableOn (fun u : ℝ => u ^ n * Real.exp (-b * u)) (Ioi 0) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow (s := (n : ℝ)) (p := 1) (b := b)
    (by have := n.cast_nonneg (α := ℝ); linarith) one_pos hb
  refine h.congr_fun (fun u _ => ?_) measurableSet_Ioi
  simp only [Real.rpow_natCast, Real.rpow_one]

theorem laplace_meas (g : ℝ → ℝ) (hg : Measurable g) (k : ℕ) (z : ℂ) :
    AEStronglyMeasurable (fun u : ℝ => (g u : ℂ) * ((-u : ℝ) : ℂ) ^ k * cexp (-z * u))
      (volume.restrict (Ioi (0 : ℝ))) := by
  apply Measurable.aestronglyMeasurable
  fun_prop

theorem laplace_bound (g : ℝ → ℝ) (C : ℝ) (hgC : ∀ u : ℝ, 0 ≤ u → |g u| ≤ C * Real.exp (2 * u)) (k : ℕ) (b : ℝ)
    (z : ℂ) (hz : 2 + b ≤ z.re) (u : ℝ) (hu : 0 < u) :
    ‖(g u : ℂ) * ((-u : ℝ) : ℂ) ^ k * cexp (-z * u)‖ ≤ C * (u ^ k * Real.exp (-b * u)) := by
  have h1 : ‖(g u : ℂ)‖ ≤ C * Real.exp (2 * u) := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact hgC u hu.le
  have h2 : ‖((-u : ℝ) : ℂ) ^ k‖ = u ^ k := by
    rw [norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos hu]
  have h3 : ‖cexp (-z * u)‖ ≤ Real.exp (-(2 + b) * u) := by
    rw [Complex.norm_exp]
    simp only [Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.neg_im, mul_zero,
      sub_zero]
    exact Real.exp_le_exp.mpr (by nlinarith)
  have hC : 0 ≤ C * Real.exp (2 * u) := le_trans (norm_nonneg _) h1
  rw [norm_mul, norm_mul, h2]
  calc ‖(g u : ℂ)‖ * u ^ k * ‖cexp (-z * u)‖
      ≤ C * Real.exp (2 * u) * u ^ k * Real.exp (-(2 + b) * u) :=
        mul_le_mul (mul_le_mul_of_nonneg_right h1 (by positivity)) h3 (norm_nonneg _)
          (mul_nonneg hC (by positivity))
    _ = C * (u ^ k * (Real.exp (2 * u) * Real.exp (-(2 + b) * u))) := by ring
    _ = C * (u ^ k * Real.exp (-b * u)) := by rw [← Real.exp_add]; ring_nf

theorem laplace_hasDerivAt (g : ℝ → ℝ) (hg : Measurable g) (C : ℝ)
    (hgC : ∀ u : ℝ, 0 ≤ u → |g u| ≤ C * Real.exp (2 * u)) (k : ℕ) (s : ℂ) (hs : 2 < s.re) :
    HasDerivAt (fun z : ℂ => ∫ u in Ioi (0 : ℝ), (g u : ℂ) * ((-u : ℝ) : ℂ) ^ k * cexp (-z * u))
      (∫ u in Ioi (0 : ℝ), (g u : ℂ) * ((-u : ℝ) : ℂ) ^ (k + 1) * cexp (-s * u)) s := by
  set δ := (s.re - 2) / 2 with hδ
  have hδpos : 0 < δ := by rw [hδ]; linarith
  have hre : ∀ z ∈ Metric.ball s δ, 2 + δ ≤ z.re := by
    intro z hz
    rw [Metric.mem_ball, dist_eq_norm] at hz
    have h1 := Complex.abs_re_le_norm (z - s)
    rw [Complex.sub_re] at h1
    have h2 := (abs_le.mp (h1.trans hz.le)).1
    linarith
  have hint : Integrable (fun u : ℝ => (g u : ℂ) * ((-u : ℝ) : ℂ) ^ k * cexp (-s * u))
      (volume.restrict (Ioi 0)) := by
    refine Integrable.mono' (Integrable.const_mul (laplace_pow_integrable k δ hδpos) C)
      (laplace_meas g hg k s) ?_
    refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun u hu => ?_)
    exact laplace_bound g C hgC k δ s (hre s (Metric.mem_ball_self hδpos)) u hu
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun z u => (g u : ℂ) * ((-u : ℝ) : ℂ) ^ k * cexp (-z * u))
    (F' := fun z u => (g u : ℂ) * ((-u : ℝ) : ℂ) ^ (k + 1) * cexp (-z * u))
    (Metric.ball_mem_nhds s hδpos)
    (Eventually.of_forall fun z => laplace_meas g hg k z) hint
    (laplace_meas g hg (k + 1) s) ?_
    (Integrable.const_mul (laplace_pow_integrable (k + 1) δ hδpos) C) ?_).2
  · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun u hu z hz => ?_)
    exact laplace_bound g C hgC (k + 1) δ z (hre z hz) u hu
  · refine Eventually.of_forall fun u z _ => ?_
    have h1 : HasDerivAt (fun w : ℂ => -w * (u : ℂ)) (-(u : ℂ)) z := by
      simpa using (hasDerivAt_id' z).neg.mul_const (u : ℂ)
    have h2 := h1.cexp.const_mul ((g u : ℂ) * ((-u : ℝ) : ℂ) ^ k)
    refine h2.congr_deriv ?_
    push_cast
    ring

/-- The `k`-th derivative of a Laplace transform is the transform of `(−u)^k g(u)` on `Re s > 2`. -/
theorem iteratedDeriv_laplace (g : ℝ → ℝ) (hg : Measurable g) (C : ℝ)
    (hgC : ∀ u : ℝ, 0 ≤ u → |g u| ≤ C * Real.exp (2 * u)) (k : ℕ) (s : ℂ) (hs : 2 < s.re) :
    iteratedDeriv k (fun z : ℂ => ∫ u in Ioi (0 : ℝ), (g u : ℂ) * cexp (-z * u)) s =
      ∫ u in Ioi (0 : ℝ), (g u : ℂ) * ((-u : ℝ) : ℂ) ^ k * cexp (-s * u) := by
  have hopen : IsOpen {z : ℂ | 2 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have key : ∀ j : ℕ, ∀ z : ℂ, 2 < z.re →
      iteratedDeriv j (fun z : ℂ => ∫ u in Ioi (0 : ℝ), (g u : ℂ) * cexp (-z * u)) z =
        ∫ u in Ioi (0 : ℝ), (g u : ℂ) * ((-u : ℝ) : ℂ) ^ j * cexp (-z * u) := by
    intro j
    induction j with
    | zero => intro z _; simp
    | succ j ih =>
      intro z hz
      rw [iteratedDeriv_succ]
      have hev : iteratedDeriv j (fun z : ℂ => ∫ u in Ioi (0 : ℝ), (g u : ℂ) * cexp (-z * u))
          =ᶠ[𝓝 z] fun w : ℂ => ∫ u in Ioi (0 : ℝ), (g u : ℂ) * ((-u : ℝ) : ℂ) ^ j * cexp (-w * u) :=
        Filter.eventually_of_mem (hopen.mem_nhds hz) fun w hw => ih w hw
      rw [hev.deriv_eq]
      exact (laplace_hasDerivAt g hg C hgC j z hz).deriv
  exact key k s hs

/-- `(−1)^k Φ^{(k)}(s)/k! = ∫₀^∞ g(u) u^k e^{−su}/k! du` on `Re s > 2`. -/
theorem coeff_eq {g : ℝ → ℝ} {Φ : ℂ → ℂ} {Z : Set ℂ} (hP : PoleData g Φ Z) (k : ℕ) {s : ℂ} (hs : 2 < s.re) :
    (-1) ^ k * iteratedDeriv k Φ s / (k.factorial : ℂ) =
      ∫ u in Ioi (0 : ℝ), (g u : ℂ) * (u : ℂ) ^ k * cexp (-s * u) / (k.factorial : ℂ) := by
  obtain ⟨C, hC⟩ := hP.growth
  have hev : Φ =ᶠ[𝓝 s] (fun z => ∫ u in Ioi (0 : ℝ), (g u : ℂ) * cexp (-z * u)) := by
    have hopen : IsOpen {z : ℂ | 2 < z.re} := isOpen_lt continuous_const Complex.continuous_re
    filter_upwards [hopen.mem_nhds hs] with z hz
    exact hP.laplace z hz
  rw [hev.iteratedDeriv_eq k, iteratedDeriv_laplace g hP.meas C hC k s hs, ← integral_const_mul, ← integral_div]
  congr 1
  funext u
  push_cast
  have e : ((-1 : ℂ)) ^ k * (-(u : ℂ)) ^ k = (u : ℂ) ^ k := by rw [← mul_pow]; ring
  calc (-1 : ℂ) ^ k * ((g u : ℂ) * (-(u : ℂ)) ^ k * cexp (-s * u)) / (k.factorial : ℂ)
      = (g u : ℂ) * ((-1 : ℂ) ^ k * (-(u : ℂ)) ^ k) * cexp (-s * u) / (k.factorial : ℂ) := by ring
    _ = (g u : ℂ) * (u : ℂ) ^ k * cexp (-s * u) / (k.factorial : ℂ) := by rw [e]

/-! ## Cauchy's estimate and the coefficients near a simple pole -/

/-- Cauchy: on a disc of radius `r` the Taylor coefficients at the centre are `O(r'^{−k})` for `r' < r`. -/
theorem cauchy_coeff {Φ : ℂ → ℂ} {z : ℂ} {r r' : ℝ} (hd : DifferentiableOn ℂ Φ (Metric.ball z r))
    (h0 : 0 < r') (h1 : r' < r) :
    ∃ M : ℝ, ∀ k : ℕ, ‖iteratedDeriv k Φ z / (k.factorial : ℂ)‖ ≤ M / r' ^ k := by
  set R : NNReal := ⟨r', h0.le⟩ with hRdef
  have hR : (R : ℝ) = r' := rfl
  refine ⟨(2 * Real.pi)⁻¹ * ∫ θ in (0:ℝ)..2 * Real.pi, ‖Φ (circleMap z r' θ)‖, fun k => ?_⟩
  have hsub : Metric.closedBall z (R : ℝ) ⊆ Metric.ball z r := by rw [hR]; exact Metric.closedBall_subset_ball h1
  have hRpos : (0 : NNReal) < R := by show (0 : ℝ) < (R : ℝ); rw [hR]; exact h0
  have hp := (hd.mono hsub).hasFPowerSeriesOnBall hRpos
  have key := hp.factorial_smul (1 : ℂ) k
  have hderiv : iteratedDeriv k Φ z / (k.factorial : ℂ) = cauchyPowerSeries Φ z (R : ℝ) k (fun _ => 1) := by
    rw [iteratedDeriv_eq_iteratedFDeriv, ← key, nsmul_eq_mul]
    have hk : (k.factorial : ℂ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
    field_simp
  rw [hderiv]
  calc ‖cauchyPowerSeries Φ z (R : ℝ) k (fun _ => 1)‖
      ≤ ‖cauchyPowerSeries Φ z (R : ℝ) k‖ * ∏ _i : Fin k, ‖(1 : ℂ)‖ := ContinuousMultilinearMap.le_opNorm _ _
    _ = ‖cauchyPowerSeries Φ z (R : ℝ) k‖ := by simp
    _ ≤ ((2 * Real.pi)⁻¹ * ∫ θ in (0:ℝ)..2 * Real.pi, ‖Φ (circleMap z (R : ℝ) θ)‖) * |(R : ℝ)|⁻¹ ^ k :=
        norm_cauchyPowerSeries_le _ _ _ _
    _ = _ := by rw [hR, abs_of_pos h0, inv_pow, div_eq_mul_inv]

theorem iteratedDeriv_simple_pole (c ρ z : ℂ) (k : ℕ) :
    iteratedDeriv k (fun s : ℂ => c * (s - ρ)⁻¹) z = c * ((-1) ^ k * (k.factorial : ℂ) * ((z - ρ) ^ (k + 1))⁻¹) := by
  rw [iteratedDeriv_const_mul_field]
  congr 1
  have e := congrFun (iteratedDeriv_comp_sub_const k (fun t : ℂ => t⁻¹) ρ) z
  rw [e, iteratedDeriv_eq_iterate, show (fun t : ℂ => t⁻¹) = Inv.inv from rfl, iter_deriv_inv,
    show (-1 - k : ℤ) = -((k + 1 : ℕ) : ℤ) by push_cast; ring, zpow_neg, zpow_natCast]

/-- Near a simple pole `ρ` (residue `c`) in a disc about `z` with no other singularity, the `k`-th coefficient at `z` is
`c/(z − ρ)^{k+1} + O(r'^{−k})`. -/
theorem pole_coeff {Φ : ℂ → ℂ} {z ρ c : ℂ} {r r' : ℝ} (hne : ρ ≠ z)
    (hd : DifferentiableOn ℂ Φ (Metric.ball z r \ {ρ}))
    (hp : ∃ h : ℂ → ℂ, AnalyticAt ℂ h ρ ∧ ∀ᶠ s in 𝓝[≠] ρ, Φ s = c / (s - ρ) + h s)
    (h0 : 0 < r') (h1 : r' < r) :
    ∃ M : ℝ, ∀ k : ℕ, ‖(-1) ^ k * iteratedDeriv k Φ z / (k.factorial : ℂ) - c / (z - ρ) ^ (k + 1)‖ ≤ M / r' ^ k := by
  obtain ⟨hfun, han, hev⟩ := hp
  have hopen : IsOpen (Metric.ball z r \ {ρ}) := Metric.isOpen_ball.sdiff isClosed_singleton
  set G : ℂ → ℂ := fun s => if s = ρ then hfun ρ else Φ s - c / (s - ρ) with hG
  have hGeq : G =ᶠ[𝓝 ρ] hfun := by
    rw [eventually_nhdsWithin_iff] at hev
    filter_upwards [hev] with s hs
    by_cases hsρ : s = ρ
    · rw [hsρ]; simp [G]
    · simp only [G, if_neg hsρ]
      rw [hs (Set.mem_compl_singleton_iff.mpr hsρ)]
      ring
  have hGd : DifferentiableOn ℂ G (Metric.ball z r) := by
    intro s hs
    by_cases hsρ : s = ρ
    · rw [hsρ]
      exact ((hGeq.differentiableAt_iff).mpr han.differentiableAt).differentiableWithinAt
    · have hmem : s ∈ Metric.ball z r \ {ρ} := ⟨hs, hsρ⟩
      have hΦ : DifferentiableAt ℂ Φ s := (hd s hmem).differentiableAt (hopen.mem_nhds hmem)
      have hloc : G =ᶠ[𝓝 s] fun t => Φ t - c / (t - ρ) := by
        filter_upwards [hopen.mem_nhds hmem] with t ht
        have htρ : t ≠ ρ := ht.2
        simp only [G, if_neg htρ]
      have hd' : DifferentiableAt ℂ (fun t => Φ t - c / (t - ρ)) s :=
        hΦ.sub ((differentiableAt_const c).div (differentiableAt_id.sub (differentiableAt_const ρ))
          (sub_ne_zero.mpr hsρ))
      exact ((hloc.differentiableAt_iff).mpr hd').differentiableWithinAt
  obtain ⟨M, hM⟩ := cauchy_coeff hGd h0 h1
  refine ⟨M, fun k => ?_⟩
  have hzρ : z ≠ ρ := Ne.symm hne
  have hr : 0 < r := lt_trans h0 h1
  have hmemz : z ∈ Metric.ball z r \ {ρ} := ⟨Metric.mem_ball_self hr, hzρ⟩
  have hloc : Φ =ᶠ[𝓝 z] G + fun s => c * (s - ρ)⁻¹ := by
    filter_upwards [hopen.mem_nhds hmemz] with t ht
    have htρ : t ≠ ρ := ht.2
    simp only [Pi.add_apply, G, if_neg htρ, div_eq_mul_inv]
    ring
  have hGc : ContDiffAt ℂ k G z :=
    (hGd.contDiffOn Metric.isOpen_ball).contDiffAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr))
  have hPc : ContDiffAt ℂ k (fun s => c * (s - ρ)⁻¹) z := by
    have hs : ContDiffAt ℂ k (fun s : ℂ => s - ρ) z := contDiffAt_id.sub contDiffAt_const
    exact contDiffAt_const.mul (hs.inv (sub_ne_zero.mpr hzρ))
  rw [hloc.iteratedDeriv_eq, iteratedDeriv_add hGc hPc, iteratedDeriv_simple_pole]
  have hfac : (k.factorial : ℂ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
  have hpow : ((-1 : ℂ)) ^ k * (-1) ^ k = 1 := by rw [← mul_pow]; norm_num
  set iG := iteratedDeriv k G z
  set X := (z - ρ) ^ (k + 1)
  have e : (-1) ^ k * (iG + c * ((-1) ^ k * (k.factorial : ℂ) * X⁻¹)) / (k.factorial : ℂ) - c / X
      = (-1) ^ k * (iG / k.factorial) := by
    calc _ = (-1) ^ k * (iG / k.factorial) + ((-1) ^ k * (-1) ^ k) * c *
          ((k.factorial : ℂ) / k.factorial) * X⁻¹ - c / X := by ring
      _ = _ := by rw [hpow, div_self hfac, div_eq_mul_inv c]; ring
  rw [e, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  exact hM k

/-- The transform is bounded on `Re s ≥ σ > 2`, so every pole has `Re ρ ≤ 2`. -/
theorem pole_re_le_two {g : ℝ → ℝ} {Φ : ℂ → ℂ} {Z : Set ℂ} (hP : PoleData g Φ Z) : ∀ ρ ∈ Z, ρ.re ≤ 2 := by
  intro ρ hρ
  by_contra hlt
  have hlt : 2 < ρ.re := not_le.mp hlt
  obtain ⟨C, hC⟩ := hP.growth
  set σ : ℝ := (2 + ρ.re) / 2 with hσdef
  have hσ : 2 < σ := by rw [hσdef]; linarith
  have hM : ∀ s : ℂ, σ ≤ s.re → ‖Φ s‖ ≤ ∫ u in Ioi (0 : ℝ), C * Real.exp (-(σ - 2) * u) := by
    intro s hs
    rw [hP.laplace s (lt_of_lt_of_le hσ hs)]
    refine norm_integral_le_of_norm_le ((exp_neg_integrableOn_Ioi 0 (sub_pos.mpr hσ)).const_mul C) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu0 : 0 ≤ u := le_of_lt hu
    have h1 := hC u hu0
    have hre : (-s * (u : ℂ)).re = -s.re * u := by simp
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp, hre]
    have h2 : Real.exp (-s.re * u) ≤ Real.exp (-σ * u) := Real.exp_le_exp.mpr (by nlinarith)
    calc |g u| * Real.exp (-s.re * u) ≤ (C * Real.exp (2 * u)) * Real.exp (-σ * u) :=
          mul_le_mul h1 h2 (Real.exp_pos _).le ((abs_nonneg _).trans h1)
      _ = C * Real.exp (-(σ - 2) * u) := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  set M := ∫ u in Ioi (0 : ℝ), C * Real.exp (-(σ - 2) * u)
  obtain ⟨c, hc, -, h, hh, hev⟩ := hP.pole ρ hρ
  have h0 : Tendsto (fun s : ℂ => s - ρ) (𝓝[≠] ρ) (𝓝 0) := by
    have : Tendsto (fun s : ℂ => s - ρ) (𝓝 ρ) (𝓝 (ρ - ρ)) := tendsto_id.sub_const ρ
    rw [sub_self] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hb : ∀ᶠ s in 𝓝[≠] ρ, ‖Φ s‖ ≤ M := by
    have : ∀ᶠ s in 𝓝 ρ, σ < s.re :=
      Complex.continuous_re.continuousAt.eventually (lt_mem_nhds (by rw [hσdef]; linarith))
    filter_upwards [this.filter_mono nhdsWithin_le_nhds] with s hs using hM s hs.le
  have h1 : Tendsto (fun s : ℂ => (s - ρ) * Φ s) (𝓝[≠] ρ) (𝓝 0) :=
    NormedField.tendsto_zero_smul_of_tendsto_zero_of_bounded h0 ⟨M, eventually_map.mpr hb⟩
  have h2 : Tendsto (fun s : ℂ => c + (s - ρ) * h s) (𝓝[≠] ρ) (𝓝 (c + 0 * h ρ)) :=
    (h0.mul (hh.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)).const_add c
  have h3 : (fun s : ℂ => (s - ρ) * Φ s) =ᶠ[𝓝[≠] ρ] fun s : ℂ => c + (s - ρ) * h s := by
    filter_upwards [hev, self_mem_nhdsWithin] with s hs hne
    have : s - ρ ≠ 0 := sub_ne_zero.mpr hne
    rw [hs]; field_simp
  have := tendsto_nhds_unique (h1.congr' h3) h2
  apply hc
  simpa using this.symm

/-! ## Where the poles are -/

theorem finite_inter_closedBall {Z : Set ℂ} (hiso : ∀ z : ℂ, 0 < z.re → ∀ᶠ w in 𝓝[≠] z, w ∉ Z) {z : ℂ} {r : ℝ}
    (hr : r < z.re) : (Z ∩ Metric.closedBall z r).Finite := by
  have hK : IsCompact (Metric.closedBall z r) := isCompact_closedBall z r
  have hpos : ∀ w ∈ Metric.closedBall z r, 0 < w.re := by
    intro w hw
    have h1 : ‖w - z‖ ≤ r := by simpa [dist_eq_norm] using hw
    have h2 : |(w - z).re| ≤ ‖w - z‖ := Complex.abs_re_le_norm _
    have h3 := (abs_le.mp (h2.trans h1)).1
    simp only [Complex.sub_re] at h3
    linarith
  obtain ⟨t, -, ht⟩ := hK.elim_nhds_subcover (fun w => {v | v ∈ ({w}ᶜ : Set ℂ) → v ∉ Z})
    (fun w hw => eventually_nhdsWithin_iff.mp (hiso w (hpos w hw)))
  refine t.finite_toSet.subset ?_
  rintro v ⟨hvZ, hvK⟩
  obtain ⟨w, hw, hvw⟩ := Set.mem_iUnion₂.mp (ht hvK)
  by_cases h : v = w
  · rw [h]; exact hw
  · exact absurd hvZ (hvw h)

theorem eq_of_equidistant {σ γ : ℝ} {a b : ℂ} (ha : a.re < σ) (hb : b.re < σ)
    (h : ‖(σ : ℂ) + γ * I - a‖ = ‖(σ : ℂ) + γ * I - b‖)
    (hγ : γ ≠ ((σ - a.re) ^ 2 + a.im ^ 2 - (σ - b.re) ^ 2 - b.im ^ 2) / (2 * (a.im - b.im))) : a = b := by
  have h2 : ‖(σ : ℂ) + γ * I - a‖ ^ 2 = ‖(σ : ℂ) + γ * I - b‖ ^ 2 := by rw [h]
  rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply] at h2
  simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.ofReal_im, Complex.sub_im, Complex.add_im, Complex.mul_im] at h2
  have him : a.im = b.im := by
    by_contra hne
    apply hγ
    have hne' : 2 * (a.im - b.im) ≠ 0 := by
      have := sub_ne_zero.mpr hne
      positivity
    rw [eq_div_iff hne']
    linear_combination -h2
  have hsq : (b.re - a.re) * ((σ - a.re) + (σ - b.re)) = 0 := by
    rw [him] at h2
    linear_combination h2
  rcases mul_eq_zero.mp hsq with h3 | h3
  · exact Complex.ext (by linarith) him
  · exfalso; linarith

/-- If a pole `ρ₁` has `σ − Re ρ₁ < D`, some point `σ + iγ` has a unique nearest pole `ρ`, isolated in a disc of radius
`r ≤ D` about `σ + iγ`. -/
theorem nearest_pole {Z : Set ℂ} (hiso : ∀ z : ℂ, 0 < z.re → ∀ᶠ w in 𝓝[≠] z, w ∉ Z) {σ D : ℝ}
    (hle : ∀ ρ ∈ Z, ρ.re < σ) (hD : D < σ) {ρ₁ : ℂ} (h₁ : ρ₁ ∈ Z) (hρ₁ : σ - ρ₁.re < D) :
    ∃ γ : ℝ, ∃ ρ ∈ Z, ∃ r : ℝ, ‖(σ : ℂ) + γ * I - ρ‖ < r ∧ r ≤ D ∧
      ∀ w ∈ Z, w ∈ Metric.ball ((σ : ℂ) + γ * I) r → w = ρ := by
  obtain ⟨ε, hε0, hε1, hε2⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ (D - (σ - ρ₁.re)) / 2 ∧ ε ≤ (σ - D) / 2 := by
    refine ⟨min (D - (σ - ρ₁.re)) (σ - D) / 2, ?_, ?_, ?_⟩
    · have := lt_min (show 0 < D - (σ - ρ₁.re) by linarith) (show 0 < σ - D by linarith)
      linarith
    · have := min_le_left (D - (σ - ρ₁.re)) (σ - D)
      linarith
    · have := min_le_right (D - (σ - ρ₁.re)) (σ - D)
      linarith
  obtain ⟨c₀, hc₀⟩ : ∃ c₀ : ℂ, c₀ = (σ : ℂ) + ρ₁.im * I := ⟨_, rfl⟩
  have hc₀re : c₀.re = σ := by rw [hc₀]; simp
  have hF : (Z ∩ Metric.closedBall c₀ (D + ε)).Finite := finite_inter_closedBall hiso (by rw [hc₀re]; linarith)
  set F := Z ∩ Metric.closedBall c₀ (D + ε) with hFdef
  set B : Set ℝ := (fun p : ℂ × ℂ =>
      ((σ - p.1.re) ^ 2 + p.1.im ^ 2 - (σ - p.2.re) ^ 2 - p.2.im ^ 2) / (2 * (p.1.im - p.2.im))) '' (F ×ˢ F)
    with hB
  have hBfin : B.Finite := (hF.prod hF).image _
  obtain ⟨γ, hγI, hγB⟩ := ((Set.Ioo_infinite (show ρ₁.im - ε < ρ₁.im + ε by linarith)).sdiff hBfin).nonempty
  set c : ℂ := (σ : ℂ) + γ * I with hc
  have hγε : |γ - ρ₁.im| < ε := abs_sub_lt_iff.mpr ⟨by linarith [hγI.2], by linarith [hγI.1]⟩
  have hcc₀ : ‖c - c₀‖ = |γ - ρ₁.im| := by
    have e : c - c₀ = ((γ - ρ₁.im : ℝ) : ℂ) * I := by rw [hc, hc₀]; push_cast; ring
    rw [e, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  have hc₀ρ₁ : ‖c₀ - ρ₁‖ = σ - ρ₁.re := by
    have e : c₀ - ρ₁ = ((σ - ρ₁.re : ℝ) : ℂ) := by apply Complex.ext <;> simp [hc₀]
    rw [e, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (sub_pos.mpr (hle ρ₁ h₁))]
  have hρ₁F : ρ₁ ∈ F := by
    refine ⟨h₁, ?_⟩
    rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev, hc₀ρ₁]
    linarith
  obtain ⟨ρ, hρF, hmin⟩ := Set.exists_min_image F (fun w => ‖c - w‖) hF ⟨ρ₁, hρ₁F⟩
  have hρ₁c : ‖c - ρ₁‖ < D := by
    have := norm_add_le (c - c₀) (c₀ - ρ₁)
    rw [sub_add_sub_cancel, hcc₀, hc₀ρ₁] at this
    linarith
  have hm : ‖c - ρ‖ ≤ ‖c - ρ₁‖ := hmin ρ₁ hρ₁F
  have hT : ∀ w ∈ F \ {ρ}, ‖c - ρ‖ < ‖c - w‖ := by
    intro w hw
    rcases lt_or_eq_of_le (hmin w hw.1) with h | h
    · exact h
    · exfalso
      exact hw.2 (eq_of_equidistant (hle w hw.1.1) (hle ρ hρF.1) h.symm
        (fun hb => hγB ⟨(w, ρ), ⟨hw.1, hρF⟩, hb.symm⟩))
  obtain ⟨r, hr, hrT⟩ : ∃ r, ‖c - ρ‖ < r ∧ ∀ t ∈ F \ {ρ}, r ≤ ‖c - t‖ := by
    rcases (F \ {ρ}).eq_empty_or_nonempty with hTe | hTne
    · refine ⟨‖c - ρ‖ + 1, by linarith, fun t ht => ?_⟩
      rw [hTe] at ht
      exact absurd ht (Set.notMem_empty t)
    · obtain ⟨t₀, ht₀, htmin⟩ := Set.exists_min_image (F \ {ρ}) (fun w => ‖c - w‖)
        (hF.subset Set.sdiff_subset) hTne
      exact ⟨‖c - t₀‖, hT t₀ ht₀, htmin⟩
  refine ⟨γ, ρ, hρF.1, min r D, lt_min hr (by linarith), min_le_right _ _, ?_⟩
  intro w hw hb
  rw [Metric.mem_ball, dist_eq_norm, norm_sub_rev] at hb
  have hwF : w ∈ F := by
    refine ⟨hw, ?_⟩
    rw [Metric.mem_closedBall, dist_eq_norm]
    have := norm_add_le (w - c) (c - c₀)
    rw [sub_add_sub_cancel, norm_sub_rev w c, hcc₀] at this
    linarith [min_le_right r D]
  by_contra hne
  have h3 := hrT w ⟨hwF, hne⟩
  linarith [min_le_left r D]

theorem eq_ofReal_of_dist_le {w : ℂ} {σ D : ℝ} (h1 : dist w (σ : ℂ) ≤ D) (h2 : D ≤ σ - w.re) :
    w = ((σ - D : ℝ) : ℂ) := by
  have hD0 : 0 ≤ D := dist_nonneg.trans h1
  rw [Complex.dist_eq_re_im, Complex.ofReal_re, Complex.ofReal_im] at h1
  have hq : (w.re - σ) ^ 2 + (w.im - 0) ^ 2 ≤ D ^ 2 := by
    have hs := Real.sq_sqrt (by positivity : (0:ℝ) ≤ (w.re - σ) ^ 2 + (w.im - 0) ^ 2)
    have h0 := Real.sqrt_nonneg ((w.re - σ) ^ 2 + (w.im - 0) ^ 2)
    nlinarith
  have him : w.im = 0 := by nlinarith [sq_nonneg w.im]
  have hre : w.re = σ - D := by nlinarith [sq_nonneg w.im]
  exact Complex.ext (by rw [Complex.ofReal_re]; exact hre) (by rw [Complex.ofReal_im]; exact him)

/-- Given a pole with `Re ρ₀ > θ`: either a pole-free disc about `σ` of radius `D ≤ σ − θ` with some pole
`σ − Re ρ₁ < D`, or the nearest pole to `σ` is real, `β > θ`, alone in a disc of radius `r > σ − β`. -/
theorem dichotomy {Z : Set ℂ} (hiso : ∀ z : ℂ, 0 < z.re → ∀ᶠ w in 𝓝[≠] z, w ∉ Z) {σ θ : ℝ}
    (hθ : 0 < θ) {ρ₀ : ℂ} (h₀ : ρ₀ ∈ Z) (hρ₀ : θ < ρ₀.re) :
    (∃ D : ℝ, D ≤ σ - θ ∧ (∀ w ∈ Z, w ∉ Metric.ball (σ : ℂ) D) ∧ ∃ ρ₁ ∈ Z, σ - ρ₁.re < D) ∨
    (∃ β : ℝ, (β : ℂ) ∈ Z ∧ θ < β ∧ ∃ r : ℝ, σ - β < r ∧ r ≤ σ - θ ∧
      ∀ w ∈ Z, w ∈ Metric.ball (σ : ℂ) r → w = β) := by
  have hfin : (Z ∩ Metric.closedBall (σ : ℂ) (σ - θ)).Finite :=
    finite_inter_closedBall hiso (by rw [Complex.ofReal_re]; linarith)
  set F := Z ∩ Metric.closedBall (σ : ℂ) (σ - θ) with hFdef
  rcases F.eq_empty_or_nonempty with hF | hF
  · left
    refine ⟨σ - θ, le_rfl, fun w hw hb => ?_, ρ₀, h₀, by linarith⟩
    have hwF : w ∈ F := ⟨hw, Metric.ball_subset_closedBall hb⟩
    rw [hF] at hwF
    exact hwF
  · obtain ⟨ρs, hρsF, hmin⟩ := Set.exists_min_image F (fun w => dist w (σ : ℂ)) hfin hF
    have hdle : dist ρs (σ : ℂ) ≤ σ - θ := Metric.mem_closedBall.mp hρsF.2
    have hball : ∀ w ∈ Z, w ∉ Metric.ball (σ : ℂ) (dist ρs (σ : ℂ)) := by
      intro w hw hb
      rw [Metric.mem_ball] at hb
      have := hmin w ⟨hw, Metric.mem_closedBall.mpr (by linarith)⟩
      linarith
    by_cases hex : ∃ ρ₁ ∈ Z, σ - ρ₁.re < dist ρs (σ : ℂ)
    · left
      exact ⟨dist ρs (σ : ℂ), hdle, hball, hex⟩
    · right
      push Not at hex
      set d := dist ρs (σ : ℂ) with hd
      have hreal : ∀ w ∈ F, dist w (σ : ℂ) = d → w = ((σ - d : ℝ) : ℂ) :=
        fun w hw he => eq_ofReal_of_dist_le (le_of_eq he) (hex w hw.1)
      have hρs := hreal ρs hρsF rfl
      have hdlt : d < σ - θ := by
        rcases lt_or_eq_of_le hdle with h | h
        · exact h
        · exfalso
          have := hex ρ₀ h₀
          linarith
      refine ⟨σ - d, hρs ▸ hρsF.1, by linarith, ?_⟩
      have hT : ∀ t ∈ F \ {((σ - d : ℝ) : ℂ)}, d < dist t (σ : ℂ) := by
        intro t ht
        rcases lt_or_eq_of_le (hmin t ht.1) with h | h
        · exact h
        · exact absurd (hreal t ht.1 h.symm) ht.2
      obtain ⟨r, hr, hrT⟩ : ∃ r, d < r ∧ ∀ t ∈ F \ {((σ - d : ℝ) : ℂ)}, r ≤ dist t (σ : ℂ) := by
        rcases (F \ {((σ - d : ℝ) : ℂ)}).eq_empty_or_nonempty with hTe | hTne
        · refine ⟨d + 1, by linarith, fun t ht => ?_⟩
          rw [hTe] at ht
          exact absurd ht (Set.notMem_empty t)
        · obtain ⟨t₀, ht₀, htmin⟩ := Set.exists_min_image (F \ {((σ - d : ℝ) : ℂ)})
            (fun w => dist w (σ : ℂ)) (hfin.subset Set.sdiff_subset) hTne
          exact ⟨dist t₀ (σ : ℂ), hT t₀ ht₀, htmin⟩
      refine ⟨min r (σ - θ), ?_, min_le_right _ _, ?_⟩
      · rw [sub_sub_cancel]
        exact lt_min hr hdlt
      · intro w hw hb
        rw [Metric.mem_ball] at hb
        have hwF : w ∈ F := ⟨hw, Metric.mem_closedBall.mpr (le_trans hb.le (min_le_right _ _))⟩
        by_contra hne
        have h3 := hrT w ⟨hwF, hne⟩
        have h4 := min_le_left r (σ - θ)
        linarith

/-! ## The windowed step -/

theorem window_ineq_integrable (k : ℕ) {σ : ℝ} (hσ : 2 < σ) :
    IntegrableOn (fun u : ℝ => u ^ k * Real.exp ((2 - σ) * u) / (k.factorial : ℝ)) (Ioi 0) := by
  have ha : 0 < (σ - 2) / 2 := by linarith
  have h1 : IntegrableOn (fun u : ℝ => (1 / ((σ - 2) / 2) ^ k) * Real.exp (-((σ - 2) / 2) * u)) (Ioi 0) :=
    (exp_neg_integrableOn_Ioi 0 ha).const_mul _
  refine Integrable.mono' h1 (by fun_prop) ?_
  refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun u hu => ?_)
  have hu0 : 0 ≤ u := le_of_lt hu
  rw [Real.norm_of_nonneg (by positivity)]
  have h3 : u ^ k * Real.exp ((2 - σ) * u) / (k.factorial : ℝ)
      = (u ^ k * Real.exp (-((σ - 2) / 2) * u) / (k.factorial : ℝ)) * Real.exp (-((σ - 2) / 2) * u) := by
    have : (2 - σ) * u = -((σ - 2) / 2) * u + -((σ - 2) / 2) * u := by ring
    rw [this, Real.exp_add]; ring
  rw [h3]
  exact mul_le_mul_of_nonneg_right (kernel_max k ha hu0) (Real.exp_pos _).le

/-- **The one-sided inequality.** With `g ≤ R` on `[U, V]` and `|g(u)| ≤ C₀ e^{2u}`:
`|a_k(σ + iγ)| + Re a_k(σ) ≤ 2 (σ − θ)^{−k} ∫_U^V R e^{−θu} + 2 C₀ ∫_{off [U,V]} u^k e^{(2−σ)u}/k!`, where `a_k(z)` is the
`k`-th moment `∫ g(u) u^k e^{−zu}/k!`. On the proof path it is where the bound's one side enters: `|g| + g ≤ 2R`. -/
theorem window_ineq {g R : ℝ → ℝ} (hg : Measurable g) {C₀ : ℝ}
    (hC : ∀ u : ℝ, 0 ≤ u → |g u| ≤ C₀ * Real.exp (2 * u)) {σ θ U V : ℝ} (hσ : 2 < σ) (hθ : θ < σ) (hU : 0 < U)
    (hR : IntegrableOn (fun u => R u * Real.exp (-θ * u)) (Icc U V))
    (hR' : ∀ u ∈ Icc U V, 0 ≤ R u ∧ g u ≤ R u) (k : ℕ) (γ : ℝ) :
    ‖∫ u in Ioi (0 : ℝ), (g u : ℂ) * (u : ℂ) ^ k * cexp (-((σ : ℂ) + γ * I) * u) / (k.factorial : ℂ)‖ ≤
      2 * (1 / (σ - θ) ^ k) * (∫ u in Icc U V, R u * Real.exp (-θ * u)) -
        (∫ u in Ioi (0 : ℝ), (g u : ℂ) * (u : ℂ) ^ k * cexp (-(σ : ℂ) * u) / (k.factorial : ℂ)).re +
        2 * C₀ * ∫ u in Ioi (0 : ℝ) \ Icc U V, u ^ k * Real.exp ((2 - σ) * u) / (k.factorial : ℝ) := by
  set w : ℝ → ℝ := fun u => u ^ k * Real.exp (-σ * u) / (k.factorial : ℝ) with hw
  set h : ℝ → ℝ := fun u => u ^ k * Real.exp ((2 - σ) * u) / (k.factorial : ℝ) with hh
  have hhi : IntegrableOn h (Ioi 0) := window_ineq_integrable k hσ
  have hw0 : ∀ u, 0 ≤ u → 0 ≤ w u := fun u hu => by simp only [hw]; positivity
  have hwm : Measurable w := by simp only [hw]; fun_prop
  have hb : ∀ u, 0 ≤ u → |g u| * w u ≤ C₀ * h u := fun u hu => by
    have : C₀ * h u = C₀ * Real.exp (2 * u) * w u := by
      simp only [hw, hh]
      have : (2 - σ) * u = 2 * u + -σ * u := by ring
      rw [this, Real.exp_add]; ring
    rw [this]
    exact mul_le_mul_of_nonneg_right (hC u hu) (hw0 u hu)
  have hI1 : IntegrableOn (fun u => |g u| * w u) (Ioi 0) := by
    refine Integrable.mono' (hhi.const_mul C₀) (hg.abs.mul hwm).aestronglyMeasurable ?_
    refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun u hu => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (hw0 u (le_of_lt hu)))]
    exact hb u (le_of_lt hu)
  have hI2 : IntegrableOn (fun u => g u * w u) (Ioi 0) := by
    refine Integrable.mono' (hhi.const_mul C₀) (hg.mul hwm).aestronglyMeasurable ?_
    refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun u hu => ?_)
    rw [norm_mul, Real.norm_of_nonneg (hw0 u (le_of_lt hu)), Real.norm_eq_abs]
    exact hb u (le_of_lt hu)
  have hL : ‖∫ u in Ioi (0 : ℝ), (g u : ℂ) * (u : ℂ) ^ k * cexp (-((σ : ℂ) + γ * I) * u) / (k.factorial : ℂ)‖
      ≤ ∫ u in Ioi (0 : ℝ), |g u| * w u := by
    refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
    refine setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
    have hu0 : 0 ≤ u := le_of_lt hu
    have hre : (-((σ : ℂ) + γ * I) * u).re = -σ * u := by simp
    simp only [hw, norm_div, norm_mul, norm_pow, Complex.norm_real, Complex.norm_exp, hre, Complex.norm_natCast,
      Real.norm_eq_abs, abs_of_nonneg hu0]
    ring
  have hM : (∫ u in Ioi (0 : ℝ), (g u : ℂ) * (u : ℂ) ^ k * cexp (-(σ : ℂ) * u) / (k.factorial : ℂ)).re
      = ∫ u in Ioi (0 : ℝ), g u * w u := by
    have : (fun u : ℝ => (g u : ℂ) * (u : ℂ) ^ k * cexp (-(σ : ℂ) * u) / (k.factorial : ℂ))
        = fun u : ℝ => ((g u * w u : ℝ) : ℂ) := by
      funext u
      simp only [hw]
      push_cast
      ring
    rw [this, integral_complex_ofReal, Complex.ofReal_re]
  have hI3 : IntegrableOn (fun u => |g u| * w u + g u * w u) (Ioi 0) := hI1.add hI2
  have hsub : Icc U V ⊆ Ioi (0 : ℝ) := fun u hu => lt_of_lt_of_le hU hu.1
  have hsplit := integral_inter_add_sdiff (μ := volume) (s := Ioi (0 : ℝ)) (t := Icc U V) measurableSet_Icc hI3
  rw [inter_eq_right.2 hsub, integral_add hI1 hI2] at hsplit
  have hA : ∫ u in Icc U V, (|g u| * w u + g u * w u)
      ≤ 2 * (1 / (σ - θ) ^ k) * (∫ u in Icc U V, R u * Real.exp (-θ * u)) := by
    rw [← integral_const_mul]
    refine setIntegral_mono_on (hI3.mono_set hsub) (hR.const_mul _) measurableSet_Icc fun u hu => ?_
    have hu0 : 0 ≤ u := le_of_lt (hsub hu)
    obtain ⟨h1, h2⟩ := hR' u hu
    have h3 : |g u| + g u ≤ 2 * R u := by rcases abs_cases (g u) with h | h <;> linarith [h.1]
    have h4 : w u ≤ 1 / (σ - θ) ^ k * Real.exp (-θ * u) := by
      have h5 := kernel_max k (sub_pos.2 hθ) hu0
      have h6 : w u = (u ^ k * Real.exp (-(σ - θ) * u) / (k.factorial : ℝ)) * Real.exp (-θ * u) := by
        simp only [hw]
        have : -σ * u = -(σ - θ) * u + -θ * u := by ring
        rw [this, Real.exp_add]; ring
      rw [h6]
      exact mul_le_mul_of_nonneg_right h5 (Real.exp_pos _).le
    calc |g u| * w u + g u * w u = (|g u| + g u) * w u := by ring
      _ ≤ (2 * R u) * w u := mul_le_mul_of_nonneg_right h3 (hw0 u hu0)
      _ ≤ (2 * R u) * (1 / (σ - θ) ^ k * Real.exp (-θ * u)) := mul_le_mul_of_nonneg_left h4 (by linarith)
      _ = _ := by ring
  have hB : ∫ u in Ioi (0 : ℝ) \ Icc U V, (|g u| * w u + g u * w u)
      ≤ 2 * C₀ * ∫ u in Ioi (0 : ℝ) \ Icc U V, h u := by
    rw [← integral_const_mul]
    refine setIntegral_mono_on (hI3.mono_set sdiff_subset) ((hhi.mono_set sdiff_subset).const_mul _)
      (measurableSet_Ioi.diff measurableSet_Icc) fun u hu => ?_
    have hu0 : 0 ≤ u := le_of_lt hu.1
    have h1 := hb u hu0
    have h2 : g u * w u ≤ |g u| * w u := mul_le_mul_of_nonneg_right (le_abs_self _) (hw0 u hu0)
    linarith
  rw [hM]
  linarith

theorem window_contra {c d e E M C : ℝ} (hc : 0 < c) (hd : 0 < d) (hde : d < e) (heE : e ≤ E)
    (H : ∀ η : ℝ, 0 < η → ∀ U₀ : ℝ, ∃ U : ℝ, U₀ ≤ U ∧ ∃ k : ℕ, U ≤ k ∧
      c / d ^ k ≤ M / e ^ k + C * Real.exp (η * U) / E ^ k) : False := by
  obtain ⟨η, hη, U₀, hU₀⟩ := growth_contra (C := |M| + |C|) hc hd hde
  obtain ⟨U, hU, k, hk, hle⟩ := H η hη (max U₀ 0)
  have h1 := hU₀ U ((le_max_left _ _).trans hU) k hk
  have hU0 : 0 ≤ U := (le_max_right _ _).trans hU
  have he : 0 < e := hd.trans hde
  have hek : 0 < e ^ k := pow_pos he k
  have hexp : 1 ≤ Real.exp (η * U) := Real.one_le_exp (by positivity)
  have h2 : M / e ^ k ≤ |M| * Real.exp (η * U) / e ^ k :=
    div_le_div_of_nonneg_right ((le_abs_self M).trans (le_mul_of_one_le_right (abs_nonneg M) hexp)) hek.le
  have h3 : C * Real.exp (η * U) / E ^ k ≤ |C| * Real.exp (η * U) / e ^ k :=
    div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right (le_abs_self C) (Real.exp_pos _).le) hek
      (pow_le_pow_left₀ he.le heE k)
  have h4 : (|M| + |C|) * Real.exp (η * U) / e ^ k
      = |M| * Real.exp (η * U) / e ^ k + |C| * Real.exp (η * U) / e ^ k := by ring
  linarith

/-- **The key bound.** There are `σ > 2` and `C` such that for every `η > 0` and `U₀` some window `U ≥ U₀` and `k ≥ U`
give `|a_k(σ + iγ)| + Re a_k(σ) ≤ C e^{ηU} (σ − θ)^{−k}` for every `γ`, where `a_k(z) = (−1)^k Φ^{(k)}(z)/k!`. -/
theorem window_key {g : ℝ → ℝ} {Φ : ℂ → ℂ} {Z : Set ℂ} (hP : PoleData g Φ Z) {θ δ : ℝ}
    (hθ : 0 < θ) (hθ1 : θ < 1) (hδ : 0 < δ) (hW : WindowHypU g θ δ) :
    ∃ σ : ℝ, 2 < σ ∧ ∃ C : ℝ, ∀ η : ℝ, 0 < η → ∀ U₀ : ℝ, ∃ U : ℝ, U₀ ≤ U ∧ ∃ k : ℕ, U ≤ k ∧ ∀ γ : ℝ,
      ‖(-1) ^ k * iteratedDeriv k Φ ((σ : ℂ) + γ * I) / (k.factorial : ℂ)‖ +
        ((-1) ^ k * iteratedDeriv k Φ (σ : ℂ) / (k.factorial : ℂ)).re ≤ C * Real.exp (η * U) / (σ - θ) ^ k := by
  obtain ⟨σ, hσ, C, hC⟩ := tails hδ
  obtain ⟨C₀, hC₀⟩ := hP.growth
  have hC₀0 : 0 ≤ C₀ := by
    have := hC₀ 0 le_rfl
    simp only [mul_zero, Real.exp_zero, mul_one] at this
    exact (abs_nonneg _).trans this
  refine ⟨σ, hσ, 2 + 2 * C₀ * |C|, fun η hη U₀ => ?_⟩
  obtain ⟨U, hU, R, hR1, hR2, hR3⟩ := hW η hη (max U₀ 1)
  have hU1 : 1 ≤ U := (le_max_right _ _).trans hU
  obtain ⟨k, hk, hk'⟩ := hC U hU1
  refine ⟨U, (le_max_left _ _).trans hU, k, hk, fun γ => ?_⟩
  have h := window_ineq hP.meas hC₀ hσ (by linarith : θ < σ) (by linarith : 0 < U) hR1 hR2 k γ
  rw [coeff_eq hP k (s := (σ : ℂ) + γ * I) (by simpa using hσ), coeff_eq hP k (s := (σ : ℂ)) (by simpa using hσ)]
  have hst : 0 < σ - θ := by linarith
  have hstk : 0 < (σ - θ) ^ k := pow_pos hst k
  have hexp : 1 ≤ Real.exp (η * U) := Real.one_le_exp (by positivity)
  have h1 : 2 * (1 / (σ - θ) ^ k) * (∫ u in Icc U ((1 + δ) * U), R u * Real.exp (-θ * u))
      ≤ 2 * (1 / (σ - θ) ^ k) * Real.exp (η * U) := mul_le_mul_of_nonneg_left hR3 (by positivity)
  have h2 : C / σ ^ k ≤ |C| * Real.exp (η * U) / (σ - θ) ^ k :=
    div_le_div₀ (by positivity) ((le_abs_self C).trans (le_mul_of_one_le_right (abs_nonneg C) hexp)) hstk
      (pow_le_pow_left₀ hst.le (by linarith) k)
  have h3 := mul_le_mul_of_nonneg_left (hk'.trans h2) (by positivity : 0 ≤ 2 * C₀)
  have h4 : (2 + 2 * C₀ * |C|) * Real.exp (η * U) / (σ - θ) ^ k
      = 2 * (1 / (σ - θ) ^ k) * Real.exp (η * U) + 2 * C₀ * (|C| * Real.exp (η * U) / (σ - θ) ^ k) := by ring
  linarith

theorem re_pos_of_mem_ball {z w : ℂ} {r : ℝ} (hr : r ≤ z.re) (hw : w ∈ Metric.ball z r) : 0 < w.re := by
  have h1 : ‖w - z‖ < r := by simpa [dist_eq_norm] using hw
  have h3 := (abs_lt.mp ((Complex.abs_re_le_norm (w - z)).trans_lt h1)).1
  simp only [Complex.sub_re] at h3
  linarith

/-- **Windowed Landau.** Pole data and the window hypothesis put every pole at `Re ρ ≤ θ`. On the proof path it is the
step that turns the bound on windows into the absence of zeros right of `θ`. -/
theorem re_le_of_window {g : ℝ → ℝ} {Φ : ℂ → ℂ} {Z : Set ℂ} (hP : PoleData g Φ Z) {θ δ : ℝ}
    (hθ : 0 < θ) (hθ1 : θ < 1) (hδ : 0 < δ) (hW : WindowHypU g θ δ) : ∀ ρ ∈ Z, ρ.re ≤ θ := by
  intro ρ₀ h₀
  by_contra hρ₀
  rw [not_le] at hρ₀
  obtain ⟨σ, hσ, C, hkey⟩ := window_key hP hθ hθ1 hδ hW
  have hle : ∀ ρ ∈ Z, ρ.re < σ := fun ρ hρ => (pole_re_le_two hP ρ hρ).trans_lt hσ
  rcases dichotomy hP.iso hθ h₀ hρ₀ with
    ⟨D, hD, hfree, ρ₁, h₁, hρ₁⟩ | ⟨β, hβZ, hβ, r, hr1, hr2, huniq⟩
  · obtain ⟨γ, ρ, hρ, r, hr1, hr2, huniq⟩ := nearest_pole hP.iso hle (by linarith : D < σ) h₁ hρ₁
    obtain ⟨c, hc, -, hp⟩ := hP.pole ρ hρ
    set z : ℂ := (σ : ℂ) + γ * I with hz
    have hzre : z.re = σ := by simp [hz]
    have hne : ρ ≠ z := by
      intro h
      have := hle ρ hρ
      rw [h, hzre] at this
      exact lt_irrefl _ this
    have hd : 0 < ‖z - ρ‖ := norm_pos_iff.2 (sub_ne_zero.2 hne.symm)
    set d := ‖z - ρ‖ with hddef
    have hdiff : DifferentiableOn ℂ Φ (Metric.ball z r \ {ρ}) := by
      refine hP.diff.mono ?_
      rintro w ⟨hw, hw'⟩
      exact ⟨re_pos_of_mem_ball (by rw [hzre]; linarith) hw, fun hZ => hw' (huniq w hZ hw)⟩
    have hdiff' : DifferentiableOn ℂ Φ (Metric.ball (σ : ℂ) D) := by
      refine hP.diff.mono ?_
      intro w hw
      exact ⟨re_pos_of_mem_ball (by rw [Complex.ofReal_re]; linarith) hw, fun hZ => hfree w hZ hw⟩
    obtain ⟨M, hM⟩ := pole_coeff (r' := (d + r) / 2) hne hdiff hp (by linarith) (by linarith)
    obtain ⟨M', hM'⟩ := cauchy_coeff (r' := (d + r) / 2) hdiff' (by linarith) (by linarith)
    refine window_contra (c := ‖c‖ / d) (d := d) (e := (d + r) / 2) (E := σ - θ) (M := M + M') (C := C)
      (div_pos (norm_pos_iff.2 hc) hd) hd (by linarith) (by linarith) fun η hη U₀ => ?_
    obtain ⟨U, hU, k, hk, hb⟩ := hkey η hη U₀
    refine ⟨U, hU, k, hk, ?_⟩
    have h1 := hb γ
    have h2 := hM k
    have h3 := hM' k
    have h4 : ‖c / (z - ρ) ^ (k + 1)‖ = ‖c‖ / d / d ^ k := by rw [norm_div, norm_pow, pow_succ', div_div]
    have h5 : ‖(-1) ^ k * iteratedDeriv k Φ (σ : ℂ) / (k.factorial : ℂ)‖
        = ‖iteratedDeriv k Φ (σ : ℂ) / (k.factorial : ℂ)‖ := by
      rw [mul_div_assoc, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
    have h6 := (abs_le.mp (Complex.abs_re_le_norm ((-1) ^ k * iteratedDeriv k Φ (σ : ℂ) / (k.factorial : ℂ)))).1
    have h7 := norm_sub_norm_le (c / (z - ρ) ^ (k + 1)) ((-1) ^ k * iteratedDeriv k Φ z / (k.factorial : ℂ))
    rw [norm_sub_rev] at h7
    rw [add_div]
    linarith
  · obtain ⟨c, -, hc, hp⟩ := hP.pole β hβZ
    obtain ⟨hc1, hc2⟩ := hc (Complex.ofReal_im β)
    have hd : 0 < σ - β := by
      have := hle β hβZ
      rw [Complex.ofReal_re] at this
      linarith
    have hne : (β : ℂ) ≠ (σ : ℂ) := by
      intro h
      have : β = σ := by exact_mod_cast h
      linarith
    have hdiff : DifferentiableOn ℂ Φ (Metric.ball (σ : ℂ) r \ {(β : ℂ)}) := by
      refine hP.diff.mono ?_
      rintro w ⟨hw, hw'⟩
      exact ⟨re_pos_of_mem_ball (by rw [Complex.ofReal_re]; linarith) hw, fun hZ => hw' (huniq w hZ hw)⟩
    obtain ⟨M, hM⟩ := pole_coeff (r' := (σ - β + r) / 2) hne hdiff hp (by linarith) (by linarith)
    refine window_contra (c := c.re / (σ - β)) (d := σ - β) (e := (σ - β + r) / 2) (E := σ - θ)
      (M := M) (C := C) (div_pos hc1 hd) hd (by linarith) (by linarith) fun η hη U₀ => ?_
    obtain ⟨U, hU, k, hk, hb⟩ := hkey η hη U₀
    refine ⟨U, hU, k, hk, ?_⟩
    have h1 := hb 0
    have h2 := hM k
    have h4 : (c / ((σ : ℂ) - β) ^ (k + 1)).re = c.re / (σ - β) / (σ - β) ^ k := by
      rw [← Complex.ofReal_sub, ← Complex.ofReal_pow, Complex.div_ofReal_re, pow_succ', div_div]
    have h6 := (abs_le.mp (Complex.abs_re_le_norm
      ((-1) ^ k * iteratedDeriv k Φ (σ : ℂ) / (k.factorial : ℂ) - c / ((σ : ℂ) - β) ^ (k + 1)))).1
    rw [Complex.sub_re, h4] at h6
    have h7 := norm_nonneg ((-1) ^ k * iteratedDeriv k Φ ((σ : ℂ) + (0 : ℝ) * I) / (k.factorial : ℂ))
    linarith

/-! ## Windows `[Y, Y^{1+δ}]` in the variable `u = log y` -/

/-- **The window hypothesis from a bound on windows.** If `G(y) ≤ C y^θ` on windows `[Y, Y^{1+δ}]` beyond every point,
`u ↦ G(e^u)` has windows `[U, (1+δ)U]` beyond every point with majorant `|C| e^{θu}`, whose weighted mass `|C| δ U` is at
most `e^{ηU}` once `U` is large. On the proof path it moves the hypothesis of the windowed step to `u = log y`. -/
theorem windowHypU_of_rpow (G : ℝ → ℝ) {θ δ C : ℝ} (hδ : 0 < δ)
    (h : ∀ Y₀ : ℝ, ∃ Y : ℝ, Y₀ ≤ Y ∧ ∀ y ∈ Icc Y (Y ^ (1 + δ)), G y ≤ C * y ^ θ) :
    WindowHypU (fun u => G (Real.exp u)) θ δ := by
  intro η hη U₀
  set K : ℝ := |C| with hK
  have hK0 : 0 ≤ K := abs_nonneg C
  obtain ⟨Y, hY, hb⟩ := h (Real.exp (max U₀ (max 1 (4 * K * δ / η ^ 2))))
  have hYpos : 0 < Y := lt_of_lt_of_le (Real.exp_pos _) hY
  set U := Real.log Y with hUdef
  have hUge : max U₀ (max 1 (4 * K * δ / η ^ 2)) ≤ U := by
    rw [hUdef, Real.le_log_iff_exp_le hYpos]; exact hY
  have hU1 : 1 ≤ U := (le_max_left _ _).trans ((le_max_right _ _).trans hUge)
  have hUK : 4 * K * δ / η ^ 2 ≤ U := (le_max_right _ _).trans ((le_max_right _ _).trans hUge)
  have hconst : ∀ u : ℝ, K * Real.exp (θ * u) * Real.exp (-θ * u) = K := fun u => by
    rw [mul_assoc, ← Real.exp_add, show θ * u + -θ * u = 0 by ring, Real.exp_zero, mul_one]
  refine ⟨U, (le_max_left _ _).trans hUge, fun u => K * Real.exp (θ * u), ?_, ?_, ?_⟩
  · simp only [hconst]
    exact integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
  · intro u hu
    refine ⟨by positivity, ?_⟩
    have hmem : Real.exp u ∈ Icc Y (Y ^ (1 + δ)) := by
      constructor
      · rw [← Real.exp_log hYpos]; exact Real.exp_le_exp.2 hu.1
      · rw [Real.rpow_def_of_pos hYpos, mul_comm]; exact Real.exp_le_exp.2 hu.2
    calc G (Real.exp u) ≤ C * Real.exp u ^ θ := hb _ hmem
      _ = C * Real.exp (θ * u) := by rw [← Real.exp_mul, mul_comm u θ]
      _ ≤ K * Real.exp (θ * u) := mul_le_mul_of_nonneg_right (le_abs_self C) (Real.exp_pos _).le
  · simp only [hconst]
    rw [setIntegral_const, Real.volume_real_Icc_of_le (by nlinarith), smul_eq_mul]
    have hη2 : 0 < η ^ 2 := by positivity
    have hKU : 4 * K * δ ≤ U * η ^ 2 := by rwa [div_le_iff₀ hη2] at hUK
    have h1 : η * U / 2 + 1 ≤ Real.exp (η * U / 2) := Real.add_one_le_exp _
    have h2 : Real.exp (η * U) = Real.exp (η * U / 2) * Real.exp (η * U / 2) := by
      rw [← Real.exp_add]; ring_nf
    have hηU : 0 ≤ η * U / 2 := by positivity
    have h3 : (η * U / 2) * (η * U / 2) ≤ Real.exp (η * U / 2) * Real.exp (η * U / 2) :=
      mul_self_le_mul_self hηU (by linarith)
    rw [h2]
    nlinarith

/-! ## The family sum's pole data -/

theorem analyticAt_dslope {f : ℂ → ℂ} {z : ℂ} (hf : AnalyticAt ℂ f z) : AnalyticAt ℂ (dslope f z) z := by
  obtain ⟨p, hp⟩ := hf
  exact ⟨_, hp.has_fpower_series_dslope_fslope⟩

/-- At a point where an analytic `f` is not locally zero, `f′/f = m/(s − ρ) + h(s)` near `ρ`, `m` the order of the zero,
`h` analytic at `ρ`. -/
theorem logDeriv_local {f : ℂ → ℂ} {ρ : ℂ} (hf : AnalyticAt ℂ f ρ) (hne : ¬ ∀ᶠ s in 𝓝 ρ, f s = 0) :
    ∃ m : ℕ, (m = 0 ↔ f ρ ≠ 0) ∧ ∃ h : ℂ → ℂ, AnalyticAt ℂ h ρ ∧
      ∀ᶠ s in 𝓝[≠] ρ, deriv f s / f s = (m : ℂ) / (s - ρ) + h s := by
  have htop : analyticOrderAt f ρ ≠ ⊤ := fun h => hne (analyticOrderAt_eq_top.mp h)
  obtain ⟨g, hg, hg0, hfg⟩ := hf.analyticOrderAt_ne_top.mp htop
  set m := analyticOrderNatAt f ρ with hm
  refine ⟨m, ?_, fun s => deriv g s / g s, hg.deriv.div hg hg0, ?_⟩
  · rw [← hf.analyticOrderAt_eq_zero, ← Nat.cast_analyticOrderNatAt htop]
    exact Nat.cast_eq_zero.symm
  · have hev : ∀ᶠ s in 𝓝 ρ, (∀ᶠ z in 𝓝 s, f z = (z - ρ) ^ m • g z) ∧ g s ≠ 0 ∧ AnalyticAt ℂ g s :=
      (Filter.Eventually.eventually_nhds hfg).and ((hg.continuousAt.eventually_ne hg0).and hg.eventually_analyticAt)
    filter_upwards [nhdsWithin_le_nhds hev, self_mem_nhdsWithin] with s hs hsne
    obtain ⟨hs1, hs2, hs3⟩ := hs
    have hsρ : s - ρ ≠ 0 := sub_ne_zero.mpr hsne
    have hd : HasDerivAt (fun z => (z - ρ) ^ m * g z) (↑m * (s - ρ) ^ (m - 1) * 1 * g s + (s - ρ) ^ m * deriv g s) s :=
      (((hasDerivAt_id' s).sub_const ρ).pow m).mul hs3.differentiableAt.hasDerivAt
    have e1 : deriv f s = deriv (fun z => (z - ρ) ^ m * g z) s := by
      apply Filter.EventuallyEq.deriv_eq
      filter_upwards [hs1] with z hz
      rw [hz, smul_eq_mul]
    have e2 : f s = (s - ρ) ^ m * g s := by simpa only [smul_eq_mul] using hs1.self_of_nhds
    rw [e1, hd.deriv, e2]
    rcases Nat.eq_zero_or_pos m with h0 | hpos
    · rw [h0]; simp
    · obtain ⟨k, hk⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
      rw [hk, Nat.add_sub_cancel, pow_succ]
      field_simp

/-- `∫₀^∞ G(e^u) e^{−su} du = ∫₁^∞ G(y) y^{−s−1} dy`. -/
theorem integral_exp_change (G : ℝ → ℂ) (s : ℂ) :
    ∫ u in Ioi (0 : ℝ), G (Real.exp u) * cexp (-s * u) = ∫ y in Ioi (1 : ℝ), G y * (y : ℂ) ^ (-s - 1) := by
  have himg : Real.exp '' Ioi 0 = Ioi 1 := by
    ext y
    constructor
    · rintro ⟨u, hu, rfl⟩
      show (1:ℝ) < Real.exp u
      rw [← Real.exp_zero]
      exact Real.exp_lt_exp.2 hu
    · intro hy
      have hy1 : (1:ℝ) < y := hy
      exact ⟨Real.log y, Real.log_pos hy1, Real.exp_log (by linarith)⟩
  rw [← himg, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
    (fun u _ => (Real.hasDerivAt_exp u).hasDerivWithinAt) Real.exp_injective.injOn]
  refine setIntegral_congr_fun measurableSet_Ioi (fun u _ => ?_)
  rw [abs_of_pos (Real.exp_pos u), Complex.real_smul,
    Complex.cpow_def_of_ne_zero (by exact_mod_cast (Real.exp_pos u).ne'),
    ← Complex.ofReal_log (Real.exp_pos u).le, Real.log_exp, Complex.ofReal_exp, mul_left_comm, ← Complex.exp_add]
  congr 2
  ring

section Family

open RH.FamilyDoor RH.Collab.Mellin DirichletCharacter
open scoped ArithmeticFunction

variable {ι : Type*} [Fintype ι] {N : ι → ℕ} [∀ i, NeZero (N i)] {χ : (i : ι) → DirichletCharacter ℂ (N i)}

variable (χ) in
/-- The zeros of `Zfam = zetaReg^{a₀} Πᵢ (L(χᵢ) L(χᵢ⁻¹))^{aᵢ}` on `Re s > 0`. -/
def zfamZeros (a0 : ℕ) (a : ι → ℕ) : Set ℂ := {ρ | 0 < ρ.re ∧ Zfam χ a0 a ρ = 0}

variable (χ) in
/-- `R(s)/(s Z(s))`, `Z = Zfam`, `R = (−Z′ + (A s − a₀) Z)/(s − 1)`: the Laplace transform of `u ↦ Gm(e^u)`. -/
def famPhi (a0 : ℕ) (a : ι → ℕ) (s : ℂ) : ℂ :=
  RZ (Zfam χ a0 a) (a0 : ℝ) (Afam χ a0 a) s / (s * Zfam χ a0 a s)

variable (a0 : ℕ) (a : ι → ℕ)

omit [∀ i, NeZero (N i)] in
theorem measurable_SC (c : ℕ → ℝ) : Measurable (SC c) := by
  have h : Measurable fun p : ℝ × ℕ => ∑ k ∈ Finset.Icc 1 p.2, (Λ k : ℝ) * c k * (p.1 / k - 1) :=
    measurable_from_prod_countable_left fun n => by
      show Measurable fun x : ℝ => ∑ k ∈ Finset.Icc 1 n, (Λ k : ℝ) * c k * (x / k - 1)
      exact Finset.measurable_sum _ fun k _ => by fun_prop
  exact h.comp (measurable_id.prodMk Nat.measurable_floor)

theorem measurable_Gm : Measurable (Gm χ a0 a) := by
  rw [show Gm χ a0 a = fun x => SC (cfam χ a0 a) x - a0 * x * Real.log x + Afam χ a0 a * x from
    funext (Gm_eq χ a0 a)]
  exact ((measurable_SC _).sub (by fun_prop)).add (by fun_prop)

theorem Gm_eq_GintC {x : ℝ} (hx : 1 ≤ x) : Gm χ a0 a x = GintC (cfam χ a0 a) a0 (Afam χ a0 a) x := by
  rw [Gm_eq, SC_eq_GintC (abs_cfam_le χ a0 a) _ _ hx]

theorem FZ_one (hχ : ∀ i, χ i ≠ 1) : FZ (Zfam χ a0 a) (a0 : ℝ) (Afam χ a0 a) 1 = 0 := by
  unfold FZ; rw [mul_one]; exact Zfam_one a0 a hχ

theorem zfam_ne_zero_of_one_le_re (hχ : ∀ i, χ i ≠ 1) {s : ℂ} (hs : 1 ≤ s.re) : Zfam χ a0 a s ≠ 0 :=
  Zfam_ne_zero a0 a (zetaReg_ne_zero_of_one_le_re hs) (fun i => LFunction_ne_zero_of_one_le_re _ (Or.inl (hχ i)) hs)
    (fun i => LFunction_ne_zero_of_one_le_re _ (Or.inl (inv_ne_one.2 (hχ i))) hs)

theorem zfam_not_eventually_zero (hχ : ∀ i, χ i ≠ 1) (z : ℂ) : ¬ ∀ᶠ w in 𝓝 z, Zfam χ a0 a w = 0 := by
  intro hz
  have hon : AnalyticOnNhd ℂ (Zfam χ a0 a) univ := fun w _ => (differentiable_Zfam a0 a hχ).analyticAt w
  have h := hon.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ (mem_univ z) hz
  exact zfam_ne_zero_of_one_le_re a0 a hχ (s := 1) (by simp) (h (mem_univ 1))

theorem famPhi_eq_tailMellin (hχ : ∀ i, χ i ≠ 1) {s : ℂ} (hs : 2 < s.re) :
    famPhi χ a0 a s = DesertTargetAudit.V305.tailMellin (rC (cfam χ a0 a) a0 (Afam χ a0 a)) s := by
  have hrel := rel_rC (abs_cfam_le χ a0 a) (Zfam χ a0 a) (a0 : ℝ) (Afam χ a0 a) (fun _ hs => Zfam_rel a0 a hχ hs)
    (FZ_one a0 a hχ) hs
  have hZ := (Zfam_rel a0 a hχ hs).1
  have hs0 : s ≠ 0 := fun h => by rw [h] at hs; norm_num at hs
  unfold famPhi
  rw [← hrel]
  field_simp

theorem tailMellin_rC_eq (s : ℂ) :
    DesertTargetAudit.V305.tailMellin (rC (cfam χ a0 a) a0 (Afam χ a0 a)) s
      = ∫ y in Ioi (1 : ℝ), ((Gm χ a0 a y : ℝ) : ℂ) * (y : ℂ) ^ (-s - 1) := by
  unfold DesertTargetAudit.V305.tailMellin
  refine setIntegral_congr_fun measurableSet_Ioi fun y hy => ?_
  have hy1 : (1 : ℝ) < y := hy
  have hy0 : 0 < y := by linarith
  have hy' : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hy0.ne'
  rw [Gm_eq_GintC a0 a hy1.le]
  unfold rC
  rw [Complex.ofReal_mul, Complex.ofReal_cpow hy0.le, mul_left_comm, ← Complex.cpow_add _ _ hy']
  congr 1
  congr 1
  push_cast
  ring

theorem famPhi_laplace (hχ : ∀ i, χ i ≠ 1) {s : ℂ} (hs : 2 < s.re) :
    famPhi χ a0 a s = ∫ u in Ioi (0 : ℝ), ((Gm χ a0 a (Real.exp u) : ℝ) : ℂ) * cexp (-s * u) := by
  rw [famPhi_eq_tailMellin a0 a hχ hs, tailMellin_rC_eq, integral_exp_change (fun y => ((Gm χ a0 a y : ℝ) : ℂ))]

/-- On `s ≠ 0, 1` with `Z(s) ≠ 0`, `Φ(s) = (−Z′/Z(s) + A s − a₀)/(s(s − 1))`. -/
theorem famPhi_eq (hχ : ∀ i, χ i ≠ 1) {s : ℂ} (hs0 : s ≠ 0) (hs1 : s ≠ 1) (hZ : Zfam χ a0 a s ≠ 0) :
    famPhi χ a0 a s = (-(deriv (Zfam χ a0 a) s / Zfam χ a0 a s) + ((Afam χ a0 a : ℂ) * s - ((a0 : ℝ) : ℂ)))
      * (1 / (s * (s - 1))) := by
  have hs1' : s - 1 ≠ 0 := sub_ne_zero.2 hs1
  unfold famPhi RZ
  rw [dslope_of_ne _ hs1, slope_def_field, FZ_one a0 a hχ, sub_zero]
  unfold FZ
  field_simp

/-- At a zero `ρ` of `Zfam` on `Re s > 0` of order `m`, `Φ = c/(s − ρ) + h(s)` with `c = −m/(ρ(ρ − 1)) ≠ 0`, real
positive when `ρ` is real (then `0 < ρ < 1`). -/
theorem famPhi_pole (hχ : ∀ i, χ i ≠ 1) {ρ : ℂ} (hρ : ρ ∈ zfamZeros χ a0 a) :
    ∃ c : ℂ, c ≠ 0 ∧ (ρ.im = 0 → 0 < c.re ∧ c.im = 0) ∧
      ∃ h : ℂ → ℂ, AnalyticAt ℂ h ρ ∧ ∀ᶠ s in 𝓝[≠] ρ, famPhi χ a0 a s = c / (s - ρ) + h s := by
  obtain ⟨hρre, hρZ⟩ := hρ
  have hZd := differentiable_Zfam a0 a hχ
  have hρ0 : ρ ≠ 0 := fun h => by rw [h] at hρre; simp at hρre
  have hρ1 : ρ ≠ 1 := fun h => zfam_ne_zero_of_one_le_re a0 a hχ (s := 1) (by simp) (h ▸ hρZ)
  obtain ⟨m, hm0, h0, hh0, hev⟩ := logDeriv_local (hZd.analyticAt ρ) (zfam_not_eventually_zero a0 a hχ ρ)
  have hm : m ≠ 0 := fun h => (hm0.1 h) hρZ
  have hmR : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero hm
  set r : ℂ → ℂ := fun s => 1 / (s * (s - 1)) with hrdef
  have hr : AnalyticAt ℂ r ρ :=
    analyticAt_const.div (analyticAt_id.mul (analyticAt_id.sub analyticAt_const)) (mul_ne_zero hρ0 (sub_ne_zero.mpr hρ1))
  have hq := analyticAt_dslope hr
  have hZne : ∀ᶠ s in 𝓝[≠] ρ, Zfam χ a0 a s ≠ 0 :=
    ((hZd.analyticAt ρ).eventually_eq_zero_or_eventually_ne_zero).resolve_left (zfam_not_eventually_zero a0 a hχ ρ)
  refine ⟨(m : ℂ) * (-1 / (ρ * (ρ - 1))), ?_, ?_, fun s => -((m : ℂ) * dslope r ρ s)
      + (-h0 s + ((Afam χ a0 a : ℂ) * s - ((a0 : ℝ) : ℂ))) * r s, ?_, ?_⟩
  · exact mul_ne_zero (by exact_mod_cast hm) (div_ne_zero (by norm_num) (mul_ne_zero hρ0 (sub_ne_zero.mpr hρ1)))
  · intro him
    have hρx : ρ = (ρ.re : ℂ) := Complex.ext (by simp) (by simp [him])
    have hlt : ρ.re < 1 := by
      by_contra hge
      push Not at hge
      exact zfam_ne_zero_of_one_le_re a0 a hχ hge hρZ
    have hc : (m : ℂ) * (-1 / (ρ * (ρ - 1))) = (((m : ℝ) * (-1 / (ρ.re * (ρ.re - 1))) : ℝ) : ℂ) := by
      push_cast
      rw [← hρx]
    rw [hc, Complex.ofReal_re, Complex.ofReal_im]
    refine ⟨?_, rfl⟩
    have hneg : ρ.re * (ρ.re - 1) < 0 := mul_neg_of_pos_of_neg hρre (by linarith)
    exact mul_pos hmR (div_pos_of_neg_of_neg (by norm_num) hneg)
  · exact (analyticAt_const.mul hq).neg.add
      ((hh0.neg.add ((analyticAt_const.mul analyticAt_id).sub analyticAt_const)).mul hr)
  · have hne0 : ∀ᶠ s in 𝓝[≠] ρ, s ≠ 0 := nhdsWithin_le_nhds (isOpen_ne.mem_nhds hρ0)
    have hne1 : ∀ᶠ s in 𝓝[≠] ρ, s ≠ 1 := nhdsWithin_le_nhds (isOpen_ne.mem_nhds hρ1)
    filter_upwards [hev, hne0, hne1, self_mem_nhdsWithin, hZne] with s hs hs0 hs1 hsρ hsZ
    have hsρ' : s - ρ ≠ 0 := sub_ne_zero.2 hsρ
    have hs1' : s - 1 ≠ 0 := sub_ne_zero.2 hs1
    have hρ1' : ρ - 1 ≠ 0 := sub_ne_zero.2 hρ1
    rw [famPhi_eq a0 a hχ hs0 hs1 hsZ, hs, dslope_of_ne _ hsρ, slope_def_field]
    simp only [hrdef]
    field_simp
    ring

/-- **The family's pole data.** `u ↦ Gm(e^u)` (`Gm = a₀ Gz + Σᵢ aᵢ · 2 Re gChi(χᵢ)`) has Laplace transform `famPhi` with
poles exactly at the zeros of `Zfam` on `Re s > 0`, simple, with residue `−m/(ρ(ρ − 1))`. On the proof path it is the input
of the windowed step for the family sum, from `RH.FamilyDoor`'s Mellin relation `rel_rC`. -/
theorem poleData_family (hχ : ∀ i, χ i ≠ 1) :
    PoleData (fun u => Gm χ a0 a (Real.exp u)) (famPhi χ a0 a) (zfamZeros χ a0 a) := by
  have hZd := differentiable_Zfam a0 a hχ
  refine ⟨(measurable_Gm a0 a).comp Real.measurable_exp, ?_, fun s hs => famPhi_laplace a0 a hχ hs,
    fun ρ hρ => hρ.1, ?_, ?_, fun ρ hρ => famPhi_pole a0 a hχ hρ⟩
  · set B : ℝ := (a0 + ∑ i, (a i : ℝ) * 2) + |((a0 : ℕ) : ℝ)| + |Afam χ a0 a|
    refine ⟨B, fun u hu => ?_⟩
    have hx : 1 ≤ Real.exp u := Real.one_le_exp hu
    have he : Real.exp u ^ 2 = Real.exp (2 * u) := by rw [sq, ← Real.exp_add, two_mul]
    rw [Gm_eq_GintC a0 a hx, ← he]
    exact abs_GintC_le (abs_cfam_le χ a0 a) _ _ hx
  · rintro s ⟨hs, hsZ⟩
    have hs' : 0 < s.re := hs
    have hZ : Zfam χ a0 a s ≠ 0 := fun h => hsZ ⟨hs', h⟩
    have hs0 : s ≠ 0 := fun h => by rw [h] at hs'; simp at hs'
    exact ((differentiable_RZ hZd _ _ s).div (differentiableAt_id.mul (hZd s)) (mul_ne_zero hs0 hZ)).differentiableWithinAt
  · intro z _
    filter_upwards [((hZd.analyticAt z).eventually_eq_zero_or_eventually_ne_zero).resolve_left
      (zfam_not_eventually_zero a0 a hχ z)] with w hw hwZ using hw hwZ.2

/-- **Windowed Landau for the family.** If `Gm(y) ≤ C y^θ` (`0 < θ < 1`) on windows `[Y, Y^{1+δ}]` beyond every point,
`Zfam` has no zero on `Re s > θ`. On the proof path it turns the bound on windows into zero-freeness of the family. -/
theorem zfam_ne_zero_of_windows (hχ : ∀ i, χ i ≠ 1) {θ δ C : ℝ} (hθ : 0 < θ) (hθ1 : θ < 1) (hδ : 0 < δ)
    (h : ∀ Y₀ : ℝ, ∃ Y : ℝ, Y₀ ≤ Y ∧ ∀ y ∈ Icc Y (Y ^ (1 + δ)), Gm χ a0 a y ≤ C * y ^ θ)
    {s : ℂ} (hs : θ < s.re) : Zfam χ a0 a s ≠ 0 := by
  intro h0
  have := re_le_of_window (poleData_family a0 a hχ) hθ hθ1 hδ (windowHypU_of_rpow (Gm χ a0 a) hδ h) s
    ⟨by linarith, h0⟩
  linarith

/-- **Windowed Landau for ζ and the family's `L`-functions.** If `Gm(y) ≤ C y^θ` (`0 < θ < 1`) on windows
`[Y, Y^{1+δ}]` beyond every point, then `ζ(s) ≠ 0` (when `a₀ ≠ 0`, `s ≠ 1`) and `L(χᵢ, s) ≠ 0` (when `aᵢ ≠ 0`) on
`Re s > θ`. On the proof path it is the windowed step at a cyclic level, applied through `famGm_eq`. -/
theorem lFunction_ne_zero_of_windows (hχ : ∀ i, χ i ≠ 1) {θ δ C : ℝ} (hθ : 0 < θ) (hθ1 : θ < 1) (hδ : 0 < δ)
    (h : ∀ Y₀ : ℝ, ∃ Y : ℝ, Y₀ ≤ Y ∧ ∀ y ∈ Icc Y (Y ^ (1 + δ)), Gm χ a0 a y ≤ C * y ^ θ) :
    (a0 ≠ 0 → ∀ s : ℂ, θ < s.re → s ≠ 1 → riemannZeta s ≠ 0) ∧
      ∀ i, a i ≠ 0 → ∀ s : ℂ, θ < s.re → LFunction (χ i) s ≠ 0 := by
  refine ⟨fun ha0 s hs hs1 hzero => ?_, fun i hi s hs h0 => ?_⟩
  · apply zfam_ne_zero_of_windows a0 a hχ hθ hθ1 hδ h hs
    unfold Zfam
    rw [zetaReg_of_ne hs1, hzero, mul_zero, zero_pow ha0, zero_mul]
  · apply zfam_ne_zero_of_windows a0 a hχ hθ hθ1 hδ h hs
    unfold Zfam
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by rw [h0, zero_mul, zero_pow hi]), mul_zero]

end Family

end RH.WindowedLandau

#print axioms RH.WindowedLandau.re_le_of_window
#print axioms RH.WindowedLandau.windowHypU_of_rpow
#print axioms RH.WindowedLandau.poleData_family
#print axioms RH.WindowedLandau.zfam_ne_zero_of_windows
#print axioms RH.WindowedLandau.lFunction_ne_zero_of_windows
