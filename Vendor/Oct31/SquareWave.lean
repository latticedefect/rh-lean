-- VENDORED from intake/raw/plans_2026-10-31/sonnet_grind/SquareWave.lean@a0af13f0 (whole file; commit a0af13f0, square-wave window facts): the module laid out at Gate A as Plans.Oct31.SquareWave, minus the
-- declarations frozen in ['Def_RH_Widen_SquareWave'], namespaces {'RH.Plans.Hammer': 'RH.Hammer', 'SonnetGrind.SquareWave': 'RH.SquareWave'} applied, node theorems renamed `_vendored`.
-- Generator: scripts/pipeline/vendor.py unit36. Do not edit; regenerate.
import Mathlib.Analysis.Complex.AbelLimit
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Real.Pi.Leibniz
import Definitions.Def_RH_Widen_SquareWave

/-!
# The square-wave series: `scaffold_squareWaveConverges` (LeibnizChebyshev.lean:105), PROVED

Standalone at the pin.  `squareWavePartialSum` and the statement are copied verbatim from
`intake/raw/thesis_rh/lean_rh_final/RiemannHypothesis/LeibnizChebyshev.lean`.
Route: `cos((2k+1)θ) = (-1)^k sin((2k+1)(π/2-θ))`; Dirichlet's test (Mathlib) for convergence;
Abel's limit theorem (Mathlib, complex) + the Taylor series of `log` for the value `π/4`.
-/

open Complex Filter Topology

namespace RH.SquareWave

lemma hasSum_odd_log_vendored {w : ℂ} (hw : ‖w‖ < 1) :
    HasSum (fun k : ℕ => w ^ (2 * k + 1) / ((2 * k + 1 : ℕ) : ℂ))
      ((log (1 + w) - log (1 - w)) / 2) := by
  have h1 := Complex.hasSum_taylorSeries_neg_log hw
  have h2 := Complex.hasSum_taylorSeries_neg_log (z := -w) (by rwa [norm_neg])
  have h3 := (h1.sub h2).div_const 2
  have e : ((-log (1 - w)) - (-log (1 - -w))) / 2 = (log (1 + w) - log (1 - w)) / 2 := by
    simp only [sub_neg_eq_add]; ring
  rw [e] at h3
  have hinj : Function.Injective (fun k : ℕ => 2 * k + 1) := by
    intro a b h; simp at h; omega
  rw [← hinj.hasSum_iff] at h3
  · have : (fun k : ℕ => w ^ (2 * k + 1) / ((2 * k + 1 : ℕ) : ℂ)) =
        ((fun n : ℕ => (w ^ n / (n : ℂ) - (-w) ^ n / (n : ℂ)) / 2) ∘ fun k : ℕ => 2 * k + 1) := by
      funext k
      simp only [Function.comp]
      have : (-w) ^ (2 * k + 1) = - w ^ (2 * k + 1) := Odd.neg_pow ⟨k, rfl⟩ w
      rw [this]; ring
    rw [this]; exact h3
  · intro n hn
    have : Even n := by
      by_contra h
      rw [Nat.not_even_iff_odd] at h
      obtain ⟨k, hk⟩ := h
      exact hn ⟨k, by simp [hk]⟩
    have hneg : (-w) ^ n = w ^ n := Even.neg_pow this w
    rw [hneg]; ring

lemma cauchy_odd_vendored (φ : ℝ) (hs : Real.sin φ ≠ 0) :
    CauchySeq (fun M : ℕ => ∑ k ∈ Finset.range M,
      (1 / (2 * (k : ℝ) + 1)) • Complex.exp (((2 * (k : ℝ) + 1) * φ : ℝ) * I)) := by
  set q : ℂ := Complex.exp ((2 * φ : ℝ) * I) with hq
  have hq1 : q ≠ 1 := by
    intro h
    have h2 := congrArg Complex.im h
    rw [hq, Complex.exp_ofReal_mul_I_im] at h2
    have : Real.sin (2 * φ) = 0 := by simpa using h2
    rw [Real.sin_two_mul] at this
    have hc : Real.cos φ = 0 := by
      rcases mul_eq_zero.mp this with h | h
      · rcases mul_eq_zero.mp h with h | h <;> [norm_num at h; exact absurd h hs]
      · exact h
    have h3 := congrArg Complex.re h
    rw [hq, Complex.exp_ofReal_mul_I_re, Real.cos_two_mul, hc] at h3
    norm_num at h3
  have hqn : ‖q‖ = 1 := by rw [hq]; exact Complex.norm_exp_ofReal_mul_I _
  have hsum : ∀ n : ℕ, ‖∑ k ∈ Finset.range n, Complex.exp (((2 * (k : ℝ) + 1) * φ : ℝ) * I)‖
      ≤ 2 / ‖q - 1‖ := by
    intro n
    have hterm : ∀ k : ℕ, Complex.exp (((2 * (k : ℝ) + 1) * φ : ℝ) * I)
        = Complex.exp ((φ : ℝ) * I) * q ^ k := by
      intro k
      rw [hq, ← Complex.exp_nat_mul, ← Complex.exp_add]
      congr 1; push_cast; ring
    simp_rw [hterm]
    rw [← Finset.mul_sum, geom_sum_eq hq1, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, norm_div]
    have hqm : q - 1 ≠ 0 := sub_ne_zero.mpr hq1
    have hpos : 0 < ‖q - 1‖ := norm_pos_iff.mpr hqm
    apply div_le_div_of_nonneg_right _ hpos.le
    calc ‖q ^ n - 1‖ ≤ ‖q ^ n‖ + ‖(1:ℂ)‖ := norm_sub_le _ _
      _ = 2 := by rw [norm_pow, hqn]; simp; norm_num
  have hanti : Antitone (fun k : ℕ => 1 / (2 * (k : ℝ) + 1)) := by
    intro a b hab
    apply one_div_le_one_div_of_le (by positivity)
    have : (a : ℝ) ≤ b := by exact_mod_cast hab
    linarith
  have hzero : Tendsto (fun k : ℕ => 1 / (2 * (k : ℝ) + 1)) atTop (𝓝 0) := by
    have h := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
      (fun k => by positivity) (fun k => ?_)
    apply one_div_le_one_div_of_le (by positivity)
    have : (0:ℝ) ≤ k := Nat.cast_nonneg k
    linarith
  exact hanti.cauchySeq_series_mul_of_tendsto_zero_of_bounded hzero hsum

lemma arg_one_add_vendored (φ : ℝ) (h0 : 0 < φ) (hπ : φ < Real.pi) :
    arg (1 + Complex.exp (φ * I)) = φ / 2 := by
  have hc : 0 < Real.cos (φ / 2) := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩
  have : 1 + Complex.exp (φ * I) = ((2 * Real.cos (φ / 2) : ℝ) : ℂ) * Complex.exp ((φ / 2 : ℝ) * I) := by
    have e1 : Complex.exp (φ * I) = Complex.exp ((φ / 2 : ℝ) * I) * Complex.exp ((φ / 2 : ℝ) * I) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [e1]
    have e2 : (1:ℂ) = Complex.exp ((φ / 2 : ℝ) * I) * Complex.exp ((-(φ / 2) : ℝ) * I) := by
      rw [← Complex.exp_add]; simp
    have e3 : ((2 * Real.cos (φ / 2) : ℝ) : ℂ) = Complex.exp ((φ / 2 : ℝ) * I) + Complex.exp ((-(φ / 2) : ℝ) * I) := by
      rw [Complex.ofReal_mul, Complex.ofReal_cos]
      rw [Complex.cos]; push_cast; ring_nf
    rw [e3]
    nth_rewrite 1 [e2]
    ring
  rw [this, Complex.arg_real_mul _ (by positivity), Complex.arg_exp_mul_I]
  rw [toIocMod_eq_self]
  constructor <;> linarith [Real.pi_pos]

lemma arg_one_sub_vendored (φ : ℝ) (h0 : 0 < φ) (hπ : φ < Real.pi) :
    arg (1 - Complex.exp (φ * I)) = (φ - Real.pi) / 2 := by
  have hs : 0 < Real.sin (φ / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have : 1 - Complex.exp (φ * I) = ((2 * Real.sin (φ / 2) : ℝ) : ℂ) * Complex.exp (((φ - Real.pi) / 2 : ℝ) * I) := by
    have e1 : Complex.exp (φ * I) = Complex.exp ((φ / 2 : ℝ) * I) * Complex.exp ((φ / 2 : ℝ) * I) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have e2 : (1:ℂ) = Complex.exp ((φ / 2 : ℝ) * I) * Complex.exp ((-(φ / 2) : ℝ) * I) := by
      rw [← Complex.exp_add]; simp
    have e4 : Complex.exp (((φ - Real.pi) / 2 : ℝ) * I) = - I * Complex.exp ((φ / 2 : ℝ) * I) := by
      have : (((φ - Real.pi) / 2 : ℝ) : ℂ) * I = (φ / 2 : ℝ) * I + (-(Real.pi / 2) : ℝ) * I := by
        push_cast; ring
      rw [this, Complex.exp_add]
      have : Complex.exp ((-(Real.pi / 2) : ℝ) * I) = -I := by
        rw [Complex.exp_mul_I]; push_cast
        rw [Complex.cos_neg, Complex.sin_neg, Complex.cos_pi_div_two, Complex.sin_pi_div_two]; simp
      rw [this]; ring
    have e3 : ((2 * Real.sin (φ / 2) : ℝ) : ℂ) = (Complex.exp ((φ / 2 : ℝ) * I) - Complex.exp ((-(φ / 2) : ℝ) * I)) / I := by
      rw [Complex.ofReal_mul, Complex.ofReal_sin, Complex.sin]; push_cast
      field_simp
      ring_nf
      simp [Complex.I_sq]
    rw [e4, e3, e1]
    nth_rewrite 1 [e2]
    field_simp
    ring_nf
  rw [this, Complex.arg_real_mul _ (by positivity), Complex.arg_exp_mul_I]
  rw [toIocMod_eq_self]
  constructor <;> linarith [Real.pi_pos]


lemma tendsto_S_pos_vendored (φ : ℝ) (h0 : 0 < φ) (hπ : φ < Real.pi) :
    Tendsto (fun M : ℕ => ∑ k ∈ Finset.range M,
      Real.sin ((2 * (k : ℝ) + 1) * φ) / (2 * (k : ℝ) + 1)) atTop (𝓝 (Real.pi / 4)) := by
  have hs : Real.sin φ ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi h0 hπ).ne'
  obtain ⟨l, hl⟩ := cauchySeq_tendsto_of_complete (cauchy_odd_vendored φ hs)
  obtain ⟨z0, hz0⟩ : ∃ z0 : ℂ, z0 = Complex.exp (φ * I) := ⟨_, rfl⟩
  obtain ⟨f, hf⟩ : ∃ f : ℕ → ℂ, f = fun k => z0 ^ (2 * k + 1) / ((2 * k + 1 : ℕ) : ℂ) := ⟨_, rfl⟩
  have hQ : ∀ M : ℕ, ∑ k ∈ Finset.range M,
      (1 / (2 * (k : ℝ) + 1)) • Complex.exp (((2 * (k : ℝ) + 1) * φ : ℝ) * I)
      = ∑ k ∈ Finset.range M, f k := by
    intro M
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [hf, hz0]
    simp only
    rw [← Complex.exp_nat_mul, Complex.real_smul]
    have : ((2 * k + 1 : ℕ) : ℂ) * (↑φ * I) = (((2 * (k : ℝ) + 1) * φ : ℝ) : ℂ) * I := by
      push_cast; ring
    rw [this]
    push_cast
    ring
  have hl' : Tendsto (fun M => ∑ k ∈ Finset.range M, f k) atTop (𝓝 l) := by
    simpa only [hQ] using hl
  have hA := Complex.tendsto_tsum_powerSeries_nhdsWithin_lt hl'
  rw [tendsto_map'_iff] at hA
  -- the explicit value of the power series for 0 < r < 1
  obtain ⟨g, hg⟩ : ∃ g : ℝ → ℂ, g = fun r =>
      (1 / (Real.sqrt r : ℂ)) * ((log (1 + (Real.sqrt r : ℂ) * z0) - log (1 - (Real.sqrt r : ℂ) * z0)) / 2) :=
    ⟨_, rfl⟩
  have hz0n : ‖z0‖ = 1 := by rw [hz0]; exact Complex.norm_exp_ofReal_mul_I _
  have heq : ∀ r : ℝ, 0 < r → r < 1 →
      ∑' n, f n * ((r : ℂ)) ^ n = g r := by
    intro r hr0 hr1
    have hs0 : 0 < Real.sqrt r := Real.sqrt_pos.mpr hr0
    have hs1 : Real.sqrt r < 1 := by
      rw [Real.sqrt_lt' one_pos]; simpa using hr1
    have hw : ‖(Real.sqrt r : ℂ) * z0‖ < 1 := by
      rw [norm_mul, hz0n, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs0]; simpa using hs1
    have hH := (hasSum_odd_log_vendored hw).mul_left (1 / (Real.sqrt r : ℂ))
    have hsr : (r : ℂ) = (Real.sqrt r : ℂ) ^ 2 := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt hr0.le]
    have hsne : (Real.sqrt r : ℂ) ≠ 0 := by exact_mod_cast hs0.ne'
    have key : ∀ k : ℕ, f k * (r : ℂ) ^ k =
        1 / (Real.sqrt r : ℂ) * (((Real.sqrt r : ℂ) * z0) ^ (2 * k + 1) / ((2 * k + 1 : ℕ) : ℂ)) := by
      intro k
      rw [hf]
      simp only
      rw [hsr, mul_pow, ← pow_mul]
      field_simp
      ring
    rw [hg]
    refine HasSum.tsum_eq ?_
    simp only [key]
    exact hH
  -- slit plane
  have ha1 : (1 + z0).arg = φ / 2 := by rw [hz0]; exact arg_one_add_vendored φ h0 hπ
  have ha2 : (1 - z0).arg = (φ - Real.pi) / 2 := by rw [hz0]; exact arg_one_sub_vendored φ h0 hπ
  have hmem1 : (1 + z0) ∈ Complex.slitPlane := by
    rw [Complex.mem_slitPlane_iff_arg]
    refine ⟨(by linarith : φ / 2 < Real.pi).ne ∘ (ha1 ▸ ·), fun h => ?_⟩
    rw [h] at ha1; simp at ha1; linarith
  have hmem2 : (1 - z0) ∈ Complex.slitPlane := by
    rw [Complex.mem_slitPlane_iff_arg]
    refine ⟨(by linarith : (φ - Real.pi) / 2 < Real.pi).ne ∘ (ha2 ▸ ·), fun h => ?_⟩
    rw [h] at ha2; simp at ha2; linarith
  have hcont : ContinuousAt g 1 := by
    rw [hg]
    have hsq : ContinuousAt (fun r : ℝ => (Real.sqrt r : ℂ)) 1 :=
      (Complex.continuous_ofReal.continuousAt).comp Real.continuous_sqrt.continuousAt
    have h1 : ContinuousAt (fun r : ℝ => log (1 + (Real.sqrt r : ℂ) * z0)) 1 := by
      apply ContinuousAt.clog (by fun_prop)
      simpa using hmem1
    have h2 : ContinuousAt (fun r : ℝ => log (1 - (Real.sqrt r : ℂ) * z0)) 1 := by
      apply ContinuousAt.clog (by fun_prop)
      simpa using hmem2
    have h3 : ContinuousAt (fun r : ℝ => 1 / (Real.sqrt r : ℂ)) 1 := by
      apply ContinuousAt.div continuousAt_const hsq
      simp
    exact h3.mul ((h1.sub h2).div_const 2)
  have hg1 : g 1 = (log (1 + z0) - log (1 - z0)) / 2 := by
    rw [hg]; simp
  have hB : Tendsto g (𝓝[<] (1:ℝ)) (𝓝 (g 1)) := hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hA' : Tendsto g (𝓝[<] (1:ℝ)) (𝓝 l) := by
    refine hA.congr' ?_
    have : ∀ᶠ r in 𝓝[<] (1:ℝ), r ∈ Set.Ioo (0:ℝ) 1 := Ioo_mem_nhdsLT one_pos
    filter_upwards [this] with r hr
    exact heq r hr.1 hr.2
  have hl_eq : l = g 1 := tendsto_nhds_unique hA' hB
  have him : l.im = Real.pi / 4 := by
    rw [hl_eq, hg1]
    have : ((log (1 + z0) - log (1 - z0)) / 2).im = ((log (1 + z0)).im - (log (1 - z0)).im) / 2 := by
      simp [Complex.div_ofNat_im]
    rw [this, Complex.log_im, Complex.log_im, ha1, ha2]
    ring
  have hfin := (Complex.continuous_im.tendsto l).comp hl
  rw [him] at hfin
  refine hfin.congr (fun M => ?_)
  simp only [Function.comp]
  rw [Complex.im_sum]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [Complex.smul_im, Complex.exp_ofReal_mul_I_im]
  simp [div_eq_inv_mul]





lemma S_neg_vendored (N : ℕ) (φ : ℝ) : S N (-φ) = - S N φ := by
  unfold S
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [mul_neg, Real.sin_neg, neg_div]

lemma S_periodic_vendored (N : ℕ) (φ : ℝ) (m : ℤ) : S N (φ - m * (2 * Real.pi)) = S N φ := by
  unfold S
  refine Finset.sum_congr rfl (fun k _ => ?_)
  have : (2 * (k : ℝ) + 1) * (φ - m * (2 * Real.pi))
      = (2 * (k : ℝ) + 1) * φ - ((2 * k + 1) * m : ℤ) * (2 * Real.pi) := by
    push_cast; ring
  rw [this, Real.sin_sub_int_mul_two_pi]

lemma tendsto_S_of_sin_pos_vendored (φ : ℝ) (h : 0 < Real.sin φ) :
    Tendsto (fun N => S N φ) atTop (𝓝 (Real.pi / 4)) := by
  set m : ℤ := ⌊φ / (2 * Real.pi)⌋ with hm
  set ψ : ℝ := φ - m * (2 * Real.pi) with hψ
  have hpi := Real.pi_pos
  have h1 : 0 ≤ ψ := by
    have := Int.floor_le (φ / (2 * Real.pi))
    rw [← hm, le_div_iff₀ (by positivity)] at this
    linarith
  have h2 : ψ < 2 * Real.pi := by
    have := Int.lt_floor_add_one (φ / (2 * Real.pi))
    rw [← hm, div_lt_iff₀ (by positivity)] at this
    linarith
  have hsin : Real.sin ψ = Real.sin φ := Real.sin_sub_int_mul_two_pi φ m
  have h3 : 0 < ψ := by
    rcases h1.lt_or_eq with h | h
    · exact h
    · rw [← h, Real.sin_zero] at hsin; linarith
  have h4 : ψ < Real.pi := by
    by_contra hc
    rw [not_lt] at hc
    have : Real.sin (ψ - Real.pi) = - Real.sin ψ := Real.sin_sub_pi ψ
    have h5 : 0 ≤ Real.sin (ψ - Real.pi) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
    linarith
  have := tendsto_S_pos_vendored ψ h3 h4
  have e : ∀ N, S N φ = S N ψ := fun N => (S_periodic_vendored N φ m).symm
  simp_rw [e]
  exact this

lemma tendsto_S_of_sin_neg_vendored (φ : ℝ) (h : Real.sin φ < 0) :
    Tendsto (fun N => S N φ) atTop (𝓝 (-(Real.pi / 4))) := by
  have := tendsto_S_of_sin_pos_vendored (-φ) (by rw [Real.sin_neg]; linarith)
  have h2 := this.neg
  simp_rw [S_neg_vendored] at h2
  simpa using h2

end RH.SquareWave

namespace RH.SquareWave




lemma cos_odd_eq_vendored (k : ℕ) (θ : ℝ) :
    Real.cos ((2 * (k : ℝ) + 1) * θ)
      = (-1 : ℝ) ^ k * Real.sin ((2 * (k : ℝ) + 1) * (Real.pi / 2 - θ)) := by
  have h : (2 * (k : ℝ) + 1) * θ
      = (k : ℝ) * Real.pi + (Real.pi / 2 - (2 * (k : ℝ) + 1) * (Real.pi / 2 - θ)) := by ring
  rw [h, Real.cos_add, Real.cos_nat_mul_pi, Real.sin_nat_mul_pi, zero_mul, sub_zero,
    Real.cos_pi_div_two_sub]

lemma sWP_eq_vendored (N : ℕ) (θ : ℝ) :
    squareWavePartialSum N θ = (4 / Real.pi) * S N (Real.pi / 2 - θ) := by
  unfold squareWavePartialSum S
  congr 1
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [cos_odd_eq_vendored]
  have : ((-1 : ℝ) ^ k) * ((-1 : ℝ) ^ k) = 1 := by rw [← mul_pow]; simp
  generalize Real.sin ((2 * (k : ℝ) + 1) * (Real.pi / 2 - θ)) = s
  rw [show (-1 : ℝ) ^ k / (2 * (k : ℝ) + 1) * ((-1 : ℝ) ^ k * s)
      = ((-1 : ℝ) ^ k * (-1 : ℝ) ^ k) * s / (2 * (k : ℝ) + 1) by ring, this, one_mul]

/-- **`scaffold_squareWaveConverges`, proved.** -/
theorem squareWaveConverges_vendored :
    ∀ θ : ℝ, Real.cos θ ≠ 0 →
      Filter.Tendsto (fun N => squareWavePartialSum N θ) Filter.atTop
        (nhds (if 0 < Real.cos θ then (1 : ℝ) else -1)) := by
  intro θ hθ
  have hsin : Real.sin (Real.pi / 2 - θ) = Real.cos θ := Real.sin_pi_div_two_sub θ
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  simp_rw [sWP_eq_vendored]
  rcases lt_or_gt_of_ne hθ with hneg | hpos
  · have h := tendsto_S_of_sin_neg_vendored (Real.pi / 2 - θ) (by rw [hsin]; exact hneg)
    rw [if_neg (not_lt.mpr hneg.le)]
    have := h.const_mul (4 / Real.pi)
    convert this using 2
    field_simp
  · have h := tendsto_S_of_sin_pos_vendored (Real.pi / 2 - θ) (by rw [hsin]; exact hpos)
    rw [if_pos hpos]
    have := h.const_mul (4 / Real.pi)
    convert this using 2
    field_simp

end RH.SquareWave
