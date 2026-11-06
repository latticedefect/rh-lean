import Mathlib.NumberTheory.ModularForms.JacobiTheta.TwoVariable
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Vendor.Nov01.Polya
import Vendor.P2M.Sol.S_Zeta23_WeilEF_vertical_line_shift
import Mathlib.Analysis.Fourier.Inversion

/-!
# Hardy's theorem: infinitely many zeros of ζ on the critical line (2026-11-05)

Tom: "hammer in lean", "we have a lot of cusp work", "pretty sure we have some contour shifts in lean already done".

G. H. Hardy (1914), by the route of Titchmarsh §10.2 through Pólya's kernel `Φ`, in five steps:
1. The cusp. `Θ₄(σ) = θ₂(½, σ)` and all its derivatives vanish as `σ → 0` inside the sector `‖σ‖ ≤ 2 Im σ`
   (`theta4_flip`, `norm_iteratedDeriv_theta4_sector_le`, `iteratedDeriv_theta4_edge`), by the flip and Cauchy estimates.
2. Φ off the real line. `PhiC w = −e^{9w/2} θ''(0, ie^{2w}) + (3i/2) e^{5w/2} θ'(0, ie^{2w})` (θ-derivative series
   `iteratedDeriv_jacobiTheta₂_zero`) is the frozen `RH.Thesis.Polya.Phi` on ℝ (`PhiC_eq_Phi`), holomorphic and even on the strip
   `|Im w| < π/4` (`differentiableOn_PhiC`, `PhiC_neg`, identity theorem from `polya_even_vendored`), and
   `Φ^{(k)}(iy) → 0` as `y → π/4⁻` (`iteratedDeriv_PhiC_edge`: `1 + ie^{2w}` sits in the cusp sector, `norm_PhiC_near_edge`).
3. The Fourier side. Φ decays on closed substrips (`PhiC_decay`); the repo's `vertical_line_shift`
   (`P2MW.S_Zeta23_WeilEF_vertical_line_shift.solution`) rotated to `horizontal_line_shift` gives
   `𝓕[Φ(· + iy)] = e^{−2πξy} Φ̂` (`fourier_PhiC_shift`); Mathlib's Fourier inversion gives `Φ(w) = ∫ e^{2πiξw} Φ̂(ξ) dξ`
   (`PhiC_eq_integral`) and, under the integral, `Φ^{(m)}(w) = ∫ (2πiξ)^m e^{2πiξw} Φ̂(ξ) dξ` (`iteratedDeriv_PhiC_eq_integral`).
4. Ξ. `Φ̂(ξ) = ∫ Φ(u) cos(2πξu) du = ½ Ξ(2πξ)` (`PhiHat_eq_xiLine`, through `H_zero_vendored`).
5. The sign argument. If `Ξ` kept one sign beyond `T`, the moments `∫ (2πξ)^{2n} e^{−2πξy} B(ξ) dξ` would stay above a fixed
   `D > 0` for some `n` and all `0 ≤ y < π/4` (a bump on `[T+1, T+2]` beats the part `|ξ| ≤ T`), against step 2
   (`not_eventually_signed`). Hence `hardy_xiLine` and `hardy_zeta`: `ζ(½ + it) = 0` for `t` beyond every bound.

All declarations: axioms `[propext, Classical.choice, Quot.sound]`. Not RH: infinitely many zeros on the line, not all.
Intake (not built). Scratch origin: `work_hammer/Hardy.lean`.
-/

open Complex Filter Topology Real

namespace RH.Plans.Hardy

noncomputable def theta4 (δ : ℝ) : ℂ := jacobiTheta₂ (1 / 2) (I * δ)

lemma theta4_flip {δ : ℝ} (hδ : 0 < δ) :
    theta4 δ = 1 / ((δ ^ (1 / 2 : ℝ) : ℝ) : ℂ) * ((Real.exp (-(π / (4 * δ))) : ℝ) : ℂ) *
      jacobiTheta₂ (-I / (2 * δ)) (I / δ) := by
  unfold theta4
  rw [jacobiTheta₂_functional_equation]
  have hδc : (δ : ℂ) ≠ 0 := by exact_mod_cast hδ.ne'
  have e1 : -I * (I * (δ : ℂ)) = δ := by rw [← mul_assoc, neg_mul, I_mul_I, neg_neg, one_mul]
  have e2 : ((δ : ℂ)) ^ (1 / 2 : ℂ) = ((δ ^ (1 / 2 : ℝ) : ℝ) : ℂ) := by
    rw [Complex.ofReal_cpow hδ.le]; norm_num
  have e3 : -(π : ℂ) * I * (1 / 2) ^ 2 / (I * δ) = ((-(π / (4 * δ)) : ℝ) : ℂ) := by
    push_cast; field_simp; ring_nf
  have e4 : (1 / 2 : ℂ) / (I * δ) = -I / (2 * δ) := by
    field_simp; rw [I_sq]; ring
  have e5 : (-1 : ℂ) / (I * δ) = I / δ := by
    field_simp; rw [I_sq]
  rw [e1, e2, e3, e4, e5, ← Complex.ofReal_exp]

/-- The transformed series is bounded by its value at `δ = 1`, for `δ ≤ 1`. -/
lemma norm_theta_tail_le {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ‖jacobiTheta₂ (-I / (2 * δ)) (I / δ)‖ ≤ ∑' n : ℤ, ‖jacobiTheta₂_term n (-I / 2) I‖ := by
  have hs1 : Summable (fun n : ℤ => ‖jacobiTheta₂_term n (-I / 2) I‖) :=
    ((summable_jacobiTheta₂_term_iff _ _).mpr (by simp)).norm
  have hsδ : Summable (fun n : ℤ => ‖jacobiTheta₂_term n (-I / (2 * δ)) (I / δ)‖) :=
    ((summable_jacobiTheta₂_term_iff _ _).mpr (by simp [Complex.div_im]; positivity)).norm
  unfold jacobiTheta₂
  refine (norm_tsum_le_tsum_norm hsδ).trans (hsδ.tsum_le_tsum (fun n => ?_) hs1)
  rw [norm_jacobiTheta₂_term, norm_jacobiTheta₂_term]
  apply Real.exp_le_exp.mpr
  have hz : (-I / (2 * (δ : ℂ))).im = -(1 / (2 * δ)) := by simp [Complex.div_im]; field_simp
  have hτ : (I / (δ : ℂ)).im = 1 / δ := by simp [Complex.div_im]
  have hz1 : (-I / 2 : ℂ).im = -(1 / 2) := by simp; norm_num
  rw [hz, hτ, hz1, Complex.I_im]
  have hk : (0 : ℝ) ≤ (n : ℝ) ^ 2 - n := by
    have : (0 : ℤ) ≤ n ^ 2 - n := by nlinarith [sq_nonneg (n : ℤ), sq_nonneg ((n : ℤ) - 1)]
    exact_mod_cast this
  have hinv : 1 ≤ 1 / δ := by rw [le_div_iff₀ hδ]; linarith
  have : -π * n ^ 2 * (1 / δ) - 2 * π * n * (-(1 / (2 * δ))) = -π * ((n ^ 2 - n) * (1 / δ)) := by
    field_simp; ring
  rw [this]
  have : -π * n ^ 2 * 1 - 2 * π * n * (-(1 / 2)) = -π * ((n ^ 2 - n) * 1) := by ring
  rw [this]
  have := Real.pi_pos
  nlinarith [mul_le_mul_of_nonneg_left hinv hk]

/-- **Hardy's engine: `θ₄(δ) → 0` as `δ → 0⁺`.** -/
theorem theta4_tendsto_zero : Tendsto theta4 (𝓝[>] 0) (𝓝 0) := by
  set C := ∑' n : ℤ, ‖jacobiTheta₂_term n (-I / 2) I‖
  have hdecay : Tendsto (fun δ : ℝ => C * ((1 / δ) ^ (1 / 2 : ℝ) * Real.exp (-(π / 4) * (1 / δ))))
      (𝓝[>] 0) (𝓝 0) := by
    have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (1 / 2) (π / 4) (by positivity)).comp
      tendsto_inv_nhdsGT_zero
    simpa [Function.comp_def] using h.const_mul C
  refine squeeze_zero_norm' ?_ hdecay
  have hev : ∀ᶠ δ in 𝓝[>] (0:ℝ), 0 < δ ∧ δ ≤ 1 := by
    filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)] with δ hδ
    exact ⟨hδ.1, hδ.2.le⟩
  filter_upwards [hev] with δ ⟨hδ, hδ1⟩
  rw [theta4_flip hδ, norm_mul, norm_mul, norm_div, norm_one, Complex.norm_real, Complex.norm_real]
  have hsq : 0 < δ ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hδ _
  rw [Real.norm_eq_abs, abs_of_pos hsq, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  have hinv : (1 / δ) ^ (1 / 2 : ℝ) = 1 / δ ^ (1 / 2 : ℝ) := by
    rw [Real.div_rpow zero_le_one hδ.le, Real.one_rpow]
  have hexp : Real.exp (-(π / 4) * (1 / δ)) = Real.exp (-(π / (4 * δ))) := by congr 1; field_simp
  rw [hinv, hexp]
  have hb := norm_theta_tail_le hδ hδ1
  have h0 : 0 ≤ 1 / δ ^ (1 / 2 : ℝ) * Real.exp (-(π / (4 * δ))) := by positivity
  calc 1 / δ ^ (1 / 2 : ℝ) * Real.exp (-(π / (4 * δ))) * ‖jacobiTheta₂ (-I / (2 * δ)) (I / δ)‖
      ≤ 1 / δ ^ (1 / 2 : ℝ) * Real.exp (-(π / (4 * δ))) * C := mul_le_mul_of_nonneg_left hb h0
    _ = C * (1 / δ ^ (1 / 2 : ℝ) * Real.exp (-(π / (4 * δ)))) := by ring

/-- **The packet's series at the cusp point `i` is the alternating series**: `θ₂(0, τ − 1) = θ₂(½, τ)`,
since `e^{−πin²} = (−1)ⁿ = e^{πin}`. With `τ = iδ`: `Σ e^{−πn²(i + δ)} = θ₄(δ)`. -/
theorem theta_shift_half (τ : ℂ) : jacobiTheta₂ 0 (τ - 1) = jacobiTheta₂ (1 / 2) τ := by
  unfold jacobiTheta₂
  refine tsum_congr fun n => ?_
  unfold jacobiTheta₂_term
  have hk : ∃ k : ℤ, (n : ℂ) ^ 2 + n = 2 * k := by
    obtain ⟨k, hk⟩ := Int.even_mul_succ_self n
    refine ⟨k, ?_⟩
    have := congrArg (Int.cast : ℤ → ℂ) hk
    push_cast at this
    linear_combination this
  obtain ⟨k, hk⟩ := hk
  have hexp : cexp (π * I * ((n : ℂ) ^ 2 + n)) = 1 := by
    rw [hk, show (π : ℂ) * I * (2 * k) = k * (2 * π * I) by ring, Complex.exp_int_mul_two_pi_mul_I]
  have e : cexp (2 * ↑π * I * ↑n * 0 + ↑π * I * ↑n ^ 2 * (τ - 1)) * cexp (π * I * ((n : ℂ) ^ 2 + n))
      = cexp (2 * ↑π * I * ↑n * (1 / 2) + ↑π * I * ↑n ^ 2 * τ) := by
    rw [← Complex.exp_add]; congr 1; ring
  rw [← e, hexp, mul_one]

/-- `θ₄(δ) = Σ e^{−πn²(i + δ)}`: the packet's full theta series at `i + δ`, in Mathlib's variables. -/
theorem theta4_eq_packet_at_cusp (δ : ℝ) : theta4 δ = jacobiTheta₂ 0 (I * δ - 1) := by
  unfold theta4; rw [theta_shift_half]

/-- **The flip bound for complex `τ`** (Hardy step 1, disc form): with `Y = Im(−1/τ) ≥ 1`,
`‖θ₂(½, τ)‖ ≤ ‖τ‖^{−½} e^{−πY/4} C`, `C = Σ_n ‖θ-term at (−i/2, i)‖`. -/
theorem norm_theta4_le {τ : ℂ} (hτ : 0 < τ.im) (hY : 1 ≤ (-1 / τ).im) :
    ‖jacobiTheta₂ (1 / 2) τ‖ ≤ ‖τ‖ ^ (-(1 / 2 : ℝ)) * Real.exp (-(π / 4) * (-1 / τ).im) *
      ∑' n : ℤ, ‖jacobiTheta₂_term n (-I / 2) I‖ := by
  have hτ0 : τ ≠ 0 := by intro h; rw [h] at hτ; simp at hτ
  set Y := (-1 / τ).im
  rw [jacobiTheta₂_functional_equation, norm_mul, norm_mul]
  have h1 : ‖1 / (-I * τ) ^ (1 / 2 : ℂ)‖ = ‖τ‖ ^ (-(1 / 2 : ℝ)) := by
    rw [norm_div, norm_one, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring, norm_cpow_real,
      norm_mul, norm_neg, Complex.norm_I, one_mul, Real.rpow_neg (norm_nonneg _), one_div]
  have h2 : ‖cexp (-π * I * (1 / 2) ^ 2 / τ)‖ = Real.exp (-(π / 4) * Y) := by
    rw [Complex.norm_exp]; congr 1
    have : -(π : ℂ) * I * (1 / 2) ^ 2 / τ = (π / 4 : ℂ) * (I * (-1 / τ)) := by ring
    rw [this, show (π : ℂ) / 4 = ((π / 4 : ℝ) : ℂ) by push_cast; ring, Complex.re_ofReal_mul,
      Complex.I_mul_re]
    ring
  have hs1 : Summable (fun n : ℤ => ‖jacobiTheta₂_term n (-I / 2) I‖) :=
    ((summable_jacobiTheta₂_term_iff _ _).mpr (by simp)).norm
  have hsτ : Summable (fun n : ℤ => ‖jacobiTheta₂_term n (1 / 2 / τ) (-1 / τ)‖) :=
    ((summable_jacobiTheta₂_term_iff _ _).mpr (by linarith)).norm
  have h3 : ‖jacobiTheta₂ (1 / 2 / τ) (-1 / τ)‖ ≤ ∑' n : ℤ, ‖jacobiTheta₂_term n (-I / 2) I‖ := by
    unfold jacobiTheta₂
    refine (norm_tsum_le_tsum_norm hsτ).trans (hsτ.tsum_le_tsum (fun n => ?_) hs1)
    rw [norm_jacobiTheta₂_term, norm_jacobiTheta₂_term]
    apply Real.exp_le_exp.mpr
    have hz : (1 / 2 / τ).im = -(Y / 2) := by
      have : (1 / 2 / τ : ℂ) = -(1 / 2) * (-1 / τ) := by ring
      rw [this]; simp [Y]; ring
    have hz1 : (-I / 2 : ℂ).im = -(1 / 2) := by simp; norm_num
    rw [hz, hz1, Complex.I_im]
    have hk : (0 : ℝ) ≤ (n : ℝ) ^ 2 - n := by
      have : (0 : ℤ) ≤ n ^ 2 - n := by nlinarith [sq_nonneg (n : ℤ), sq_nonneg ((n : ℤ) - 1)]
      exact_mod_cast this
    have := Real.pi_pos
    nlinarith [mul_le_mul_of_nonneg_left hY hk]
  rw [h1, h2]
  have hp : 0 ≤ ‖τ‖ ^ (-(1 / 2 : ℝ)) * Real.exp (-(π / 4) * Y) := by positivity
  calc ‖τ‖ ^ (-(1 / 2 : ℝ)) * Real.exp (-(π / 4) * Y) * ‖jacobiTheta₂ (1 / 2 / τ) (-1 / τ)‖
      ≤ ‖τ‖ ^ (-(1 / 2 : ℝ)) * Real.exp (-(π / 4) * Y) * ∑' n : ℤ, ‖jacobiTheta₂_term n (-I / 2) I‖ :=
        mul_le_mul_of_nonneg_left h3 hp

/-- **Every derivative of `Θ₄` vanishes at the cusp** (Hardy step 1 complete): Cauchy's estimate on the disc of radius
`δ/2` around `iδ`, where the flip bound makes `Θ₄` exponentially small. -/
theorem iteratedDeriv_theta4_tendsto_zero (k : ℕ) :
    Tendsto (fun δ : ℝ => ‖iteratedDeriv k (jacobiTheta₂ (1 / 2)) (I * δ)‖) (𝓝[>] 0) (𝓝 0) := by
  set C₀ := ∑' n : ℤ, ‖jacobiTheta₂_term n (-I / 2) I‖
  have hC₀ : 0 ≤ C₀ := tsum_nonneg fun n => norm_nonneg _
  -- the bound g(δ) = k! C₀ 2^{k+½} (1/δ)^{k+½} e^{−π/(18δ)} → 0
  have hdecay : Tendsto (fun δ : ℝ => k.factorial * C₀ * 2 ^ ((k : ℝ) + 1 / 2) *
      ((1 / δ) ^ ((k : ℝ) + 1 / 2) * Real.exp (-(π / 18) * (1 / δ)))) (𝓝[>] 0) (𝓝 0) := by
    have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((k : ℝ) + 1 / 2) (π / 18) (by positivity)).comp
      tendsto_inv_nhdsGT_zero
    simpa [Function.comp_def] using h.const_mul (k.factorial * C₀ * 2 ^ ((k : ℝ) + 1 / 2))
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hdecay
  filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < 2 / 9 by norm_num)] with δ ⟨hδ, hδ2⟩
  set R := δ / 2 with hRdef
  have hR : 0 < R := by positivity
  have hU : DifferentiableOn ℂ (jacobiTheta₂ (1 / 2)) {τ : ℂ | 0 < τ.im} := fun τ hτ =>
    (differentiableAt_jacobiTheta₂_snd _ hτ).differentiableWithinAt
  have hsub : Metric.closedBall (I * δ) R ⊆ {τ : ℂ | 0 < τ.im} := by
    intro z hz
    rw [Metric.mem_closedBall, dist_eq_norm] at hz
    have := Complex.abs_im_le_norm (z - I * δ)
    simp only [Complex.sub_im, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, one_mul, zero_add] at this
    show 0 < z.im
    have := abs_le.mp (this.trans hz); linarith [this.1]
  have hdiff : DiffContOnCl ℂ (jacobiTheta₂ (1 / 2)) (Metric.ball (I * δ) R) :=
    hU.diffContOnCl_ball hsub
  set Cδ := (δ / 2) ^ (-(1 / 2 : ℝ)) * Real.exp (-(π / 18) * (1 / δ)) * C₀
  have hsphere : ∀ z ∈ Metric.sphere (I * δ) R, ‖jacobiTheta₂ (1 / 2) z‖ ≤ Cδ := by
    intro z hz
    rw [mem_sphere_iff_norm] at hz
    have him := Complex.abs_im_le_norm (z - I * δ)
    simp only [Complex.sub_im, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, one_mul, zero_add] at him
    rw [hz] at him
    obtain ⟨hlo, hhi⟩ := abs_le.mp him
    have hzim : δ / 2 ≤ z.im := by linarith
    have hzpos : 0 < z.im := by linarith
    have hnorm_le : ‖z‖ ≤ 3 * δ / 2 := by
      have := norm_add_le (z - I * δ) (I * δ)
      rw [sub_add_cancel, hz, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos hδ] at this
      linarith
    have hnorm_ge : δ / 2 ≤ ‖z‖ := hzim.trans ((le_abs_self _).trans (Complex.abs_im_le_norm z))
    have hY : (-1 / z).im = z.im / ‖z‖ ^ 2 := by
      rw [neg_div, Complex.neg_im, Complex.div_im, ← Complex.sq_norm]; simp
    have hz0 : 0 < ‖z‖ := by linarith
    have hYlow : 2 / (9 * δ) ≤ (-1 / z).im := by
      rw [hY, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_le_mul hnorm_le hnorm_le hz0.le (by linarith)]
    have hY1 : 1 ≤ (-1 / z).im := le_trans (by rw [le_div_iff₀ (by positivity)]; linarith) hYlow
    refine (norm_theta4_le hzpos hY1).trans ?_
    have h1 : ‖z‖ ^ (-(1 / 2 : ℝ)) ≤ (δ / 2) ^ (-(1 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hnorm_ge (by norm_num)
    have h2 : Real.exp (-(π / 4) * (-1 / z).im) ≤ Real.exp (-(π / 18) * (1 / δ)) := by
      apply Real.exp_le_exp.mpr
      have hp := Real.pi_pos
      have : -(π / 18) * (1 / δ) = -(π / 4) * (2 / (9 * δ)) := by field_simp; ring
      rw [this]; nlinarith
    have := mul_le_mul h1 h2 (Real.exp_pos _).le (by positivity)
    exact mul_le_mul_of_nonneg_right this hC₀
  have hc := norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le k hR hdiff hsphere
  refine hc.trans (le_of_eq ?_)
  have hδ2' : (0 : ℝ) < δ / 2 := by positivity
  have e1 : (δ / 2) ^ (-(1 / 2 : ℝ)) / (δ / 2) ^ k = 2 ^ ((k : ℝ) + 1 / 2) * (1 / δ) ^ ((k : ℝ) + 1 / 2) := by
    rw [← Real.rpow_natCast, div_eq_mul_inv, ← Real.rpow_neg hδ2'.le, ← Real.rpow_add hδ2',
      show (2 : ℝ) ^ ((k : ℝ) + 1 / 2) * (1 / δ) ^ ((k : ℝ) + 1 / 2) = (2 * (1 / δ)) ^ ((k : ℝ) + 1 / 2) by
        rw [Real.mul_rpow (by norm_num) (by positivity)],
      show 2 * (1 / δ) = (δ / 2)⁻¹ by field_simp, Real.inv_rpow hδ2'.le, ← Real.rpow_neg hδ2'.le]
    congr 1; ring
  calc (k.factorial : ℝ) * Cδ / R ^ k
      = k.factorial * C₀ * ((δ / 2) ^ (-(1 / 2 : ℝ)) / (δ / 2) ^ k) * Real.exp (-(π / 18) * (1 / δ)) := by
        simp only [Cδ, hRdef]; ring
    _ = _ := by rw [e1]; ring

/-- **Cusp vanishing in a sector** (the approach of Φ's edge): for `τ` with `0 < Im τ ≤ 2/25` and `‖τ‖ ≤ 2 Im τ`,
`‖Θ₄^{(k)}(τ)‖ ≤ k! C₀ (Im τ/2)^{−½−k} e^{−π/(50 Im τ)}`. -/
theorem norm_iteratedDeriv_theta4_sector_le (k : ℕ) {τ : ℂ} (hτ : 0 < τ.im) (hsmall : τ.im ≤ 2 / 25)
    (hsec : ‖τ‖ ≤ 2 * τ.im) :
    ‖iteratedDeriv k (jacobiTheta₂ (1 / 2)) τ‖ ≤
      k.factorial * ((τ.im / 2) ^ (-(1 / 2 : ℝ)) * Real.exp (-(π / 50) * (1 / τ.im)) *
        ∑' n : ℤ, ‖jacobiTheta₂_term n (-I / 2) I‖) / (τ.im / 2) ^ k := by
  set h := τ.im
  set C₀ := ∑' n : ℤ, ‖jacobiTheta₂_term n (-I / 2) I‖
  have hC₀ : 0 ≤ C₀ := tsum_nonneg fun n => norm_nonneg _
  set R := h / 2 with hRdef
  have hR : 0 < R := by positivity
  have hU : DifferentiableOn ℂ (jacobiTheta₂ (1 / 2)) {τ : ℂ | 0 < τ.im} := fun τ hτ =>
    (differentiableAt_jacobiTheta₂_snd _ hτ).differentiableWithinAt
  have himlow : ∀ z, ‖z - τ‖ ≤ R → h / 2 ≤ z.im := by
    intro z hz
    have := Complex.abs_im_le_norm (z - τ)
    rw [Complex.sub_im] at this
    have := abs_le.mp (this.trans hz); linarith [this.1]
  have hsub : Metric.closedBall τ R ⊆ {τ : ℂ | 0 < τ.im} := by
    intro z hz
    rw [Metric.mem_closedBall, dist_eq_norm] at hz
    show 0 < z.im; linarith [himlow z hz]
  have hdiff : DiffContOnCl ℂ (jacobiTheta₂ (1 / 2)) (Metric.ball τ R) := hU.diffContOnCl_ball hsub
  have hsphere : ∀ z ∈ Metric.sphere τ R, ‖jacobiTheta₂ (1 / 2) z‖ ≤
      (h / 2) ^ (-(1 / 2 : ℝ)) * Real.exp (-(π / 50) * (1 / h)) * C₀ := by
    intro z hz
    rw [mem_sphere_iff_norm] at hz
    have hzim : h / 2 ≤ z.im := himlow z hz.le
    have hzpos : 0 < z.im := by linarith
    have hnorm_le : ‖z‖ ≤ 5 * h / 2 := by
      have := norm_add_le (z - τ) τ
      rw [sub_add_cancel, hz] at this; linarith
    have hnorm_ge : h / 2 ≤ ‖z‖ := hzim.trans ((le_abs_self _).trans (Complex.abs_im_le_norm z))
    have hz0 : 0 < ‖z‖ := by linarith
    have hY : (-1 / z).im = z.im / ‖z‖ ^ 2 := by
      rw [neg_div, Complex.neg_im, Complex.div_im, ← Complex.sq_norm]; simp
    have hYlow : 2 / (25 * h) ≤ (-1 / z).im := by
      rw [hY, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_le_mul hnorm_le hnorm_le hz0.le (by linarith)]
    have hY1 : 1 ≤ (-1 / z).im := le_trans (by rw [le_div_iff₀ (by positivity)]; linarith) hYlow
    refine (norm_theta4_le hzpos hY1).trans ?_
    have h1 : ‖z‖ ^ (-(1 / 2 : ℝ)) ≤ (h / 2) ^ (-(1 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hnorm_ge (by norm_num)
    have h2 : Real.exp (-(π / 4) * (-1 / z).im) ≤ Real.exp (-(π / 50) * (1 / h)) := by
      apply Real.exp_le_exp.mpr
      have hp := Real.pi_pos
      have : -(π / 50) * (1 / h) = -(π / 4) * (2 / (25 * h)) := by field_simp; ring
      rw [this]; nlinarith
    exact mul_le_mul_of_nonneg_right (mul_le_mul h1 h2 (Real.exp_pos _).le (by positivity)) hC₀
  exact norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le k hR hdiff hsphere

/-- The point where Φ's θ-series sits at `w = iy`, shifted to the cusp `0`: `σ(y) = 1 + i e^{2iy}`. -/
noncomputable def edgePt (y : ℝ) : ℂ := ((1 - Real.sin (2 * y) : ℝ) : ℂ) + I * ((Real.cos (2 * y) : ℝ) : ℂ)

/-- **At Φ's edge every derivative of `Θ₄` vanishes**: as `y → π/4⁻`, `Θ₄^{(k)}(σ(y)) → 0`. -/
theorem iteratedDeriv_theta4_edge (k : ℕ) :
    Tendsto (fun y : ℝ => ‖iteratedDeriv k (jacobiTheta₂ (1 / 2)) (edgePt y)‖) (𝓝[<] (π / 4)) (𝓝 0) := by
  set C₀ := ∑' n : ℤ, ‖jacobiTheta₂_term n (-I / 2) I‖
  have hcos : Tendsto (fun y : ℝ => Real.cos (2 * y)) (𝓝[<] (π / 4)) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have : Real.cos (2 * (π / 4)) = 0 := by rw [show 2 * (π / 4) = π / 2 by ring, Real.cos_pi_div_two]
      rw [← this]
      exact ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).tendsto _).mono_left
        nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ) < π / 4 by positivity)] with y hy
      show 0 < Real.cos (2 * y)
      apply Real.cos_pos_of_mem_Ioo; constructor <;> linarith [hy.1, hy.2, Real.pi_pos]
  have hdecay : Tendsto (fun h : ℝ => k.factorial * C₀ * 2 ^ ((k : ℝ) + 1 / 2) *
      ((1 / h) ^ ((k : ℝ) + 1 / 2) * Real.exp (-(π / 50) * (1 / h)))) (𝓝[>] 0) (𝓝 0) := by
    have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((k : ℝ) + 1 / 2) (π / 50) (by positivity)).comp
      tendsto_inv_nhdsGT_zero
    simpa [Function.comp_def] using h.const_mul (k.factorial * C₀ * 2 ^ ((k : ℝ) + 1 / 2))
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ (hdecay.comp hcos)
  have hsmall : ∀ᶠ y in 𝓝[<] (π / 4), Real.cos (2 * y) ≤ 2 / 25 ∧ 0 ≤ Real.sin (2 * y) := by
    have h1 := hcos.eventually (Ioo_mem_nhdsGT (show (0:ℝ) < 2 / 25 by norm_num))
    filter_upwards [h1, Ioo_mem_nhdsLT (show (0:ℝ) < π / 4 by positivity)] with y hy hy'
    refine ⟨hy.2.le, Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hy'.1]) (by linarith [hy'.2, Real.pi_pos])⟩
  filter_upwards [hsmall, hcos.eventually self_mem_nhdsWithin] with y ⟨hc, hs⟩ hpos
  have hpos' : 0 < Real.cos (2 * y) := hpos
  have him : (edgePt y).im = Real.cos (2 * y) := by
    simp only [edgePt, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, zero_mul, one_mul, zero_add]
  have hre : (edgePt y).re = 1 - Real.sin (2 * y) := by
    simp only [edgePt, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_im, zero_mul, one_mul, mul_zero, sub_zero, add_zero]
  have hsec : ‖edgePt y‖ ≤ 2 * (edgePt y).im := by
    rw [him]
    have hsq : ‖edgePt y‖ ^ 2 = 2 * (1 - Real.sin (2 * y)) := by
      rw [Complex.sq_norm, Complex.normSq_apply, hre, him]
      nlinarith [Real.sin_sq_add_cos_sq (2 * y)]
    have hle : ‖edgePt y‖ ^ 2 ≤ (2 * Real.cos (2 * y)) ^ 2 := by
      rw [hsq]; nlinarith [Real.sin_sq_add_cos_sq (2 * y), Real.sin_le_one (2 * y)]
    by_contra hcon
    push_neg at hcon
    nlinarith [norm_nonneg (edgePt y), hcon, hle, hpos']
  have hb := norm_iteratedDeriv_theta4_sector_le k (by rw [him]; exact hpos') (by rw [him]; exact hc) hsec
  rw [him] at hb
  refine hb.trans (le_of_eq ?_)
  set h := Real.cos (2 * y)
  have hh2 : (0 : ℝ) < h / 2 := by positivity
  have e1 : (h / 2) ^ (-(1 / 2 : ℝ)) / (h / 2) ^ k = 2 ^ ((k : ℝ) + 1 / 2) * (1 / h) ^ ((k : ℝ) + 1 / 2) := by
    rw [← Real.rpow_natCast, div_eq_mul_inv, ← Real.rpow_neg hh2.le, ← Real.rpow_add hh2,
      show (2 : ℝ) ^ ((k : ℝ) + 1 / 2) * (1 / h) ^ ((k : ℝ) + 1 / 2) = (2 * (1 / h)) ^ ((k : ℝ) + 1 / 2) by
        rw [Real.mul_rpow (by norm_num) (by positivity)],
      show 2 * (1 / h) = (h / 2)⁻¹ by field_simp, Real.inv_rpow hh2.le, ← Real.rpow_neg hh2.le]
    congr 1; ring
  calc (k.factorial : ℝ) * ((h / 2) ^ (-(1 / 2 : ℝ)) * Real.exp (-(π / 50) * (1 / h)) * C₀) / (h / 2) ^ k
      = k.factorial * C₀ * ((h / 2) ^ (-(1 / 2 : ℝ)) / (h / 2) ^ k) * Real.exp (-(π / 50) * (1 / h)) := by ring
    _ = _ := by rw [e1]; simp only [Function.comp]; ring

/-! ## Step 2b: Pólya's kernel off the real line -/

/-- **The θ-derivative series**: `θ^{(k)}(0, τ) = Σ_n (π i n²)^k e^{π i n² τ}` on the upper half-plane. -/
theorem iteratedDeriv_jacobiTheta₂_zero (k : ℕ) {τ : ℂ} (hτ : 0 < τ.im) :
    HasSum (fun n : ℤ => (π * I * (n : ℂ) ^ 2) ^ k * jacobiTheta₂_term n 0 τ)
      (iteratedDeriv k (jacobiTheta₂ 0) τ) := by
  induction k generalizing τ with
  | zero =>
    simpa [iteratedDeriv_zero] using hasSum_jacobiTheta₂_term 0 hτ
  | succ k ih =>
    set T := τ.im / 2
    have hT : 0 < T := by positivity
    set U : Set ℂ := {w | T < w.im}
    have hU : IsOpen U := isOpen_lt continuous_const Complex.continuous_im
    have hτU : τ ∈ U := by show T < τ.im; simp only [T]; linarith
    have heq : iteratedDeriv k (jacobiTheta₂ 0) =ᶠ[𝓝 τ]
        fun w => ∑' n : ℤ, (π * I * (n : ℂ) ^ 2) ^ k * jacobiTheta₂_term n 0 w := by
      filter_upwards [hU.mem_nhds hτU] with w hw
      exact ((ih (hT.trans hw)).tsum_eq).symm
    rw [iteratedDeriv_succ, heq.deriv_eq]
    have hterm : ∀ n : ℤ, ∀ w, HasDerivAt (fun w => (π * I * (n : ℂ) ^ 2) ^ k * jacobiTheta₂_term n 0 w)
        ((π * I * (n : ℂ) ^ 2) ^ (k + 1) * jacobiTheta₂_term n 0 w) w := by
      intro n w
      have h := ((hasDerivAt_id w).const_mul (π * I * (n : ℂ) ^ 2)).const_add (2 * π * I * n * 0) |>.cexp
      have h2 := h.const_mul ((π * I * (n : ℂ) ^ 2) ^ k)
      refine HasDerivAt.congr_deriv h2 ?_
      simp only [jacobiTheta₂_term, id, mul_one, pow_succ]; ring
    have hsum := hasSum_deriv_of_summable_norm (U := U) (z := τ)
      (u := fun n : ℤ => ((π * n ^ 2) ^ k : ℝ) * Real.exp (-π * (T * n ^ 2 - 2 * 0 * |n|)))
      ?_ (fun n => fun w _ => (hterm n w).differentiableAt.differentiableWithinAt) hU ?_ hτU
    · have e : (fun n : ℤ => deriv (fun w => (π * I * (n : ℂ) ^ 2) ^ k * jacobiTheta₂_term n 0 w) τ) =
          fun n : ℤ => (π * I * (n : ℂ) ^ 2) ^ (k + 1) * jacobiTheta₂_term n 0 τ :=
        funext fun n => (hterm n τ).deriv
      rw [e] at hsum; exact hsum
    · have := (summable_pow_mul_jacobiTheta₂_term_bound 0 hT (2 * k)).mul_left (π ^ k)
      refine this.congr fun n => ?_
      rw [mul_pow, ← pow_mul, ← mul_assoc]
      congr 2
      push_cast; rw [pow_mul, pow_mul, sq_abs]
    · intro n w hw
      rw [norm_mul, norm_pow, norm_jacobiTheta₂_term]
      have hw' : T < w.im := hw
      gcongr
      · simp [Complex.norm_real, abs_of_pos Real.pi_pos]
      · simp only [Complex.zero_im, mul_zero, sub_zero, zero_mul]
        have : 0 ≤ (n : ℝ) ^ 2 := sq_nonneg _
        nlinarith [mul_le_mul_of_nonneg_left hw'.le (mul_nonneg Real.pi_pos.le this)]

/-- **Pólya's kernel continued off the real line**: `Φ(w) = −e^{9w/2} θ''(0, i e^{2w}) + (3i/2) e^{5w/2} θ'(0, i e^{2w})`. -/
noncomputable def PhiC (w : ℂ) : ℂ :=
  -cexp (9 * w / 2) * iteratedDeriv 2 (jacobiTheta₂ 0) (I * cexp (2 * w))
    + 3 * I / 2 * cexp (5 * w / 2) * iteratedDeriv 1 (jacobiTheta₂ 0) (I * cexp (2 * w))

/-- On the real line `PhiC` is Pólya's series `Σ_{n ≥ 0} (2π²n⁴e^{9u/2} − 3πn²e^{5u/2}) e^{−πn²e^{2u}}`. -/
theorem PhiC_ofReal (u : ℝ) :
    HasSum (fun n : ℕ => (((2 * π ^ 2 * (n : ℝ) ^ 4 * Real.exp (9 * u / 2)
      - 3 * π * (n : ℝ) ^ 2 * Real.exp (5 * u / 2)) * Real.exp (-(π * (n : ℝ) ^ 2 * Real.exp (2 * u))) : ℝ) : ℂ))
      (PhiC u) := by
  have hτ : 0 < (I * cexp (2 * (u : ℂ))).im := by
    rw [show (2 : ℂ) * u = ((2 * u : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_exp, Complex.mul_im,
      Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, one_mul, zero_add]
    exact Real.exp_pos _
  have h2 := (iteratedDeriv_jacobiTheta₂_zero 2 hτ).mul_left (-cexp (9 * (u : ℂ) / 2))
  have h1 := (iteratedDeriv_jacobiTheta₂_zero 1 hτ).mul_left (3 * I / 2 * cexp (5 * (u : ℂ) / 2))
  set g : ℤ → ℂ := fun n => (((π ^ 2 * (n : ℝ) ^ 4 * Real.exp (9 * u / 2)
      - 3 / 2 * π * (n : ℝ) ^ 2 * Real.exp (5 * u / 2)) * Real.exp (-(π * (n : ℝ) ^ 2 * Real.exp (2 * u))) : ℝ) : ℂ)
  have hg : HasSum g (PhiC u) := by
    refine (h2.add h1).congr_fun fun n => ?_
    simp only [g, jacobiTheta₂_term]
    have e1 : cexp (2 * π * I * n * 0 + π * I * n ^ 2 * (I * cexp (2 * u))) =
        ((Real.exp (-(π * (n : ℝ) ^ 2 * Real.exp (2 * u))) : ℝ) : ℂ) := by
      rw [Complex.ofReal_exp]; congr 1; push_cast
      rw [show (2 : ℂ) * u = ((2 * u : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_exp]
      push_cast; ring_nf; rw [Complex.I_sq]; ring
    rw [e1]; push_cast
    set E := cexp (-(π * (n : ℂ) ^ 2 * cexp (2 * u)))
    linear_combination (π ^ 2 * (n : ℂ) ^ 4 * cexp (9 * u / 2) * E
      - 3 / 2 * π * (n : ℂ) ^ 2 * cexp (5 * u / 2) * E) * Complex.I_sq
  have hn := hg.nat_add_neg
  have hg0 : g 0 = 0 := by simp [g]
  rw [hg0, add_zero] at hn
  refine hn.congr_fun fun n => ?_
  simp only [g, Int.cast_neg, Int.cast_natCast, even_two.neg_pow, show (4 : ℕ) = 2 * 2 from rfl,
    pow_mul]
  push_cast; ring

/-- **The cusp sector near the edge**: for `ε ≤ 1/40` and `‖η‖ ≤ ε/4`, `σ = 1 − e^{−2iε + η}` has
`ε ≤ Im σ ≤ 3ε`, `Im σ ≤ 2/25` and `‖σ‖ ≤ 2 Im σ`. -/
theorem sigma_sector {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1 / 40) {η : ℂ} (hη : ‖η‖ ≤ ε / 4) :
    ε ≤ (1 - cexp (-2 * I * ε + η)).im ∧ (1 - cexp (-2 * I * ε + η)).im ≤ 3 * ε ∧
      (1 - cexp (-2 * I * ε + η)).im ≤ 2 / 25 ∧
      ‖1 - cexp (-2 * I * ε + η)‖ ≤ 2 * (1 - cexp (-2 * I * ε + η)).im := by
  set ξ := -2 * I * ε + η
  have hξ : ‖ξ‖ ≤ 2 * ε + ε / 4 := by
    refine (norm_add_le _ _).trans ?_
    have : ‖-2 * I * (ε : ℂ)‖ = 2 * ε := by
      simp [Complex.norm_real, abs_of_pos hε]
    rw [this]; linarith
  have hξ1 : ‖ξ‖ ≤ 1 := by linarith
  set R := cexp ξ - 1 - ξ
  have hR : ‖R‖ ≤ ‖ξ‖ ^ 2 := Complex.norm_exp_sub_one_sub_id_le hξ1
  have hσ : 1 - cexp ξ = -ξ - R := by simp only [R]; ring
  have hξim : ξ.im = -2 * ε + η.im := by simp [ξ]
  have hηim := Complex.abs_im_le_norm η
  have hRim := Complex.abs_im_le_norm R
  have hRsq : ‖R‖ ≤ (9 / 4 * ε) ^ 2 := hR.trans (by
    have := norm_nonneg ξ; nlinarith)
  have him : (1 - cexp ξ).im = 2 * ε - η.im - R.im := by
    rw [hσ, Complex.sub_im, Complex.neg_im, hξim]; ring
  have hnorm : ‖1 - cexp ξ‖ ≤ 9 / 4 * ε + (9 / 4 * ε) ^ 2 := by
    rw [hσ]; refine (norm_sub_le _ _).trans ?_; rw [norm_neg]; linarith
  rw [him] at *
  have a1 := abs_le.mp hηim
  have a2 := abs_le.mp hRim
  refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩

/-- `θ(0, ·)` is `Θ₄` moved to the cusp at `−1`, derivative by derivative. -/
theorem iteratedDeriv_theta_zero_eq (j : ℕ) (τ : ℂ) :
    iteratedDeriv j (jacobiTheta₂ 0) τ = iteratedDeriv j (jacobiTheta₂ (1 / 2)) (τ + 1) := by
  have : jacobiTheta₂ 0 = fun τ => jacobiTheta₂ (1 / 2) (τ + 1) :=
    funext fun τ => by rw [← theta_shift_half, add_sub_cancel_right]
  rw [this, iteratedDeriv_comp_add_const]

/-- The sector bound with natural powers: `‖Θ₄^{(j)}(σ)‖ ≤ j! C₀ (2/h)^{j+1} e^{−π/(50h)}`, `h = Im σ`. -/
theorem norm_iteratedDeriv_theta4_sector_le' (j : ℕ) {σ : ℂ} (hσ : 0 < σ.im) (hsmall : σ.im ≤ 2 / 25)
    (hsec : ‖σ‖ ≤ 2 * σ.im) :
    ‖iteratedDeriv j (jacobiTheta₂ (1 / 2)) σ‖ ≤
      j.factorial * (∑' n : ℤ, ‖jacobiTheta₂_term n (-I / 2) I‖) * (2 / σ.im) ^ (j + 1) *
        Real.exp (-(π / 50) * (1 / σ.im)) := by
  refine (norm_iteratedDeriv_theta4_sector_le j hσ hsmall hsec).trans (le_of_eq_of_le rfl ?_)
  set h := σ.im
  set C₀ := ∑' n : ℤ, ‖jacobiTheta₂_term n (-I / 2) I‖
  have hC₀ : 0 ≤ C₀ := tsum_nonneg fun n => norm_nonneg _
  have hh2 : 0 < h / 2 := by positivity
  have hle : (h / 2) ^ (-(1 / 2 : ℝ)) ≤ 2 / h := by
    have := Real.rpow_le_rpow_of_exponent_ge hh2 (by linarith) (show (-1 : ℝ) ≤ -(1 / 2) by norm_num)
    rwa [Real.rpow_neg_one, inv_div] at this
  have hpow : (2 / h) ^ (j + 1) = (2 / h) * (1 / (h / 2) ^ j) := by
    rw [pow_succ, one_div, ← inv_pow, inv_div]; ring
  rw [hpow]
  have hE := (Real.exp_pos (-(π / 50) * (1 / h))).le
  have hpj : 0 < (h / 2) ^ j := pow_pos hh2 j
  rw [div_eq_mul_one_div]
  have := mul_le_mul_of_nonneg_right hle (mul_nonneg (mul_nonneg hE hC₀) (one_div_pos.mpr hpj).le)
  calc (j.factorial : ℝ) * ((h / 2) ^ (-(1 / 2 : ℝ)) * Real.exp (-(π / 50) * (1 / h)) * C₀) * (1 / (h / 2) ^ j)
      = j.factorial * ((h / 2) ^ (-(1 / 2 : ℝ)) * (Real.exp (-(π / 50) * (1 / h)) * C₀ * (1 / (h / 2) ^ j))) := by
        ring
    _ ≤ j.factorial * (2 / h * (Real.exp (-(π / 50) * (1 / h)) * C₀ * (1 / (h / 2) ^ j))) := by gcongr
    _ = _ := by ring

/-- At `w = iy + ζ` the θ-argument of Φ, moved to the cusp, is `1 − e^{−2i(π/4 − y) + 2ζ}`. -/
theorem edge_sigma_eq (y : ℝ) (ζ : ℂ) :
    I * cexp (2 * (I * y + ζ)) + 1 = 1 - cexp (-2 * I * ((π / 4 - y : ℝ) : ℂ) + 2 * ζ) := by
  have : 2 * (I * y + ζ) = π / 2 * I + (-2 * I * ((π / 4 - y : ℝ) : ℂ) + 2 * ζ) := by push_cast; ring
  rw [this, Complex.exp_add, Complex.exp_pi_div_two_mul_I]
  linear_combination cexp (-2 * I * ((π / 4 - y : ℝ) : ℂ) + 2 * ζ) * Complex.I_sq

/-- **Φ is exponentially small near its edge point `iπ/4`**: within `ε/8` of `i(π/4 − ε)`,
`‖Φ(w)‖ ≤ 4e C₀ (2/ε)³ e^{−π/(150ε)}` (and `w` is inside Φ's strip). -/
theorem norm_PhiC_near_edge {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1 / 40) {w : ℂ}
    (hw : ‖w - I * ((π / 4 - ε : ℝ) : ℂ)‖ ≤ ε / 8) :
    0 < (I * cexp (2 * w)).im ∧
      ‖PhiC w‖ ≤ 4 * Real.exp 1 * (∑' n : ℤ, ‖jacobiTheta₂_term n (-I / 2) I‖) * (2 / ε) ^ 3 *
        Real.exp (-(π / 150) * (1 / ε)) := by
  set C₀ := ∑' n : ℤ, ‖jacobiTheta₂_term n (-I / 2) I‖
  have hC₀ : 0 ≤ C₀ := tsum_nonneg fun n => norm_nonneg _
  set ζ := w - I * ((π / 4 - ε : ℝ) : ℂ)
  have hwζ : w = I * ((π / 4 - ε : ℝ) : ℂ) + ζ := by simp only [ζ]; ring
  have hη : ‖2 * ζ‖ ≤ ε / 4 := by rw [norm_mul]; norm_num; linarith
  obtain ⟨hlo, hhi, hsm, hsec⟩ := sigma_sector hε hε1 hη
  have hσ : I * cexp (2 * w) + 1 = 1 - cexp (-2 * I * ε + 2 * ζ) := by
    rw [hwζ, edge_sigma_eq]; congr 3; push_cast; ring
  set σ := 1 - cexp (-2 * I * ε + 2 * ζ)
  have hτim : (I * cexp (2 * w)).im = σ.im := by
    rw [← hσ, Complex.add_im, Complex.one_im, add_zero]
  have hpos : 0 < σ.im := by linarith
  refine ⟨hτim ▸ hpos, ?_⟩
  -- the two θ-derivatives
  have hθ : ∀ j : ℕ, ‖iteratedDeriv j (jacobiTheta₂ 0) (I * cexp (2 * w))‖ ≤
      j.factorial * C₀ * (2 / ε) ^ (j + 1) * Real.exp (-(π / 150) * (1 / ε)) := by
    intro j
    rw [iteratedDeriv_theta_zero_eq, hσ]
    refine (norm_iteratedDeriv_theta4_sector_le' j hpos hsm hsec).trans ?_
    have h1 : (2 / σ.im) ^ (j + 1) ≤ (2 / ε) ^ (j + 1) :=
      pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_left (by norm_num) hε hlo) _
    have h2 : Real.exp (-(π / 50) * (1 / σ.im)) ≤ Real.exp (-(π / 150) * (1 / ε)) := by
      apply Real.exp_le_exp.mpr
      have : 1 / (3 * ε) ≤ 1 / σ.im := one_div_le_one_div_of_le hpos hhi
      have hp := Real.pi_pos
      have e : -(π / 150) * (1 / ε) = -(π / 50) * (1 / (3 * ε)) := by field_simp; ring
      rw [e]; nlinarith
    have hf : (0 : ℝ) ≤ j.factorial * C₀ := by positivity
    gcongr
  -- the exponential prefactors
  have hre : |w.re| ≤ ε / 8 := by
    have : w.re = ζ.re := by rw [hwζ]; simp
    rw [this]; exact (Complex.abs_re_le_norm ζ).trans hw
  have hexp : ∀ c : ℝ, 0 ≤ c → c ≤ 9 / 2 → ‖cexp (c * w)‖ ≤ Real.exp 1 := by
    intro c hc0 hc
    rw [Complex.norm_exp, Real.exp_le_exp]
    have : (c * w).re = c * w.re := by simp
    rw [this]
    have := (abs_le.mp hre).2
    nlinarith
  have e9 : cexp (9 * w / 2) = cexp ((9 / 2 : ℝ) * w) := by congr 1; push_cast; ring
  have e5 : cexp (5 * w / 2) = cexp ((5 / 2 : ℝ) * w) := by congr 1; push_cast; ring
  set E := Real.exp (-(π / 150) * (1 / ε))
  have hE : 0 ≤ E := (Real.exp_pos _).le
  have hq : 1 ≤ 2 / ε := by rw [le_div_iff₀ hε]; linarith
  have hq2 : (2 / ε) ^ 2 ≤ (2 / ε) ^ 3 := pow_le_pow_right₀ hq (by norm_num)
  have h9 := hexp (9 / 2) (by norm_num) le_rfl
  have h5 := hexp (5 / 2) (by norm_num) (by norm_num)
  have t2 := hθ 2
  have t1 := hθ 1
  simp only [Nat.factorial, Nat.succ_eq_add_one, zero_add, mul_one, Nat.cast_one, one_mul,
    Nat.reduceAdd, Nat.cast_ofNat] at t1 t2
  unfold PhiC
  rw [e9, e5]
  calc ‖-cexp ((9 / 2 : ℝ) * w) * iteratedDeriv 2 (jacobiTheta₂ 0) (I * cexp (2 * w)) +
        3 * I / 2 * cexp ((5 / 2 : ℝ) * w) * iteratedDeriv 1 (jacobiTheta₂ 0) (I * cexp (2 * w))‖
      ≤ ‖cexp ((9 / 2 : ℝ) * w)‖ * ‖iteratedDeriv 2 (jacobiTheta₂ 0) (I * cexp (2 * w))‖ +
        3 / 2 * (‖cexp ((5 / 2 : ℝ) * w)‖ * ‖iteratedDeriv 1 (jacobiTheta₂ 0) (I * cexp (2 * w))‖) := by
        refine (norm_add_le _ _).trans (le_of_eq ?_)
        rw [norm_mul, norm_neg, norm_mul, norm_mul, norm_div, norm_mul]
        simp; ring
    _ ≤ Real.exp 1 * (2 * C₀ * (2 / ε) ^ 3 * E) + 3 / 2 * (Real.exp 1 * (C₀ * (2 / ε) ^ 2 * E)) := by
        gcongr
    _ ≤ 4 * Real.exp 1 * C₀ * (2 / ε) ^ 3 * E := by
        have := Real.exp_pos 1
        have : C₀ * (2 / ε) ^ 2 * E ≤ C₀ * (2 / ε) ^ 3 * E := by gcongr
        nlinarith [mul_nonneg (mul_nonneg hC₀ (pow_nonneg (by positivity : (0:ℝ) ≤ 2 / ε) 3)) hE]

/-- Φ is holomorphic on its strip `{w : Re e^{2w} > 0}`. -/
theorem differentiableOn_PhiC : DifferentiableOn ℂ PhiC {w | 0 < (I * cexp (2 * w)).im} := by
  have hH : IsOpen {τ : ℂ | 0 < τ.im} := isOpen_lt continuous_const Complex.continuous_im
  have hA : AnalyticOnNhd ℂ (jacobiTheta₂ 0) {τ | 0 < τ.im} :=
    DifferentiableOn.analyticOnNhd (fun τ hτ => (differentiableAt_jacobiTheta₂_snd 0 hτ).differentiableWithinAt) hH
  have hj : ∀ j : ℕ, ∀ τ : ℂ, 0 < τ.im → DifferentiableAt ℂ (iteratedDeriv j (jacobiTheta₂ 0)) τ := by
    intro j τ hτ
    rw [iteratedDeriv_eq_iterate]
    exact (hA.iterated_deriv j τ hτ).differentiableAt
  intro w hw
  have hg : DifferentiableAt ℂ (fun w : ℂ => I * cexp (2 * w)) w := by fun_prop
  apply DifferentiableAt.differentiableWithinAt
  have h2 := (hj 2 _ hw).comp w hg
  have h1 := (hj 1 _ hw).comp w hg
  exact ((DifferentiableAt.mul (show DifferentiableAt ℂ (fun w : ℂ => -cexp (9 * w / 2)) w by fun_prop) h2).add
    (DifferentiableAt.mul (show DifferentiableAt ℂ (fun w : ℂ => 3 * I / 2 * cexp (5 * w / 2)) w by fun_prop) h1) :)

/-- **At Φ's edge every derivative of Φ vanishes**: `Φ^{(k)}(iy) → 0` as `y → π/4⁻`. -/
theorem iteratedDeriv_PhiC_edge (k : ℕ) :
    Tendsto (fun y : ℝ => ‖iteratedDeriv k PhiC (I * y)‖) (𝓝[<] (π / 4)) (𝓝 0) := by
  set C₀ := ∑' n : ℤ, ‖jacobiTheta₂_term n (-I / 2) I‖
  set K := k.factorial * (4 * Real.exp 1 * C₀) * 8 ^ (k + 1)
  have hε : Tendsto (fun y : ℝ => π / 4 - y) (𝓝[<] (π / 4)) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have : Tendsto (fun y : ℝ => π / 4 - y) (𝓝 (π / 4)) (𝓝 (π / 4 - π / 4)) :=
        tendsto_const_nhds.sub tendsto_id
      rw [sub_self] at this; exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with y hy
      show 0 < π / 4 - y; linarith [show y < π / 4 from hy]
  have hdecay : Tendsto (fun ε : ℝ => K * ((1 / ε) ^ (((k + 3 : ℕ)) : ℝ) * Real.exp (-(π / 150) * (1 / ε))))
      (𝓝[>] 0) (𝓝 0) := by
    have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (((k + 3 : ℕ)) : ℝ) (π / 150) (by positivity)).comp
      tendsto_inv_nhdsGT_zero
    simpa [Function.comp_def] using h.const_mul K
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ (hdecay.comp hε)
  filter_upwards [Ioo_mem_nhdsLT (show π / 4 - 1 / 40 < π / 4 by linarith)] with y hy
  set ε := π / 4 - y
  have hε0 : 0 < ε := by simp only [ε]; linarith [hy.2]
  have hε1 : ε ≤ 1 / 40 := by simp only [ε]; linarith [hy.1]
  have hy' : (y : ℂ) = ((π / 4 - ε : ℝ) : ℂ) := by simp only [ε]; congr 1; ring
  set c := I * (y : ℂ)
  have hR : 0 < ε / 8 := by positivity
  have hsub : Metric.closedBall c (ε / 8) ⊆ {w | 0 < (I * cexp (2 * w)).im} := by
    intro z hz
    rw [Metric.mem_closedBall, dist_eq_norm] at hz
    have hz' : ‖z - I * ((π / 4 - ε : ℝ) : ℂ)‖ ≤ ε / 8 := by rw [← hy']; exact hz
    exact (norm_PhiC_near_edge hε0 hε1 hz').1
  have hdiff : DiffContOnCl ℂ PhiC (Metric.ball c (ε / 8)) := differentiableOn_PhiC.diffContOnCl_ball hsub
  have hsphere : ∀ z ∈ Metric.sphere c (ε / 8), ‖PhiC z‖ ≤
      4 * Real.exp 1 * C₀ * (2 / ε) ^ 3 * Real.exp (-(π / 150) * (1 / ε)) := by
    intro z hz
    rw [mem_sphere_iff_norm] at hz
    have hz' : ‖z - I * ((π / 4 - ε : ℝ) : ℂ)‖ ≤ ε / 8 := by rw [← hy']; exact hz.le
    exact (norm_PhiC_near_edge hε0 hε1 hz').2
  refine (norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le k hR hdiff hsphere).trans (le_of_eq ?_)
  simp only [Function.comp, Real.rpow_natCast]
  change _ = K * ((1 / ε) ^ (k + 3) * Real.exp (-(π / 150) * (1 / ε)))
  have key : ∀ C E x : ℝ, x ≠ 0 → (k.factorial : ℝ) * (4 * Real.exp 1 * C * (2 / x) ^ 3 * E) / (x / 8) ^ k =
      k.factorial * (4 * Real.exp 1 * C) * 8 ^ (k + 1) * ((1 / x) ^ (k + 3) * E) := by
    intro C E x hx
    rw [div_pow, one_div_pow, div_pow, pow_add, pow_succ]
    field_simp
    ring
  exact key C₀ _ ε hε0.ne'

/-- `PhiC` is the repo's Pólya kernel `RH.Thesis.Polya.Phi` on the real line. -/
theorem PhiC_eq_Phi (u : ℝ) : PhiC u = (RH.Thesis.Polya.Phi u : ℂ) := by
  rw [(PhiC_ofReal u).tsum_eq.symm, ← Complex.ofReal_tsum]
  rfl

/-! ## Step 3: the Fourier side -/

open scoped FourierTransform

theorem im_I_mul_cexp_two (w : ℂ) : (I * cexp (2 * w)).im = Real.exp (2 * w.re) * Real.cos (2 * w.im) := by
  simp [Complex.exp_re, Complex.mul_re, Complex.mul_im]

/-- Φ's strip `|Im w| < π/4`. -/
def PhiStrip : Set ℂ := {w | |w.im| < π / 4}

theorem isOpen_PhiStrip : IsOpen PhiStrip :=
  isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const

theorem PhiStrip_sub {w : ℂ} (hw : w ∈ PhiStrip) : 0 < (I * cexp (2 * w)).im := by
  rw [im_I_mul_cexp_two]
  have hw' := abs_lt.mp (show |w.im| < π / 4 from hw)
  exact mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩)

theorem analyticOnNhd_PhiC : AnalyticOnNhd ℂ PhiC PhiStrip :=
  (differentiableOn_PhiC.mono fun _ hw => PhiStrip_sub hw).analyticOnNhd isOpen_PhiStrip

/-- **Φ is even on its whole strip** (identity theorem from the real evenness `polya_even_vendored`). -/
theorem PhiC_neg {w : ℂ} (hw : w ∈ PhiStrip) : PhiC (-w) = PhiC w := by
  have hneg : ∀ w ∈ PhiStrip, -w ∈ PhiStrip := fun w hw => by
    show |(-w).im| < π / 4; rw [Complex.neg_im, abs_neg]; exact hw
  have hg : AnalyticOnNhd ℂ (fun w => PhiC (-w)) PhiStrip := fun w hw =>
    (analyticOnNhd_PhiC (-w) (hneg w hw)).comp (analyticAt_id.neg)
  have hconv : Convex ℝ PhiStrip := by
    intro a ha b hb s t hs ht hst
    show |(s • a + t • b).im| < π / 4
    have : (s • a + t • b).im = s * a.im + t * b.im := by simp
    rw [this]
    calc |s * a.im + t * b.im| ≤ s * |a.im| + t * |b.im| := by
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul, abs_mul, abs_of_nonneg hs, abs_of_nonneg ht]
      _ < π / 4 := by
          have ha' : |a.im| < π / 4 := ha
          have hb' : |b.im| < π / 4 := hb
          rcases eq_or_lt_of_le hs with h | h
          · subst h; simp at hst; subst hst; simpa using hb'
          · have e : s * (π / 4) + t * (π / 4) = π / 4 := by rw [← add_mul, hst, one_mul]
            linarith [mul_lt_mul_of_pos_left ha' h, mul_le_mul_of_nonneg_left hb'.le ht]
  have h0 : (0 : ℂ) ∈ PhiStrip := by show |(0 : ℂ).im| < π / 4; simp [Real.pi_pos]
  have hseq : Tendsto (fun n : ℕ => (((1 : ℝ) / (n + 1) : ℝ) : ℂ)) atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun n => ?_⟩
    · have := (Complex.continuous_ofReal.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat
      simpa [Function.comp_def] using this
    · show _ ≠ _; norm_cast; positivity
  have hfreq : ∃ᶠ z in 𝓝[≠] (0 : ℂ), PhiC (-z) = PhiC z := by
    refine hseq.frequently (Frequently.of_forall fun n => ?_)
    rw [← Complex.ofReal_neg, PhiC_eq_Phi, PhiC_eq_Phi, RH.Thesis.Polya.HZero.polya_even_vendored]
  exact (hg.eqOn_of_preconnected_of_frequently_eq analyticOnNhd_PhiC hconv.isPreconnected h0 hfreq hw)

/-- Far up the half-plane the θ-derivatives decay like `e^{−π Im τ}`: for `j ≥ 1`, `0 < c ≤ Im τ`,
`‖θ^{(j)}(0, τ)‖ ≤ e^{−π(Im τ − c/2)} Σ_n (πn²)^j e^{−πn² c/2}`. -/
theorem norm_iteratedDeriv_theta_zero_le {j : ℕ} (hj : 1 ≤ j) {c : ℝ} (hc : 0 < c) {τ : ℂ} (hs : c ≤ τ.im) :
    ‖iteratedDeriv j (jacobiTheta₂ 0) τ‖ ≤
      Real.exp (-π * (τ.im - c / 2)) * ∑' n : ℤ, (π * (n : ℝ) ^ 2) ^ j * Real.exp (-π * (n : ℝ) ^ 2 * (c / 2)) := by
  have hsum : Summable fun n : ℤ => (π * (n : ℝ) ^ 2) ^ j * Real.exp (-π * (n : ℝ) ^ 2 * (c / 2)) := by
    have := (summable_pow_mul_jacobiTheta₂_term_bound 0 (half_pos hc) (2 * j)).mul_left (π ^ j)
    refine this.congr fun n => ?_
    rw [mul_pow, ← pow_mul, ← mul_assoc]
    congr 2
    · push_cast; rw [pow_mul, pow_mul, sq_abs]
    · ring
  refine (iteratedDeriv_jacobiTheta₂_zero j (hc.trans_le hs)).norm_le_of_bounded (hsum.hasSum.mul_left _) fun n => ?_
  rw [norm_mul, norm_pow, norm_jacobiTheta₂_term]
  have hn : ‖(π : ℂ) * I * (n : ℂ) ^ 2‖ = π * (n : ℝ) ^ 2 := by
    simp [Complex.norm_real, abs_of_pos Real.pi_pos]
  rw [hn]
  rcases eq_or_ne n 0 with rfl | hn0
  · simp [zero_pow (by omega : j ≠ 0)]
  · have hn1 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by
      have : (1 : ℤ) ≤ n ^ 2 := by nlinarith [Int.one_le_abs hn0, sq_abs n]
      exact_mod_cast this
    rw [show Real.exp (-π * (τ.im - c / 2)) * ((π * (n : ℝ) ^ 2) ^ j * Real.exp (-π * (n : ℝ) ^ 2 * (c / 2))) =
      (π * (n : ℝ) ^ 2) ^ j * (Real.exp (-π * (τ.im - c / 2)) * Real.exp (-π * (n : ℝ) ^ 2 * (c / 2))) by ring,
      ← Real.exp_add]
    gcongr
    simp only [Complex.zero_im, mul_zero, sub_zero]
    have := Real.pi_pos
    nlinarith [mul_nonneg (mul_nonneg this.le (by linarith : (0:ℝ) ≤ (n : ℝ) ^ 2 - 1))
      (by linarith : (0:ℝ) ≤ τ.im - c / 2)]

/-- **Φ decays along its strip**: on `|Im w| ≤ y₁ < π/4`, `‖Φ(w)‖ ≤ K e^{−|Re w|}`. -/
theorem PhiC_decay {y₁ : ℝ} (hy0 : 0 ≤ y₁) (hy1 : y₁ < π / 4) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ w : ℂ, |w.im| ≤ y₁ → ‖PhiC w‖ ≤ K * Real.exp (-|w.re|) := by
  set c := Real.cos (2 * y₁)
  have hc : 0 < c := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩
  set S : ℕ → ℝ := fun j => ∑' n : ℤ, (π * (n : ℝ) ^ 2) ^ j * Real.exp (-π * (n : ℝ) ^ 2 * (c / 2))
  have hS : ∀ j, 0 ≤ S j := fun j => tsum_nonneg fun n => by positivity
  set L := 121 / (32 * π * c)
  set K := (S 2 + 3 / 2 * S 1) * (Real.exp (π * c / 2) * Real.exp L)
  have hK : 0 ≤ K := by have := hS 1; have := hS 2; positivity
  have main : ∀ w : ℂ, |w.im| ≤ y₁ → 0 ≤ w.re → ‖PhiC w‖ ≤ K * Real.exp (-w.re) := by
    intro w hw hu
    set u := w.re
    have hcos : c ≤ Real.cos (2 * w.im) := by
      rw [← Real.cos_abs (2 * w.im)]
      apply Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos])
      rw [abs_mul, abs_two]; linarith
    set s := (I * cexp (2 * w)).im
    have hs : s = Real.exp (2 * u) * Real.cos (2 * w.im) := im_I_mul_cexp_two w
    have he : 1 + 2 * u + (2 * u) ^ 2 / 2 ≤ Real.exp (2 * u) := Real.quadratic_le_exp_of_nonneg (by linarith)
    have hse : c * Real.exp (2 * u) ≤ s := by
      rw [hs, mul_comm]; exact mul_le_mul_of_nonneg_left hcos (Real.exp_pos _).le
    have hcs : c ≤ s := by nlinarith
    have t2 := norm_iteratedDeriv_theta_zero_le (by norm_num : 1 ≤ 2) hc hcs
    have t1 := norm_iteratedDeriv_theta_zero_le le_rfl hc hcs
    set X := Real.exp (-π * (s - c / 2))
    have key : Real.exp (9 * u / 2) * X ≤ Real.exp (π * c / 2) * Real.exp L * Real.exp (-u) := by
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
      have hp := Real.pi_pos
      have hpc : 0 < π * c := mul_pos hp hc
      have hsq : 0 ≤ 2 * π * c * (u - 11 / (8 * π * c)) ^ 2 := by positivity
      have hL : 2 * π * c * (u - 11 / (8 * π * c)) ^ 2 = 2 * π * c * u ^ 2 - 11 / 2 * u + L := by
        simp only [L]; field_simp; ring
      nlinarith [mul_le_mul_of_nonneg_left hse hp.le]
    have n9 : ‖cexp (9 * w / 2)‖ = Real.exp (9 * u / 2) := by rw [Complex.norm_exp]; simp [u]
    have n5 : ‖cexp (5 * w / 2)‖ ≤ Real.exp (9 * u / 2) := by
      rw [Complex.norm_exp, Real.exp_le_exp]; simp [u]; linarith
    have hX : 0 ≤ X := (Real.exp_pos _).le
    unfold PhiC
    calc ‖-cexp (9 * w / 2) * iteratedDeriv 2 (jacobiTheta₂ 0) (I * cexp (2 * w)) +
          3 * I / 2 * cexp (5 * w / 2) * iteratedDeriv 1 (jacobiTheta₂ 0) (I * cexp (2 * w))‖
        ≤ ‖cexp (9 * w / 2)‖ * ‖iteratedDeriv 2 (jacobiTheta₂ 0) (I * cexp (2 * w))‖ +
          3 / 2 * (‖cexp (5 * w / 2)‖ * ‖iteratedDeriv 1 (jacobiTheta₂ 0) (I * cexp (2 * w))‖) := by
          refine (norm_add_le _ _).trans (le_of_eq ?_)
          rw [norm_mul, norm_neg, norm_mul, norm_mul, norm_div, norm_mul]
          simp; ring
      _ ≤ Real.exp (9 * u / 2) * (X * S 2) + 3 / 2 * (Real.exp (9 * u / 2) * (X * S 1)) := by
          rw [n9]; gcongr
      _ = (S 2 + 3 / 2 * S 1) * (Real.exp (9 * u / 2) * X) := by ring
      _ ≤ (S 2 + 3 / 2 * S 1) * (Real.exp (π * c / 2) * Real.exp L * Real.exp (-u)) := by
          have := hS 1; have := hS 2; gcongr
      _ = K * Real.exp (-u) := by simp only [K]; ring
  refine ⟨K, hK, fun w hw => ?_⟩
  rcases le_or_gt 0 w.re with hu | hu
  · rw [abs_of_nonneg hu]; exact main w hw hu
  · have hmem : w ∈ PhiStrip := lt_of_le_of_lt hw hy1
    rw [← PhiC_neg hmem, abs_of_neg hu]
    have := main (-w) (by rw [Complex.neg_im, abs_neg]; exact hw) (by rw [Complex.neg_re]; linarith)
    rwa [Complex.neg_re] at this

/-- **The horizontal contour shift** (the repo's `vertical_line_shift`, rotated by `i`). -/
theorem horizontal_line_shift {f : ℂ → ℂ} {a b : ℝ} (hab : a ≤ b)
    (hf : ∀ s : ℂ, a ≤ s.im → s.im ≤ b → DifferentiableAt ℂ f s)
    {φ : ℝ → ℝ} (hφ : MeasureTheory.Integrable φ) (hbound : ∀ u y : ℝ, a ≤ y → y ≤ b → ‖f (u + y * I)‖ ≤ φ u)
    (hφtop : Tendsto φ atTop (𝓝 0)) (hφbot : Tendsto φ atBot (𝓝 0)) :
    ∫ u : ℝ, f (u + b * I) = ∫ u : ℝ, f (u + a * I) := by
  have hrot : ∀ σ t : ℝ, I * ((σ : ℂ) + t * I) = ((-t : ℝ) : ℂ) + σ * I := by
    intro σ t; push_cast; linear_combination (t : ℂ) * Complex.I_sq
  have h := P2MW.S_Zeta23_WeilEF_vertical_line_shift.solution (f := fun s => f (I * s)) hab
    (fun s h1 h2 => by
      have : (I * s).im = s.re := by simp
      exact (hf (I * s) (this ▸ h1) (this ▸ h2)).comp s (differentiableAt_id.const_mul I))
    (φ := fun t => φ (-t)) hφ.comp_neg
    (fun σ t h1 h2 => by rw [hrot]; exact hbound _ _ h1 h2)
    (hφbot.comp tendsto_neg_atTop_atBot) (hφtop.comp tendsto_neg_atBot_atTop)
  simp only [hrot] at h
  have e : ∀ c : ℝ, ∫ t : ℝ, f (((-t : ℝ) : ℂ) + c * I) = ∫ u : ℝ, f (u + c * I) := fun c =>
    MeasureTheory.integral_neg_eq_self (fun u : ℝ => f (u + c * I)) _
  rw [e, e] at h
  exact h

theorem exp_neg_abs_le (x : ℝ) : Real.exp (-|x|) ≤ 2 * (1 + x ^ 2)⁻¹ := by
  have h := Real.quadratic_le_exp_of_nonneg (abs_nonneg x)
  rw [Real.exp_neg, sq_abs] at *
  rw [inv_le_iff_one_le_mul₀' (Real.exp_pos _)]
  rw [← sq_abs] at h
  have : (1 + x ^ 2) ≤ 2 * Real.exp |x| := by nlinarith [abs_nonneg x, sq_abs x]
  have hpos : 0 < 1 + x ^ 2 := by positivity
  calc 1 = (1 + x ^ 2) * (1 + x ^ 2)⁻¹ := by field_simp
    _ ≤ (2 * Real.exp |x|) * (1 + x ^ 2)⁻¹ := by gcongr
    _ = Real.exp |x| * (2 * (1 + x ^ 2)⁻¹) := by ring

theorem differentiableAt_PhiC {s : ℂ} (hs : s ∈ PhiStrip) : DifferentiableAt ℂ PhiC s :=
  (analyticOnNhd_PhiC s hs).differentiableAt

theorem tendsto_inv_one_add_sq_atTop : Tendsto (fun u : ℝ => (1 + u ^ 2)⁻¹) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_left _ 1 (tendsto_pow_atTop two_ne_zero))

theorem tendsto_inv_one_add_sq_atBot : Tendsto (fun u : ℝ => (1 + u ^ 2)⁻¹) atBot (𝓝 0) := by
  have := tendsto_inv_one_add_sq_atTop.comp tendsto_neg_atBot_atTop
  simpa [Function.comp_def, neg_sq] using this

/-- **Shifting Φ's Fourier integral to the line `Im w = y`**: `𝓕[Φ(· + iy)](ξ) = e^{−2πξy} 𝓕[Φ](ξ)`. -/
theorem fourier_PhiC_shift {y : ℝ} (hy : |y| < π / 4) (ξ : ℝ) :
    𝓕 (fun u : ℝ => PhiC (u + y * I)) ξ = Real.exp (-2 * π * ξ * y) * 𝓕 (fun u : ℝ => PhiC u) ξ := by
  obtain ⟨K, hK, hdec⟩ := PhiC_decay (abs_nonneg y) hy
  set f : ℂ → ℂ := fun w => cexp (-2 * π * I * ξ * w) * PhiC w
  have hfd : ∀ s : ℂ, |s.im| ≤ |y| → DifferentiableAt ℂ f s := fun s hs =>
    (by fun_prop : DifferentiableAt ℂ (fun w : ℂ => cexp (-2 * π * I * ξ * w)) s).mul
      (differentiableAt_PhiC (lt_of_le_of_lt hs hy))
  set φ : ℝ → ℝ := fun u => Real.exp (2 * π * |ξ| * |y|) * K * (2 * (1 + u ^ 2)⁻¹)
  have hφ : MeasureTheory.Integrable φ := (integrable_inv_one_add_sq.const_mul 2).const_mul _
  have hfu : ∀ u t : ℝ, f (u + t * I) =
      cexp (((-2 * π * u * ξ : ℝ) : ℂ) * I) * (Real.exp (2 * π * ξ * t) * PhiC (u + t * I)) := by
    intro u t
    simp only [f]
    rw [Complex.ofReal_exp, ← mul_assoc, ← Complex.exp_add]
    congr 2; push_cast; linear_combination (-2 * π * ξ * t : ℂ) * Complex.I_sq
  have hbound : ∀ u t : ℝ, |t| ≤ |y| → ‖f (u + t * I)‖ ≤ φ u := by
    intro u t ht
    rw [hfu, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    have h1 : Real.exp (2 * π * ξ * t) ≤ Real.exp (2 * π * |ξ| * |y|) := by
      apply Real.exp_le_exp.mpr
      have := Real.pi_pos
      have : ξ * t ≤ |ξ| * |y| := (le_abs_self _).trans (by rw [abs_mul]; gcongr)
      nlinarith
    have h2 := hdec (u + t * I) (by simpa using ht)
    have h3 : Real.exp (-|(u + t * I : ℂ).re|) ≤ 2 * (1 + u ^ 2)⁻¹ := by simpa using exp_neg_abs_le u
    calc Real.exp (2 * π * ξ * t) * ‖PhiC (u + t * I)‖
        ≤ Real.exp (2 * π * |ξ| * |y|) * (K * (2 * (1 + u ^ 2)⁻¹)) := by
          gcongr; exact h2.trans (mul_le_mul_of_nonneg_left h3 hK)
      _ = φ u := by simp only [φ]; ring
  have htop : Tendsto φ atTop (𝓝 0) := by
    simpa using (tendsto_inv_one_add_sq_atTop.const_mul 2).const_mul (Real.exp (2 * π * |ξ| * |y|) * K)
  have hbot : Tendsto φ atBot (𝓝 0) := by
    simpa using (tendsto_inv_one_add_sq_atBot.const_mul 2).const_mul (Real.exp (2 * π * |ξ| * |y|) * K)
  -- the shift between the lines 0 and y
  have hshift : ∫ u : ℝ, f (u + y * I) = ∫ u : ℝ, f (u + (0 : ℝ) * I) := by
    have hy1 := le_abs_self y
    have hy2 := neg_abs_le y
    have hy3 := abs_nonneg y
    rcases le_total 0 y with h0 | h0
    · have hd : ∀ s : ℂ, 0 ≤ s.im → s.im ≤ y → DifferentiableAt ℂ f s := fun s h1 h2 =>
        hfd s (abs_le.mpr ⟨by linarith, by linarith⟩)
      have hb : ∀ u t : ℝ, 0 ≤ t → t ≤ y → ‖f (u + t * I)‖ ≤ φ u := fun u t h1 h2 =>
        hbound u t (abs_le.mpr ⟨by linarith, by linarith⟩)
      exact horizontal_line_shift h0 hd hφ hb htop hbot
    · have hd : ∀ s : ℂ, y ≤ s.im → s.im ≤ 0 → DifferentiableAt ℂ f s := fun s h1 h2 =>
        hfd s (abs_le.mpr ⟨by linarith, by linarith⟩)
      have hb : ∀ u t : ℝ, y ≤ t → t ≤ 0 → ‖f (u + t * I)‖ ≤ φ u := fun u t h1 h2 =>
        hbound u t (abs_le.mpr ⟨by linarith, by linarith⟩)
      exact (horizontal_line_shift h0 hd hφ hb htop hbot).symm
  simp only [hfu, Complex.ofReal_zero, zero_mul, add_zero, mul_zero, Real.exp_zero, one_mul] at hshift
  rw [fourier_real_eq_integral_exp_smul, fourier_real_eq_integral_exp_smul]
  simp only [smul_eq_mul]
  have e : ∫ u : ℝ, cexp (((-2 * π * u * ξ : ℝ) : ℂ) * I) * (Real.exp (2 * π * ξ * y) * PhiC (u + y * I)) =
      Real.exp (2 * π * ξ * y) * ∫ u : ℝ, cexp (((-2 * π * u * ξ : ℝ) : ℂ) * I) * PhiC (u + y * I) := by
    rw [← MeasureTheory.integral_const_mul]; congr 1; funext u; ring
  rw [e] at hshift
  have h0f : ∀ u : ℝ, f u = cexp (((-2 * π * u * ξ : ℝ) : ℂ) * I) * PhiC u := by
    intro u; have := hfu u 0; simpa using this
  simp only [h0f] at hshift
  rw [← hshift, ← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add]
  simp

/-- Φ on a horizontal line inside the strip is dominated by `K · 2/(1+u²)`. -/
theorem PhiC_line_bound {y₁ : ℝ} (hy0 : 0 ≤ y₁) (hy1 : y₁ < π / 4) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ u t : ℝ, |t| ≤ y₁ → ‖PhiC (u + t * I)‖ ≤ K * (2 * (1 + u ^ 2)⁻¹) := by
  obtain ⟨K, hK, h⟩ := PhiC_decay hy0 hy1
  refine ⟨K, hK, fun u t ht => (h _ (by simpa using ht)).trans ?_⟩
  gcongr; simpa using exp_neg_abs_le u

theorem continuous_PhiC_line {y : ℝ} (hy : |y| < π / 4) : Continuous fun u : ℝ => PhiC (u + y * I) := by
  refine continuous_iff_continuousAt.mpr fun u => ?_
  have hmem : (u : ℂ) + y * I ∈ PhiStrip := by show |((u : ℂ) + y * I).im| < π / 4; simpa using hy
  exact ContinuousAt.comp (g := PhiC) (f := fun u : ℝ => (u : ℂ) + y * I) (differentiableAt_PhiC hmem).continuousAt
    (by fun_prop : Continuous fun u : ℝ => (u : ℂ) + y * I).continuousAt

theorem integrable_PhiC_line {y : ℝ} (hy : |y| < π / 4) :
    MeasureTheory.Integrable fun u : ℝ => PhiC (u + y * I) := by
  obtain ⟨K, hK, h⟩ := PhiC_line_bound (abs_nonneg y) hy
  exact ((integrable_inv_one_add_sq.const_mul 2).const_mul K).mono' (continuous_PhiC_line hy).aestronglyMeasurable
    (Eventually.of_forall fun u => h u y le_rfl)

theorem norm_fourier_le_integral_norm (g : ℝ → ℂ) (ξ : ℝ) : ‖𝓕 g ξ‖ ≤ ∫ u : ℝ, ‖g u‖ := by
  rw [fourier_real_eq_integral_exp_smul]
  refine (MeasureTheory.norm_integral_le_integral_norm _).trans (le_of_eq ?_)
  congr 1; funext u; rw [norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul]

/-- **Φ̂ decays exponentially**: for `0 ≤ y₂ < π/4`, `‖Φ̂(ξ)‖ ≤ M e^{−2π y₂ |ξ|}`. -/
theorem norm_fourier_PhiC_le {y₂ : ℝ} (hy0 : 0 ≤ y₂) (hy1 : y₂ < π / 4) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ ξ : ℝ, ‖𝓕 (fun u : ℝ => PhiC u) ξ‖ ≤ M * Real.exp (-2 * π * y₂ * |ξ|) := by
  obtain ⟨K, hK, h⟩ := PhiC_line_bound hy0 hy1
  refine ⟨K * (2 * π), by positivity, fun ξ => ?_⟩
  set y' := if 0 ≤ ξ then -y₂ else y₂
  have hy' : |y'| = y₂ := by simp only [y']; split_ifs <;> simp [abs_of_nonneg hy0]
  have he : -2 * π * ξ * y' = 2 * π * y₂ * |ξ| := by
    simp only [y']; split_ifs with hξ
    · rw [abs_of_nonneg hξ]; ring
    · rw [abs_of_neg (not_le.mp hξ)]; ring
  have hs := fourier_PhiC_shift (show |y'| < π / 4 by rw [hy']; exact hy1) ξ
  have hA : 𝓕 (fun u : ℝ => PhiC u) ξ =
      (Real.exp (-2 * π * y₂ * |ξ|) : ℂ) * 𝓕 (fun u : ℝ => PhiC (u + y' * I)) ξ := by
    rw [hs, he, ← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add]; simp
  have hL : ∫ u : ℝ, ‖PhiC (u + y' * I)‖ ≤ K * (2 * π) := by
    calc ∫ u : ℝ, ‖PhiC (u + y' * I)‖ ≤ ∫ u : ℝ, K * (2 * (1 + u ^ 2)⁻¹) :=
          MeasureTheory.integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
            ((integrable_inv_one_add_sq.const_mul 2).const_mul K)
            (Eventually.of_forall fun u => h u y' hy'.le)
      _ = K * (2 * π) := by rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
          integral_univ_inv_one_add_sq]
  rw [hA, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), mul_comm]
  exact mul_le_mul_of_nonneg_right ((norm_fourier_le_integral_norm _ ξ).trans hL) (Real.exp_pos _).le

/-- **Fourier inversion on the line `Im w = y`**: `Φ(iy) = ∫ e^{−2πξy} Φ̂(ξ) dξ` for `|y| < π/4`. -/
theorem PhiC_I_mul_eq {y : ℝ} (hy : |y| < π / 4) :
    PhiC (y * I) = ∫ ξ : ℝ, (Real.exp (-2 * π * ξ * y) : ℂ) * 𝓕 (fun u : ℝ => PhiC u) ξ := by
  set g : ℝ → ℂ := fun u => PhiC (u + y * I)
  have hgi : MeasureTheory.Integrable g := integrable_PhiC_line hy
  have hgc : Continuous g := continuous_PhiC_line hy
  have hFg : 𝓕 g = fun ξ => (Real.exp (-2 * π * ξ * y) : ℂ) * 𝓕 (fun u : ℝ => PhiC u) ξ :=
    funext fun ξ => fourier_PhiC_shift hy ξ
  set y₂ := (|y| + π / 4) / 2
  obtain ⟨M, hM, hA⟩ := norm_fourier_PhiC_le (y₂ := y₂) (by positivity) (by simp only [y₂]; linarith)
  set a := 2 * π * (y₂ - |y|)
  have ha : 0 < a := by have := Real.pi_pos; simp only [a, y₂]; nlinarith
  have hFc : Continuous (𝓕 g) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar (by fun_prop) hgi
  have hFi : MeasureTheory.Integrable (𝓕 g) := by
    have hmaj : MeasureTheory.Integrable fun ξ : ℝ => M * (2 * (1 + (a * ξ) ^ 2)⁻¹) :=
      ((integrable_inv_one_add_sq.comp_mul_left' ha.ne').const_mul 2).const_mul M
    refine hmaj.mono' hFc.aestronglyMeasurable (Eventually.of_forall fun ξ => ?_)
    rw [hFg]; simp only
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    have h1 : Real.exp (-2 * π * ξ * y) * Real.exp (-2 * π * y₂ * |ξ|) ≤ Real.exp (-|a * ξ|) := by
      rw [← Real.exp_add, Real.exp_le_exp, abs_mul, abs_of_pos ha]
      have : -(ξ * y) ≤ |ξ| * |y| := by rw [← abs_mul]; exact neg_le_abs _
      simp only [a]; nlinarith [Real.pi_pos]
    calc Real.exp (-2 * π * ξ * y) * ‖𝓕 (fun u : ℝ => PhiC u) ξ‖
        ≤ Real.exp (-2 * π * ξ * y) * (M * Real.exp (-2 * π * y₂ * |ξ|)) := by gcongr; exact hA ξ
      _ = M * (Real.exp (-2 * π * ξ * y) * Real.exp (-2 * π * y₂ * |ξ|)) := by ring
      _ ≤ M * (2 * (1 + (a * ξ) ^ 2)⁻¹) := mul_le_mul_of_nonneg_left (h1.trans (exp_neg_abs_le _)) hM
  have hinv := hgi.fourierInv_fourier_eq hFi hgc.continuousAt (v := 0)
  simp only [g, Complex.ofReal_zero, zero_add] at hinv
  rw [← hinv, fourierInv_eq', hFg]
  simp

/-- `|ξ|^m e^{−a|ξ|}` is integrable. -/
theorem integrable_pow_abs_mul_exp_neg {a : ℝ} (ha : 0 < a) (m : ℕ) :
    MeasureTheory.Integrable fun ξ : ℝ => |ξ| ^ m * Real.exp (-a * |ξ|) := by
  set C := (m.factorial : ℝ) * (2 / a) ^ m * 2
  have hmaj : MeasureTheory.Integrable fun ξ : ℝ => C * (1 + (a / 2 * ξ) ^ 2)⁻¹ :=
    (integrable_inv_one_add_sq.comp_mul_left' (by positivity)).const_mul C
  refine hmaj.mono' (by fun_prop : Continuous _).aestronglyMeasurable (Eventually.of_forall fun ξ => ?_)
  have hx : 0 ≤ a / 2 * |ξ| := by positivity
  have h1 := Real.pow_div_factorial_le_exp (x := a / 2 * |ξ|) hx m
  have hf : (0 : ℝ) < m.factorial := by exact_mod_cast m.factorial_pos
  have h2 : |ξ| ^ m ≤ m.factorial * (2 / a) ^ m * Real.exp (a / 2 * |ξ|) := by
    rw [div_le_iff₀ hf, mul_pow] at h1
    have : (2 / a) ^ m * (a / 2) ^ m = 1 := by rw [← mul_pow]; field_simp; simp
    nlinarith [pow_nonneg (abs_nonneg ξ) m, pow_pos (show 0 < 2 / a by positivity) m]
  have h3 : Real.exp (a / 2 * |ξ|) * Real.exp (-a * |ξ|) = Real.exp (-|a / 2 * ξ|) := by
    rw [← Real.exp_add, abs_mul, abs_of_pos (by positivity : 0 < a / 2)]; congr 1; ring
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  calc |ξ| ^ m * Real.exp (-a * |ξ|) ≤ m.factorial * (2 / a) ^ m * Real.exp (a / 2 * |ξ|) * Real.exp (-a * |ξ|) :=
        mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
    _ = m.factorial * (2 / a) ^ m * Real.exp (-|a / 2 * ξ|) := by rw [mul_assoc, h3]
    _ ≤ m.factorial * (2 / a) ^ m * (2 * (1 + (a / 2 * ξ) ^ 2)⁻¹) :=
        mul_le_mul_of_nonneg_left (exp_neg_abs_le _) (by positivity)
    _ = C * (1 + (a / 2 * ξ) ^ 2)⁻¹ := by simp only [C]; ring

/-- The Fourier transform of Pólya's kernel along the real line. -/
noncomputable def PhiHat (ξ : ℝ) : ℂ := 𝓕 (fun u : ℝ => PhiC u) ξ

theorem continuous_PhiHat : Continuous PhiHat := by
  have h : MeasureTheory.Integrable fun u : ℝ => PhiC u := by
    simpa using integrable_PhiC_line (y := 0) (by simp [Real.pi_pos])
  exact VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar (by fun_prop) h

/-- **Φ is the Fourier integral of Φ̂ on its whole strip**: `Φ(w) = ∫ e^{2πiξw} Φ̂(ξ) dξ`. -/
theorem PhiC_eq_integral {w : ℂ} (hw : w ∈ PhiStrip) :
    PhiC w = ∫ ξ : ℝ, cexp (2 * π * I * ξ * w) * PhiHat ξ := by
  set y := w.im
  have hy : |y| < π / 4 := hw
  set g : ℝ → ℂ := fun u => PhiC (u + y * I)
  have hgi : MeasureTheory.Integrable g := integrable_PhiC_line hy
  have hgc : Continuous g := continuous_PhiC_line hy
  have hFg : 𝓕 g = fun ξ => (Real.exp (-2 * π * ξ * y) : ℂ) * 𝓕 (fun u : ℝ => PhiC u) ξ :=
    funext fun ξ => fourier_PhiC_shift hy ξ
  set y₂ := (|y| + π / 4) / 2
  obtain ⟨M, hM, hA⟩ := norm_fourier_PhiC_le (y₂ := y₂) (by positivity) (by simp only [y₂]; linarith)
  set a := 2 * π * (y₂ - |y|)
  have ha : 0 < a := by have := Real.pi_pos; simp only [a, y₂]; nlinarith
  have hFc : Continuous (𝓕 g) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar (by fun_prop) hgi
  have hFi : MeasureTheory.Integrable (𝓕 g) := by
    have hmaj : MeasureTheory.Integrable fun ξ : ℝ => M * (2 * (1 + (a * ξ) ^ 2)⁻¹) :=
      ((integrable_inv_one_add_sq.comp_mul_left' ha.ne').const_mul 2).const_mul M
    refine hmaj.mono' hFc.aestronglyMeasurable (Eventually.of_forall fun ξ => ?_)
    rw [hFg]; simp only
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    have h1 : Real.exp (-2 * π * ξ * y) * Real.exp (-2 * π * y₂ * |ξ|) ≤ Real.exp (-|a * ξ|) := by
      rw [← Real.exp_add, Real.exp_le_exp, abs_mul, abs_of_pos ha]
      have : -(ξ * y) ≤ |ξ| * |y| := by rw [← abs_mul]; exact neg_le_abs _
      simp only [a]; nlinarith [Real.pi_pos]
    calc Real.exp (-2 * π * ξ * y) * ‖𝓕 (fun u : ℝ => PhiC u) ξ‖
        ≤ Real.exp (-2 * π * ξ * y) * (M * Real.exp (-2 * π * y₂ * |ξ|)) := by gcongr; exact hA ξ
      _ = M * (Real.exp (-2 * π * ξ * y) * Real.exp (-2 * π * y₂ * |ξ|)) := by ring
      _ ≤ M * (2 * (1 + (a * ξ) ^ 2)⁻¹) := mul_le_mul_of_nonneg_left (h1.trans (exp_neg_abs_le _)) hM
  have hinv := hgi.fourierInv_fourier_eq hFi hgc.continuousAt (v := w.re)
  simp only [g] at hinv
  rw [show (w.re : ℂ) + y * I = w from Complex.re_add_im w] at hinv
  rw [← hinv, fourierInv_eq', hFg]
  congr 1; funext ξ
  simp only [smul_eq_mul, PhiHat, inner, star_trivial, RCLike.re_to_real]
  rw [← mul_assoc, Complex.ofReal_exp, ← Complex.exp_add]
  congr 2
  conv_rhs => rw [← Complex.re_add_im w]
  push_cast; simp only [y]; ring_nf; rw [Complex.I_sq]; ring

theorem norm_moment_integrand_le {M y₂ y₃ : ℝ} (hM : 0 ≤ M)
    (hA : ∀ ξ : ℝ, ‖PhiHat ξ‖ ≤ M * Real.exp (-2 * π * y₂ * |ξ|)) (k : ℕ) {x : ℂ} (hx : |x.im| ≤ y₃) (ξ : ℝ) :
    ‖(2 * π * I * ξ) ^ k * cexp (2 * π * I * ξ * x) * PhiHat ξ‖ ≤
      (2 * π) ^ k * M * (|ξ| ^ k * Real.exp (-(2 * π * (y₂ - y₃)) * |ξ|)) := by
  rw [norm_mul, norm_mul, norm_pow, Complex.norm_exp]
  have h1 : ‖(2 * π * I * ξ : ℂ)‖ = 2 * π * |ξ| := by
    simp [Complex.norm_real, abs_of_pos Real.pi_pos]
  have h2 : (2 * π * I * ξ * x).re = -2 * π * ξ * x.im := by simp
  rw [h1, h2]
  have h3 : Real.exp (-2 * π * ξ * x.im) * Real.exp (-2 * π * y₂ * |ξ|) ≤
      Real.exp (-(2 * π * (y₂ - y₃)) * |ξ|) := by
    rw [← Real.exp_add, Real.exp_le_exp]
    have : -(ξ * x.im) ≤ |ξ| * y₃ := by
      have := neg_le_abs (ξ * x.im); rw [abs_mul] at this
      exact this.trans (mul_le_mul_of_nonneg_left hx (abs_nonneg _))
    nlinarith [Real.pi_pos]
  calc (2 * π * |ξ|) ^ k * Real.exp (-2 * π * ξ * x.im) * ‖PhiHat ξ‖
      ≤ (2 * π * |ξ|) ^ k * Real.exp (-2 * π * ξ * x.im) * (M * Real.exp (-2 * π * y₂ * |ξ|)) := by
        gcongr; exact hA ξ
    _ = (2 * π) ^ k * M * (|ξ| ^ k * (Real.exp (-2 * π * ξ * x.im) * Real.exp (-2 * π * y₂ * |ξ|))) := by
        rw [mul_pow]; ring
    _ ≤ _ := by gcongr

/-- **Φ's derivatives as Fourier moments**: `Φ^{(m)}(w) = ∫ (2πiξ)^m e^{2πiξw} Φ̂(ξ) dξ` on the strip. -/
theorem iteratedDeriv_PhiC_eq_integral (m : ℕ) {w : ℂ} (hw : w ∈ PhiStrip) :
    iteratedDeriv m PhiC w = ∫ ξ : ℝ, (2 * π * I * ξ) ^ m * cexp (2 * π * I * ξ * w) * PhiHat ξ := by
  induction m generalizing w with
  | zero => simp [PhiC_eq_integral hw]
  | succ m ih =>
    have heq : iteratedDeriv m PhiC =ᶠ[𝓝 w]
        fun x => ∫ ξ : ℝ, (2 * π * I * ξ) ^ m * cexp (2 * π * I * ξ * x) * PhiHat ξ := by
      filter_upwards [isOpen_PhiStrip.mem_nhds hw] with x hx using ih hx
    rw [iteratedDeriv_succ, heq.deriv_eq]
    have hw' : |w.im| < π / 4 := hw
    set r := (π / 4 - |w.im|) / 2
    have hr : 0 < r := by simp only [r]; linarith
    set y₃ := |w.im| + r
    set y₂ := (y₃ + π / 4) / 2
    have hy₃ : y₃ < π / 4 := by simp only [y₃, r]; linarith
    obtain ⟨M, hM, hA⟩ := norm_fourier_PhiC_le (y₂ := y₂) (by positivity) (by simp only [y₂]; linarith)
    have hA' : ∀ ξ : ℝ, ‖PhiHat ξ‖ ≤ M * Real.exp (-2 * π * y₂ * |ξ|) := hA
    set a := 2 * π * (y₂ - y₃)
    have ha : 0 < a := by have := Real.pi_pos; simp only [a, y₂]; nlinarith
    have hball : ∀ x ∈ Metric.ball w r, |x.im| ≤ y₃ := by
      intro x hx
      rw [Metric.mem_ball, dist_eq_norm] at hx
      have h1 := Complex.abs_im_le_norm (x - w)
      rw [Complex.sub_im] at h1
      have := abs_sub_abs_le_abs_sub x.im w.im
      simp only [y₃]; linarith
    have hcont : ∀ (k : ℕ) (x : ℂ), Continuous fun ξ : ℝ =>
        (2 * π * I * ξ) ^ k * cexp (2 * π * I * ξ * x) * PhiHat ξ := fun k x =>
      (by fun_prop : Continuous fun ξ : ℝ => (2 * π * I * ξ) ^ k * cexp (2 * π * I * ξ * x)).mul continuous_PhiHat
    have hint : ∀ k : ℕ, MeasureTheory.Integrable fun ξ : ℝ =>
        (2 * π) ^ k * M * (|ξ| ^ k * Real.exp (-a * |ξ|)) := fun k =>
      (integrable_pow_abs_mul_exp_neg ha k).const_mul _
    have hderiv : ∀ (ξ : ℝ) (x : ℂ), HasDerivAt
        (fun x => (2 * π * I * ξ) ^ m * cexp (2 * π * I * ξ * x) * PhiHat ξ)
        ((2 * π * I * ξ) ^ (m + 1) * cexp (2 * π * I * ξ * x) * PhiHat ξ) x := by
      intro ξ x
      have h := (((hasDerivAt_id x).const_mul (2 * π * I * ξ)).cexp.const_mul ((2 * π * I * ξ) ^ m)).mul_const
        (PhiHat ξ)
      refine h.congr_deriv ?_
      simp only [id, mul_one, pow_succ]; ring
    have := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := MeasureTheory.volume)
      (F := fun x ξ => (2 * π * I * ξ) ^ m * cexp (2 * π * I * ξ * x) * PhiHat ξ)
      (F' := fun x ξ => (2 * π * I * ξ) ^ (m + 1) * cexp (2 * π * I * ξ * x) * PhiHat ξ)
      (bound := fun ξ => (2 * π) ^ (m + 1) * M * (|ξ| ^ (m + 1) * Real.exp (-a * |ξ|)))
      (Metric.ball_mem_nhds w hr)
      (Eventually.of_forall fun x => (hcont m x).aestronglyMeasurable)
      ((hint m).mono' (hcont m w).aestronglyMeasurable (Eventually.of_forall fun ξ =>
        norm_moment_integrand_le hM hA' m (hball w (Metric.mem_ball_self hr)) ξ))
      (hcont (m + 1) w).aestronglyMeasurable
      (Eventually.of_forall fun ξ x hx => norm_moment_integrand_le hM hA' (m + 1) (hball x hx) ξ)
      (hint (m + 1))
      (Eventually.of_forall fun ξ x _ => hderiv ξ x)
    exact this.2.deriv

open RH.Thesis.Polya in
/-- **Φ̂ is Riemann's Ξ**: `Φ̂(ξ) = ∫ Φ(u) cos(2πξu) du = 2 H(0, 2πξ) = ½ Ξ(2πξ)`. -/
theorem PhiHat_eq_xiLine (ξ : ℝ) :
    PhiHat ξ = ((∫ u : ℝ, Phi u * Real.cos (2 * π * ξ * u) : ℝ) : ℂ) ∧
      PhiHat ξ = 1 / 2 * xiLine ((2 * π * ξ : ℝ) : ℂ) := by
  have hc : Continuous fun u : ℝ => PhiC u := by
    simpa using continuous_PhiC_line (y := 0) (by simp [Real.pi_pos])
  have hi : MeasureTheory.Integrable fun u : ℝ => PhiC u := by
    simpa using integrable_PhiC_line (y := 0) (by simp [Real.pi_pos])
  set g : ℝ → ℂ := fun u => cexp (((-2 * π * u * ξ : ℝ) : ℂ) * I) * PhiC u
  have hgi : MeasureTheory.Integrable g :=
    hi.norm.mono' ((by fun_prop : Continuous fun u : ℝ => cexp (((-2 * π * u * ξ : ℝ) : ℂ) * I)).mul hc).aestronglyMeasurable
      (Eventually.of_forall fun u => by
        simp only [g, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, le_refl])
  have hP : PhiHat ξ = ∫ u, g u := by
    simp only [PhiHat, fourier_real_eq_integral_exp_smul, smul_eq_mul, g]
  have hneg : ∫ u, g u = ∫ u, g (-u) := (MeasureTheory.integral_neg_eq_self g _).symm
  have h2 : 2 * PhiHat ξ = ((2 * ∫ u : ℝ, Phi u * Real.cos (2 * π * ξ * u) : ℝ) : ℂ) := by
    rw [two_mul, hP]; nth_rewrite 2 [hneg]
    rw [← MeasureTheory.integral_add hgi hgi.comp_neg, Complex.ofReal_mul, ← integral_complex_ofReal,
      ← MeasureTheory.integral_const_mul]
    push_cast
    congr 1; funext u
    simp only [g]
    rw [PhiC_eq_Phi, PhiC_eq_Phi, RH.Thesis.Polya.HZero.polya_even_vendored]
    have hcos : Complex.cos (2 * π * ξ * u) = (cexp (((-2 * π * u * ξ : ℝ) : ℂ) * I) +
        cexp (((-2 * π * -u * ξ : ℝ) : ℂ) * I)) / 2 := by
      rw [Complex.cos]; congr 1; rw [add_comm]; congr 1 <;> congr 1 <;> push_cast <;> ring
    rw [hcos]; ring
  have hreal : PhiHat ξ = ((∫ u : ℝ, Phi u * Real.cos (2 * π * ξ * u) : ℝ) : ℂ) := by
    have := h2; push_cast at this
    exact mul_left_cancel₀ two_ne_zero this
  refine ⟨hreal, ?_⟩
  -- the half-line: `∫_ℝ Φ cos = 2 ∫_{u>0} Φ cos = 2 H(0, 2πξ)`
  have heven : ∫ u : ℝ, Phi u * Real.cos (2 * π * ξ * u) =
      2 * ∫ u in Set.Ioi (0 : ℝ), Phi u * Real.cos (2 * π * ξ * u) := by
    rw [← integral_comp_abs (f := fun u => Phi u * Real.cos (2 * π * ξ * u))]
    congr 1; funext u
    rcases le_or_gt 0 u with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_neg h, RH.Thesis.Polya.HZero.polya_even_vendored, mul_neg, Real.cos_neg]
  have hH : H 0 ((2 * π * ξ : ℝ) : ℂ) = ((∫ u in Set.Ioi (0 : ℝ), Phi u * Real.cos (2 * π * ξ * u) : ℝ) : ℂ) := by
    unfold H
    rw [← integral_complex_ofReal]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
    simp only [zero_mul, Real.exp_zero, one_mul]
    rw [← Complex.ofReal_mul, ← Complex.ofReal_cos]; push_cast; ring_nf
  have hx := H_zero_vendored ((2 * π * ξ : ℝ) : ℂ)
  rw [hH] at hx
  rw [hreal, heven, Complex.ofReal_mul, hx]; norm_num; ring

/-! ## Step 4: the sign argument -/

open RH.Thesis.Polya in
/-- `Φ̂` as a real function: `B(ξ) = ∫ Φ(u) cos(2πξu) du = ½ Ξ(2πξ)`. -/
noncomputable def Bx (ξ : ℝ) : ℝ := ∫ u : ℝ, Phi u * Real.cos (2 * π * ξ * u)

theorem PhiHat_eq_Bx (ξ : ℝ) : PhiHat ξ = (Bx ξ : ℂ) := (PhiHat_eq_xiLine ξ).1

theorem continuous_Bx : Continuous Bx := by
  have : Bx = fun ξ => (PhiHat ξ).re := funext fun ξ => by rw [PhiHat_eq_Bx]; simp
  rw [this]; exact Complex.continuous_re.comp continuous_PhiHat

theorem Bx_neg (ξ : ℝ) : Bx (-ξ) = Bx ξ := by
  unfold Bx; congr 1; funext u
  rw [show 2 * π * -ξ * u = -(2 * π * ξ * u) by ring, Real.cos_neg]

theorem integrable_moment (k : ℕ) {x : ℂ} (hx : x ∈ PhiStrip) :
    MeasureTheory.Integrable fun ξ : ℝ => (2 * π * I * ξ) ^ k * cexp (2 * π * I * ξ * x) * PhiHat ξ := by
  have hx' : |x.im| < π / 4 := hx
  set y₂ := (|x.im| + π / 4) / 2
  obtain ⟨M, hM, hA⟩ := norm_fourier_PhiC_le (y₂ := y₂) (by positivity) (by simp only [y₂]; linarith)
  have ha : 0 < 2 * π * (y₂ - |x.im|) := by have := Real.pi_pos; simp only [y₂]; nlinarith
  exact ((integrable_pow_abs_mul_exp_neg ha k).const_mul ((2 * π) ^ k * M)).mono'
    ((by fun_prop : Continuous fun ξ : ℝ => (2 * π * I * ξ) ^ k * cexp (2 * π * I * ξ * x)).mul
      continuous_PhiHat).aestronglyMeasurable
    (Eventually.of_forall fun ξ => norm_moment_integrand_le hM hA k le_rfl ξ)

/-- **The real moments**: `Φ^{(2n)}(iy) = (−1)^n ∫ (2πξ)^{2n} e^{−2πξy} B(ξ) dξ`, the integrand integrable. -/
theorem moment_real (n : ℕ) {y : ℝ} (hy : |y| < π / 4) :
    MeasureTheory.Integrable (fun ξ : ℝ => (2 * π * ξ) ^ (2 * n) * Real.exp (-2 * π * ξ * y) * Bx ξ) ∧
      iteratedDeriv (2 * n) PhiC (I * y) =
        (((-1) ^ n * ∫ ξ : ℝ, (2 * π * ξ) ^ (2 * n) * Real.exp (-2 * π * ξ * y) * Bx ξ : ℝ) : ℂ) := by
  have hmem : I * (y : ℂ) ∈ PhiStrip := by show |(I * (y : ℂ)).im| < π / 4; simpa using hy
  have hpt : ∀ ξ : ℝ, (2 * π * I * ξ) ^ (2 * n) * cexp (2 * π * I * ξ * (I * y)) * PhiHat ξ =
      (((-1) ^ n * ((2 * π * ξ) ^ (2 * n) * Real.exp (-2 * π * ξ * y) * Bx ξ) : ℝ) : ℂ) := by
    intro ξ
    have hsq : (2 * π * I * ξ : ℂ) ^ 2 = -((2 * π * ξ : ℂ) ^ 2) := by
      linear_combination (2 * π * ξ : ℂ) ^ 2 * Complex.I_sq
    rw [PhiHat_eq_Bx, pow_mul, hsq, neg_pow]
    have : cexp (2 * π * I * ξ * (I * y)) = ((Real.exp (-2 * π * ξ * y) : ℝ) : ℂ) := by
      rw [Complex.ofReal_exp]; congr 1; push_cast; linear_combination (2 * π * ξ * y : ℂ) * Complex.I_sq
    rw [this, ← pow_mul]; push_cast; ring
  have hint := integrable_moment (2 * n) hmem
  simp only [hpt] at hint
  refine ⟨?_, ?_⟩
  · refine hint.norm.mono' ((by fun_prop : Continuous fun ξ : ℝ => (2 * π * ξ) ^ (2 * n) *
      Real.exp (-2 * π * ξ * y)).mul continuous_Bx).aestronglyMeasurable (Eventually.of_forall fun ξ => ?_)
    rw [Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul ((-1) ^ n), abs_pow, abs_neg, abs_one,
      one_pow, one_mul]
  · rw [iteratedDeriv_PhiC_eq_integral (2 * n) hmem]
    simp only [hpt]
    rw [integral_complex_ofReal, MeasureTheory.integral_const_mul]

/-- **Hardy's contradiction**: `Ξ` cannot keep one sign on a half-line. If `σ B(ξ) > 0` for all `ξ > T`
(`σ = ±1`), the `2n`-th moments of `B` against `e^{−2πξy}` stay above a fixed `D > 0` for some `n` and all
`0 ≤ y < π/4`, while `Φ^{(2n)}(iy) → 0` at the edge. -/
theorem not_eventually_signed {σ : ℝ} (hσ : |σ| = 1) {T : ℝ} (hT : 1 ≤ T)
    (hpos : ∀ ξ, T < ξ → 0 < σ * Bx ξ) : False := by
  have hpos' : ∀ ξ, T < |ξ| → 0 < σ * Bx ξ := by
    intro ξ hξ
    rcases le_or_gt 0 ξ with h | h
    · rw [abs_of_nonneg h] at hξ; exact hpos ξ hξ
    · rw [abs_of_neg h] at hξ; rw [← Bx_neg]; exact hpos (-ξ) hξ
  -- the positive bump on `J = [T+1, T+2]`
  set J := Set.Icc (T + 1) (T + 2)
  obtain ⟨ξ₀, hξ₀J, hmin⟩ := (isCompact_Icc (a := T + 1) (b := T + 2)).exists_isMinOn
    (Set.nonempty_Icc.mpr (by linarith)) ((continuous_const.mul continuous_Bx).continuousOn (s := J))
  set β := σ * Bx ξ₀
  have hβ : 0 < β := hpos ξ₀ (by linarith [hξ₀J.1])
  have hβJ : ∀ ξ ∈ J, β ≤ σ * Bx ξ := fun ξ hξ => hmin hξ
  -- `∫ |B|`
  have hBint : MeasureTheory.Integrable Bx := by
    have := (moment_real 0 (y := 0) (by simp [Real.pi_pos])).1; simpa using this
  set C := ∫ ξ : ℝ, |Bx ξ|
  have hC : 0 ≤ C := MeasureTheory.integral_nonneg fun _ => abs_nonneg _
  set c₁ := Real.exp (-2 * π * (T + 2)) * β
  have hc₁ : 0 < c₁ := by positivity
  -- choose `n`
  set r := ((T + 1) / T) ^ 2
  have hr : 1 < r := by
    have : 1 < (T + 1) / T := by rw [lt_div_iff₀ (by linarith)]; linarith
    nlinarith
  obtain ⟨n, hn⟩ := ((tendsto_pow_atTop_atTop_of_one_lt hr).eventually_gt_atTop
    (Real.exp (2 * π * T) * C / c₁)).exists
  set Q := (2 * π * T) ^ (2 * n) * Real.exp (2 * π * T)
  set P := (2 * π * (T + 1)) ^ (2 * n) * c₁
  set D := P - Q * C
  have hPQ : (2 * π * (T + 1)) ^ (2 * n) = (2 * π * T) ^ (2 * n) * r ^ n := by
    simp only [r]; rw [← pow_mul, ← mul_pow, pow_mul, pow_mul]; congr 1; field_simp
  have hD : 0 < D := by
    have h1 : Real.exp (2 * π * T) * C < r ^ n * c₁ := by rwa [div_lt_iff₀ hc₁] at hn
    have h2 : 0 < (2 * π * T) ^ (2 * n) := by have := Real.pi_pos; positivity
    simp only [D, P, Q, hPQ]
    nlinarith [mul_lt_mul_of_pos_left h1 h2]
  -- the uniform lower bound
  have hlow : ∀ y : ℝ, 0 ≤ y → y < π / 4 →
      D ≤ σ * ∫ ξ : ℝ, (2 * π * ξ) ^ (2 * n) * Real.exp (-2 * π * ξ * y) * Bx ξ := by
    intro y hy0 hy1
    have hy1' : y < 1 := by linarith [Real.pi_lt_four]
    have hgi := (moment_real n (y := y) (by rw [abs_of_nonneg hy0]; exact hy1)).1
    set h : ℝ → ℝ := fun ξ => J.indicator (fun _ => P) ξ - Q * |Bx ξ|
    have hhi : MeasureTheory.Integrable h :=
      (continuous_const.integrableOn_Icc.integrable_indicator measurableSet_Icc).sub (hBint.abs.const_mul Q)
    have hint_h : ∫ ξ, h ξ = D := by
      rw [MeasureTheory.integral_sub (continuous_const.integrableOn_Icc.integrable_indicator measurableSet_Icc)
        (hBint.abs.const_mul Q), MeasureTheory.integral_indicator measurableSet_Icc,
        MeasureTheory.setIntegral_const, MeasureTheory.integral_const_mul,
        Real.volume_real_Icc_of_le (by linarith)]
      simp only [D, smul_eq_mul]
      rw [show T + 2 - (T + 1) = 1 by ring, one_mul]
    rw [← hint_h, ← MeasureTheory.integral_const_mul]
    refine MeasureTheory.integral_mono hhi (hgi.const_mul σ) fun ξ => ?_
    simp only [h]
    have hE0 : 0 ≤ (2 * π * ξ) ^ (2 * n) * Real.exp (-2 * π * ξ * y) := by
      rw [pow_mul]; positivity
    have hrw : σ * ((2 * π * ξ) ^ (2 * n) * Real.exp (-2 * π * ξ * y) * Bx ξ) =
        (2 * π * ξ) ^ (2 * n) * Real.exp (-2 * π * ξ * y) * (σ * Bx ξ) := by ring
    rw [hrw]
    have hQB : 0 ≤ Q * |Bx ξ| := by have := Real.pi_pos; positivity
    by_cases hJ : ξ ∈ J
    · rw [Set.indicator_of_mem hJ]
      have hξ1 : T + 1 ≤ ξ := hJ.1
      have hE : (2 * π * (T + 1)) ^ (2 * n) * Real.exp (-2 * π * (T + 2)) ≤
          (2 * π * ξ) ^ (2 * n) * Real.exp (-2 * π * ξ * y) := by
        have hp := Real.pi_pos
        have hξ2 : ξ ≤ T + 2 := hJ.2
        refine mul_le_mul (pow_le_pow_left₀ (by positivity) (by nlinarith) _)
          (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le (by rw [pow_mul]; positivity)
        have : ξ * y ≤ (T + 2) * 1 := mul_le_mul hξ2 hy1'.le hy0 (by linarith)
        nlinarith
      have := mul_le_mul hE (hβJ ξ hJ) hβ.le hE0
      simp only [P, c₁]
      nlinarith
    · rw [Set.indicator_of_notMem hJ, zero_sub]
      rcases lt_or_ge T |ξ| with hξ | hξ
      · have := mul_nonneg hE0 (hpos' ξ hξ).le
        linarith
      · have hE : (2 * π * ξ) ^ (2 * n) * Real.exp (-2 * π * ξ * y) ≤ Q := by
          have hp := Real.pi_pos
          have hsq : (2 * π * ξ) ^ 2 ≤ (2 * π * T) ^ 2 := by
            have : ξ ^ 2 ≤ T ^ 2 := sq_le_sq.mpr (by rwa [abs_of_nonneg (by linarith : (0:ℝ) ≤ T)])
            nlinarith [sq_nonneg π]
          have hpow : (2 * π * ξ) ^ (2 * n) ≤ (2 * π * T) ^ (2 * n) := by
            rw [pow_mul, pow_mul]; exact pow_le_pow_left₀ (sq_nonneg _) hsq n
          have hexp : Real.exp (-2 * π * ξ * y) ≤ Real.exp (2 * π * T) := by
            apply Real.exp_le_exp.mpr
            have : -(ξ * y) ≤ |ξ| * y := by
              have := neg_le_abs (ξ * y); rwa [abs_mul, abs_of_nonneg hy0] at this
            have : |ξ| * y ≤ T * 1 := mul_le_mul hξ hy1'.le hy0 (by linarith)
            nlinarith
          exact mul_le_mul hpow hexp (Real.exp_pos _).le (by rw [pow_mul]; positivity)
        have h1 : -(Q * |Bx ξ|) ≤ -((2 * π * ξ) ^ (2 * n) * Real.exp (-2 * π * ξ * y) * |Bx ξ|) := by
          have := mul_le_mul_of_nonneg_right hE (abs_nonneg (Bx ξ)); linarith
        have h2 : -|Bx ξ| ≤ σ * Bx ξ := by
          have := neg_abs_le (σ * Bx ξ); rwa [abs_mul, hσ, one_mul] at this
        nlinarith [mul_le_mul_of_nonneg_left h2 hE0]
  -- the edge forces the moments to `0`
  have hedge := iteratedDeriv_PhiC_edge (2 * n)
  have hev : ∀ᶠ y : ℝ in 𝓝[<] (π / 4), ‖iteratedDeriv (2 * n) PhiC (I * (y : ℂ))‖ < D :=
    hedge.eventually (gt_mem_nhds hD)
  have hev2 : ∀ᶠ y : ℝ in 𝓝[<] (π / 4), 0 < y ∧ y < π / 4 :=
    Ioo_mem_nhdsLT (show (0 : ℝ) < π / 4 by positivity)
  obtain ⟨y, hy, hy0, hy1⟩ := (hev.and hev2).exists
  have hm := (moment_real n (y := y) (by rw [abs_of_pos hy0]; exact hy1)).2
  rw [hm, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul] at hy
  have hl := hlow y hy0.le hy1
  have : σ * (∫ ξ : ℝ, (2 * π * ξ) ^ (2 * n) * Real.exp (-2 * π * ξ * y) * Bx ξ) ≤
      |∫ ξ : ℝ, (2 * π * ξ) ^ (2 * n) * Real.exp (-2 * π * ξ * y) * Bx ξ| := by
    have := le_abs_self (σ * ∫ ξ : ℝ, (2 * π * ξ) ^ (2 * n) * Real.exp (-2 * π * ξ * y) * Bx ξ)
    rwa [abs_mul, hσ, one_mul] at this
  linarith

open RH.Thesis.Polya in
/-- **Hardy's theorem (1914)**: `Ξ` has real zeros beyond every bound, i.e. `ξ(½ + it) = 0` for arbitrarily
large real `t`. -/
theorem hardy_xiLine (T : ℝ) : ∃ t : ℝ, T < t ∧ xiLine (t : ℂ) = 0 := by
  by_contra hcon
  push_neg at hcon
  set T' := max 1 (T / (2 * π))
  have hT' : 1 ≤ T' := le_max_left _ _
  have hne : ∀ ξ, T' < ξ → Bx ξ ≠ 0 := by
    intro ξ hξ h0
    have h2 : T < 2 * π * ξ := by
      have := (le_max_right 1 (T / (2 * π))).trans_lt hξ
      rw [div_lt_iff₀ (by positivity)] at this; linarith
    apply hcon (2 * π * ξ) h2
    have := (PhiHat_eq_xiLine ξ).2
    rw [PhiHat_eq_Bx, h0, Complex.ofReal_zero] at this
    have h := this.symm
    simpa using h
  set ξ₁ := T' + 1
  set σ : ℝ := if 0 < Bx ξ₁ then 1 else -1
  have hσ : |σ| = 1 := by simp only [σ]; split_ifs <;> simp
  have hσ1 : 0 < σ * Bx ξ₁ := by
    have := hne ξ₁ (by simp only [ξ₁]; linarith)
    simp only [σ]; split_ifs with h
    · linarith
    · have : Bx ξ₁ < 0 := lt_of_le_of_ne (not_lt.mp h) this
      linarith
  refine not_eventually_signed hσ hT' fun ξ hξ => ?_
  by_contra hle
  push_neg at hle
  have hcont : ContinuousOn (fun x => σ * Bx x) (Set.uIcc ξ₁ ξ) :=
    (continuous_const.mul continuous_Bx).continuousOn
  have h0 : (0 : ℝ) ∈ Set.uIcc (σ * Bx ξ₁) (σ * Bx ξ) := Set.mem_uIcc.mpr (Or.inr ⟨hle, hσ1.le⟩)
  obtain ⟨c, hc, hc0⟩ := intermediate_value_uIcc hcont h0
  have hcT : T' < c := by
    rcases Set.mem_uIcc.mp hc with h | h
    · simp only [ξ₁] at h; linarith [h.1]
    · linarith [h.1]
  have hσ0 : σ ≠ 0 := by intro h; rw [h] at hσ; simp at hσ
  exact hne c hcT ((mul_eq_zero.mp hc0).resolve_left hσ0)

open RH.Thesis.Polya in
/-- **Hardy's theorem for ζ**: the Riemann zeta function has zeros `½ + it` on the critical line with `t`
beyond every bound — infinitely many zeros on `Re s = ½`. -/
theorem hardy_zeta (T : ℝ) : ∃ t : ℝ, T < t ∧ riemannZeta (1 / 2 + t * I) = 0 := by
  obtain ⟨t, ht, h0⟩ := hardy_xiLine T
  exact ⟨t, ht, ((RH.Thesis.Xi.xi_zero_iff _).mp h0).1⟩

end RH.Plans.Hardy
#print axioms RH.Plans.Hardy.theta4_flip
#print axioms RH.Plans.Hardy.norm_theta_tail_le
#print axioms RH.Plans.Hardy.theta4_tendsto_zero
#print axioms RH.Plans.Hardy.theta_shift_half
#print axioms RH.Plans.Hardy.theta4_eq_packet_at_cusp
#print axioms RH.Plans.Hardy.norm_theta4_le
#print axioms RH.Plans.Hardy.iteratedDeriv_theta4_tendsto_zero
#print axioms RH.Plans.Hardy.norm_iteratedDeriv_theta4_sector_le
#print axioms RH.Plans.Hardy.iteratedDeriv_theta4_edge
#print axioms RH.Plans.Hardy.iteratedDeriv_jacobiTheta₂_zero
#print axioms RH.Plans.Hardy.PhiC_ofReal
#print axioms RH.Plans.Hardy.sigma_sector
#print axioms RH.Plans.Hardy.iteratedDeriv_theta_zero_eq
#print axioms RH.Plans.Hardy.norm_iteratedDeriv_theta4_sector_le'
#print axioms RH.Plans.Hardy.edge_sigma_eq
#print axioms RH.Plans.Hardy.norm_PhiC_near_edge
#print axioms RH.Plans.Hardy.differentiableOn_PhiC
#print axioms RH.Plans.Hardy.iteratedDeriv_PhiC_edge
#print axioms RH.Plans.Hardy.PhiC_eq_Phi
#print axioms RH.Plans.Hardy.im_I_mul_cexp_two
#print axioms RH.Plans.Hardy.isOpen_PhiStrip
#print axioms RH.Plans.Hardy.PhiStrip_sub
#print axioms RH.Plans.Hardy.analyticOnNhd_PhiC
#print axioms RH.Plans.Hardy.PhiC_neg
#print axioms RH.Plans.Hardy.norm_iteratedDeriv_theta_zero_le
#print axioms RH.Plans.Hardy.PhiC_decay
#print axioms RH.Plans.Hardy.horizontal_line_shift
#print axioms RH.Plans.Hardy.exp_neg_abs_le
#print axioms RH.Plans.Hardy.differentiableAt_PhiC
#print axioms RH.Plans.Hardy.tendsto_inv_one_add_sq_atTop
#print axioms RH.Plans.Hardy.tendsto_inv_one_add_sq_atBot
#print axioms RH.Plans.Hardy.fourier_PhiC_shift
#print axioms RH.Plans.Hardy.PhiC_line_bound
#print axioms RH.Plans.Hardy.continuous_PhiC_line
#print axioms RH.Plans.Hardy.integrable_PhiC_line
#print axioms RH.Plans.Hardy.norm_fourier_le_integral_norm
#print axioms RH.Plans.Hardy.norm_fourier_PhiC_le
#print axioms RH.Plans.Hardy.PhiC_I_mul_eq
#print axioms RH.Plans.Hardy.integrable_pow_abs_mul_exp_neg
#print axioms RH.Plans.Hardy.continuous_PhiHat
#print axioms RH.Plans.Hardy.PhiC_eq_integral
#print axioms RH.Plans.Hardy.norm_moment_integrand_le
#print axioms RH.Plans.Hardy.iteratedDeriv_PhiC_eq_integral
#print axioms RH.Plans.Hardy.PhiHat_eq_xiLine
#print axioms RH.Plans.Hardy.PhiHat_eq_Bx
#print axioms RH.Plans.Hardy.continuous_Bx
#print axioms RH.Plans.Hardy.Bx_neg
#print axioms RH.Plans.Hardy.integrable_moment
#print axioms RH.Plans.Hardy.moment_real
#print axioms RH.Plans.Hardy.not_eventually_signed
#print axioms RH.Plans.Hardy.hardy_xiLine
#print axioms RH.Plans.Hardy.hardy_zeta
