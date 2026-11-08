import Mathlib

/-!
# The symmetric ξ-window (V69)

The window integral of ζ (`LoopPoints.lean`) collects the vanishing integrals of half-width `d`. Its ξ-version

  `windowXi d s = W_ξ(s, d) = ∫_{-d}^{d} ξ(s + iv) dv`

is entire in `s` and inherits both symmetries of ξ.

* `riemannXi_conj`: `ξ(conj s) = conj ξ(s)` at every point.
* **`windowXi_mirror`**: `W_ξ(1 - conj s, d) = conj W_ξ(s, d)`.
* **`windowXi_crit_im`**, **`windowXi_crit_eq`**: on the critical line `W_ξ(1/2 + im, d) = ∫_{m-d}^{m+d} Ξ`, a real
  number. The ξ-trail on the line is the real path `A(t) = ∫₀ᵗ Ξ`, and its vanishing integrals of half-width `d` are
  the level coincidences `A(m - d) = A(m + d)`.
* `hasDerivAt_windowXi`: `∂_s W_ξ(s, d) = -i (ξ(s + id) - ξ(s - id))`; on the line it is `-i (Ξ(m + d) - Ξ(m - d))`
  (`deriv_windowXi_crit`). So an on-line zero is simple iff `Ξ(m + d) ≠ Ξ(m - d)`.
* `windowXi_lin_near`: near a simple zero, every `W_ξ(·, d)` with `d` near `d₀` stays within half its slope of one
  linear map on one disc (so it is injective there).
* **`windowXi_simple_zero_stays`**: a simple on-line zero of `W_ξ(·, d₀)` stays on the line: for every `d` near `d₀`
  the disc holds exactly one zero, and it is on the line.
* **`windowXi_zeros_on_line_near`**: near any on-line point with `Ξ(m₀ + d₀) ≠ Ξ(m₀ - d₀)` every zero of `W_ξ(·, d)`,
  `d` near `d₀`, is on the line (mirror pairs + injectivity). **`windowXi_zeros_on_line_near_nonvacuous`**: such points
  exist (`exists_Xi_ne`: `ξ(2) = π/3 ≠ 1 = ξ(0)` and the identity theorem).
* **`windowXi_offline_collision`**: off-line zeros can accumulate at an on-line point `(1/2 + im₀, d₀)` only at a
  collision, `A(m₀ + d₀) = A(m₀ - d₀)` and `Ξ(m₀ + d₀) = Ξ(m₀ - d₀)`, i.e. a double zero.
* **`windowXi_curve_leaves_at_collision`**: a continuous curve of zeros that is on the line at `d₁` and off it at `d₂`
  leaves the line at a collision `d* ∈ [d₁, d₂)`.
-/

open Complex Real Set Filter Topology Metric ComplexConjugate

namespace Generations

/-! ### Symmetries of ξ and of the window -/

/-- `ξ` commutes with conjugation at every point. -/
lemma riemannXi_conj (s : ℂ) : riemannXi (conj s) = conj (riemannXi s) := by
  by_cases h0 : 0 < s.re
  · by_cases h1 : s = 1
    · subst h1; simp [riemannXi]
    · exact riemannXi_conj_of_re_pos h0 h1
  · by_cases hs : s = 0
    · subst hs; simp [riemannXi]
    · have h0' : 0 < (1 - s).re := by
        rw [Complex.sub_re, Complex.one_re]; linarith [not_lt.mp h0]
      have h1' : 1 - s ≠ 1 := by
        intro h; apply hs; linear_combination -h
      have e : 1 - conj s = conj (1 - s) := by rw [map_sub, map_one]
      rw [← riemannXi_one_sub (conj s), e, riemannXi_conj_of_re_pos h0' h1', riemannXi_one_sub]

lemma xw_intervalIntegral_conj (f : ℝ → ℂ) (a b : ℝ) :
    ∫ x in a..b, conj (f x) = conj (∫ x in a..b, f x) := by
  simp only [intervalIntegral, map_sub, integral_conj]

/-- The ξ-window: `W_ξ(s, d) = ∫_{-d}^{d} ξ(s + iv) dv`. -/
noncomputable def windowXi (d : ℝ) (s : ℂ) : ℂ := ∫ v in (-d)..d, riemannXi (s + v * I)

/-- **Mirror law.** `W_ξ(1 - conj s, d) = conj W_ξ(s, d)`. -/
theorem windowXi_mirror (d : ℝ) (s : ℂ) : windowXi d (1 - conj s) = conj (windowXi d s) := by
  unfold windowXi
  rw [← xw_intervalIntegral_conj]
  refine intervalIntegral.integral_congr (fun v _ => ?_)
  rw [← riemannXi_conj, ← riemannXi_one_sub (1 - conj s + v * I)]
  congr 1
  apply Complex.ext
  · simp
  · simp; ring

/-- Zeros of the window come in mirror pairs. -/
lemma windowXi_zero_mirror {d : ℝ} {s : ℂ} (h : windowXi d s = 0) : windowXi d (1 - conj s) = 0 := by
  rw [windowXi_mirror, h, map_zero]

lemma xw_crit_mirror (m : ℝ) : 1 - conj (1 / 2 + (m : ℂ) * I) = 1 / 2 + (m : ℂ) * I := by
  apply Complex.ext <;> simp; norm_num

/-- **The ξ-window is real on the critical line.** -/
theorem windowXi_crit_im (d m : ℝ) : (windowXi d (1 / 2 + (m : ℂ) * I)).im = 0 := by
  have h := congrArg Complex.im (windowXi_mirror d (1 / 2 + (m : ℂ) * I))
  rw [xw_crit_mirror, Complex.conj_im] at h
  linarith

lemma xw_xi_crit (t : ℝ) : riemannXi (1 / 2 + (t : ℂ) * I) = (Xi t : ℂ) :=
  Complex.ext (by rw [Complex.ofReal_re]; rfl) (by rw [Complex.ofReal_im]; exact xi_crit_im t)

/-- **On the line the ξ-window is the moving integral of Ξ:** `W_ξ(1/2 + im, d) = ∫_{m-d}^{m+d} Ξ`. -/
theorem windowXi_crit_eq (d m : ℝ) :
    windowXi d (1 / 2 + (m : ℂ) * I) = ((∫ u in (m - d)..(m + d), Xi u : ℝ) : ℂ) := by
  have e : ∀ v : ℝ, riemannXi (1 / 2 + (m : ℂ) * I + (v : ℂ) * I) = ((Xi (m + v) : ℝ) : ℂ) := by
    intro v
    rw [← xw_xi_crit]; congr 1; push_cast; ring
  rw [windowXi, intervalIntegral.integral_congr (fun v _ => e v), intervalIntegral.integral_ofReal]
  congr 1
  rw [intervalIntegral.integral_comp_add_left Xi m, sub_eq_add_neg]

/-! ### The window as a difference of a primitive; its `s`-derivative -/

lemma xw_norm_add_vert (z : ℂ) (v : ℝ) : ‖z + v * I‖ ≤ ‖z‖ + |v| := by
  calc ‖z + v * I‖ ≤ ‖z‖ + ‖(v : ℂ) * I‖ := norm_add_le _ _
    _ = ‖z‖ + |v| := by rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]

lemma xw_abs_le_of_mem_uIcc {v d : ℝ} (hv : v ∈ uIcc (-d) d) : |v| ≤ |d| := by
  rcases Set.mem_uIcc.mp hv with h | h
  · exact abs_le.mpr ⟨by linarith [neg_abs_le d, le_abs_self d, neg_le_abs d],
      by linarith [neg_abs_le d, le_abs_self d, neg_le_abs d]⟩
  · exact abs_le.mpr ⟨by linarith [neg_abs_le d, le_abs_self d, neg_le_abs d],
      by linarith [neg_abs_le d, le_abs_self d, neg_le_abs d]⟩

lemma xw_primitive_exists (c : ℂ) (R : ℝ) : ∃ Ψ : ℂ → ℂ, ∀ z ∈ ball c R, HasDerivAt Ψ (riemannXi z) z :=
  (differentiable_riemannXi.differentiableOn).isExactOn_ball

/-- On a disc, `W_ξ(s, d) = -i (Ψ(s + id) - Ψ(s - id))` for a primitive `Ψ` of ξ. -/
lemma windowXi_primitive {c : ℂ} {R : ℝ} {Ψ : ℂ → ℂ}
    (hΨ : ∀ z ∈ ball c R, HasDerivAt Ψ (riemannXi z) z) {d : ℝ} {s : ℂ} (hs : ‖s - c‖ + |d| < R) :
    windowXi d s = -I * (Ψ (s + d * I) - Ψ (s - d * I)) := by
  have hmem : ∀ v ∈ uIcc (-d) d, s + v * I ∈ ball c R := by
    intro v hv
    have hv' := xw_abs_le_of_mem_uIcc hv
    rw [mem_ball, dist_eq_norm, show s + v * I - c = (s - c) + v * I by ring]
    linarith [xw_norm_add_vert (s - c) v]
  have hder : ∀ v ∈ uIcc (-d) d,
      HasDerivAt (fun v : ℝ => Ψ (s + v * I)) (riemannXi (s + v * I) * I) v := by
    intro v hv
    have hpath : HasDerivAt (fun v : ℝ => s + (v : ℂ) * I) I v := by
      simpa using ((hasDerivAt_id v).ofReal_comp.mul_const I).const_add s
    exact (hΨ _ (hmem v hv)).comp v hpath
  have hcont : Continuous (fun v : ℝ => riemannXi (s + v * I) * I) := by
    have : Continuous (fun v : ℝ => s + (v : ℂ) * I) := by fun_prop
    exact (differentiable_riemannXi.continuous.comp this).mul continuous_const
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hder (hcont.intervalIntegrable _ _)
  rw [intervalIntegral.integral_mul_const] at hFTC
  have e : s + ((-d : ℝ) : ℂ) * I = s - d * I := by push_cast; ring
  rw [e] at hFTC
  rw [windowXi]
  linear_combination (-I) * hFTC + (∫ v in (-d)..d, riemannXi (s + v * I)) * I_sq

/-- `∂_s W_ξ(s, d) = -i (ξ(s + id) - ξ(s - id))`. -/
theorem hasDerivAt_windowXi (d : ℝ) (s : ℂ) :
    HasDerivAt (windowXi d) (-I * (riemannXi (s + d * I) - riemannXi (s - d * I))) s := by
  obtain ⟨Ψ, hΨ⟩ := xw_primitive_exists s (|d| + 1)
  have hdI : ‖(d : ℂ) * I‖ = |d| := by
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  have hp : s + d * I ∈ ball s (|d| + 1) := by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, hdI]; linarith
  have hm : s - d * I ∈ ball s (|d| + 1) := by
    rw [mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, hdI]; linarith
  have a : HasDerivAt (fun z => Ψ (z + d * I)) (riemannXi (s + d * I)) s := by
    simpa using (hΨ _ hp).comp s ((hasDerivAt_id s).add_const ((d : ℂ) * I))
  have b : HasDerivAt (fun z => Ψ (z - d * I)) (riemannXi (s - d * I)) s := by
    simpa using (hΨ _ hm).comp s ((hasDerivAt_id s).sub_const ((d : ℂ) * I))
  have hG := (a.sub b).const_mul (-I)
  refine hG.congr_of_eventuallyEq ?_
  filter_upwards [ball_mem_nhds s one_pos] with z hz
  apply windowXi_primitive hΨ
  rw [mem_ball, dist_eq_norm] at hz
  linarith

lemma continuous_windowXi (d : ℝ) : Continuous (windowXi d) :=
  continuous_iff_continuousAt.mpr fun s => (hasDerivAt_windowXi d s).continuousAt

/-- On the line, `∂_s W_ξ(1/2 + im, d) = -i (Ξ(m + d) - Ξ(m - d))`: an on-line zero is simple iff
`Ξ(m + d) ≠ Ξ(m - d)`. -/
theorem deriv_windowXi_crit (d m : ℝ) :
    deriv (windowXi d) (1 / 2 + (m : ℂ) * I) = -I * ((Xi (m + d) - Xi (m - d) : ℝ) : ℂ) := by
  rw [(hasDerivAt_windowXi d _).deriv]
  have ep : (1 / 2 + (m : ℂ) * I) + d * I = 1 / 2 + ((m + d : ℝ) : ℂ) * I := by push_cast; ring
  have em : (1 / 2 + (m : ℂ) * I) - d * I = 1 / 2 + ((m - d : ℝ) : ℂ) * I := by push_cast; ring
  rw [ep, em, xw_xi_crit, xw_xi_crit]
  push_cast; ring

/-- `W_ξ` is jointly continuous in `(s, d)`. -/
lemma continuousAt_windowXi (s₀ : ℂ) (d₀ : ℝ) :
    ContinuousAt (fun p : ℂ × ℝ => windowXi p.2 p.1) (s₀, d₀) := by
  obtain ⟨Ψ, hΨ⟩ := xw_primitive_exists s₀ (|d₀| + 2)
  have hdI : ‖(d₀ : ℂ) * I‖ = |d₀| := by
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  have hp : s₀ + d₀ * I ∈ ball s₀ (|d₀| + 2) := by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, hdI]; linarith
  have hm : s₀ - d₀ * I ∈ ball s₀ (|d₀| + 2) := by
    rw [mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, hdI]; linarith
  have cp : ContinuousAt (fun p : ℂ × ℝ => Ψ (p.1 + (p.2 : ℂ) * I)) (s₀, d₀) :=
    ContinuousAt.comp (g := Ψ) (f := fun p : ℂ × ℝ => p.1 + (p.2 : ℂ) * I) (hΨ _ hp).continuousAt
      (by fun_prop)
  have cm : ContinuousAt (fun p : ℂ × ℝ => Ψ (p.1 - (p.2 : ℂ) * I)) (s₀, d₀) :=
    ContinuousAt.comp (g := Ψ) (f := fun p : ℂ × ℝ => p.1 - (p.2 : ℂ) * I) (hΨ _ hm).continuousAt
      (by fun_prop)
  have hG : ContinuousAt
      (fun p : ℂ × ℝ => -I * (Ψ (p.1 + (p.2 : ℂ) * I) - Ψ (p.1 - (p.2 : ℂ) * I))) (s₀, d₀) :=
    continuousAt_const.mul (cp.sub cm)
  refine hG.congr ?_
  filter_upwards [Metric.ball_mem_nhds ((s₀, d₀) : ℂ × ℝ) (by norm_num : (0 : ℝ) < 1 / 2)] with p hp'
  rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, dist_eq_norm, Real.dist_eq] at hp'
  symm
  apply windowXi_primitive hΨ
  linarith [abs_sub_abs_le_abs_sub p.2 d₀]

lemma continuousAt_windowXi_d (s₀ : ℂ) (d₀ : ℝ) : ContinuousAt (fun d : ℝ => windowXi d s₀) d₀ :=
  ContinuousAt.comp (g := fun p : ℂ × ℝ => windowXi p.2 p.1) (f := fun d : ℝ => (s₀, d))
    (continuousAt_windowXi s₀ d₀) (by fun_prop)

/-! ### A simple on-line zero stays on the line -/

/-- **Uniform linearization near a simple zero.** If `ξ(s₀ + id₀) ≠ ξ(s₀ - id₀)`, then on one disc and for all `d`
near `d₀`, `W_ξ(·, d)` differs from the linear map `L = ∂_s W_ξ(s₀, d₀)` by at most `‖L‖/2` times the step. -/
lemma windowXi_lin_near (s₀ : ℂ) (d₀ : ℝ) (hL : riemannXi (s₀ + d₀ * I) ≠ riemannXi (s₀ - d₀ * I)) :
    ∃ η > 0, ∀ d : ℝ, |d - d₀| < η → ∀ z ∈ ball s₀ η, ∀ z' ∈ ball s₀ η,
      ‖(windowXi d z' - windowXi d z) -
          (-I * (riemannXi (s₀ + d₀ * I) - riemannXi (s₀ - d₀ * I))) * (z' - z)‖
        ≤ ‖riemannXi (s₀ + d₀ * I) - riemannXi (s₀ - d₀ * I)‖ / 2 * ‖z' - z‖ := by
  set a₀ := riemannXi (s₀ + d₀ * I) with ha₀
  set b₀ := riemannXi (s₀ - d₀ * I) with hb₀
  have hκpos : 0 < ‖a₀ - b₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hL)
  obtain ⟨η₁, hη₁, h₁⟩ := Metric.continuousAt_iff.mp
    (differentiable_riemannXi.continuous.continuousAt (x := s₀ + d₀ * I)) (‖a₀ - b₀‖ / 4) (by positivity)
  obtain ⟨η₂, hη₂, h₂⟩ := Metric.continuousAt_iff.mp
    (differentiable_riemannXi.continuous.continuousAt (x := s₀ - d₀ * I)) (‖a₀ - b₀‖ / 4) (by positivity)
  refine ⟨min η₁ η₂ / 2, by positivity, ?_⟩
  intro d hd z hz z' hz'
  set L := -I * (a₀ - b₀) with hL'
  have hder : ∀ w ∈ ball s₀ (min η₁ η₂ / 2), HasDerivWithinAt (fun w => windowXi d w - L * w)
      (-I * (riemannXi (w + d * I) - riemannXi (w - d * I)) - L) (ball s₀ (min η₁ η₂ / 2)) w := by
    intro w _
    have h := (hasDerivAt_windowXi d w).sub ((hasDerivAt_id w).const_mul L)
    simpa using h.hasDerivWithinAt
  have hbound : ∀ w ∈ ball s₀ (min η₁ η₂ / 2),
      ‖-I * (riemannXi (w + d * I) - riemannXi (w - d * I)) - L‖ ≤ ‖a₀ - b₀‖ / 2 := by
    intro w hw
    rw [mem_ball, dist_eq_norm] at hw
    have hwa : dist (w + d * I) (s₀ + d₀ * I) < η₁ := by
      rw [dist_eq_norm, show w + d * I - (s₀ + d₀ * I) = (w - s₀) + ((d - d₀ : ℝ) : ℂ) * I by push_cast; ring]
      have := xw_norm_add_vert (w - s₀) (d - d₀)
      have := min_le_left η₁ η₂
      linarith
    have hwb : dist (w - d * I) (s₀ - d₀ * I) < η₂ := by
      rw [dist_eq_norm, show w - d * I - (s₀ - d₀ * I) = (w - s₀) + ((d₀ - d : ℝ) : ℂ) * I by push_cast; ring]
      have := xw_norm_add_vert (w - s₀) (d₀ - d)
      have := min_le_right η₁ η₂
      have : |d₀ - d| = |d - d₀| := abs_sub_comm _ _
      linarith
    have ea := h₁ hwa
    have eb := h₂ hwb
    rw [dist_eq_norm] at ea eb
    have e : -I * (riemannXi (w + d * I) - riemannXi (w - d * I)) - L =
        -I * ((riemannXi (w + d * I) - a₀) - (riemannXi (w - d * I) - b₀)) := by rw [hL']; ring
    rw [e, norm_mul, norm_neg, Complex.norm_I, one_mul]
    linarith [norm_sub_le (riemannXi (w + d * I) - a₀) (riemannXi (w - d * I) - b₀)]
  have hmvt := (convex_ball s₀ (min η₁ η₂ / 2)).norm_image_sub_le_of_norm_hasDerivWithin_le hder hbound hz hz'
  have e : windowXi d z' - L * z' - (windowXi d z - L * z) = (windowXi d z' - windowXi d z) - L * (z' - z) := by
    ring
  rw [e] at hmvt
  exact hmvt

/-- **A simple on-line zero stays on the line.** If `W_ξ(1/2 + im₀, d₀) = 0` and `Ξ(m₀ + d₀) ≠ Ξ(m₀ - d₀)` (a simple
zero), then for every `d` near `d₀` the disc of radius `r` about `1/2 + im₀` holds exactly one zero of `W_ξ(·, d)`,
and that zero is on the critical line. -/
theorem windowXi_simple_zero_stays {m₀ d₀ : ℝ}
    (hz : windowXi d₀ (1 / 2 + (m₀ : ℂ) * I) = 0) (hs : Xi (m₀ + d₀) ≠ Xi (m₀ - d₀)) :
    ∃ r > 0, ∃ δ > 0, ∀ d : ℝ, |d - d₀| < δ →
      ∃ m : ℝ, |m - m₀| < r ∧ windowXi d (1 / 2 + (m : ℂ) * I) = 0 ∧
        ∀ s ∈ ball (1 / 2 + (m₀ : ℂ) * I) r, windowXi d s = 0 → s = 1 / 2 + (m : ℂ) * I := by
  set s₀ : ℂ := 1 / 2 + (m₀ : ℂ) * I with hs₀
  have ep : s₀ + d₀ * I = 1 / 2 + ((m₀ + d₀ : ℝ) : ℂ) * I := by rw [hs₀]; push_cast; ring
  have em : s₀ - d₀ * I = 1 / 2 + ((m₀ - d₀ : ℝ) : ℂ) * I := by rw [hs₀]; push_cast; ring
  set k : ℝ := Xi (m₀ + d₀) - Xi (m₀ - d₀) with hk
  have hk0 : k ≠ 0 := sub_ne_zero.mpr hs
  have hkpos : 0 < |k| := abs_pos.mpr hk0
  have hL : riemannXi (s₀ + d₀ * I) ≠ riemannXi (s₀ - d₀ * I) := by
    rw [ep, em, xw_xi_crit, xw_xi_crit]; exact_mod_cast hs
  have hdiff : riemannXi (s₀ + d₀ * I) - riemannXi (s₀ - d₀ * I) = (k : ℂ) := by
    rw [ep, em, xw_xi_crit, xw_xi_crit, hk]; push_cast; ring
  obtain ⟨η, hη, hlin⟩ := windowXi_lin_near s₀ d₀ hL
  rw [hdiff] at hlin
  have hnk : ‖(k : ℂ)‖ = |k| := by rw [Complex.norm_real, Real.norm_eq_abs]
  rw [hnk] at hlin
  set ρ := η / 2 with hρ
  have hρpos : 0 < ρ := by positivity
  have hρη : ρ < η := by rw [hρ]; linarith
  obtain ⟨δ₁, hδ₁, hcont⟩ := Metric.continuousAt_iff.mp (continuousAt_windowXi_d s₀ d₀)
    (|k| * ρ / 2) (by positivity)
  refine ⟨η, hη, min η δ₁, lt_min hη hδ₁, ?_⟩
  intro d hd
  have hdη : |d - d₀| < η := lt_of_lt_of_le hd (min_le_left _ _)
  have hdδ : dist d d₀ < δ₁ := by rw [Real.dist_eq]; exact lt_of_lt_of_le hd (min_le_right _ _)
  have hW0 : ‖windowXi d s₀‖ < |k| * ρ / 2 := by
    have := hcont hdδ
    rwa [dist_eq_norm, hz, sub_zero] at this
  have hpt : ∀ x : ℝ, |x| < η → 1 / 2 + ((m₀ + x : ℝ) : ℂ) * I ∈ ball s₀ η := by
    intro x hx
    rw [mem_ball, dist_eq_norm, hs₀,
      show 1 / 2 + ((m₀ + x : ℝ) : ℂ) * I - (1 / 2 + (m₀ : ℂ) * I) = (x : ℂ) * I by push_cast; ring,
      norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
    exact hx
  -- the real function on the line
  set φ : ℝ → ℝ := fun m => (windowXi d (1 / 2 + (m : ℂ) * I)).re with hφ
  have hφc : Continuous φ :=
    Complex.continuous_re.comp ((continuous_windowXi d).comp (by fun_prop))
  have hlinφ : ∀ x : ℝ, |x| < η → |φ (m₀ + x) - φ m₀ - k * x| ≤ |k| / 2 * |x| := by
    intro x hx
    have h := hlin d hdη s₀ (mem_ball_self hη) _ (hpt x hx)
    have e : 1 / 2 + ((m₀ + x : ℝ) : ℂ) * I - s₀ = (x : ℂ) * I := by rw [hs₀]; push_cast; ring
    rw [e] at h
    have e2 : -I * (k : ℂ) * ((x : ℂ) * I) = ((k * x : ℝ) : ℂ) := by
      push_cast; ring_nf; rw [I_sq]; ring
    rw [e2] at h
    have hn : ‖(x : ℂ) * I‖ = |x| := by
      rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
    rw [hn] at h
    have hre := (Complex.abs_re_le_norm _).trans h
    simp only [Complex.sub_re, Complex.ofReal_re] at hre
    exact hre
  have hφ0 : |φ m₀| < |k| * ρ / 2 := lt_of_le_of_lt (Complex.abs_re_le_norm _) hW0
  have hρabs : |ρ| = ρ := abs_of_pos hρpos
  have hρabs' : |-ρ| = ρ := by rw [abs_neg, hρabs]
  have h1 := hlinφ ρ (by rw [hρabs]; exact hρη)
  have h2 := hlinφ (-ρ) (by rw [hρabs']; exact hρη)
  rw [hρabs] at h1
  rw [hρabs'] at h2
  have hk2 : |k| * |k| = k ^ 2 := by rw [← sq, sq_abs]
  have a0' : |k * φ m₀| < k ^ 2 * ρ / 2 := by
    rw [abs_mul]
    calc |k| * |φ m₀| < |k| * (|k| * ρ / 2) := mul_lt_mul_of_pos_left hφ0 hkpos
      _ = k ^ 2 * ρ / 2 := by rw [← hk2]; ring
  have a1 : |k * (φ (m₀ + ρ) - φ m₀ - k * ρ)| ≤ k ^ 2 * ρ / 2 := by
    rw [abs_mul]
    calc |k| * |φ (m₀ + ρ) - φ m₀ - k * ρ| ≤ |k| * (|k| / 2 * ρ) := mul_le_mul_of_nonneg_left h1 (abs_nonneg k)
      _ = k ^ 2 * ρ / 2 := by rw [← hk2]; ring
  have a2 : |k * (φ (m₀ + -ρ) - φ m₀ - k * -ρ)| ≤ k ^ 2 * ρ / 2 := by
    rw [abs_mul]
    calc |k| * |φ (m₀ + -ρ) - φ m₀ - k * -ρ| ≤ |k| * (|k| / 2 * ρ) :=
          mul_le_mul_of_nonneg_left h2 (abs_nonneg k)
      _ = k ^ 2 * ρ / 2 := by rw [← hk2]; ring
  have hpos : 0 < k * φ (m₀ + ρ) := by
    have e : k * φ (m₀ + ρ) = k * φ m₀ + k ^ 2 * ρ + k * (φ (m₀ + ρ) - φ m₀ - k * ρ) := by ring
    rw [e]
    linarith [neg_abs_le (k * φ m₀), neg_abs_le (k * (φ (m₀ + ρ) - φ m₀ - k * ρ))]
  have hneg : k * φ (m₀ + -ρ) < 0 := by
    have e : k * φ (m₀ + -ρ) = k * φ m₀ - k ^ 2 * ρ + k * (φ (m₀ + -ρ) - φ m₀ - k * -ρ) := by ring
    rw [e]
    linarith [le_abs_self (k * φ m₀), le_abs_self (k * (φ (m₀ + -ρ) - φ m₀ - k * -ρ))]
  -- intermediate value theorem on the line
  have hab : m₀ + -ρ ≤ m₀ + ρ := by linarith
  have hivt := intermediate_value_Icc (f := fun m => k * φ m) hab ((continuous_const.mul hφc).continuousOn)
  obtain ⟨m, hm, hm0⟩ := hivt ⟨hneg.le, hpos.le⟩
  have hφm : φ m = 0 := by
    rcases mul_eq_zero.mp hm0 with h | h
    · exact absurd h hk0
    · exact h
  have hmabs : |m - m₀| ≤ ρ := abs_le.mpr ⟨by linarith [hm.1], by linarith [hm.2]⟩
  have hWm : windowXi d (1 / 2 + (m : ℂ) * I) = 0 :=
    Complex.ext (by rw [Complex.zero_re]; exact hφm) (by rw [Complex.zero_im]; exact windowXi_crit_im d m)
  refine ⟨m, lt_of_le_of_lt hmabs hρη, hWm, ?_⟩
  -- uniqueness on the disc
  intro s hsb hWs
  have hmb : 1 / 2 + (m : ℂ) * I ∈ ball s₀ η := by
    have := hpt (m - m₀) (lt_of_le_of_lt hmabs hρη)
    rwa [show m₀ + (m - m₀) = m by ring] at this
  have h := hlin d hdη _ hmb s hsb
  rw [hWs, hWm, sub_self, zero_sub, norm_neg, norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul, hnk] at h
  have hN := norm_nonneg (s - (1 / 2 + (m : ℂ) * I))
  have hN0 : ‖s - (1 / 2 + (m : ℂ) * I)‖ ≤ 0 := by
    by_contra hlt
    push_neg at hlt
    have := mul_pos hkpos hlt
    linarith
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hN0)

/-! ### Leaving the line requires a collision -/

/-- **Off-line zeros reach the line only at collisions.** If off-line zeros of `W_ξ(·, d)` accumulate at the on-line
point `(1/2 + im₀, d₀)`, then that point is a zero with `Ξ(m₀ + d₀) = Ξ(m₀ - d₀)`: with `A' = Ξ`, both
`A(m₀ + d₀) = A(m₀ - d₀)` and `A'(m₀ + d₀) = A'(m₀ - d₀)` — a double zero of `W_ξ(·, d₀)`. -/
theorem windowXi_offline_collision {m₀ d₀ : ℝ}
    (hacc : ∀ ε > 0, ∃ d : ℝ, |d - d₀| < ε ∧ ∃ s : ℂ, ‖s - (1 / 2 + (m₀ : ℂ) * I)‖ < ε ∧
      windowXi d s = 0 ∧ s.re ≠ 1 / 2) :
    windowXi d₀ (1 / 2 + (m₀ : ℂ) * I) = 0 ∧ Xi (m₀ + d₀) = Xi (m₀ - d₀) := by
  set s₀ : ℂ := 1 / 2 + (m₀ : ℂ) * I with hs₀
  have hz : windowXi d₀ s₀ = 0 := by
    by_contra hne
    obtain ⟨ε, hε, hc⟩ := Metric.continuousAt_iff.mp (continuousAt_windowXi s₀ d₀) ‖windowXi d₀ s₀‖
      (norm_pos_iff.mpr hne)
    obtain ⟨d, hd, s, hs, hw, -⟩ := hacc ε hε
    have hdist : dist (s, d) (s₀, d₀) < ε := by
      rw [Prod.dist_eq, max_lt_iff, dist_eq_norm, Real.dist_eq]; exact ⟨hs, hd⟩
    have h := hc hdist
    simp only at h
    rw [hw, dist_eq_norm, zero_sub, norm_neg] at h
    exact lt_irrefl _ h
  refine ⟨hz, ?_⟩
  by_contra hne
  obtain ⟨r, hr, δ, hδ, hstay⟩ := windowXi_simple_zero_stays hz hne
  obtain ⟨d, hd, s, hs, hw, hre⟩ := hacc (min r δ) (lt_min hr hδ)
  obtain ⟨m, -, -, huniq⟩ := hstay d (lt_of_lt_of_le hd (min_le_right _ _))
  have hsb : s ∈ ball s₀ r := by rw [mem_ball, dist_eq_norm]; exact lt_of_lt_of_le hs (min_le_left _ _)
  have h := huniq s hsb hw
  apply hre
  rw [h]; simp

/-- **A curve of window zeros leaves the line only through a collision.** Let `c` be a continuous curve of zeros of
`W_ξ(·, d)`, `d ∈ [d₁, d₂]`, on the line at `d₁` and off it at `d₂`. Then at some `d* ∈ [d₁, d₂)` it is on the line at
a double zero: `W_ξ = 0`, `∂_s W_ξ = 0`, and `Ξ(m + d*) = Ξ(m - d*)` with `m = Im c(d*)`. -/
theorem windowXi_curve_leaves_at_collision {c : ℝ → ℂ} {d₁ d₂ : ℝ} (h12 : d₁ ≤ d₂)
    (hc : ContinuousOn c (Icc d₁ d₂)) (hzero : ∀ d ∈ Icc d₁ d₂, windowXi d (c d) = 0)
    (h1 : (c d₁).re = 1 / 2) (h2 : (c d₂).re ≠ 1 / 2) :
    ∃ d ∈ Ico d₁ d₂, (c d).re = 1 / 2 ∧ windowXi d (c d) = 0 ∧ deriv (windowXi d) (c d) = 0 ∧
      Xi ((c d).im + d) = Xi ((c d).im - d) := by
  set S := Icc d₁ d₂ ∩ (fun d => (c d).re) ⁻¹' {1 / 2} with hS
  have hcl : IsClosed S :=
    (Complex.continuous_re.comp_continuousOn hc).preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
  have hcpt : IsCompact S := isCompact_Icc.of_isClosed_subset hcl inter_subset_left
  have hne : S.Nonempty := ⟨d₁, ⟨left_mem_Icc.mpr h12, h1⟩⟩
  obtain ⟨d, ⟨hdI, hdre⟩, hmax⟩ := hcpt.exists_isGreatest hne
  have hdre' : (c d).re = 1 / 2 := hdre
  have hlt : d < d₂ := by
    rcases eq_or_lt_of_le hdI.2 with h | h
    · rw [h] at hdre'; exact absurd hdre' h2
    · exact h
  have hcd : c d = 1 / 2 + ((c d).im : ℂ) * I := by
    apply Complex.ext <;> simp [hdre']
  -- off-line zeros accumulate at `(c d, d)`
  have hacc : ∀ ε > 0, ∃ e : ℝ, |e - d| < ε ∧ ∃ s : ℂ, ‖s - (1 / 2 + ((c d).im : ℂ) * I)‖ < ε ∧
      windowXi e s = 0 ∧ s.re ≠ 1 / 2 := by
    intro ε hε
    obtain ⟨δ, hδ, hcδ⟩ := Metric.continuousWithinAt_iff.mp (hc d hdI) ε hε
    set e := min d₂ (d + min δ ε / 2) with he
    have hmpos : 0 < min δ ε := lt_min hδ hε
    have hde : d < e := lt_min hlt (by linarith)
    have hed : e - d ≤ min δ ε / 2 := by
      have := min_le_right d₂ (d + min δ ε / 2); linarith
    have heI : e ∈ Icc d₁ d₂ := ⟨by linarith [hdI.1], min_le_left _ _⟩
    have hdist : dist e d < δ := by
      rw [Real.dist_eq, abs_of_pos (by linarith)]
      linarith [min_le_left δ ε]
    refine ⟨e, ?_, c e, ?_, hzero e heI, ?_⟩
    · rw [abs_of_pos (by linarith)]; linarith [min_le_right δ ε]
    · rw [← hcd, ← dist_eq_norm]; exact hcδ heI hdist
    · intro hre
      have := hmax ⟨heI, hre⟩
      linarith
  obtain ⟨-, hXi⟩ := windowXi_offline_collision hacc
  refine ⟨d, ⟨hdI.1, hlt⟩, hdre', hzero d hdI, ?_, hXi⟩
  rw [hcd, deriv_windowXi_crit, hXi, sub_self]
  simp

/-! ### Near a non-degenerate on-line point every window zero is on the line; such points exist -/

/-- **Window zeros near a non-degenerate on-line point are on the line.** If `Ξ(m₀ + d₀) ≠ Ξ(m₀ - d₀)`, then for every
`d` near `d₀`, each zero of `W_ξ(·, d)` in a disc about `1/2 + im₀` lies on the critical line: its mirror partner
`1 - conj s` is a zero in the same disc, and `W_ξ(·, d)` is injective there. -/
theorem windowXi_zeros_on_line_near {m₀ d₀ : ℝ} (hs : Xi (m₀ + d₀) ≠ Xi (m₀ - d₀)) :
    ∃ r > 0, ∃ δ > 0, ∀ d : ℝ, |d - d₀| < δ → ∀ s ∈ ball (1 / 2 + (m₀ : ℂ) * I) r,
      windowXi d s = 0 → s.re = 1 / 2 := by
  set s₀ : ℂ := 1 / 2 + (m₀ : ℂ) * I with hs₀
  have ep : s₀ + d₀ * I = 1 / 2 + ((m₀ + d₀ : ℝ) : ℂ) * I := by rw [hs₀]; push_cast; ring
  have em : s₀ - d₀ * I = 1 / 2 + ((m₀ - d₀ : ℝ) : ℂ) * I := by rw [hs₀]; push_cast; ring
  have hL : riemannXi (s₀ + d₀ * I) ≠ riemannXi (s₀ - d₀ * I) := by
    rw [ep, em, xw_xi_crit, xw_xi_crit]; exact_mod_cast hs
  obtain ⟨η, hη, hlin⟩ := windowXi_lin_near s₀ d₀ hL
  refine ⟨η, hη, η, hη, fun d hd s hsb hW => ?_⟩
  have hm0 : 1 - conj s₀ = s₀ := by rw [hs₀]; exact xw_crit_mirror m₀
  have hsum : s₀ + conj s₀ = 1 := by linear_combination -hm0
  have hmir : 1 - conj s ∈ ball s₀ η := by
    rw [mem_ball, dist_eq_norm] at hsb ⊢
    have e : 1 - conj s - s₀ = conj (s₀ - s) := by
      rw [map_sub]; linear_combination -hsum
    rw [e, Complex.norm_conj, norm_sub_rev]
    exact hsb
  have h := hlin d hd s hsb (1 - conj s) hmir
  rw [hW, windowXi_zero_mirror hW, sub_self, zero_sub, norm_neg, norm_mul, norm_mul, norm_neg, Complex.norm_I,
    one_mul] at h
  have hκ : 0 < ‖riemannXi (s₀ + d₀ * I) - riemannXi (s₀ - d₀ * I)‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hL)
  have hN : ‖1 - conj s - s‖ = 0 := by
    by_contra hne
    have hpos := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)
    have := mul_pos hκ hpos
    linarith
  have h0 := congrArg Complex.re (norm_eq_zero.mp hN)
  simp only [Complex.sub_re, Complex.one_re, Complex.conj_re, Complex.zero_re] at h0
  linarith

lemma riemannXi_two : riemannXi 2 = (π : ℂ) / 3 := by
  rw [riemannXi_eq (by norm_num) (by norm_num), completed_eq_Gammaℝ_mul (by norm_num), riemannZeta_two,
    Complex.Gammaℝ, show (2 : ℂ) / 2 = 1 by norm_num, Complex.Gamma_one, show -(2 : ℂ) / 2 = -1 by norm_num,
    Complex.cpow_neg_one]
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  field_simp
  ring

/-- `Ξ` is not constant on the line (`ξ(2) = π/3 ≠ 1 = ξ(0)`, identity theorem). -/
theorem exists_Xi_ne : ∃ a b : ℝ, a < b ∧ Xi a ≠ Xi b := by
  by_contra hno
  push_neg at hno
  have hconst : ∀ t : ℝ, riemannXi (1 / 2 + (t : ℂ) * I) = riemannXi (1 / 2) := by
    intro t
    have h0 : riemannXi (1 / 2 + ((0 : ℝ) : ℂ) * I) = riemannXi (1 / 2) := by simp
    rw [xw_xi_crit, ← h0, xw_xi_crit]
    rcases lt_trichotomy t 0 with h | h | h
    · rw [hno t 0 h]
    · rw [h]
    · rw [hno 0 t h]
  have hf : AnalyticOnNhd ℂ (fun z => riemannXi z - riemannXi (1 / 2)) univ := fun z _ =>
    (differentiable_riemannXi.sub_const _).analyticAt z
  rcases (hf (1 / 2) (mem_univ _)).eventually_eq_zero_or_eventually_ne_zero with h | h
  · have heq := hf.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ (mem_univ (1 / 2 : ℂ)) h
    have e2 := heq (mem_univ 2)
    have e0 := heq (mem_univ 0)
    simp only [Pi.zero_apply] at e2 e0
    rw [riemannXi_two] at e2
    have hx0 : riemannXi 0 = 1 := by simp [riemannXi]
    rw [hx0] at e0
    have hπ : (π : ℝ) / 3 = 1 := by
      have : (π : ℂ) / 3 = 1 := by linear_combination e2 - e0
      exact_mod_cast this
    linarith [Real.pi_gt_three]
  · rw [eventually_nhdsWithin_iff] at h
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp h
    have hdist : dist (1 / 2 + ((ε / 2 : ℝ) : ℂ) * I) (1 / 2 : ℂ) < ε := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (by linarith)]
      linarith
    have hne : (1 / 2 + ((ε / 2 : ℝ) : ℂ) * I) ∈ ({(1 / 2 : ℂ)}ᶜ : Set ℂ) := by
      intro hm
      have := congrArg Complex.im (Set.mem_singleton_iff.mp hm)
      simp at this
      linarith
    exact hball hdist hne (by rw [hconst, sub_self])

/-- **Non-vacuity:** non-degenerate on-line points `(m₀, d₀)`, `d₀ > 0`, exist. -/
theorem windowXi_zeros_on_line_near_nonvacuous : ∃ m₀ d₀ : ℝ, 0 < d₀ ∧ Xi (m₀ + d₀) ≠ Xi (m₀ - d₀) := by
  obtain ⟨a, b, hab, hne⟩ := exists_Xi_ne
  refine ⟨(a + b) / 2, (b - a) / 2, by linarith, ?_⟩
  rw [show (a + b) / 2 + (b - a) / 2 = b by ring, show (a + b) / 2 - (b - a) / 2 = a by ring]
  exact Ne.symm hne

end Generations
