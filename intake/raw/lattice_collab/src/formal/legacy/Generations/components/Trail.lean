import Mathlib

/-!
# The ζ trail (V55)

`zetaTrail t = ∫₀ᵗ ζ(1/2 + iu) du`, drawn as a planar curve.

* Step 1 `hasDerivAt_zetaTrail`, `zetaTrail_stops_iff`: the trail's velocity is `ζ(1/2+it)`, so it stops
  exactly at the zeros on the critical line (touchdowns).
* Step 2 `zeta_crit_eq`: `ζ(1/2+it) = u(t) · Z(t)` with `u(t) = conj Γ_ℝ / ‖Γ_ℝ‖ = e^{-iθ(t)}` a unit vector
  (`heading_eq_exp`) and `Z(t)` real: the trail always moves along the lens heading `±u(t)`, with signed speed `Z`.
* Step 3 `zeta_crit_eq_heading_sq_mul_conj`: the functional equation on the line is the reflection
  `ζ(1/2+it) = u(t)² · conj ζ(1/2+it)`, with factor `Γ_ℝ(1-s)/Γ_ℝ(s) = u(t)²` (`chi_crit`), unimodular.
* Step 4 (the wheel) `oneTermTrail_eq`, `oneTermTrail_im_ge`, `oneTermTrail_touch_iff`, `norm_oneTermTrail_sub_center`:
  keeping only `n = 1` with a constant lens speed `ω`, the trail is an exact cycloid: a wheel of radius `1/(2ω)`
  whose centre moves at unit speed, rolling on the line `Im = -1/ω` without slipping; it touches the line exactly
  where it stops.
* Step 5 (no slip, every term) `natCast_cpow_crit_sub_one`, `norm_mirror_eq_norm_direct`, `direct_add_mirror_eq`,
  `direct_add_mirror_eq_zero_iff`: on the critical line the mirror terms `c · n^{s-1}` (`‖c‖ = 1`) move at exactly the
  speed of the direct terms `n^{-s}`; ground + wheel always moves along `±e^{-iφ}` and stops exactly when the two are
  antiparallel.
* Step 6 (cusp) `trail_cusp_left`, `trail_cusp_right`: at a sign change of `Z` the trail's unit tangent flips from
  `-u(t₀)` to `+u(t₀)`.
-/

open Complex ComplexConjugate Filter Topology

namespace Generations

lemma half_add_mul_I_ne_one (t : ℝ) : (1 / 2 + (t : ℂ) * I) ≠ 1 := by
  intro h
  have := congrArg Complex.re h
  norm_num at this

lemma continuous_zeta_crit : Continuous (fun u : ℝ => riemannZeta (1 / 2 + u * I)) := by
  rw [continuous_iff_continuousAt]
  intro u
  have hg : Continuous (fun u : ℝ => (1 / 2 : ℂ) + u * I) := by fun_prop
  exact ContinuousAt.comp (g := riemannZeta)
    (differentiableAt_riemannZeta (half_add_mul_I_ne_one u)).continuousAt hg.continuousAt

/-- The ζ trail. -/
noncomputable def zetaTrail (t : ℝ) : ℂ := ∫ u in (0 : ℝ)..t, riemannZeta (1 / 2 + u * I)

/-- **Step 1.** The trail's velocity is ζ on the critical line. -/
theorem hasDerivAt_zetaTrail (t : ℝ) : HasDerivAt zetaTrail (riemannZeta (1 / 2 + t * I)) t :=
  (continuous_zeta_crit.integral_hasStrictDerivAt 0 t).hasDerivAt

/-- **Step 1'.** Touchdowns: the trail stops exactly at the zeros of ζ on the critical line. -/
theorem zetaTrail_stops_iff (t : ℝ) : deriv zetaTrail t = 0 ↔ riemannZeta (1 / 2 + t * I) = 0 := by
  rw [(hasDerivAt_zetaTrail t).deriv]

/-! ## Step 2: heading and signed speed -/

lemma Gammaℝ_crit_ne_zero (t : ℝ) : Gammaℝ (1 / 2 + t * I) ≠ 0 :=
  Gammaℝ_ne_zero_of_re_pos (by simp)

/-- The lens heading `u(t) = conj Γ_ℝ(1/2+it) / ‖Γ_ℝ(1/2+it)‖` (`= e^{-iθ(t)}`, `heading_eq_exp`). -/
noncomputable def heading (t : ℝ) : ℂ :=
  conj (Gammaℝ (1 / 2 + t * I)) / (‖Gammaℝ (1 / 2 + t * I)‖ : ℂ)

/-- Hardy's `Z`: the trail's signed speed. -/
noncomputable def hardyZ (t : ℝ) : ℝ :=
  (completedRiemannZeta (1 / 2 + t * I)).re / ‖Gammaℝ (1 / 2 + t * I)‖

lemma norm_heading (t : ℝ) : ‖heading t‖ = 1 := by
  have h := norm_ne_zero_iff.mpr (Gammaℝ_crit_ne_zero t)
  rw [heading, norm_div, RCLike.norm_conj, Complex.norm_real, norm_norm, div_self h]

/-- The heading is the Riemann–Siegel phase: `u(t) = e^{-iθ(t)}`. -/
theorem heading_eq_exp (t : ℝ) : heading t = exp (-(rsTheta t : ℂ) * I) := by
  have h := congrArg conj (rsTheta_phase t)
  rw [← Complex.exp_conj, map_div₀, Complex.conj_ofReal] at h
  rw [heading, ← h]
  congr 1
  simp [Complex.conj_ofReal]

lemma Gammaℝ_mul_conj (t : ℝ) :
    Gammaℝ (1 / 2 + t * I) * conj (Gammaℝ (1 / 2 + t * I)) =
      ((‖Gammaℝ (1 / 2 + t * I)‖ : ℝ) : ℂ) ^ 2 := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; ring

/-- **Step 2.** `ζ(1/2+it) = u(t) · Z(t)`: the trail moves along the lens heading with real signed speed `Z`. -/
theorem zeta_crit_eq (t : ℝ) : riemannZeta (1 / 2 + t * I) = heading t * (hardyZ t : ℂ) := by
  set s : ℂ := 1 / 2 + t * I with hs
  have hre : 0 < s.re := by simp [hs]
  have hG : Gammaℝ s ≠ 0 := Gammaℝ_crit_ne_zero t
  have hn : ((‖Gammaℝ s‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hG
  have him : (completedRiemannZeta s).im = 0 := by rw [hs]; exact completedRiemannZeta_critical_real t
  have hreal : completedRiemannZeta s = ((completedRiemannZeta s).re : ℂ) := by
    apply Complex.ext <;> simp [him]
  have hz : riemannZeta s = completedRiemannZeta s / Gammaℝ s := by
    rw [completed_eq_Gammaℝ_mul hre]; field_simp
  have hm := Gammaℝ_mul_conj t
  rw [← hs] at hm
  rw [hz, hreal, heading, hardyZ, ← hs]
  push_cast
  rw [div_mul_div_comm, div_eq_div_iff hG (mul_ne_zero hn hn)]
  linear_combination (-((completedRiemannZeta s).re : ℂ)) * hm

/-- The signed speed is the speed: `‖ζ(1/2+it)‖ = |Z(t)|`. -/
theorem norm_zeta_crit (t : ℝ) : ‖riemannZeta (1 / 2 + t * I)‖ = |hardyZ t| := by
  rw [zeta_crit_eq, norm_mul, norm_heading, one_mul, Complex.norm_real, Real.norm_eq_abs]

/-- Touchdowns are the zeros of `Z`. -/
theorem zetaTrail_stops_iff_hardyZ (t : ℝ) : deriv zetaTrail t = 0 ↔ hardyZ t = 0 := by
  rw [zetaTrail_stops_iff, zeta_crit_eq, mul_eq_zero, Complex.ofReal_eq_zero]
  constructor
  · rintro (h | h)
    · exact absurd (congrArg norm h) (by rw [norm_heading, norm_zero]; exact one_ne_zero)
    · exact h
  · exact Or.inr

/-! ## Step 3: the functional equation is a reflection -/

/-- The functional-equation factor on the line: `Γ_ℝ(1-s)/Γ_ℝ(s) = u(t)²`, a unit complex number. -/
theorem chi_crit (t : ℝ) :
    Gammaℝ (1 - (1 / 2 + t * I)) / Gammaℝ (1 / 2 + t * I) = heading t ^ 2 := by
  set s : ℂ := 1 / 2 + t * I with hs
  have hG : Gammaℝ s ≠ 0 := Gammaℝ_crit_ne_zero t
  have hn : ((‖Gammaℝ s‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hG
  have hcs : 1 - s = conj s := by apply Complex.ext <;> norm_num [hs]
  have hm := Gammaℝ_mul_conj t
  rw [← hs] at hm
  rw [hcs, Gammaℝ_conj, heading, ← hs, div_pow, div_eq_div_iff hG (pow_ne_zero 2 hn)]
  linear_combination (-(conj (Gammaℝ s))) * hm

/-- **Step 3.** On the critical line the functional equation reads `ζ = u² · conj ζ`: the velocity is its own
reflection in the line through `0` with direction `u(t)`. -/
theorem zeta_crit_eq_heading_sq_mul_conj (t : ℝ) :
    riemannZeta (1 / 2 + t * I) = heading t ^ 2 * conj (riemannZeta (1 / 2 + t * I)) := by
  rw [zeta_crit_eq, map_mul, Complex.conj_ofReal]
  have hu : heading t * conj (heading t) = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_heading]; norm_num
  linear_combination (-(heading t) * (hardyZ t : ℂ)) * hu

/-! ## Step 4: one term is an exact cycloid (a wheel rolling without slipping) -/

/-- The one-term trail with constant lens speed `ω`: velocity `1 + e^{-2iωu}`. -/
noncomputable def oneTermTrail (ω t : ℝ) : ℂ :=
  ∫ u in (0 : ℝ)..t, (1 + exp (-(2 * (ω : ℂ)) * (u : ℂ) * I))

lemma hasDerivAt_cycloid (ω : ℝ) (hω : ω ≠ 0) (u : ℝ) :
    HasDerivAt (fun u : ℝ => ((u : ℂ) - I / (2 * ω)) + I / (2 * ω) * exp (-(2 * (ω : ℂ)) * (u : ℂ) * I))
      (1 + exp (-(2 * (ω : ℂ)) * (u : ℂ) * I)) u := by
  have hω' : (ω : ℂ) ≠ 0 := by exact_mod_cast hω
  have h1 : HasDerivAt (fun u : ℝ => (u : ℂ)) 1 u := (hasDerivAt_id u).ofReal_comp
  have h2 : HasDerivAt (fun u : ℝ => -(2 * (ω : ℂ)) * (u : ℂ) * I) (-(2 * (ω : ℂ)) * 1 * I) u :=
    (h1.const_mul _).mul_const _
  have h3 := (h2.cexp).const_mul (I / (2 * ω))
  convert (h1.sub_const (I / (2 * ω))).add h3 using 1
  field_simp
  ring_nf
  rw [Complex.I_sq]
  ring

/-- **Step 4.** The one-term trail is an exact cycloid: centre `t - i/(2ω)`, radius `1/(2ω)`. -/
theorem oneTermTrail_eq {ω : ℝ} (hω : ω ≠ 0) (t : ℝ) :
    oneTermTrail ω t = ((t : ℂ) - I / (2 * ω)) + I / (2 * ω) * exp (-(2 * (ω : ℂ)) * (t : ℂ) * I) := by
  have hcont : Continuous (fun u : ℝ => (1 + exp (-(2 * (ω : ℂ)) * (u : ℂ) * I))) := by fun_prop
  rw [oneTermTrail, intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u _ => hasDerivAt_cycloid ω hω u) (hcont.intervalIntegrable _ _)]
  simp

/-- The point is always at distance `1/(2|ω|)` from the centre `t - i/(2ω)`, which moves at unit speed:
a wheel of radius `1/(2ω)` turning at angular speed `2ω`, so its rim speed equals its centre's speed (no slip). -/
theorem norm_oneTermTrail_sub_center {ω : ℝ} (hω : ω ≠ 0) (t : ℝ) :
    ‖oneTermTrail ω t - ((t : ℂ) - I / (2 * ω))‖ = 1 / (2 * |ω|) := by
  rw [oneTermTrail_eq hω, add_sub_cancel_left, norm_mul]
  have he : ‖exp (-(2 * (ω : ℂ)) * (t : ℂ) * I)‖ = 1 := by
    have : -(2 * (ω : ℂ)) * (t : ℂ) * I = ((-(2 * ω * t) : ℝ) : ℂ) * I := by push_cast; ring
    rw [this, Complex.norm_exp_ofReal_mul_I]
  rw [he, mul_one, norm_div, Complex.norm_I, norm_mul, Complex.norm_ofNat, Complex.norm_real,
    Real.norm_eq_abs]

/-- The cycloid in coordinates: `x = t + sin(2ωt)/(2ω)`, `y = (cos(2ωt) - 1)/(2ω)`. -/
lemma oneTermTrail_cartesian {ω : ℝ} (hω : ω ≠ 0) (t : ℝ) :
    oneTermTrail ω t = ((t + Real.sin (2 * ω * t) / (2 * ω) : ℝ) : ℂ) +
      (((Real.cos (2 * ω * t) - 1) / (2 * ω) : ℝ) : ℂ) * I := by
  have : -(2 * (ω : ℂ)) * (t : ℂ) * I = ((-(2 * ω * t) : ℝ) : ℂ) * I := by push_cast; ring
  have hω' : (ω : ℂ) ≠ 0 := by exact_mod_cast hω
  rw [oneTermTrail_eq hω, this, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_neg, Real.sin_neg]
  push_cast
  field_simp
  ring_nf
  rw [Complex.I_sq]
  ring

lemma oneTermTrail_im {ω : ℝ} (hω : ω ≠ 0) (t : ℝ) :
    (oneTermTrail ω t).im = (Real.cos (2 * ω * t) - 1) / (2 * ω) := by
  rw [oneTermTrail_cartesian hω, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im]
  ring

/-- The one-term velocity in coordinates. -/
lemma oneTerm_velocity_cartesian (ω t : ℝ) :
    1 + exp (-(2 * (ω : ℂ)) * (t : ℂ) * I) =
      ((1 + Real.cos (2 * ω * t) : ℝ) : ℂ) + ((-Real.sin (2 * ω * t) : ℝ) : ℂ) * I := by
  have : -(2 * (ω : ℂ)) * (t : ℂ) * I = ((-(2 * ω * t) : ℝ) : ℂ) * I := by push_cast; ring
  rw [this, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
  push_cast; ring

/-- The one-term trail stops exactly when `cos(2ωt) = -1`. -/
lemma oneTerm_velocity_eq_zero_iff (ω t : ℝ) :
    1 + exp (-(2 * (ω : ℂ)) * (t : ℂ) * I) = 0 ↔ Real.cos (2 * ω * t) = -1 := by
  rw [oneTerm_velocity_cartesian, Complex.ext_iff]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.ofReal_im,
    Complex.I_im, Complex.zero_re, Complex.add_im, Complex.mul_im, Complex.zero_im]
  constructor
  · rintro ⟨h1, -⟩; linarith
  · intro h
    have hs : Real.sin (2 * ω * t) = 0 := by nlinarith [Real.sin_sq_add_cos_sq (2 * ω * t)]
    constructor <;> simp [h, hs]

/-- **The ground.** The one-term trail never goes below the line `Im = -1/ω` (`ω > 0`). -/
theorem oneTermTrail_im_ge {ω : ℝ} (hω : 0 < ω) (t : ℝ) : -1 / ω ≤ (oneTermTrail ω t).im := by
  rw [oneTermTrail_im hω.ne', div_le_div_iff₀ hω (by positivity)]
  nlinarith [Real.neg_one_le_cos (2 * ω * t)]

/-- **Touchdown = rolling contact.** The one-term trail touches the ground exactly when it stops. -/
theorem oneTermTrail_touch_iff {ω : ℝ} (hω : 0 < ω) (t : ℝ) :
    (oneTermTrail ω t).im = -1 / ω ↔ 1 + exp (-(2 * (ω : ℂ)) * (t : ℂ) * I) = 0 := by
  rw [oneTerm_velocity_eq_zero_iff, oneTermTrail_im hω.ne']
  constructor
  · intro h; field_simp at h; linarith
  · intro h; rw [h]; field_simp; ring

/-! ## Step 5: no slip for every term -/

/-- On the critical line `n^{s-1} = conj(n^{-s})`. -/
lemma natCast_cpow_crit_sub_one (n : ℕ) (t : ℝ) :
    (n : ℂ) ^ ((1 / 2 + t * I) - 1) = conj ((n : ℂ) ^ (-(1 / 2 + t * I))) := by
  have harg : (n : ℂ).arg ≠ Real.pi := by rw [Complex.natCast_arg]; exact Real.pi_ne_zero.symm
  have hc : conj (-(1 / 2 + (t : ℂ) * I)) = (1 / 2 + t * I) - 1 := by
    apply Complex.ext <;> norm_num
  rw [← hc, Complex.cpow_conj _ _ harg, Complex.conj_natCast]

/-- **Step 5.** The mirror terms (any unimodular factor `c`) move at exactly the speed of the direct terms. -/
theorem norm_mirror_eq_norm_direct (S : Finset ℕ) (t : ℝ) {c : ℂ} (hc : ‖c‖ = 1) :
    ‖c * ∑ n ∈ S, (n : ℂ) ^ ((1 / 2 + t * I) - 1)‖ = ‖∑ n ∈ S, (n : ℂ) ^ (-(1 / 2 + t * I))‖ := by
  simp_rw [natCast_cpow_crit_sub_one]
  rw [← map_sum, norm_mul, hc, one_mul, RCLike.norm_conj]

/-- Ground + wheel always moves along `±e^{-iφ}`: `D + e^{-2iφ} conj D = e^{-iφ} · 2 Re(e^{iφ} D)`. -/
theorem direct_add_mirror_eq (D : ℂ) (φ : ℝ) :
    D + exp (-(2 * (φ : ℂ)) * I) * conj D =
      exp (-(φ : ℂ) * I) * ((2 * (exp ((φ : ℂ) * I) * D).re : ℝ) : ℂ) := by
  rw [← Complex.add_conj, map_mul, ← Complex.exp_conj]
  have hc : conj ((φ : ℂ) * I) = -(φ : ℂ) * I := by simp [Complex.conj_ofReal]
  rw [hc]
  have e1 : exp (-(φ : ℂ) * I) * exp ((φ : ℂ) * I) = 1 := by rw [← Complex.exp_add]; ring_nf; simp
  have e2 : exp (-(φ : ℂ) * I) * exp (-(φ : ℂ) * I) = exp (-(2 * (φ : ℂ)) * I) := by
    rw [← Complex.exp_add]; ring_nf
  linear_combination (-D) * e1 - conj D * e2

/-- **Every antiparallel moment is a touchdown:** ground + wheel stops iff `Re(e^{iφ} D) = 0`. -/
theorem direct_add_mirror_eq_zero_iff (D : ℂ) (φ : ℝ) :
    D + exp (-(2 * (φ : ℂ)) * I) * conj D = 0 ↔ (exp ((φ : ℂ) * I) * D).re = 0 := by
  rw [direct_add_mirror_eq, mul_eq_zero, Complex.ofReal_eq_zero]
  simp [Complex.exp_ne_zero]

/-! ## Step 6: touchdowns are cusps -/

lemma continuous_Gammaℝ_crit : Continuous (fun t : ℝ => Gammaℝ (1 / 2 + t * I)) := by
  have hinv : Continuous (fun t : ℝ => (Gammaℝ (1 / 2 + t * I))⁻¹) :=
    differentiable_Gammaℝ_inv.continuous.comp (by fun_prop)
  have := hinv.inv₀ (fun t => inv_ne_zero (Gammaℝ_crit_ne_zero t))
  simpa using this

lemma continuous_heading : Continuous heading := by
  unfold heading
  have hG := continuous_Gammaℝ_crit
  exact (Complex.continuous_conj.comp hG).div (Complex.continuous_ofReal.comp hG.norm)
    (fun t => by exact_mod_cast norm_ne_zero_iff.mpr (Gammaℝ_crit_ne_zero t))

/-- Away from touchdowns the unit tangent is `sign(Z) · u(t)`. -/
lemma unit_tangent_eq {t : ℝ} (h : hardyZ t ≠ 0) :
    riemannZeta (1 / 2 + t * I) / (‖riemannZeta (1 / 2 + t * I)‖ : ℂ) =
      ((SignType.sign (hardyZ t) : ℝ) : ℂ) * heading t := by
  rw [norm_zeta_crit, zeta_crit_eq]
  have : ((hardyZ t : ℝ) : ℂ) ≠ 0 := by exact_mod_cast h
  rcases lt_or_gt_of_ne h with hneg | hpos
  · rw [abs_of_neg hneg, sign_neg hneg]
    push_cast; field_simp; simp
  · rw [abs_of_pos hpos, sign_pos hpos]
    field_simp; simp

/-- **Step 6 (cusp, arriving).** If `Z < 0` just before `t₀`, the trail arrives at `t₀` moving along `-u(t₀)`. -/
theorem trail_cusp_left {t₀ : ℝ} (h : ∀ᶠ t in 𝓝[<] t₀, hardyZ t < 0) :
    Tendsto (fun t : ℝ => riemannZeta (1 / 2 + t * I) / (‖riemannZeta (1 / 2 + t * I)‖ : ℂ)) (𝓝[<] t₀)
      (𝓝 (-heading t₀)) := by
  have hlim : Tendsto (fun t => -heading t) (𝓝[<] t₀) (𝓝 (-heading t₀)) :=
    (continuous_heading.neg.tendsto t₀).mono_left nhdsWithin_le_nhds
  refine hlim.congr' ?_
  filter_upwards [h] with t ht
  rw [unit_tangent_eq ht.ne, sign_neg ht]
  simp

/-- **Step 6 (cusp, leaving).** If `Z > 0` just after `t₀`, the trail leaves `t₀` along `+u(t₀)`: at a sign change of
`Z` the direction of motion reverses (a cusp). -/
theorem trail_cusp_right {t₀ : ℝ} (h : ∀ᶠ t in 𝓝[>] t₀, 0 < hardyZ t) :
    Tendsto (fun t : ℝ => riemannZeta (1 / 2 + t * I) / (‖riemannZeta (1 / 2 + t * I)‖ : ℂ)) (𝓝[>] t₀)
      (𝓝 (heading t₀)) := by
  have hlim : Tendsto heading (𝓝[>] t₀) (𝓝 (heading t₀)) :=
    (continuous_heading.tendsto t₀).mono_left nhdsWithin_le_nhds
  refine hlim.congr' ?_
  filter_upwards [h] with t ht
  rw [unit_tangent_eq ht.ne', sign_pos ht]
  simp

end Generations
