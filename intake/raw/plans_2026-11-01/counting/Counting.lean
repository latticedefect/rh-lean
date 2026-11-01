import Mathlib
import Definitions.Def_RH_Thesis_WeilForm
import Definitions.Def_RH_Thesis_Kerr
import Definitions.Def_RH_Thesis_Xi
import Definitions.Def_RH_Thesis_Zeros
import Definitions.Def_RH_Hub
import Theorems.Thm_RH_Thesis_Kerr_rsTheta_hasDerivAt
import Theorems.Thm_RH_Thesis_Kerr_gammaFactor_polar
import Theorems.Thm_RH_Thesis_Throat_throat
import Theorems.Thm_RH_Thesis_Xi_xi_zero_iff
import Theorems.Thm_RH_Thesis_Xi_xi_conj
import Theorems.Thm_RH_Thesis_Xi_xi_differentiable
import Theorems.Thm_RH_Thesis_Xi_riemannZeta_conj
import Theorems.Thm_RH_Thesis_Xi_completedRiemannZeta_conj
import Theorems.Thm_RH_Thesis_Reflection_xi_one_sub
import Definitions.Def_RH_Thesis_Reflection
import Theorems.Thm_RH_Thesis_Reflection_isNontrivialZero_reflect
import Theorems.Thm_RH_Thesis_Reflection_reflect_involutive
import Theorems.Thm_RH_Thesis_xiZero_im_ne_zero
import Theorems.Thm_RH_Hub_leaf_iff_mathlibRH
import Theorems.Thm_RH_ArgumentPrinciple_finite_zeros_of_isCompact
import Definitions.Def_RH_WeilParity_Sectors
import Definitions.Def_RH_WeilParity_Weil
import Definitions.Def_RH_WeilParity_Conv
import Definitions.Def_RH_WeilParity_ArchIntegrable
import Definitions.Def_RH_Thesis_PhotonFree
import Theorems.Thm_RH_ConnectLeeYang_weil_conv_eq_weilForm
import Theorems.Thm_RH_Thesis_Base_window_hasCompactSupport
import Theorems.Thm_RH_Thesis_CC_integrable_cosTransform_sq
import Theorems.Thm_RH_Thesis_CC_fourier_window
import Theorems.Thm_RH_Hub_leaf_iff_photonFree
import Vendor.Nov01.WeilBridge
import Vendor.Nov01.ConnectWeil

/-!
# Counting (2026-11-01): the thermal / counting picture of RH, chased in Lean

Tom: "is A just the flip rate of temperature and prime just half flips, maybe lined-up half flips where the
prime resonance come from", "is Riemann just counting how many blackholes can be aligned half flips",
"chase all of this I think its close to what I think".

This file separates, line by line, what is a THEOREM here and what is INTERPRETATION.

* Section A (thermal throat). Theorem content: the sealed throat correlator `1/√cosh x` is
  `(cosh x)^(-2h)` with `h = 1/4`, and the complex-shift identities `cosh z = -i sinh (z + iπ/2)`,
  `cosh (z + iπ) = -cosh z`.  INTERPRETATION (docstrings only): Unruh/Bisognano-Wichmann temperature `β = 2π`,
  the shift `iπ/2` in the scaling variable is the KMS half period, the sign change under the full shift is the
  "flip".  None of the physics is formalised.
* Section B (thermal floor).  Theorem content: a globally continuous branch `θ` of the Riemann-Siegel phase,
  `archKernel = 2 θ'`, `θ` is odd, `Γ(¼ + it/2) = |Γ| e^{i(θ + (t/2) log π)}`, and the Fourier form of the
  Weil form `W = (2/π) ∫₀^∞ ĝ² (θ' − P_x)`.  INTERPRETATION: `θ'` = smooth zero density = "thermal floor";
  `P_x` = "prime half-flip sum".
* Section C (Hardy's flip function).  Theorem content: `Λ(½+it)` is real, `Zr` is even, the zeros of `ζ` on the
  critical line are exactly the zeros of `Zr`; and Hardy's `Z = e^{iθ} ζ(½+it)` is real, with `Zr = π^{-1/4}|Γ| Z`.
* Section D (counting).  Theorem content: `N(T)`, `N₀(T)` are finite, and `RiemannHypothesis ↔ ∀ T > 0, N₀(T) = N(T)`.
  This is a true restatement of RH; it is NOT progress toward RH (see NOTES.md).
-/

open Complex

/-! ## Section A: the thermal throat -/

/-! ### INTERPRETATION (not formalised; nothing below uses it)
The dilation flow on the half line has Rindler/Unruh structure: the vacuum restricted to a half line is thermal for
the dilation generator at inverse temperature `β = 2π` (Bisognano-Wichmann), and the modular conjugation is the
reflection.  In the scaling variable `x = π t / β` a thermal two-point function of a primary of weight `h` is
`(sinh x)^(-2h)` in real time; the throat correlator `(cosh x)^(-2h)`, `h = 1/4`, is the same function at the half-period
shift `x ↦ x + iπ/2` (the KMS half period `iβ/2`), because `cosh z = -i sinh (z + iπ/2)`.  The full shift `iπ` (a
full imaginary period) multiplies by `-1`: a "flip"; two half shifts compose to one flip.  What the Lean below proves
is only the algebra of those complex shifts and that the sealed throat equals `(cosh x)^(-1/2)`.  That the throat
IS an Unruh/KMS state, and that "A = flip rate of temperature", are NOT statements proved or even stated here.
-/

namespace RH.Counting.A

/-- A thermal two-point function of a primary of weight `h` at the modular temperature, in the scaling variable
`x = π t / β`: `G_h(x) = (cosh x)^(-2h)`. (Real argument; `cosh x ≥ 1` so the real power is the honest one.) -/
noncomputable def thermal (h x : ℝ) : ℝ := (Real.cosh x) ^ (-2 * h)

/-- **The throat correlator is a thermal two-point function with `h = ¼`.**  Pure algebra:
`1/√(cosh x) = (cosh x)^(-1/2)`. -/
theorem throat_eq_thermal (x : ℝ) : 1 / Real.sqrt (Real.cosh x) = thermal (1 / 4) x := by
  unfold thermal
  rw [Real.sqrt_eq_rpow, one_div, ← Real.rpow_neg (Real.cosh_pos x).le]
  norm_num

/-- The sealed throat identity restated: `⟨ξ, U_x ξ⟩ = G_{1/4}(x)`. -/
theorem throat_is_thermal (x : ℝ) :
    ∫ u, RH.Thesis.Throat.xi u * RH.Thesis.Throat.dilate x RH.Thesis.Throat.xi u = thermal (1 / 4) x := by
  rw [RH.Thesis.Throat.throat, throat_eq_thermal]

/-- The thermal correlator is even in `x` (time reversal / modular reflection at the level of the correlator). -/
theorem thermal_even (h x : ℝ) : thermal h (-x) = thermal h x := by
  unfold thermal; rw [Real.cosh_neg]

/-- It is positive and equals `1` at `x = 0`. -/
theorem thermal_pos (h x : ℝ) : 0 < thermal h x := by
  unfold thermal; exact Real.rpow_pos_of_pos (Real.cosh_pos x) _

theorem thermal_zero (h : ℝ) : thermal h 0 = 1 := by
  unfold thermal; simp

/-- **Half-period shift.**  `cosh z = -i · sinh (z + iπ/2)`. -/
theorem cosh_eq_neg_I_mul_sinh_add (z : ℂ) :
    Complex.cosh z = -I * Complex.sinh (z + (Real.pi : ℂ) / 2 * I) := by
  rw [Complex.sinh_add, show ((Real.pi : ℂ) / 2 * I) = ((Real.pi / 2 : ℝ) : ℂ) * I by push_cast; ring,
    Complex.cosh_mul_I, Complex.sinh_mul_I]
  rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_two, Real.sin_pi_div_two]
  simp
  ring_nf
  simp [Complex.I_sq]

/-- `sinh` half-shift: `sinh (z + iπ/2) = i cosh z`. -/
theorem sinh_add_half (z : ℂ) : Complex.sinh (z + (Real.pi : ℂ) / 2 * I) = I * Complex.cosh z := by
  have h := cosh_eq_neg_I_mul_sinh_add z
  have : Complex.sinh (z + (Real.pi : ℂ) / 2 * I) = I * Complex.cosh z := by
    rw [h]; ring_nf; simp [Complex.I_sq]
  exact this

/-- `cosh` half-shift: `cosh (z + iπ/2) = i sinh z`. -/
theorem cosh_add_half (z : ℂ) : Complex.cosh (z + (Real.pi : ℂ) / 2 * I) = I * Complex.sinh z := by
  rw [Complex.cosh_add, show ((Real.pi : ℂ) / 2 * I) = ((Real.pi / 2 : ℝ) : ℂ) * I by push_cast; ring,
    Complex.cosh_mul_I, Complex.sinh_mul_I]
  rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_two, Real.sin_pi_div_two]
  simp
  ring

/-- **Full-period shift is the flip.**  `cosh (z + iπ) = -cosh z`. -/
theorem cosh_add_pi_I (z : ℂ) : Complex.cosh (z + (Real.pi : ℂ) * I) = - Complex.cosh z := by
  rw [Complex.cosh_add, Complex.cosh_mul_I, Complex.sinh_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_pi, Real.sin_pi]
  simp

theorem sinh_add_pi_I (z : ℂ) : Complex.sinh (z + (Real.pi : ℂ) * I) = - Complex.sinh z := by
  rw [Complex.sinh_add, Complex.cosh_mul_I, Complex.sinh_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_pi, Real.sin_pi]
  simp

/-- **Two half flips make one flip** (the half shift applied twice is the full shift, and the factor `i` squares to `-1`):
`cosh (z + iπ/2 + iπ/2) = -cosh z`, derived from the half-shift identities only. -/
theorem two_half_flips (z : ℂ) :
    Complex.cosh ((z + (Real.pi : ℂ) / 2 * I) + (Real.pi : ℂ) / 2 * I) = - Complex.cosh z := by
  rw [cosh_add_half, sinh_add_half]
  ring_nf
  simp [Complex.I_sq]

end RH.Counting.A

/-! ## Section B: the thermal floor is the smooth zero density -/

namespace RH.Counting.B

open RH.Thesis

theorem continuousOn_digamma_re_pos :
    ContinuousOn Complex.digamma {z : ℂ | 0 < z.re} := by
  have hU : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hd : DifferentiableOn ℂ Complex.Gamma {z : ℂ | 0 < z.re} := by
    intro z hz
    refine (Complex.differentiableAt_Gamma z (fun m hm => ?_)).differentiableWithinAt
    have : z.re = -(m : ℝ) := by rw [hm]; simp
    have hz' : 0 < z.re := hz
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    linarith
  have ha : AnalyticOnNhd ℂ Complex.Gamma {z : ℂ | 0 < z.re} := hd.analyticOnNhd hU
  have hda : AnalyticOnNhd ℂ (deriv Complex.Gamma) {z : ℂ | 0 < z.re} := ha.deriv
  have : Complex.digamma = fun z => deriv Complex.Gamma z / Complex.Gamma z := by
    funext z; simp [Complex.digamma_def, logDeriv_apply]
  rw [this]
  refine hda.continuousOn.div hd.continuousOn (fun z hz => Complex.Gamma_ne_zero_of_re_pos hz)

theorem continuous_digamma_line :
    Continuous fun τ : ℝ => Complex.digamma (1 / 4 + (τ : ℂ) / 2 * I) := by
  refine continuousOn_digamma_re_pos.comp_continuous (by fun_prop) (fun τ => ?_)
  simp

theorem continuous_archKernel : Continuous archKernel := by
  unfold archKernel
  exact (Complex.continuous_re.comp continuous_digamma_line).sub continuous_const


/-- The continuous phase `Φ(t) = ∫₀ᵗ ½ Re ψ(¼ + is/2) ds` (= `Im log Γ(¼ + it/2)` along the continuous branch). -/
noncomputable def phase (t : ℝ) : ℝ := ∫ s in (0 : ℝ)..t, (1 / 2) * (Complex.digamma (1 / 4 + (s : ℂ) / 2 * I)).re

/-- `θ(t) = Φ(t) - (t/2) log π`, the Riemann-Siegel theta function (continuous branch). -/
noncomputable def theta (t : ℝ) : ℝ := phase t - t / 2 * Real.log Real.pi

theorem continuous_phaseIntegrand :
    Continuous fun s : ℝ => (1 / 2) * (Complex.digamma (1 / 4 + (s : ℂ) / 2 * I)).re :=
  continuous_const.mul (Complex.continuous_re.comp continuous_digamma_line)

theorem phase_hasDerivAt (t : ℝ) :
    HasDerivAt phase ((1 / 2) * (Complex.digamma (1 / 4 + (t : ℂ) / 2 * I)).re) t :=
  (continuous_phaseIntegrand.integral_hasStrictDerivAt 0 t).hasDerivAt

theorem theta_hasDerivAt (t : ℝ) : HasDerivAt theta (archKernel t / 2) t := by
  have h : HasDerivAt (fun t : ℝ => phase t - t / 2 * Real.log Real.pi)
      ((1 / 2) * (Complex.digamma (1 / 4 + (t : ℂ) / 2 * I)).re - 1 / 2 * Real.log Real.pi) t :=
    (phase_hasDerivAt t).sub (((hasDerivAt_id t).div_const 2).mul_const (Real.log Real.pi))
  have e : archKernel t / 2 = (1 / 2) * (Complex.digamma (1 / 4 + (t : ℂ) / 2 * I)).re - 1 / 2 * Real.log Real.pi := by
    unfold archKernel; ring
  rw [e]; exact h

/-- **`k(τ) = 2 θ'(τ)`**: the archimedean kernel of the Weil form is twice the phase velocity of the
Riemann-Siegel phase. -/
theorem archKernel_eq_two_thetaDeriv (τ : ℝ) : archKernel τ = 2 * deriv theta τ := by
  rw [(theta_hasDerivAt τ).deriv]; ring

theorem theta_zero : theta 0 = 0 := by simp [theta, phase]

theorem differentiable_theta : Differentiable ℝ theta := fun t => (theta_hasDerivAt t).differentiableAt


/-- The (continuous) modulus exponent `C(t) = ∫₀ᵗ ½ Im ψ(¼ + is/2) ds`. -/
noncomputable def modExp (t : ℝ) : ℝ := ∫ s in (0 : ℝ)..t, (1 / 2) * (Complex.digamma (1 / 4 + (s : ℂ) / 2 * I)).im

theorem modExp_hasDerivAt (t : ℝ) :
    HasDerivAt modExp ((1 / 2) * (Complex.digamma (1 / 4 + (t : ℂ) / 2 * I)).im) t :=
  ((continuous_const.mul (Complex.continuous_im.comp continuous_digamma_line)).integral_hasStrictDerivAt 0 t).hasDerivAt

theorem gamma_hasDerivAt (t : ℝ) :
    HasDerivAt (fun t : ℝ => Complex.Gamma (1 / 4 + (t : ℂ) / 2 * I))
      (Complex.digamma (1 / 4 + (t : ℂ) / 2 * I) * Complex.Gamma (1 / 4 + (t : ℂ) / 2 * I) * (I / 2)) t := by
  set z : ℂ := 1 / 4 + (t : ℂ) / 2 * I with hz
  have hz0 : ∀ m : ℕ, z ≠ -m := by
    intro m hm
    have h1 := congrArg Complex.re hm
    simp [hz] at h1
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    linarith
  have hΓ : HasDerivAt Complex.Gamma (deriv Complex.Gamma z) z := (Complex.differentiableAt_Gamma z hz0).hasDerivAt
  have hin : HasDerivAt (fun w : ℂ => 1 / 4 + w / 2 * I) (I / 2) (t : ℂ) := by
    have h := (((hasDerivAt_id (t : ℂ)).div_const 2).mul_const I).const_add (1 / 4 : ℂ)
    exact h.congr_deriv (by simp; ring)
  have hcomp := HasDerivAt.comp (t : ℂ) hΓ hin
  have := hcomp.comp_ofReal
  have hGne : Complex.Gamma z ≠ 0 := Complex.Gamma_ne_zero hz0
  have hψ : deriv Complex.Gamma z = Complex.digamma z * Complex.Gamma z := by
    rw [Complex.digamma_def, logDeriv_apply]; field_simp
  rw [hψ] at this
  exact this


/-- The ODE for the polar decomposition: `w(t) = Γ(¼+it/2) e^{-iΦ(t)} e^{C(t)}` has derivative `0`. -/
theorem polarProduct_hasDerivAt (t : ℝ) :
    HasDerivAt (fun t : ℝ => Complex.Gamma (1 / 4 + (t : ℂ) / 2 * I) * Complex.exp (-((phase t : ℂ) * I))
        * Complex.exp (modExp t : ℂ)) 0 t := by
  have d1 := gamma_hasDerivAt t
  have d2 : HasDerivAt (fun t : ℝ => Complex.exp (-((phase t : ℂ) * I)))
      (Complex.exp (-((phase t : ℂ) * I)) *
        (-(((1 / 2) * (Complex.digamma (1 / 4 + (t : ℂ) / 2 * I)).re : ℝ) * I))) t := by
    have := ((phase_hasDerivAt t).ofReal_comp.mul_const I).neg.cexp
    simpa using this
  have d3 : HasDerivAt (fun t : ℝ => Complex.exp (modExp t : ℂ))
      (Complex.exp (modExp t : ℂ) * (((1 / 2) * (Complex.digamma (1 / 4 + (t : ℂ) / 2 * I)).im : ℝ) : ℂ)) t :=
    (modExp_hasDerivAt t).ofReal_comp.cexp
  have h := (d1.mul d2).mul d3
  refine h.congr_deriv ?_
  set ψ := Complex.digamma (1 / 4 + (t : ℂ) / 2 * I) with hψ
  have hψ' : ψ = (ψ.re : ℂ) + (ψ.im : ℂ) * I := (Complex.re_add_im ψ).symm
  push_cast
  rw [hψ']
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero, Complex.ofReal_im,
    Complex.I_im, mul_one, sub_self, add_zero, Complex.add_im, Complex.mul_im, zero_add]
  ring_nf
  simp [Complex.I_sq]
  ring


theorem phase_zero : phase 0 = 0 := by simp [phase]
theorem modExp_zero : modExp 0 = 0 := by simp [modExp]

/-- **Polar form of the throat's Gamma factor along the continuous branch.**
`Γ(¼ + it/2) = |Γ(¼ + it/2)| · e^{i(θ(t) + (t/2) log π)}` with `θ` the *continuous* phase. -/
theorem gamma_eq_polar (t : ℝ) :
    Complex.Gamma (1 / 4 + (t : ℂ) / 2 * I)
      = (‖Complex.Gamma (1 / 4 + (t : ℂ) / 2 * I)‖ : ℂ) *
        Complex.exp (((theta t + t / 2 * Real.log Real.pi : ℝ) : ℂ) * I) := by
  have hdiff : Differentiable ℝ (fun t : ℝ => Complex.Gamma (1 / 4 + (t : ℂ) / 2 * I)
      * Complex.exp (-((phase t : ℂ) * I)) * Complex.exp (modExp t : ℂ)) := fun t =>
    (polarProduct_hasDerivAt t).differentiableAt
  have hc := is_const_of_deriv_eq_zero hdiff (fun t => (polarProduct_hasDerivAt t).deriv) t 0
  simp only [phase_zero, modExp_zero, Complex.ofReal_zero, zero_mul, neg_zero, Complex.exp_zero, mul_one,
    Complex.ofReal_zero, zero_div, zero_mul, add_zero] at hc
  have hG4 : Complex.Gamma (1 / 4 : ℂ) = ((Real.Gamma (1 / 4) : ℝ) : ℂ) := by
    have := Complex.Gamma_ofReal (1 / 4 : ℝ)
    push_cast at this
    exact this
  have hGpos : 0 < Real.Gamma (1 / 4) := Real.Gamma_pos_of_pos (by norm_num)
  set r : ℝ := Real.Gamma (1 / 4) * Real.exp (-modExp t) with hr
  have hrpos : 0 < r := mul_pos hGpos (Real.exp_pos _)
  have hform : Complex.Gamma (1 / 4 + (t : ℂ) / 2 * I) = (r : ℂ) * Complex.exp ((phase t : ℂ) * I) := by
    have h1 : Complex.Gamma (1 / 4 + (t : ℂ) / 2 * I) * Complex.exp (-((phase t : ℂ) * I)) * Complex.exp (modExp t : ℂ)
        = ((Real.Gamma (1 / 4) : ℝ) : ℂ) := by rw [hc, hG4]
    have e1 : Complex.exp (-((phase t : ℂ) * I)) * Complex.exp ((phase t : ℂ) * I) = 1 := by
      rw [← Complex.exp_add]; simp
    have e2 : Complex.exp (modExp t : ℂ) * Complex.exp (-(modExp t : ℂ)) = 1 := by
      rw [← Complex.exp_add]; simp
    rw [hr]
    push_cast
    calc Complex.Gamma (1 / 4 + (t : ℂ) / 2 * I)
        = Complex.Gamma (1 / 4 + (t : ℂ) / 2 * I) * (Complex.exp (-((phase t : ℂ) * I)) * Complex.exp ((phase t : ℂ) * I))
            * (Complex.exp (modExp t : ℂ) * Complex.exp (-(modExp t : ℂ))) := by rw [e1, e2]; ring
      _ = (Complex.Gamma (1 / 4 + (t : ℂ) / 2 * I) * Complex.exp (-((phase t : ℂ) * I)) * Complex.exp (modExp t : ℂ))
            * Complex.exp ((phase t : ℂ) * I) * Complex.exp (-(modExp t : ℂ)) := by ring
      _ = _ := by rw [h1]; ring
  have hnorm : ‖Complex.Gamma (1 / 4 + (t : ℂ) / 2 * I)‖ = r := by
    rw [hform, norm_mul, Complex.norm_real, Complex.norm_exp_ofReal_mul_I, mul_one, Real.norm_eq_abs,
      abs_of_pos hrpos]
  rw [hnorm, hform]
  congr 2
  unfold theta
  push_cast
  ring


theorem digamma_conj (z : ℂ) : Complex.digamma (starRingEnd ℂ z) = starRingEnd ℂ (Complex.digamma z) := by
  have hG : (starRingEnd ℂ) ∘ Complex.Gamma ∘ (starRingEnd ℂ) = Complex.Gamma := by
    funext w; simp [Complex.Gamma_conj]
  have hd : deriv Complex.Gamma (starRingEnd ℂ z) = starRingEnd ℂ (deriv Complex.Gamma z) := by
    have := congrFun (deriv_conj_conj (f := Complex.Gamma)) (starRingEnd ℂ z)
    rw [hG] at this
    simpa using this
  simp only [Complex.digamma_def, logDeriv_apply, hd, Complex.Gamma_conj, map_div₀]

theorem phaseIntegrand_even (s : ℝ) :
    (1 / 2) * (Complex.digamma (1 / 4 + ((-s : ℝ) : ℂ) / 2 * I)).re
      = (1 / 2) * (Complex.digamma (1 / 4 + (s : ℂ) / 2 * I)).re := by
  have : (1 / 4 + ((-s : ℝ) : ℂ) / 2 * I) = starRingEnd ℂ (1 / 4 + (s : ℂ) / 2 * I) := by
    simp only [map_add, map_mul, map_div₀, map_one, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
    push_cast; ring
  rw [this, digamma_conj]; simp

theorem phase_odd (t : ℝ) : phase (-t) = - phase t := by
  unfold phase
  have h := intervalIntegral.integral_comp_neg (a := 0) (b := t)
    (fun x : ℝ => (1 / 2) * (Complex.digamma (1 / 4 + (x : ℂ) / 2 * I)).re)
  simp only [phaseIntegrand_even, neg_zero] at h
  have h2 := intervalIntegral.integral_symm (μ := MeasureTheory.volume) (a := 0) (b := -t)
    (f := fun x : ℝ => (1 / 2) * (Complex.digamma (1 / 4 + (x : ℂ) / 2 * I)).re)
  linarith

theorem theta_odd (t : ℝ) : theta (-t) = - theta t := by
  unfold theta; rw [phase_odd]; ring

/-- **`θ` is a continuous branch of the sealed Riemann-Siegel phase**: it differs from `Complex.arg Γ - (t/2) log π`
(the `rsTheta` of the Kerr unit, which jumps by `2π` whenever `Γ(¼+it/2)` crosses the negative axis) by `2π k(t)`,
`k(t) ∈ ℤ`. -/
theorem theta_eq_rsTheta_add_int (t : ℝ) :
    ∃ k : ℤ, theta t = RH.Thesis.Kerr.rsTheta t + 2 * Real.pi * k := by
  have h1 := gamma_eq_polar t
  have h2 := RH.Thesis.Kerr.gammaFactor_polar t
  unfold RH.Thesis.Kerr.gammaFactor at h2
  have hne : Complex.Gamma (1 / 4 + (t : ℂ) / 2 * I) ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (by simp)
  have hn : Real.sqrt (RH.Thesis.Kerr.throat t) = ‖Complex.Gamma (1 / 4 + (t : ℂ) / 2 * I)‖ := by
    unfold RH.Thesis.Kerr.throat RH.Thesis.Kerr.gammaFactor
    rw [Complex.normSq_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]
  rw [hn] at h2
  have hn0 : ((‖Complex.Gamma (1 / 4 + (t : ℂ) / 2 * I)‖ : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast norm_ne_zero_iff.mpr hne
  have hexp : Complex.exp (((theta t + t / 2 * Real.log Real.pi : ℝ) : ℂ) * I)
      = Complex.exp (((RH.Thesis.Kerr.rsTheta t + t / 2 * Real.log Real.pi : ℝ) : ℂ) * I) :=
    mul_left_cancel₀ hn0 (h1.symm.trans h2)
  obtain ⟨n, hn'⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp
  refine ⟨n, ?_⟩
  have := congrArg Complex.im hn'
  simp at this
  linarith

end RH.Counting.B

/-! ## Section B': the Fourier form of the Weil form -/

/-! VERBATIM from `intake/raw/plans_2026-11-01/doors/door2/Door2.lean` (Part B: `primeSym`, `weilKernel`, `ft_conv`,
`autocorr_inv`, `autocorr_fourier`, `integrable_sq_cos`, `primeComb_fourier`, `weilForm_fourier`), copied because intake
files are not modules and cannot be imported; only the one cross-reference to `RH.Door2.cosTransform_continuous_aux`
is renamed to this namespace. -/
namespace RH.Counting.Door2Verbatim

open MeasureTheory RH.Thesis RH.WeilParity
open scoped FourierTransform Convolution

open scoped ArithmeticFunction in
/-- `P_x(τ) = Σ_{n ≤ x} Λ(n) n^{-1/2} cos(τ log n)`: the cosine transform of the prime comb. -/
noncomputable def primeSym (x τ : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (ArithmeticFunction.vonMangoldt n) / Real.sqrt (n : ℝ) * Real.cos (τ * Real.log (n : ℝ))

/-- The Weil kernel at level `x` on the photon-free sector: `k(τ) − 2 P_x(τ)`. -/
noncomputable def weilKernel (x τ : ℝ) : ℝ := archKernel τ - 2 * primeSym x τ

/-! Fourier inversion for the autocorrelation of a window (filled). -/

theorem ft_conv {x : ℝ} {g : ℝ → ℝ} (hg : IsWindow x g) (ξ : ℝ) :
    𝓕 (fun u : ℝ => ((RH.WeilParity.conv g g u : ℝ) : ℂ)) ξ
      = (((RH.Thesis.cosTransform g (2 * Real.pi * ξ)) ^ 2 : ℝ) : ℂ) := by
  have hgi : Integrable g := hg.smooth.continuous.integrable_of_hasCompactSupport
    (RH.Thesis.Base.window_hasCompactSupport hg)
  have hG : Integrable (fun u : ℝ => (g u : ℂ)) := hgi.ofReal
  have hconv : (fun u : ℝ => ((RH.WeilParity.conv g g u : ℝ) : ℂ))
      = (fun u : ℝ => (g u : ℂ)) ⋆[ContinuousLinearMap.mul ℂ ℂ] (fun u : ℝ => (g u : ℂ)) := by
    funext u
    rw [convolution_mul, RH.ConnectLeeYang.conv_eq_integral_sub hg.even,
      show ((∫ t, g t * g (u - t) : ℝ) : ℂ) = ∫ t, ((g t * g (u - t) : ℝ) : ℂ) from
        (integral_ofReal).symm]
    simp
  rw [hconv, Real.fourier_mul_convolution_eq hG hG, RH.Thesis.Base.fourier_window hg]
  simp [sq]


theorem cosTransform_continuous_aux {x : ℝ} {g : ℝ → ℝ} (hg : IsWindow x g) :
    Continuous (RH.Thesis.cosTransform g) := RH.ConnectWeil.cosTransform_continuous hg

theorem autocorr_inv {x : ℝ} {g : ℝ → ℝ} (hg : IsWindow x g) (t : ℝ) :
    RH.WeilParity.conv g g t = (1 / (2 * Real.pi)) * ∫ r : ℝ, RH.Thesis.cosTransform g r ^ 2 * Real.cos (r * t) := by
  have hfc : Continuous (RH.WeilParity.conv g g) := RH.ConnectLeeYang.conv_continuous' hg
  have hfi : Integrable (RH.WeilParity.conv g g) :=
    hfc.integrable_of_hasCompactSupport (RH.ConnectLeeYang.conv_hasCompactSupport' hg)
  have hc2 : Integrable (fun r => RH.Thesis.cosTransform g r ^ 2) :=
    RH.Thesis.CC.integrable_cosTransform_sq hg
  have hFi : Integrable (fun u : ℝ => ((RH.WeilParity.conv g g u : ℝ) : ℂ)) := hfi.ofReal
  have hFc : Continuous (fun u : ℝ => ((RH.WeilParity.conv g g u : ℝ) : ℂ)) := Complex.continuous_ofReal.comp hfc
  have hFT : Integrable (𝓕 (fun u : ℝ => ((RH.WeilParity.conv g g u : ℝ) : ℂ))) := by
    have : (𝓕 (fun u : ℝ => ((RH.WeilParity.conv g g u : ℝ) : ℂ))) =
        fun ξ => (((RH.Thesis.cosTransform g (2 * Real.pi * ξ)) ^ 2 : ℝ) : ℂ) := funext (ft_conv hg)
    rw [this]
    exact (hc2.comp_mul_left' (by positivity : (2 * Real.pi) ≠ 0)).ofReal
  have hinv := hFc.fourierInv_fourier_eq hFi hFT
  have h0 := congrFun hinv t
  rw [Real.fourierInv_eq'] at h0
  have h1 := congrArg Complex.re h0
  have hFTe : ∀ ξ, 𝓕 (fun u : ℝ => ((RH.WeilParity.conv g g u : ℝ) : ℂ)) ξ
      = (((RH.Thesis.cosTransform g (2 * Real.pi * ξ)) ^ 2 : ℝ) : ℂ) := ft_conv hg
  simp only [hFTe] at h1
  have hc2' : Integrable (fun ξ : ℝ => RH.Thesis.cosTransform g (2 * Real.pi * ξ) ^ 2) :=
    hc2.comp_mul_left' (by positivity : (2 * Real.pi) ≠ 0)
  have hcosc : Continuous (RH.Thesis.cosTransform g) := RH.Counting.Door2Verbatim.cosTransform_continuous_aux hg
  have key : ∀ v : ℝ, (Complex.exp (↑(2 * Real.pi * inner ℝ v t) * Complex.I) •
      (((RH.Thesis.cosTransform g (2 * Real.pi * v)) ^ 2 : ℝ) : ℂ)).re
      = Real.cos (2 * Real.pi * v * t) * RH.Thesis.cosTransform g (2 * Real.pi * v) ^ 2 := by
    intro v
    have : inner ℝ v t = v * t := by simp [mul_comm]
    rw [this, smul_eq_mul, Complex.re_mul_ofReal, Complex.exp_ofReal_mul_I_re]
    ring_nf
  have hint2 : Integrable (fun v : ℝ => Complex.exp (↑(2 * Real.pi * inner ℝ v t) * Complex.I) •
      (((RH.Thesis.cosTransform g (2 * Real.pi * v)) ^ 2 : ℝ) : ℂ)) := by
    refine Integrable.mono' hc2' ?_ ?_
    · refine Continuous.aestronglyMeasurable ?_
      have := (hcosc.comp (continuous_const.mul continuous_id : Continuous fun v : ℝ => 2 * Real.pi * v))
      fun_prop
    · refine Filter.Eventually.of_forall fun v => ?_
      rw [norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (sq_nonneg _)]
  have h2 : (∫ (v : ℝ), Complex.exp (↑(2 * Real.pi * inner ℝ v t) * Complex.I) •
      (((RH.Thesis.cosTransform g (2 * Real.pi * v)) ^ 2 : ℝ) : ℂ)).re
      = ∫ v : ℝ, Real.cos (2 * Real.pi * v * t) * RH.Thesis.cosTransform g (2 * Real.pi * v) ^ 2 := by
    have := integral_re hint2
    simp only [RCLike.re_to_complex] at this
    rw [← this]
    exact integral_congr_ae (Filter.Eventually.of_forall key)
  rw [h2, Complex.ofReal_re] at h1
  rw [← h1]
  have h3 := Measure.integral_comp_mul_left (fun r : ℝ => Real.cos (r * t) * RH.Thesis.cosTransform g r ^ 2)
    (2 * Real.pi)
  have h3' : ∫ v : ℝ, Real.cos (2 * Real.pi * v * t) * RH.Thesis.cosTransform g (2 * Real.pi * v) ^ 2
      = |(2 * Real.pi)⁻¹| • ∫ r : ℝ, Real.cos (r * t) * RH.Thesis.cosTransform g r ^ 2 := h3
  rw [h3', abs_of_pos (by positivity : (0:ℝ) < (2 * Real.pi)⁻¹), smul_eq_mul, one_div]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun r => ?_)
  simp only
  ring


theorem autocorr_fourier_proof {x : ℝ} {g : ℝ → ℝ} (hg : IsWindow x g) (t : ℝ) :
    autocorr g t = (1 / Real.pi) * ∫ τ in Set.Ioi (0 : ℝ), RH.Thesis.cosTransform g τ ^ 2 * Real.cos (τ * t) := by
  have hc2 : Integrable (fun r => RH.Thesis.cosTransform g r ^ 2) :=
    RH.Thesis.CC.integrable_cosTransform_sq hg
  have hcosc : Continuous (RH.Thesis.cosTransform g) := RH.ConnectWeil.cosTransform_continuous hg
  have hF : Integrable (fun r : ℝ => RH.Thesis.cosTransform g r ^ 2 * Real.cos (r * t)) := by
    refine Integrable.mono' hc2 ?_ ?_
    · exact (by fun_prop : Continuous fun r : ℝ => RH.Thesis.cosTransform g r ^ 2 * Real.cos (r * t)).aestronglyMeasurable
    · refine Filter.Eventually.of_forall fun r => ?_
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact mul_le_of_le_one_right (sq_nonneg _) (Real.abs_cos_le_one _)
  have hev : ∀ r : ℝ, RH.Thesis.cosTransform g (-r) ^ 2 * Real.cos (-r * t)
      = RH.Thesis.cosTransform g r ^ 2 * Real.cos (r * t) := by
    intro r
    rw [RH.ConnectLeeYang.cosTransform_neg, neg_mul, Real.cos_neg]
  rw [← RH.ConnectLeeYang.conv_eq_autocorr hg.even, autocorr_inv hg,
    RH.ConnectLeeYang.integral_even_eq_two_mul hF hev]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp
  exact integral_congr_ae (Filter.Eventually.of_forall fun r => by simp only [mul_comm t r])


/-- Fourier inversion of the autocorrelation of a window: `A_g(t) = (1/π) ∫₀^∞ ĝ(τ)² cos(τt) dτ`.
(Filled. The sealed golden-kernel lemmas take it as a hypothesis `hinv`.) -/
theorem autocorr_fourier {x : ℝ} {g : ℝ → ℝ} (hg : IsWindow x g) (t : ℝ) :
    autocorr g t = (1 / Real.pi) * ∫ τ in Set.Ioi (0 : ℝ), RH.Thesis.cosTransform g τ ^ 2 * Real.cos (τ * t) :=
  autocorr_fourier_proof hg t

theorem integrable_sq_cos {x : ℝ} {g : ℝ → ℝ} (hg : IsWindow x g) (t : ℝ) :
    Integrable (fun r : ℝ => RH.Thesis.cosTransform g r ^ 2 * Real.cos (r * t)) := by
  have hc2 : Integrable (fun r => RH.Thesis.cosTransform g r ^ 2) :=
    RH.Thesis.CC.integrable_cosTransform_sq hg
  have hcosc : Continuous (RH.Thesis.cosTransform g) := RH.ConnectWeil.cosTransform_continuous hg
  refine Integrable.mono' hc2 ?_ ?_
  · exact (by fun_prop : Continuous fun r : ℝ => RH.Thesis.cosTransform g r ^ 2 * Real.cos (r * t)).aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun r => ?_
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact mul_le_of_le_one_right (sq_nonneg _) (Real.abs_cos_le_one _)

/-- The prime comb in Fourier form. -/
theorem primeComb_fourier {x y : ℝ} {g : ℝ → ℝ} (hg : IsWindow y g) :
    primeComb x g = (1 / Real.pi) * ∫ τ in Set.Ioi (0 : ℝ), RH.Thesis.cosTransform g τ ^ 2 * primeSym x τ := by
  unfold primeComb primeSym
  have h1 : ∀ τ : ℝ, RH.Thesis.cosTransform g τ ^ 2 * ∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
      (ArithmeticFunction.vonMangoldt n) / Real.sqrt (n : ℝ) * Real.cos (τ * Real.log (n : ℝ))
      = ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (ArithmeticFunction.vonMangoldt n) / Real.sqrt (n : ℝ) *
          (RH.Thesis.cosTransform g τ ^ 2 * Real.cos (τ * Real.log (n : ℝ))) := by
    intro τ
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => by ring
  simp_rw [h1]
  rw [integral_finsetSum]
  · simp_rw [integral_const_mul, autocorr_fourier hg, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => by ring
  · intro n _
    exact ((integrable_sq_cos hg (Real.log n)).integrableOn).const_mul _

/-- **Photon-free form as one Fourier integral**: `W_x(g) = (1/π) ∫₀^∞ ĝ(τ)² (k(τ) − 2 P_x(τ)) dτ`
for a window of level `x` with zero pole moment. -/
theorem weilForm_fourier {x : ℝ} {g : ℝ → ℝ} (hg : IsWindow x g) (hpole : poleMoment g = 0) :
    weilForm x g = (1 / Real.pi) * ∫ τ in Set.Ioi (0 : ℝ), RH.Thesis.cosTransform g τ ^ 2 * weilKernel x τ := by
  have hA : IntegrableOn (fun τ : ℝ => RH.Thesis.cosTransform g τ ^ 2 * archKernel τ) (Set.Ioi 0) := by
    have := RH.ConnectWeil.archInt_all (ι := Unit) (y := x) (φ := fun _ => g) (fun _ => hg) () ()
    simpa only [sq] using this
  have hP : IntegrableOn (fun τ : ℝ => RH.Thesis.cosTransform g τ ^ 2 * (2 * primeSym x τ)) (Set.Ioi 0) := by
    have h2 : IntegrableOn (fun τ : ℝ => RH.Thesis.cosTransform g τ ^ 2 * primeSym x τ) (Set.Ioi 0) := by
      unfold primeSym
      have h1 : ∀ τ : ℝ, RH.Thesis.cosTransform g τ ^ 2 * ∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
          (ArithmeticFunction.vonMangoldt n) / Real.sqrt (n : ℝ) * Real.cos (τ * Real.log (n : ℝ))
          = ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (ArithmeticFunction.vonMangoldt n) / Real.sqrt (n : ℝ) *
              (RH.Thesis.cosTransform g τ ^ 2 * Real.cos (τ * Real.log (n : ℝ))) := by
        intro τ
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun n _ => by ring
      simp_rw [h1]
      exact integrable_finsetSum _ fun n _ => ((integrable_sq_cos hg (Real.log n)).integrableOn).const_mul _
    exact IntegrableOn.congr_fun (h2.const_mul 2) (fun τ _ => by ring) measurableSet_Ioi
  have hsub : ∫ τ in Set.Ioi (0 : ℝ), RH.Thesis.cosTransform g τ ^ 2 * weilKernel x τ
      = (∫ τ in Set.Ioi (0 : ℝ), RH.Thesis.cosTransform g τ ^ 2 * archKernel τ)
        - 2 * ∫ τ in Set.Ioi (0 : ℝ), RH.Thesis.cosTransform g τ ^ 2 * primeSym x τ := by
    unfold weilKernel
    simp_rw [mul_sub]
    rw [integral_sub hA hP]
    congr 1
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun τ => ?_)
    simp only
    ring
  rw [hsub]
  unfold weilForm
  rw [hpole, primeComb_fourier hg]
  ring


end RH.Counting.Door2Verbatim

/-! ## Section B'': the Weil form is (thermal floor) minus (prime half-flip sum) -/

namespace RH.Counting.B

open MeasureTheory RH.Thesis RH.Counting.Door2Verbatim

/-- Pointwise: Door 2's Weil kernel is `2 (θ' - P_x)`. -/
theorem weilKernel_eq_two_thetaDeriv (x τ : ℝ) :
    weilKernel x τ = 2 * (deriv theta τ - primeSym x τ) := by
  unfold weilKernel
  rw [archKernel_eq_two_thetaDeriv]; ring

/-- **Door 2's `weilForm_fourier`, restated**: for a window of level `x` with zero pole moment,
`W_x(g) = (2/π) ∫₀^∞ ĝ(τ)² (θ'(τ) - P_x(τ)) dτ`.  `θ'` is the smooth zero density ("thermal floor"),
`P_x(τ) = Σ_{n≤x} Λ(n) n^{-1/2} cos(τ log n)` the prime sum. -/
theorem weilForm_thermal {x : ℝ} {g : ℝ → ℝ} (hg : IsWindow x g) (hpole : poleMoment g = 0) :
    weilForm x g = (2 / Real.pi) * ∫ τ in Set.Ioi (0 : ℝ),
      cosTransform g τ ^ 2 * (deriv theta τ - primeSym x τ) := by
  rw [weilForm_fourier hg hpole]
  have h : ∀ τ : ℝ, cosTransform g τ ^ 2 * weilKernel x τ
      = 2 * (cosTransform g τ ^ 2 * (deriv theta τ - primeSym x τ)) := by
    intro τ; rw [weilKernel_eq_two_thetaDeriv]; ring
  simp_rw [h]
  rw [integral_const_mul]
  field_simp

theorem integrableOn_sq_primeSym {y : ℝ} {g : ℝ → ℝ} (hg : IsWindow y g) (x : ℝ) :
    IntegrableOn (fun τ : ℝ => cosTransform g τ ^ 2 * primeSym x τ) (Set.Ioi 0) := by
  unfold primeSym
  have h1 : ∀ τ : ℝ, cosTransform g τ ^ 2 * ∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
      (ArithmeticFunction.vonMangoldt n) / Real.sqrt (n : ℝ) * Real.cos (τ * Real.log (n : ℝ))
      = ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (ArithmeticFunction.vonMangoldt n) / Real.sqrt (n : ℝ) *
          (cosTransform g τ ^ 2 * Real.cos (τ * Real.log (n : ℝ))) := by
    intro τ
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => by ring
  simp_rw [h1]
  exact integrable_finsetSum _ fun n _ => ((integrable_sq_cos hg (Real.log n)).integrableOn).const_mul _

theorem integrableOn_sq_thetaDeriv {y : ℝ} {g : ℝ → ℝ} (hg : IsWindow y g) :
    IntegrableOn (fun τ : ℝ => cosTransform g τ ^ 2 * deriv theta τ) (Set.Ioi 0) := by
  have hA : IntegrableOn (fun τ : ℝ => cosTransform g τ ^ 2 * archKernel τ) (Set.Ioi 0) := by
    have := RH.ConnectWeil.archInt_all (ι := Unit) (y := y) (φ := fun _ => g) (fun _ => hg) () ()
    simpa only [sq] using this
  refine IntegrableOn.congr_fun (hA.const_mul (1 / 2)) (fun τ _ => ?_) measurableSet_Ioi
  rw [archKernel_eq_two_thetaDeriv]; ring

/-- The thermal floor of the window `g`: `(2/π) ∫₀^∞ ĝ² θ'` (smooth zero density against the window's spectrum). -/
noncomputable def floorTerm (g : ℝ → ℝ) : ℝ :=
  (2 / Real.pi) * ∫ τ in Set.Ioi (0 : ℝ), cosTransform g τ ^ 2 * deriv theta τ

/-- The prime half-flip term of the window `g` at level `x`: `(2/π) ∫₀^∞ ĝ² P_x`. -/
noncomputable def flipTerm (x : ℝ) (g : ℝ → ℝ) : ℝ :=
  (2 / Real.pi) * ∫ τ in Set.Ioi (0 : ℝ), cosTransform g τ ^ 2 * primeSym x τ

/-- **Weil form = thermal floor minus prime half-flips**, on pole-free windows. -/
theorem weilForm_floor_sub_flips {x : ℝ} {g : ℝ → ℝ} (hg : IsWindow x g) (hpole : poleMoment g = 0) :
    weilForm x g = floorTerm g - flipTerm x g := by
  rw [weilForm_thermal hg hpole]
  unfold floorTerm flipTerm
  simp_rw [mul_sub]
  rw [integral_sub (integrableOn_sq_thetaDeriv hg) (integrableOn_sq_primeSym hg x)]
  ring

/-- **RH iff the thermal floor dominates the prime half-flip sum** on every pole-free window of every level. -/
theorem rh_iff_floor_ge_flips : _root_.RiemannHypothesis ↔
    ∀ x : ℝ, 1 < x → ∀ g : ℝ → ℝ, IsWindow x g → poleMoment g = 0 → flipTerm x g ≤ floorTerm g := by
  rw [← RH.Hub.leaf_iff_mathlibRH, RH.Hub.leaf_iff_photonFree]
  unfold RH.Thesis.PhotonFree.PhotonFreePositivity
  refine forall_congr' fun x => forall_congr' fun hx => forall_congr' fun g => forall_congr' fun hg =>
    forall_congr' fun hpole => ?_
  rw [weilForm_floor_sub_flips hg hpole]
  exact sub_nonneg

end RH.Counting.B

/-! ## Section C: Hardy's flip function -/

namespace RH.Counting.C

open RH.Thesis.Xi

/-- `Λ(½ + it)` is real for real `t`.  `Λ(s̄) = conj Λ(s)` and `Λ(1-s) = Λ(s)`, and on the line `1 - s = s̄`. -/
theorem completedRiemannZeta_critical_conj (t : ℝ) :
    starRingEnd ℂ (completedRiemannZeta (1 / 2 + (t : ℂ) * I)) = completedRiemannZeta (1 / 2 + (t : ℂ) * I) := by
  have h1 : starRingEnd ℂ (1 / 2 + (t : ℂ) * I) = 1 - (1 / 2 + (t : ℂ) * I) := by
    apply Complex.ext
    · simp; norm_num
    · simp
  rw [← completedRiemannZeta_conj, h1, completedRiemannZeta_one_sub]

theorem completedRiemannZeta_critical_im (t : ℝ) : (completedRiemannZeta (1 / 2 + (t : ℂ) * I)).im = 0 := by
  have := completedRiemannZeta_critical_conj t
  exact Complex.conj_eq_iff_im.mp this

/-- **The flip function.**  `Zr(t) = Re Λ(½ + it)`: real, even. -/
noncomputable def Zr (t : ℝ) : ℝ := (completedRiemannZeta (1 / 2 + (t : ℂ) * I)).re

theorem Zr_eq (t : ℝ) : completedRiemannZeta (1 / 2 + (t : ℂ) * I) = (Zr t : ℂ) :=
  Complex.ext (by simp only [Complex.ofReal_re]; rfl)
    (by rw [Complex.ofReal_im]; exact completedRiemannZeta_critical_im t)

/-- **Flip symmetry.**  `Zr(-t) = Zr(t)`. -/
theorem Zr_even (t : ℝ) : Zr (-t) = Zr t := by
  unfold Zr
  have : (1 / 2 + ((-t : ℝ) : ℂ) * I) = 1 - (1 / 2 + (t : ℂ) * I) := by
    push_cast; ring
  rw [this, completedRiemannZeta_one_sub]

/-- **Zeros on the line are exactly the zeros of the real flip function.** -/
theorem zeta_critical_zero_iff (t : ℝ) : riemannZeta (1 / 2 + (t : ℂ) * I) = 0 ↔ Zr t = 0 := by
  have hs0 : (1 / 2 + (t : ℂ) * I) ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp at this
  have hΓ : Complex.Gammaℝ (1 / 2 + (t : ℂ) * I) ≠ 0 :=
    Complex.Gammaℝ_ne_zero_of_re_pos (by simp)
  rw [riemannZeta_def_of_ne_zero hs0, div_eq_zero_iff, Zr_eq]
  simp only [hΓ, or_false, Complex.ofReal_eq_zero]

end RH.Counting.C


/-! ## Section C': the flip function is Hardy's Z -/

namespace RH.Counting.C

open RH.Counting.B

/-- `A(t) = π^{-1/4} |Γ(¼ + it/2)| > 0`. -/
noncomputable def gammaAmp (t : ℝ) : ℝ := Real.pi ^ (-(1 / 4 : ℝ)) * ‖Complex.Gamma (1 / 4 + (t : ℂ) / 2 * I)‖

theorem gammaAmp_pos (t : ℝ) : 0 < gammaAmp t := by
  unfold gammaAmp
  have hne : Complex.Gamma (1 / 4 + (t : ℂ) / 2 * I) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by simp)
  exact mul_pos (Real.rpow_pos_of_pos Real.pi_pos _) (norm_pos_iff.mpr hne)

/-- The archimedean factor on the line is amplitude times pure phase: `Γℝ(½ + it) = A(t) e^{iθ(t)}`. -/
theorem gammaℝ_critical (t : ℝ) :
    Complex.Gammaℝ (1 / 2 + (t : ℂ) * I) = (gammaAmp t : ℂ) * Complex.exp ((theta t : ℂ) * I) := by
  have hs : (1 / 2 + (t : ℂ) * I) / 2 = 1 / 4 + (t : ℂ) / 2 * I := by ring
  rw [Complex.Gammaℝ_def, hs, gamma_eq_polar t]
  have hpi : ((Real.pi : ℝ) : ℂ) ^ (-(1 / 2 + (t : ℂ) * I) / 2)
      = ((Real.pi ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) * Complex.exp (-((t / 2 * Real.log Real.pi : ℝ) : ℂ) * I) := by
    rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast Real.pi_ne_zero), ← Complex.ofReal_log Real.pi_pos.le]
    rw [Real.rpow_def_of_pos Real.pi_pos, Complex.ofReal_exp]
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [hpi]
  unfold gammaAmp
  have : Complex.exp (((theta t + t / 2 * Real.log Real.pi : ℝ) : ℂ) * I)
      = Complex.exp ((theta t : ℂ) * I) * Complex.exp (((t / 2 * Real.log Real.pi : ℝ) : ℂ) * I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [this]
  have e : Complex.exp (-((t / 2 * Real.log Real.pi : ℝ) : ℂ) * I)
      * Complex.exp (((t / 2 * Real.log Real.pi : ℝ) : ℂ) * I) = 1 := by
    rw [← Complex.exp_add]; simp
  push_cast at e ⊢
  linear_combination (((Real.pi ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) * (‖Complex.Gamma (1 / 4 + (t : ℂ) / 2 * I)‖ : ℂ)
    * Complex.exp ((theta t : ℂ) * I)) * e

/-- **Hardy's Z function** `Z(t) = Re (e^{iθ(t)} ζ(½ + it))`. -/
noncomputable def hardyZ (t : ℝ) : ℝ := (Complex.exp ((theta t : ℂ) * I) * riemannZeta (1 / 2 + (t : ℂ) * I)).re

/-- `Λ(½+it) = A(t) · e^{iθ} ζ(½+it)`. -/
theorem Zr_eq_amp_mul (t : ℝ) :
    (Zr t : ℂ) = (gammaAmp t : ℂ) * (Complex.exp ((theta t : ℂ) * I) * riemannZeta (1 / 2 + (t : ℂ) * I)) := by
  have hs0 : (1 / 2 + (t : ℂ) * I) ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this
  have hΓ : Complex.Gammaℝ (1 / 2 + (t : ℂ) * I) ≠ 0 := Complex.Gammaℝ_ne_zero_of_re_pos (by simp)
  rw [← Zr_eq, ← mul_assoc, ← gammaℝ_critical, riemannZeta_def_of_ne_zero hs0]
  exact (mul_div_cancel₀ _ hΓ).symm

/-- **The critical-line values of `ζ` are a pure phase times a real number**:
`e^{iθ(t)} ζ(½ + it)` is real (it is Hardy's `Z`), equal to `Zr(t)/A(t)`. -/
theorem hardy_real (t : ℝ) :
    Complex.exp ((theta t : ℂ) * I) * riemannZeta (1 / 2 + (t : ℂ) * I) = (hardyZ t : ℂ) := by
  have h := Zr_eq_amp_mul t
  have hA : (gammaAmp t : ℂ) ≠ 0 := by exact_mod_cast (gammaAmp_pos t).ne'
  have h2 : Complex.exp ((theta t : ℂ) * I) * riemannZeta (1 / 2 + (t : ℂ) * I) = ((Zr t / gammaAmp t : ℝ) : ℂ) := by
    push_cast
    rw [h]; field_simp
  have h3 : hardyZ t = Zr t / gammaAmp t := by
    unfold hardyZ; rw [h2]; simp
  rw [h3]; exact h2

/-- `ζ(½ + it) = e^{-iθ(t)} Z(t)`. -/
theorem zeta_critical_polar (t : ℝ) :
    riemannZeta (1 / 2 + (t : ℂ) * I) = Complex.exp (-(theta t : ℂ) * I) * (hardyZ t : ℂ) := by
  rw [← hardy_real t, ← mul_assoc, ← Complex.exp_add]
  have : -(theta t : ℂ) * I + (theta t : ℂ) * I = 0 := by ring
  rw [this]; simp

/-- **`Zr = A · Z`**: the completed flip function is Hardy's `Z` rescaled by the positive amplitude. -/
theorem Zr_eq_amp_mul_hardyZ (t : ℝ) : Zr t = gammaAmp t * hardyZ t := by
  have h := Zr_eq_amp_mul t
  rw [hardy_real t] at h
  exact_mod_cast h

/-- Zeros of `ζ` on the line are exactly zeros of Hardy's `Z`. -/
theorem zeta_critical_zero_iff_hardyZ (t : ℝ) : riemannZeta (1 / 2 + (t : ℂ) * I) = 0 ↔ hardyZ t = 0 := by
  rw [zeta_critical_zero_iff, Zr_eq_amp_mul_hardyZ]
  have := gammaAmp_pos t
  constructor
  · intro h; exact (mul_eq_zero.mp h).resolve_left this.ne'
  · intro h; rw [h, mul_zero]

end RH.Counting.C

/-! ## Section D: RH as counting -/

/-! ### Remarks (docstring only, not theorems)
**Riemann-von Mangoldt.**  `N(T) = θ(T)/π + 1 + S(T)` with `S(T) = arg ζ(½ + iT)/π` (argument by continuous variation
along the horizontal line from `2` to `2 + iT` to `½ + iT`), counting zeros with multiplicity.  In this file's language
`θ(T)/π` is the smooth "thermal floor" (Section B: `θ' = k/2` with `k` the Weil archimedean kernel) and `S(T)` is the
prime half-flip fluctuation, with mean zero and size `O(log T)`.  Neither formula is proved here, and `N` below counts
DISTINCT zeros (`Set.ncard`), which agrees with the multiplicity count unless some zero is multiple.
**Known proportions (not formalised).**  Selberg: a positive proportion of zeros are on the line.  Levinson: at least
1/3.  Conrey (1989): at least 40.77 percent (about 41 percent after Bui-Conrey-Young).  Under RH, `N₀(T) = N(T)`.  Nothing in this file
changes those numbers.
-/

namespace RH.Counting.D

open RH.Thesis RH.Thesis.Xi

/-- Nontrivial zeros with `0 < Im ρ ≤ T`. -/
def zerosUpTo (T : ℝ) : Set ℂ := {ρ | IsNontrivialZero ρ ∧ 0 < ρ.im ∧ ρ.im ≤ T}

/-- The ones on the critical line. -/
def onLineUpTo (T : ℝ) : Set ℂ := {ρ | ρ ∈ zerosUpTo T ∧ ρ.re = 1 / 2}

/-- `N(T)`: the number of (distinct) nontrivial zeros with `0 < Im ρ ≤ T`. -/
noncomputable def N (T : ℝ) : ℕ := (zerosUpTo T).ncard

/-- `N₀(T)`: the number of those on the critical line ("aligned"). -/
noncomputable def N₀ (T : ℝ) : ℕ := (onLineUpTo T).ncard

theorem zerosUpTo_finite (T : ℝ) : (zerosUpTo T).Finite := by
  have hK : IsCompact (Metric.closedBall (0 : ℂ) (1 + T)) := isCompact_closedBall _ _
  have hfin := RH.ArgumentPrinciple.finite_zeros_of_isCompact (U := Set.univ) (K := Metric.closedBall (0 : ℂ) (1 + T))
    (f := xi) isPreconnected_univ (Set.subset_univ _) hK
    (xi_differentiable.differentiableOn.analyticOnNhd isOpen_univ)
    ⟨0, Set.mem_univ _, by simp [xi]⟩
  refine hfin.subset ?_
  intro ρ ⟨hρ, him0, himT⟩
  refine ⟨?_, (xi_zero_iff ρ).mpr hρ⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  have h1 := Complex.norm_le_abs_re_add_abs_im ρ
  have h2 : |ρ.re| ≤ 1 := by rw [abs_of_pos hρ.2.1]; exact hρ.2.2.le
  have h3 : |ρ.im| ≤ T := by rw [abs_of_pos him0]; exact himT
  linarith

theorem onLineUpTo_subset (T : ℝ) : onLineUpTo T ⊆ zerosUpTo T := fun _ h => h.1

theorem N₀_le_N (T : ℝ) : N₀ T ≤ N T :=
  Set.ncard_le_ncard (onLineUpTo_subset T) (zerosUpTo_finite T)

/-- Mathlib's `RiemannHypothesis` is equivalent to the statement about zeros in the open strip. -/
theorem rh_iff_strip : _root_.RiemannHypothesis ↔ ∀ ρ : ℂ, IsNontrivialZero ρ → ρ.re = 1 / 2 := by
  rw [← RH.Hub.leaf_iff_mathlibRH]
  constructor
  · intro hleaf ρ hρ
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1 : IsNontrivialZero (1 - ρ) := by
        rw [← xi_zero_iff, RH.Thesis.Reflection.xi_one_sub, xi_zero_iff]; exact hρ
      have : (1 / 2 : ℝ) < (1 - ρ).re := by simp; linarith
      exact hleaf _ this h1.1
    · exact hleaf ρ hgt hρ.1
  · intro h s hs hz
    have hre : s.re < 1 := by
      by_contra hge
      exact riemannZeta_ne_zero_of_one_le_re (not_lt.mp hge) hz
    have := h s ⟨hz, by linarith, hre⟩
    linarith

/-- **RH as counting aligned zeros.**  Every nontrivial zero in the upper half plane up to height `T` is on the line
iff `N₀(T) = N(T)` for all `T`. -/
theorem rh_iff_count : _root_.RiemannHypothesis ↔ ∀ T : ℝ, 0 < T → N₀ T = N T := by
  rw [rh_iff_strip]
  constructor
  · intro h T _
    unfold N₀ N
    congr 1
    ext ρ
    exact ⟨fun hρ => hρ.1, fun hρ => ⟨hρ, h ρ hρ.1⟩⟩
  · intro h ρ hρ
    by_contra hne
    -- reduce to the upper half plane
    have him : ρ.im ≠ 0 := xiZero_im_ne_zero ((xi_zero_iff ρ).mpr hρ)
    obtain ⟨σ, hσ, hσim, hσre⟩ : ∃ σ : ℂ, IsNontrivialZero σ ∧ 0 < σ.im ∧ σ.re ≠ 1 / 2 := by
      rcases lt_or_gt_of_ne him with hneg | hpos
      · refine ⟨starRingEnd ℂ ρ, ?_, by simpa using hneg, by simpa using hne⟩
        rw [← xi_zero_iff, xi_conj, (xi_zero_iff ρ).mpr hρ]; simp
      · exact ⟨ρ, hρ, hpos, hne⟩
    have hT := h σ.im hσim
    have hsub : onLineUpTo σ.im ⊆ zerosUpTo σ.im := onLineUpTo_subset _
    have hmem : σ ∈ zerosUpTo σ.im \ onLineUpTo σ.im := ⟨⟨hσ, hσim, le_rfl⟩, fun h' => hσre h'.2⟩
    have hlt : N₀ σ.im < N σ.im := by
      unfold N₀ N
      apply Set.ncard_lt_ncard _ (zerosUpTo_finite _)
      refine ⟨hsub, fun hsup => ?_⟩
      exact hmem.2 (hsup hmem.1)
    omega

/-- The mirror `ρ ↦ 1 - conj ρ` fixes the height and fixes the point exactly on the critical line. -/
theorem reflect_im (ρ : ℂ) : (RH.Thesis.Reflection.reflect ρ).im = ρ.im := by
  simp [RH.Thesis.Reflection.reflect]

theorem reflect_re (ρ : ℂ) : (RH.Thesis.Reflection.reflect ρ).re = 1 - ρ.re := by
  simp [RH.Thesis.Reflection.reflect]

theorem reflect_mem_zerosUpTo {T : ℝ} {ρ : ℂ} (h : ρ ∈ zerosUpTo T) :
    RH.Thesis.Reflection.reflect ρ ∈ zerosUpTo T :=
  ⟨RH.Thesis.Reflection.isNontrivialZero_reflect h.1, by rw [reflect_im]; exact h.2.1, by rw [reflect_im]; exact h.2.2⟩

/-- **A misaligned zero is never alone.**  The off-line zeros up to height `T` come in mirror pairs
`{ρ, 1 - conj ρ}` (the functional equation and `ξ(s̄) = conj ξ(s)`), so `N(T) - N₀(T)` is even. -/
theorem even_off_line (T : ℝ) : Even (N T - N₀ T) := by
  classical
  set S : Finset ℂ := (zerosUpTo_finite T).toFinset with hS
  have hmem : ∀ ρ, ρ ∈ S ↔ ρ ∈ zerosUpTo T := fun ρ => by simp [hS]
  have hN : N T = S.card := by
    unfold N; exact Set.ncard_eq_toFinset_card _ (zerosUpTo_finite T)
  have hN0 : N₀ T = (S.filter (fun ρ => ρ.re = 1 / 2)).card := by
    unfold N₀
    rw [← Set.ncard_coe_finset]
    congr 1; ext ρ
    simp [onLineUpTo, hmem]
  have hsplit := Finset.card_filter_add_card_filter_not (s := S) (fun ρ : ℂ => ρ.re = 1 / 2)
  have hcard : N T - N₀ T = (S.filter (fun ρ => ¬ ρ.re = 1 / 2)).card := by omega
  rw [hcard]
  set F : Finset ℂ := S.filter (fun ρ => ¬ ρ.re = 1 / 2) with hF
  have hFmem : ∀ ρ ∈ F, ρ ∈ zerosUpTo T ∧ ρ.re ≠ 1 / 2 := fun ρ hρ => by
    rw [hF, Finset.mem_filter, hmem] at hρ; exact hρ
  have key : ∏ ρ ∈ F, (-1 : ℤˣ) = 1 := by
    refine Finset.prod_involution (fun ρ _ => RH.Thesis.Reflection.reflect ρ) (fun _ _ => by simp) ?_ ?_ ?_
    · intro ρ hρ _ h
      have h1 := congrArg Complex.re h
      rw [reflect_re] at h1
      exact (hFmem ρ hρ).2 (by linarith)
    · intro ρ hρ
      rw [hF, Finset.mem_filter, hmem]
      refine ⟨reflect_mem_zerosUpTo ((hFmem ρ hρ).1), ?_⟩
      rw [reflect_re]
      intro h; exact (hFmem ρ hρ).2 (by linarith)
    · intro ρ _; exact RH.Thesis.Reflection.reflect_involutive ρ
  rw [Finset.prod_const] at key
  exact (neg_one_pow_eq_one_iff_even (by decide)).mp key

end RH.Counting.D
