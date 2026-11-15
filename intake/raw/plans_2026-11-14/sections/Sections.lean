-- rh-lean's own. The sections of `Spec ℤ` as the span of the dilates of the sealed periodized ground state (the image of
-- the Poisson-sum map on the Gaussian), their Mellin transforms at the zeros of `ζ`, the continuity of Mellin evaluation
-- in the weighted square norm of a strip, and the density door: a target with nonzero Mellin transform at `s` that the
-- sections approximate in that norm forces `ζ(s) ≠ 0`.
import Mathlib
import Definitions.Def_RH_BerryKeating_Theta
import Definitions.Def_RH_Thesis_Throat_Dilate
import Theorems.Thm_RH_BerryKeating_Theta_hasMellin_periodizedReg
import Theorems.Thm_RH_BerryKeating_Theta_periodized_eq
import Theorems.Thm_RH_BerryKeating_Theta_riemannZeta_eq_zero_iff_mellin_periodizedReg
import Theorems.Thm_RH_BerryKeating_mellin_dilate
import Theorems.Thm_RH_BerryKeating_mellin_xi
import Theorems.Thm_RH_riemann_hypothesis_of_zeta_ne_zero

set_option autoImplicit false
noncomputable section

namespace RH.Sections

open MeasureTheory Set Filter Asymptotics Topology RH.Thesis.Throat RH.BerryKeating RH.BerryKeating.Theta

/-! ### The sections and their Mellin transforms -/

/-- The sections: the real span of the dilates `u ↦ e^{x/2} P(e^x u)` of the regularised periodized ground state
`P(u) = Σ_{n ≥ 1} ξ(n u) − 2^{1/4}/(2u)`. -/
def sections : Submodule ℝ (ℝ → ℝ) :=
  Submodule.span ℝ (Set.range fun x : ℝ => dilate x periodizedReg)

/-- A dilate of a function with a convergent Mellin transform at `s` has one.
Proof path: the generators of the sections have Mellin transforms on the critical strip. -/
lemma mellinConvergent_dilate {f : ℝ → ℝ} {s : ℂ} (x : ℝ)
    (hf : MellinConvergent (fun u => ((f u : ℝ) : ℂ)) s) :
    MellinConvergent (fun u => ((dilate x f u : ℝ) : ℂ)) s := by
  have h1 : MellinConvergent (fun u => ((f (Real.exp x * u) : ℝ) : ℂ)) s :=
    (MellinConvergent.comp_mul_left (f := fun u => ((f u : ℝ) : ℂ)) (Real.exp_pos x)).mpr hf
  have h2 := h1.const_smul ((Real.exp (x / 2) : ℝ) : ℂ)
  have he : (fun u => ((dilate x f u : ℝ) : ℂ))
      = fun u => ((Real.exp (x / 2) : ℝ) : ℂ) • ((f (Real.exp x * u) : ℝ) : ℂ) := by
    funext u; simp [dilate]
  rw [he]; exact h2

/-- On the critical strip the dilate by `x` of the periodized ground state has Mellin transform
`e^{x(1/2 − s)} · (2^{1/4}/2) · Λ(s)`.
Proof path: every section's Mellin transform is a multiple of the completed zeta function. -/
theorem hasMellin_dilate_periodizedReg (x : ℝ) {s : ℂ} (h0 : 0 < s.re) (h1 : s.re < 1) :
    HasMellin (fun u => ((dilate x periodizedReg u : ℝ) : ℂ)) s
      (Complex.exp (x * (1 / 2 - s)) * ((((2 : ℝ) ^ (1 / 4 : ℝ) / 2 : ℝ) : ℂ) * completedRiemannZeta s)) := by
  have h := hasMellin_periodizedReg h0 h1
  exact ⟨mellinConvergent_dilate x h.1, by rw [mellin_dilate, h.2]⟩

/-- At a zero of `ζ` in the critical strip every section has a convergent Mellin transform, equal to `0`.
Proof path: the Mellin evaluation at a zero annihilates the sections, which is what the density door uses. -/
theorem hasMellin_section_of_zeta_eq_zero {S : ℝ → ℝ} (hS : S ∈ sections) {s : ℂ} (h0 : 0 < s.re)
    (h1 : s.re < 1) (hz : riemannZeta s = 0) : HasMellin (fun u => ((S u : ℝ) : ℂ)) s 0 := by
  induction hS using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨x, rfl⟩ := hf
    refine ⟨mellinConvergent_dilate x (hasMellin_periodizedReg h0 h1).1, ?_⟩
    rw [mellin_dilate, (riemannZeta_eq_zero_iff_mellin_periodizedReg h0 h1).mp hz, mul_zero]
  | zero =>
    refine ⟨?_, ?_⟩
    · simp [MellinConvergent]
    · simp [mellin]
  | add f g _ _ hf hg =>
    have h := hasMellin_add hf.1 hg.1
    rw [hf.2, hg.2, add_zero] at h
    have he : (fun u => (((f + g) u : ℝ) : ℂ)) = fun u => ((f u : ℝ) : ℂ) + ((g u : ℝ) : ℂ) := by
      funext u; simp
    rw [he]; exact h
  | smul c f _ hf =>
    have he : (fun u => (((c • f) u : ℝ) : ℂ)) = fun u => ((c : ℝ) : ℂ) • ((f u : ℝ) : ℂ) := by
      funext u; simp
    rw [he]
    exact ⟨hf.1.const_smul _, by rw [mellin_const_smul, hf.2, smul_zero]⟩

/-! ### The weighted square norm of a strip -/

/-- The weight of the strip `(a, b)`: `u^{2a−1}` on `(0, 1]` and `u^{2b−1}` on `(1, ∞)`. -/
def wt (a b u : ℝ) : ℝ := if u ≤ 1 then u ^ (2 * a - 1) else u ^ (2 * b - 1)

/-- The weight is positive on `(0, ∞)`. Proof path: division by the weight in the Cauchy–Schwarz step. -/
lemma wt_pos (a b : ℝ) {u : ℝ} (hu : 0 < u) : 0 < wt a b u := by
  unfold wt; split_ifs <;> exact Real.rpow_pos_of_pos hu _

/-- The weighted square norm `∫₀^∞ f(u)² w(u) du` of the strip `(a, b)`. -/
def normSq (a b : ℝ) (f : ℝ → ℝ) : ℝ := ∫ u in Ioi (0 : ℝ), f u ^ 2 * wt a b u

/-- `f` is measurable and its weighted square is integrable on `(0, ∞)`. -/
def FiniteNorm (a b : ℝ) (f : ℝ → ℝ) : Prop :=
  AEStronglyMeasurable f (volume.restrict (Ioi (0 : ℝ))) ∧
    IntegrableOn (fun u => f u ^ 2 * wt a b u) (Ioi (0 : ℝ))

/-- The dual kernel `u^{2σ−2}/w(u)`: the weighted square of `u^{σ−1}/w(u)`. -/
def dualK (a b σ u : ℝ) : ℝ := u ^ (2 * σ - 2) / wt a b u

/-- The mass of the dual kernel, `1/(2(σ−a)) + 1/(2(b−σ))`. -/
def mass (a b σ : ℝ) : ℝ := 1 / (2 * (σ - a)) + 1 / (2 * (b - σ))

variable {a b σ : ℝ}

lemma dualK_Ioc {u : ℝ} (hu : u ∈ Ioc (0 : ℝ) 1) : dualK a b σ u = u ^ (2 * (σ - a) - 1) := by
  unfold dualK wt
  rw [if_pos hu.2, ← Real.rpow_sub hu.1]
  congr 1; ring

lemma dualK_Ioi {u : ℝ} (hu : u ∈ Ioi (1 : ℝ)) : dualK a b σ u = u ^ (2 * (σ - b) - 1) := by
  unfold dualK wt
  rw [if_neg (not_le.mpr hu), ← Real.rpow_sub (lt_trans one_pos hu)]
  congr 1; ring

lemma integrableOn_dualK_Ioc (h : a < σ) : IntegrableOn (dualK a b σ) (Ioc (0 : ℝ) 1) := by
  have h1 : IntegrableOn (fun u : ℝ => u ^ (2 * (σ - a) - 1)) (Ioc (0 : ℝ) 1) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
      (intervalIntegral.intervalIntegrable_rpow' (by linarith))
  exact h1.congr_fun (fun u hu => (dualK_Ioc hu).symm) measurableSet_Ioc

lemma integral_dualK_Ioc (h : a < σ) : ∫ u in Ioc (0 : ℝ) 1, dualK a b σ u = 1 / (2 * (σ - a)) := by
  rw [setIntegral_congr_fun measurableSet_Ioc (fun u hu => dualK_Ioc (a := a) (b := b) (σ := σ) hu),
    ← intervalIntegral.integral_of_le zero_le_one, integral_rpow (Or.inl (by linarith))]
  have h2 : 2 * (σ - a) - 1 + 1 = 2 * (σ - a) := by ring
  rw [h2, Real.one_rpow, Real.zero_rpow (by linarith), sub_zero]

lemma integrableOn_dualK_Ioi (h : σ < b) : IntegrableOn (dualK a b σ) (Ioi (1 : ℝ)) :=
  (integrableOn_Ioi_rpow_of_lt (by linarith : 2 * (σ - b) - 1 < -1) one_pos).congr_fun
    (fun u hu => (dualK_Ioi hu).symm) measurableSet_Ioi

lemma integral_dualK_Ioi (h : σ < b) : ∫ u in Ioi (1 : ℝ), dualK a b σ u = 1 / (2 * (b - σ)) := by
  rw [setIntegral_congr_fun measurableSet_Ioi (fun u hu => dualK_Ioi (a := a) (b := b) (σ := σ) hu),
    integral_Ioi_rpow_of_lt (by linarith) one_pos]
  have h2 : 2 * (σ - b) - 1 + 1 = -(2 * (b - σ)) := by ring
  rw [h2, Real.one_rpow, neg_div_neg_eq]

/-- The dual kernel is integrable on `(0, ∞)` when `a < σ < b`.
Proof path: the constant in the bound of Mellin evaluation by the norm. -/
lemma integrableOn_dualK (ha : a < σ) (hb : σ < b) : IntegrableOn (dualK a b σ) (Ioi (0 : ℝ)) := by
  rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one' ℝ)]
  exact (integrableOn_dualK_Ioc ha).union (integrableOn_dualK_Ioi hb)

/-- `∫₀^∞ u^{2σ−2}/w(u) du = 1/(2(σ−a)) + 1/(2(b−σ))` for `a < σ < b`.
Proof path: the constant in the bound of Mellin evaluation by the norm. -/
lemma integral_dualK (ha : a < σ) (hb : σ < b) : ∫ u in Ioi (0 : ℝ), dualK a b σ u = mass a b σ := by
  rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one' ℝ),
    setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi (integrableOn_dualK_Ioc ha)
      (integrableOn_dualK_Ioi hb), integral_dualK_Ioc ha, integral_dualK_Ioi hb]
  rfl

lemma mass_pos (ha : a < σ) (hb : σ < b) : 0 < mass a b σ := by
  unfold mass
  have h1 := sub_pos.mpr ha
  have h2 := sub_pos.mpr hb
  positivity

/-- The pointwise inequality behind Cauchy–Schwarz: `|y| u^{σ−1} ≤ (t y² w(u) + t⁻¹ u^{2σ−2}/w(u))/2`. -/
lemma pointwise_le {u t : ℝ} (hu : 0 < u) (ht : 0 < t) (y : ℝ) :
    |y| * u ^ (σ - 1) ≤ (t * (y ^ 2 * wt a b u) + t⁻¹ * dualK a b σ u) / 2 := by
  have hw := wt_pos a b hu
  have hY : u ^ (2 * σ - 2) = (u ^ (σ - 1)) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hu.le]; congr 1; push_cast; ring
  unfold dualK
  rw [hY, ← sq_abs y]
  generalize wt a b u = W at hw ⊢
  generalize u ^ (σ - 1) = Y
  have htW : 0 < t * W := mul_pos ht hw
  have h3 : t * (|y| ^ 2 * W) + t⁻¹ * (Y ^ 2 / W) - |y| * Y * 2 = (t * |y| * W - Y) ^ 2 / (t * W) := by
    field_simp; ring
  have h4 := div_nonneg (sq_nonneg (t * |y| * W - Y)) htW.le
  linarith

/-- If `X ≤ (t N + C/t)/2` for every `t > 0` then `X² ≤ C N` (the optimisation in `t` of Cauchy–Schwarz). -/
lemma sq_le_of_forall {X N C : ℝ} (hX : 0 ≤ X) (hN : 0 ≤ N) (hC : 0 < C)
    (h : ∀ t : ℝ, 0 < t → X ≤ (t * N + t⁻¹ * C) / 2) : X ^ 2 ≤ C * N := by
  rcases hX.eq_or_lt with hX0 | hXpos
  · rw [← hX0]; simp; positivity
  rcases hN.eq_or_lt with hN0 | hNpos
  · exfalso
    have h1 := h (C / X) (div_pos hC hXpos)
    have h2 : (C / X)⁻¹ * C = X := by field_simp
    rw [← hN0, mul_zero, zero_add, h2] at h1
    linarith
  · have h1 := h (X / N) (div_pos hXpos hNpos)
    have h2 : X / N * N = X := by field_simp
    have h3 : (X / N)⁻¹ * C = N * C / X := by field_simp
    rw [h2, h3] at h1
    have h4 : X ≤ N * C / X := by linarith
    rw [le_div_iff₀ hXpos] at h4
    nlinarith

/-- **Mellin evaluation is continuous in the norm of the strip.** For `a < Re s < b` and `f` of finite norm, the Mellin
transform of `f` converges at `s` and `|𝓜f(s)|² ≤ (1/(2(σ−a)) + 1/(2(b−σ))) · ∫₀^∞ f² w`.
Proof path: turns approximation in the norm into convergence of Mellin transforms at a point of the strip. -/
theorem mellin_bound {s : ℂ} (ha : a < s.re) (hb : s.re < b) {f : ℝ → ℝ} (hf : FiniteNorm a b f) :
    MellinConvergent (fun u => ((f u : ℝ) : ℂ)) s ∧
      ‖mellin (fun u => ((f u : ℝ) : ℂ)) s‖ ^ 2 ≤ mass a b s.re * normSq a b f := by
  have hK := integrableOn_dualK ha hb
  have hnorm : ∀ u ∈ Ioi (0 : ℝ), ‖((u : ℂ) ^ (s - 1)) • ((f u : ℝ) : ℂ)‖ = |f u| * u ^ (s.re - 1) := by
    intro u hu
    rw [norm_smul, Complex.norm_cpow_eq_rpow_re_of_pos hu, Complex.norm_real, Real.norm_eq_abs, mul_comm]
    simp
  have hB : ∀ t : ℝ, IntegrableOn (fun u => (t * (f u ^ 2 * wt a b u) + t⁻¹ * dualK a b s.re u) / 2) (Ioi (0 : ℝ)) :=
    fun t => ((hf.2.const_mul t).add (hK.const_mul t⁻¹)).div_const 2
  have hmeas : AEStronglyMeasurable (fun u : ℝ => ((u : ℂ) ^ (s - 1)) • ((f u : ℝ) : ℂ))
      (volume.restrict (Ioi (0 : ℝ))) :=
    ((Complex.measurable_ofReal.pow_const (s - 1)).aestronglyMeasurable).smul
      (Complex.continuous_ofReal.comp_aestronglyMeasurable hf.1)
  have hconv : MellinConvergent (fun u => ((f u : ℝ) : ℂ)) s := by
    refine Integrable.mono' (hB 1) hmeas ?_
    refine (ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall fun u hu => ?_)
    rw [hnorm u hu]
    exact pointwise_le hu one_pos (f u)
  refine ⟨hconv, ?_⟩
  have hG : IntegrableOn (fun u => |f u| * u ^ (s.re - 1)) (Ioi (0 : ℝ)) :=
    IntegrableOn.congr_fun (Integrable.norm hconv) (fun u hu => hnorm u hu) measurableSet_Ioi
  have hle : ‖mellin (fun u => ((f u : ℝ) : ℂ)) s‖ ≤ ∫ u in Ioi (0 : ℝ), |f u| * u ^ (s.re - 1) := by
    unfold mellin
    refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
    exact setIntegral_congr_fun measurableSet_Ioi (fun u hu => hnorm u hu)
  have hXnn : 0 ≤ ∫ u in Ioi (0 : ℝ), |f u| * u ^ (s.re - 1) :=
    setIntegral_nonneg measurableSet_Ioi fun u hu =>
      mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (le_of_lt hu) _)
  have hNnn : 0 ≤ normSq a b f :=
    setIntegral_nonneg measurableSet_Ioi fun u hu => mul_nonneg (sq_nonneg _) (wt_pos a b hu).le
  have ht : ∀ t : ℝ, 0 < t →
      (∫ u in Ioi (0 : ℝ), |f u| * u ^ (s.re - 1)) ≤ (t * normSq a b f + t⁻¹ * mass a b s.re) / 2 := by
    intro t ht
    have h1 := setIntegral_mono_on hG (hB t) measurableSet_Ioi (fun u hu => pointwise_le hu ht (f u))
    have h2 : (∫ u in Ioi (0 : ℝ), (t * (f u ^ 2 * wt a b u) + t⁻¹ * dualK a b s.re u) / 2)
        = (t * normSq a b f + t⁻¹ * mass a b s.re) / 2 := by
      rw [integral_div, integral_add (hf.2.const_mul t) (hK.const_mul t⁻¹), integral_const_mul,
        integral_const_mul, integral_dualK ha hb]
      rfl
    linarith
  calc ‖mellin (fun u => ((f u : ℝ) : ℂ)) s‖ ^ 2
      ≤ (∫ u in Ioi (0 : ℝ), |f u| * u ^ (s.re - 1)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hle 2
    _ ≤ mass a b s.re * normSq a b f := sq_le_of_forall hXnn hNnn (mass_pos ha hb) ht

/-! ### The density door -/

/-- The sections approximate `f` in the norm of the strip `(a, b)`. -/
def Approx (a b : ℝ) (f : ℝ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ S ∈ sections,
    FiniteNorm a b (fun u => S u - f u) ∧ normSq a b (fun u => S u - f u) < ε

/-- **The door with one section.** For a strip `(a, b) ⊆ (0, 1)` and a point `s` of it: if some section `S` is so close
to `f` that `(1/(2(σ−a)) + 1/(2(b−σ))) · ‖S − f‖² < |𝓜f(s)|²`, then `ζ(s) ≠ 0`.
Proof path: a zero of `ζ` in the strip is a functional of norm at most the square root of the mass that kills every
section, so its value on `f` is at most that multiple of the distance from `f` to the sections. -/
theorem zeta_ne_zero_of_close {s : ℂ} (ha0 : 0 ≤ a) (ha : a < s.re) (hb : s.re < b) (hb1 : b ≤ 1) {f S : ℝ → ℝ}
    (hS : S ∈ sections) (hfin : FiniteNorm a b (fun u => S u - f u))
    (hlt : mass a b s.re * normSq a b (fun u => S u - f u) < ‖mellin (fun u => ((f u : ℝ) : ℂ)) s‖ ^ 2) :
    riemannZeta s ≠ 0 := by
  intro hz
  have h0 : 0 < s.re := lt_of_le_of_lt ha0 ha
  have h1 : s.re < 1 := lt_of_lt_of_le hb hb1
  have hSm := hasMellin_section_of_zeta_eq_zero hS h0 h1 hz
  obtain ⟨hconv, hbd⟩ := mellin_bound ha hb hfin
  have hsub := hasMellin_sub hSm.1 hconv
  have hfun : (fun u => ((S u : ℝ) : ℂ) - (((S u - f u : ℝ)) : ℂ)) = fun u => ((f u : ℝ) : ℂ) := by
    funext u; push_cast; ring
  rw [hfun] at hsub
  rw [hsub.2, hSm.2, zero_sub, norm_neg] at hlt
  exact lt_irrefl _ (lt_of_le_of_lt hbd hlt)

/-- **The density door at a point.** If the sections approximate, in the norm of a strip `(a, b) ⊆ (0, 1)`, a function
whose Mellin transform does not vanish at a point `s` of the strip, then `ζ(s) ≠ 0`.
Proof path: the one-section door with a section close enough. -/
theorem zeta_ne_zero_of_approx {s : ℂ} (ha0 : 0 ≤ a) (ha : a < s.re) (hb : s.re < b) (hb1 : b ≤ 1) {f : ℝ → ℝ}
    (hfm : mellin (fun u => ((f u : ℝ) : ℂ)) s ≠ 0) (happ : Approx a b f) : riemannZeta s ≠ 0 := by
  have hmass := mass_pos ha hb
  have hpos : 0 < ‖mellin (fun u => ((f u : ℝ) : ℂ)) s‖ ^ 2 := by positivity
  obtain ⟨S, hS, hfin, hlt⟩ := happ _ (div_pos hpos hmass)
  refine zeta_ne_zero_of_close ha0 ha hb hb1 hS hfin ?_
  calc mass a b s.re * normSq a b (fun u => S u - f u)
      < mass a b s.re * (‖mellin (fun u => ((f u : ℝ) : ℂ)) s‖ ^ 2 / mass a b s.re) :=
        mul_lt_mul_of_pos_left hlt hmass
    _ = ‖mellin (fun u => ((f u : ℝ) : ℂ)) s‖ ^ 2 := mul_div_cancel₀ _ hmass.ne'

/-- **The density door.** If one function whose Mellin transform has no zero in `1/2 < Re s < 1` is approximated by the
sections in the norm of every strip `(a, b)` with `1/2 < a < b < 1`, then the Riemann hypothesis holds.
Proof path: the door of the sections route; its hypothesis is the vanishing of the cokernel of the sections on those strips. -/
theorem riemannHypothesis_of_approx (f : ℝ → ℝ)
    (hf : ∀ s : ℂ, 1 / 2 < s.re → s.re < 1 → mellin (fun u => ((f u : ℝ) : ℂ)) s ≠ 0)
    (happ : ∀ a b : ℝ, 1 / 2 < a → a < b → b < 1 → Approx a b f) : RiemannHypothesis := by
  apply RH.riemann_hypothesis_of_zeta_ne_zero
  intro s hs
  rcases lt_or_ge s.re 1 with h1 | h1
  · exact zeta_ne_zero_of_approx (a := (1 / 2 + s.re) / 2) (b := (s.re + 1) / 2) (by linarith) (by linarith)
      (by linarith) (by linarith) (hf s hs h1) (happ _ _ (by linarith) (by linarith) (by linarith))
  · exact riemannZeta_ne_zero_of_one_le_re h1

/-- **The density door with the ground state as target.** If the sections approximate the Gaussian ground state `ξ`
in the norm of every strip `(a, b)` with `1/2 < a < b < 1`, then the Riemann hypothesis holds.
Proof path: the same door with the one target the sealed record already has a Mellin transform for (`2^{1/4} Γℝ(s)/2`). -/
theorem riemannHypothesis_of_approx_xi
    (happ : ∀ a b : ℝ, 1 / 2 < a → a < b → b < 1 → Approx a b xi) : RiemannHypothesis :=
  riemannHypothesis_of_approx xi (fun s hs _ => by
    rw [mellin_xi (by linarith)]
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity))
      (div_ne_zero (Complex.Gammaℝ_ne_zero_of_re_pos (by linarith)) two_ne_zero)) happ

/-! ### The sections and the ground state have finite norm in every strip inside `(0, 1)` -/

/-- Continuous on `(0, ∞)`, bounded near `0`, and `O(1/u)` at infinity. -/
def Tame (f : ℝ → ℝ) : Prop :=
  ContinuousOn f (Ioi (0 : ℝ)) ∧ f =O[𝓝[>] (0 : ℝ)] (fun _ => (1 : ℝ)) ∧ f =O[atTop] (fun u : ℝ => u⁻¹)

lemma tame_zero : Tame (0 : ℝ → ℝ) := ⟨continuousOn_const, isBigO_zero _ _, isBigO_zero _ _⟩

lemma Tame.add {f g : ℝ → ℝ} (hf : Tame f) (hg : Tame g) : Tame (f + g) :=
  ⟨hf.1.add hg.1, hf.2.1.add hg.2.1, hf.2.2.add hg.2.2⟩

lemma Tame.smul {f : ℝ → ℝ} (c : ℝ) (hf : Tame f) : Tame (c • f) :=
  ⟨hf.1.const_smul c, hf.2.1.const_smul_left c, hf.2.2.const_smul_left c⟩

lemma Tame.dilate {f : ℝ → ℝ} (x : ℝ) (hf : Tame f) : Tame (RH.Thesis.Throat.dilate x f) := by
  have hpos := Real.exp_pos x
  have hmaps : MapsTo (fun u : ℝ => Real.exp x * u) (Ioi 0) (Ioi 0) := fun u hu => mul_pos hpos hu
  have hfun : RH.Thesis.Throat.dilate x f = fun u => Real.exp (x / 2) * f (Real.exp x * u) := by funext u; rfl
  rw [hfun]
  refine ⟨?_, ?_, ?_⟩
  · exact continuousOn_const.mul (hf.1.comp (continuous_const.mul continuous_id).continuousOn hmaps)
  · have ht : Tendsto (fun u : ℝ => Real.exp x * u) (𝓝[>] 0) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have h : Tendsto (fun u : ℝ => Real.exp x * u) (𝓝 0) (𝓝 (Real.exp x * 0)) :=
          (continuous_const.mul continuous_id).tendsto 0
        rw [mul_zero] at h
        exact h.mono_left nhdsWithin_le_nhds
      · exact eventually_nhdsWithin_of_forall fun u hu => hmaps hu
    exact (hf.2.1.comp_tendsto ht).const_mul_left _
  · have ht : Tendsto (fun u : ℝ => Real.exp x * u) atTop atTop := tendsto_id.const_mul_atTop hpos
    have h1 := hf.2.2.comp_tendsto ht
    have h2 : (fun u : ℝ => (Real.exp x * u)⁻¹) =O[atTop] (fun u : ℝ => u⁻¹) := by
      have h : (fun u : ℝ => (Real.exp x * u)⁻¹) = fun u => (Real.exp x)⁻¹ * u⁻¹ := by funext u; rw [mul_inv]
      rw [h]; exact (isBigO_refl _ _).const_mul_left _
    exact (h1.trans h2).const_mul_left _

lemma measurable_wt (a b : ℝ) : Measurable (wt a b) := by
  show Measurable (fun u : ℝ => if u ≤ 1 then u ^ (2 * a - 1) else u ^ (2 * b - 1))
  exact Measurable.ite measurableSet_Iic (measurable_id.pow_const _) (measurable_id.pow_const _)

lemma wt_le (a b : ℝ) {u : ℝ} (hu : 0 < u) : wt a b u ≤ u ^ (2 * a - 1) + u ^ (2 * b - 1) := by
  unfold wt; split_ifs
  · linarith [Real.rpow_nonneg hu.le (2 * b - 1)]
  · linarith [Real.rpow_nonneg hu.le (2 * a - 1)]

/-- A tame function has finite norm in every strip `(a, b)` with `0 < a` and `b < 1`.
Proof path: places the sections and the ground state in the space where the density door's distance is measured. -/
lemma Tame.finiteNorm {f : ℝ → ℝ} (hf : Tame f) (ha : 0 < a) (ha1 : a < 1) (hb : 0 < b) (hb1 : b < 1) :
    FiniteNorm a b f := by
  obtain ⟨hc, h0, htop⟩ := hf
  have hsq_c : ContinuousOn (fun u => f u ^ 2) (Ioi (0 : ℝ)) := hc.pow 2
  have hli : LocallyIntegrableOn (fun u => f u ^ 2) (Ioi (0 : ℝ)) := hsq_c.locallyIntegrableOn measurableSet_Ioi
  have h0' : (fun u => f u ^ 2) =O[𝓝[>] (0 : ℝ)] (· ^ (-(0 : ℝ))) := by
    have h := h0.pow 2
    simpa using h
  have htop' : (fun u => f u ^ 2) =O[atTop] (· ^ (-(2 : ℝ))) := by
    refine (htop.pow 2).trans (IsBigO.of_bound 1 ?_)
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
    rw [one_mul, Real.rpow_neg hu.le, Real.rpow_two, inv_pow]
  have hA := mellin_convergent_of_isBigO_scalar hli htop' (by linarith : 2 * a < 2) h0' (by linarith : (0 : ℝ) < 2 * a)
  have hB := mellin_convergent_of_isBigO_scalar hli htop' (by linarith : 2 * b < 2) h0' (by linarith : (0 : ℝ) < 2 * b)
  refine ⟨hc.aestronglyMeasurable measurableSet_Ioi, ?_⟩
  refine Integrable.mono' (hA.add hB) ?_ ?_
  · exact (hsq_c.aestronglyMeasurable measurableSet_Ioi).mul (measurable_wt a b).aestronglyMeasurable
  · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall fun u hu => ?_)
    have hw := wt_pos a b hu
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) hw.le)]
    calc f u ^ 2 * wt a b u ≤ f u ^ 2 * (u ^ (2 * a - 1) + u ^ (2 * b - 1)) :=
          mul_le_mul_of_nonneg_left (wt_le a b hu) (sq_nonneg _)
      _ = u ^ (2 * a - 1) * f u ^ 2 + u ^ (2 * b - 1) * f u ^ 2 := by ring

/-- `e^{−p u²} = O(1/u)` at infinity. -/
lemma isBigO_exp_neg_mul_sq {p : ℝ} (hp : 0 < p) :
    (fun u : ℝ => Real.exp (-p * u ^ 2)) =O[atTop] (fun u : ℝ => u⁻¹) := by
  have ht : Tendsto (fun u : ℝ => u ^ 2) atTop atTop := tendsto_pow_atTop two_ne_zero
  have h3 := (isLittleO_exp_neg_mul_rpow_atTop hp (-(1 / 2 : ℝ))).isBigO.comp_tendsto ht
  refine h3.trans (IsBigO.of_bound 1 ?_)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
  rw [one_mul]
  apply le_of_eq
  congr 1
  simp only [Function.comp]
  rw [Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow, Real.sqrt_sq hu.le]

/-- For `u > 0`: `P(u) − 2^{1/4}/(2u) = (2^{1/4}/2)(ϑ(u²) − 1 − 1/u)`. -/
lemma periodizedReg_eq {u : ℝ} (hu : 0 < u) :
    periodizedReg u = 2 ^ (1 / 4 : ℝ) / 2 * (HurwitzZeta.evenKernel 0 (u ^ 2) - 1 - u⁻¹) := by
  unfold periodizedReg poleTerm
  rw [periodized_eq hu]; ring

/-- The regularised periodized ground state is continuous on `(0, ∞)`, bounded near `0` (the theta functional equation)
and `O(1/u)` at infinity.
Proof path: the generator of the sections lies in the space of every strip inside `(0, 1)`. -/
lemma tame_periodizedReg : Tame periodizedReg := by
  have hmaps : MapsTo (fun u : ℝ => u ^ 2) (Ioi 0) (Ioi 0) :=
    fun u (hu : 0 < u) => show (0 : ℝ) < u ^ 2 from pow_pos hu 2
  refine ⟨?_, ?_, ?_⟩
  · have h1 : ContinuousOn (fun u : ℝ => 2 ^ (1 / 4 : ℝ) / 2 * (HurwitzZeta.evenKernel 0 (u ^ 2) - 1 - u⁻¹))
        (Ioi 0) := by
      refine continuousOn_const.mul ((((HurwitzZeta.continuousOn_evenKernel 0).comp
        (continuous_pow 2).continuousOn hmaps).sub continuousOn_const).sub ?_)
      exact continuousOn_inv₀.mono (fun u hu => ne_of_gt hu)
    exact h1.congr (fun u hu => periodizedReg_eq hu)
  · obtain ⟨p, hp, hO⟩ := HurwitzZeta.isBigO_atTop_cosKernel_sub 0
    have ht : Tendsto (fun u : ℝ => 1 / u ^ 2) (𝓝[>] 0) atTop := by
      have h2 := (tendsto_pow_atTop (two_ne_zero)).comp (tendsto_inv_nhdsGT_zero (𝕜 := ℝ))
      refine h2.congr (fun u => ?_)
      simp [one_div, inv_pow]
    have h1 := hO.comp_tendsto ht
    have h2 : (fun u : ℝ => Real.exp (-p * (1 / u ^ 2))) =O[𝓝[>] 0] (fun u : ℝ => u) := by
      have h3 := (isLittleO_exp_neg_mul_rpow_atTop hp (-(1 / 2 : ℝ))).isBigO.comp_tendsto ht
      refine h3.trans (IsBigO.of_bound 1 ?_)
      filter_upwards [self_mem_nhdsWithin] with u hu
      have hu' : (0 : ℝ) < u := hu
      rw [one_mul]
      apply le_of_eq
      congr 1
      simp only [Function.comp]
      rw [Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow, one_div, Real.sqrt_inv, Real.sqrt_sq hu'.le, inv_inv]
    have h4 : (fun u : ℝ => u⁻¹ * (HurwitzZeta.cosKernel 0 (1 / u ^ 2) - 1)) =O[𝓝[>] 0] (fun _ : ℝ => (1 : ℝ)) := by
      refine ((isBigO_refl (fun u : ℝ => u⁻¹) _).mul (h1.trans h2)).trans (IsBigO.of_bound 1 ?_)
      filter_upwards [self_mem_nhdsWithin] with u hu
      have hu' : (0 : ℝ) < u := hu
      rw [inv_mul_cancel₀ hu'.ne', one_mul]
    have h5 : (fun u : ℝ => 2 ^ (1 / 4 : ℝ) / 2 * (u⁻¹ * (HurwitzZeta.cosKernel 0 (1 / u ^ 2) - 1) - 1))
        =O[𝓝[>] 0] (fun _ : ℝ => (1 : ℝ)) := (h4.sub (isBigO_refl _ _)).const_mul_left _
    refine h5.congr' ?_ EventuallyEq.rfl
    filter_upwards [self_mem_nhdsWithin] with u hu
    have hu' : (0 : ℝ) < u := hu
    rw [periodizedReg_eq hu', HurwitzZeta.evenKernel_functional_equation, ← Real.sqrt_eq_rpow, Real.sqrt_sq hu'.le]
    ring
  · obtain ⟨p, hp, hO⟩ := HurwitzZeta.isBigO_atTop_evenKernel_sub 0
    have hO' : (fun x : ℝ => HurwitzZeta.evenKernel 0 x - 1) =O[atTop] fun x => Real.exp (-p * x) := by
      simpa using hO
    have ht : Tendsto (fun u : ℝ => u ^ 2) atTop atTop := tendsto_pow_atTop two_ne_zero
    have h1 := hO'.comp_tendsto ht
    have h4 : (fun u : ℝ => 2 ^ (1 / 4 : ℝ) / 2 * (HurwitzZeta.evenKernel 0 (u ^ 2) - 1 - u⁻¹))
        =O[atTop] (fun u : ℝ => u⁻¹) :=
      ((h1.trans (isBigO_exp_neg_mul_sq hp)).sub (isBigO_refl _ _)).const_mul_left _
    refine h4.congr' ?_ EventuallyEq.rfl
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
    exact (periodizedReg_eq hu).symm

/-- The Gaussian ground state is tame. Proof path: the target of the density door lies in the space of every strip. -/
lemma tame_xi : Tame xi := by
  have hfun : xi = fun u => 2 ^ (1 / 4 : ℝ) * Real.exp (-Real.pi * u ^ 2) := by funext u; rfl
  rw [hfun]
  refine ⟨by fun_prop, ?_, (isBigO_exp_neg_mul_sq Real.pi_pos).const_mul_left _⟩
  refine IsBigO.of_bound (2 ^ (1 / 4 : ℝ)) (Eventually.of_forall fun u => ?_)
  have h2 : (0 : ℝ) < 2 ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos two_pos _
  have h1 : Real.exp (-Real.pi * u ^ 2) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith [Real.pi_pos, sq_nonneg u])
  rw [norm_one, mul_one, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg h2.le (Real.exp_pos _).le)]
  nlinarith [Real.exp_pos (-Real.pi * u ^ 2)]

/-- Every section is tame. Proof path: every section lies in the space of every strip inside `(0, 1)`. -/
lemma tame_of_mem_sections {S : ℝ → ℝ} (hS : S ∈ sections) : Tame S := by
  induction hS using Submodule.span_induction with
  | mem f hf => obtain ⟨x, rfl⟩ := hf; exact tame_periodizedReg.dilate x
  | zero => exact tame_zero
  | add f g _ _ hf hg => exact hf.add hg
  | smul c f _ hf => exact hf.smul c

/-- A section minus the ground state has finite norm in every strip `(a, b)` with `0 < a` and `b < 1`.
Proof path: the distance from the ground state to the sections is a number, so the door's hypothesis is a statement about it. -/
theorem finiteNorm_section_sub_xi {S : ℝ → ℝ} (hS : S ∈ sections) (ha : 0 < a) (ha1 : a < 1) (hb : 0 < b)
    (hb1 : b < 1) : FiniteNorm a b (fun u => S u - xi u) := by
  have h : Tame (S + (-1 : ℝ) • xi) := (tame_of_mem_sections hS).add (tame_xi.smul (-1))
  have he : (fun u => S u - xi u) = S + (-1 : ℝ) • xi := by funext u; simp [sub_eq_add_neg]
  rw [he]; exact h.finiteNorm ha ha1 hb hb1

/-- **The certificate form with the ground state.** For `0 < a < Re s < b < 1`: one section `S` with
`(1/(2(σ−a)) + 1/(2(b−σ))) · ‖S − ξ‖² < |2^{1/4} Γℝ(s)/2|²` proves `ζ(s) ≠ 0`.
Proof path: the sections route's finite test at a point; no hypothesis beyond the inequality between two numbers. -/
theorem zeta_ne_zero_of_section_close_xi {s : ℂ} (ha0 : 0 < a) (ha : a < s.re) (hb : s.re < b) (hb1 : b < 1)
    {S : ℝ → ℝ} (hS : S ∈ sections)
    (hlt : mass a b s.re * normSq a b (fun u => S u - xi u)
      < ‖((2 ^ (1 / 4 : ℝ) : ℝ) : ℂ) * (Complex.Gammaℝ s / 2)‖ ^ 2) : riemannZeta s ≠ 0 := by
  rw [← mellin_xi (lt_trans ha0 ha)] at hlt
  exact zeta_ne_zero_of_close ha0.le ha hb hb1.le hS
    (finiteNorm_section_sub_xi hS ha0 (by linarith) (by linarith) hb1) hlt

/-- **The sections door.** If the distance from the Gaussian ground state `ξ` to the sections is `0` in the norm of
every strip `(a, b)` with `1/2 < a < b < 1`, then the Riemann hypothesis holds.
Proof path: the door of the sections route; its one hypothesis is that the cokernel of the sections vanishes on the
strips to the right of the critical line. -/
theorem riemannHypothesis_of_dist_xi
    (h : ∀ a b : ℝ, 1 / 2 < a → a < b → b < 1 → ∀ ε : ℝ, 0 < ε →
      ∃ S ∈ sections, normSq a b (fun u => S u - xi u) < ε) : RiemannHypothesis :=
  riemannHypothesis_of_approx_xi fun a b ha hab hb ε hε => by
    obtain ⟨S, hS, hlt⟩ := h a b ha hab hb ε hε
    exact ⟨S, hS, finiteNorm_section_sub_xi hS (by linarith) (by linarith) (by linarith) (by linarith), hlt⟩

end RH.Sections

#print axioms RH.Sections.hasMellin_dilate_periodizedReg
#print axioms RH.Sections.hasMellin_section_of_zeta_eq_zero
#print axioms RH.Sections.integral_dualK
#print axioms RH.Sections.mellin_bound
#print axioms RH.Sections.zeta_ne_zero_of_close
#print axioms RH.Sections.zeta_ne_zero_of_approx
#print axioms RH.Sections.riemannHypothesis_of_approx
#print axioms RH.Sections.riemannHypothesis_of_approx_xi
#print axioms RH.Sections.tame_periodizedReg
#print axioms RH.Sections.finiteNorm_section_sub_xi
#print axioms RH.Sections.zeta_ne_zero_of_section_close_xi
#print axioms RH.Sections.riemannHypothesis_of_dist_xi
