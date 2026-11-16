-- VENDORED from intake/raw/plans_2026-11-07/natural_hodge/RealisationNoGo.lean@6c3c5b34 (whole file, sealed as it is; source sha256 84b3adbb08903c1c9dbd3fccf26e6f81d02beb7bf866cda90cf6109acfd7692e): only the import lines are mapped to the
-- build's modules.
-- Generator: scripts/seal_whole.py. Do not edit; regenerate.
import Mathlib
import Definitions.Def_RH_NaturalHodgeWiring
import Definitions.Def_RH_BrandtTower_Metric
import Theorems.Thm_RH_NaturalHodge_poleMoment_heckeW
import Theorems.Thm_RH_Companion_isWindow_sub
import Theorems.Thm_RH_Companion_poleMoment_sub
import Definitions.Def_RH_DoorsMisc_Bet
import Theorems.Thm_RH_NaturalHodge_isWindow_heckeW
import Theorems.Thm_RH_Bet_weilForm_ge_energy
import Theorems.Thm_RH_Bet_Sx_nonneg
import Theorems.Thm_RH_Thesis_Base_plancherel_window
import Theorems.Thm_RH_Thesis_CC_integrable_cosTransform_sq

/-!
# The window realisation tower is blind to the Fricke defect

`WindowRealisationTower` (the open input of the natural Hodge route) asks, at every scale `x`, for a finite Brandt level
`B x` at one prime `p` and a linear window map `v x` with `weilForm x g = Re ⟪v g, v g⟫` on photon-free windows, Hecke
equivariant (`hecke`) and Fricke-fixed (`fricke_fixed`: `T_p v g = v g`). At `ℓ = p` the two together force
`v (heckeW_p g − g) = T_p v g − v g = 0`. So the Weil form vanishes on the Fricke defect `heckeW_p g − g`, and is blind to it:
`weilForm x (f + t (heckeW_p g − g)) = weilForm x f` for every photon-free window `f`.

Hence the realisation cannot exist as soon as, for every prime `p`, some photon-free window `g` (with `heckeW_p g` a window
at the same level) has `weilForm x (heckeW_p g − g) ≠ 0` (`FrickeVisible`). Classically this holds: on a narrow bump the
archimedean part dominates, and the Fourier multiplier of `heckeW_p` is `2√p cos(τ log p)`, whose square averages to `2p ≠ 1`
at high frequency, so `weilForm (heckeW_p g) ≈ 2p · weilForm g`. `frickeVisible` proves it: on a photon-free bump of
half-width `a ≤ log p / 4` the defect `heckeW_p g − g` is `−g` near `0`, its low frequencies carry `O(a)` of its mass, and
above the cutoff the archimedean kernel beats the prime sum (`weilForm_ge_energy`), so `weilForm x (heckeW_p g − g) > 0`.
Hence `windowRealisation_tower_false`.
-/

set_option autoImplicit false

open RH.Thesis RH.NaturalHodge RH.NaturalHodgeWiring RH.Bet MeasureTheory

namespace RH.RealisationNoGo

theorem isWindow_smul {x : ℝ} {h : ℝ → ℝ} (hh : IsWindow x h) (t : ℝ) : IsWindow x (t • h) where
  smooth := hh.smooth.const_smul t
  even := fun w => by simp [hh.even w]
  support := fun w hw => by simp [hh.support w hw]

theorem poleMoment_smul (t : ℝ) (h : ℝ → ℝ) : poleMoment (t • h) = t * poleMoment h := by
  unfold poleMoment
  rw [← MeasureTheory.integral_const_mul]
  congr 1
  funext w
  simp [mul_assoc]

variable (W : WindowRealisationTower)

/-- **The Fricke defect is a photon-free window.** For a photon-free window `g` at level `x` whose `p`-Hecke image is a
window at level `x`, `heckeW_p g − g` is a photon-free window at level `x`.
Proof path: the natural Hodge route; the direction the realisation's Fricke condition kills. -/
theorem fricke_defect_window {x : ℝ} {g : ℝ → ℝ} (hg : IsWindow x g) (hgM : poleMoment g = 0)
    (hg' : IsWindow x (heckeW W.p g)) :
    IsWindow x (heckeW W.p g - g) ∧ poleMoment (heckeW W.p g - g) = 0 := by
  refine ⟨RH.Companion.isWindow_sub hg' hg, ?_⟩
  rw [RH.Companion.poleMoment_sub hg' hg, poleMoment_heckeW W.p (W.B x).level_prime.pos hg, hgM]
  ring

/-- **The realisation kills the Fricke defect**: `v (heckeW_p g − g) = 0`.
Proof path: the natural Hodge route; `hecke` at the level prime and `fricke_fixed` together. -/
theorem v_fricke_defect {x : ℝ} (hx : 1 < x) {g : ℝ → ℝ} (hg : IsWindow x g) (hgM : poleMoment g = 0)
    (hg' : IsWindow x (heckeW W.p g)) : W.v x (heckeW W.p g - g) = 0 := by
  rw [map_sub, W.hecke x hx W.p (W.B x).level_prime g hg hgM hg', W.fricke_fixed x hx g hg hgM, sub_self]

/-- **The Weil form vanishes on the Fricke defect** under a window realisation tower.
Proof path: the natural Hodge route; the realisation forces `weilForm x (heckeW_p g − g) = 0`. -/
theorem weilForm_fricke_defect {x : ℝ} (hx : 1 < x) {g : ℝ → ℝ} (hg : IsWindow x g) (hgM : poleMoment g = 0)
    (hg' : IsWindow x (heckeW W.p g)) : weilForm x (heckeW W.p g - g) = 0 := by
  obtain ⟨hw, hm⟩ := fricke_defect_window W hg hgM hg'
  rw [W.weil_eq x hx _ hw hm, v_fricke_defect W hx hg hgM hg']
  simp [RH.BrandtTower.ip, RH.BrandtTower.eip]

/-- **The Weil form is blind to the Fricke defect** under a window realisation tower: adding any multiple of
`heckeW_p g − g` to a photon-free window `f` does not change `weilForm x f`.
Proof path: the natural Hodge route; the realisation's quadratic form has the Fricke defect in its kernel. -/
theorem weilForm_blind {x : ℝ} (hx : 1 < x) {g : ℝ → ℝ} (hg : IsWindow x g) (hgM : poleMoment g = 0)
    (hg' : IsWindow x (heckeW W.p g)) {f : ℝ → ℝ} (hf : IsWindow x f) (hfM : poleMoment f = 0) (t : ℝ) :
    weilForm x (f + t • (heckeW W.p g - g)) = weilForm x f := by
  obtain ⟨hw, hm⟩ := fricke_defect_window W hg hgM hg'
  have he : f + t • (heckeW W.p g - g) = f - (-t) • (heckeW W.p g - g) := by
    funext w; simp
  have hsw : IsWindow x (f + t • (heckeW W.p g - g)) := by
    rw [he]; exact RH.Companion.isWindow_sub hf (isWindow_smul hw (-t))
  have hsm : poleMoment (f + t • (heckeW W.p g - g)) = 0 := by
    rw [he, RH.Companion.poleMoment_sub hf (isWindow_smul hw (-t)), poleMoment_smul, hm, hfM]; ring
  rw [W.weil_eq x hx _ hsw hsm, W.weil_eq x hx f hf hfM, map_add, map_smul, v_fricke_defect W hx hg hgM hg',
    smul_zero, add_zero]

/-- **Fricke visibility**, the analytic input of the no-go: for every prime `p` there is a photon-free window `g` at some
level `x > 1`, whose `p`-Hecke image is a window at level `x`, on which the Weil form sees the Fricke defect. -/
def FrickeVisible : Prop :=
  ∀ p : ℕ, p.Prime → ∃ x : ℝ, ∃ g : ℝ → ℝ, 1 < x ∧ IsWindow x g ∧ poleMoment g = 0 ∧
    IsWindow x (heckeW p g) ∧ weilForm x (heckeW p g - g) ≠ 0

/-- **The no-go.** Under Fricke visibility, no window realisation tower exists: the open input
`windowRealisation_tower_statement` of the natural Hodge route is false.
Proof path: the natural Hodge route; its open input is inconsistent with the Weil form's response to the level prime. -/
theorem not_windowRealisation_tower (hV : FrickeVisible) : ¬ windowRealisation_tower_statement := by
  rintro ⟨W⟩
  obtain ⟨x, g, hx, hg, hgM, hg', hne⟩ := hV W.p (W.B 2).level_prime
  exact hne (weilForm_fricke_defect W hx hg hgM hg')

/-! ## Fricke visibility: narrow photon-free bumps -/

/-! ## Even symmetrisation of a bump centred at `0` -/

/-- The even symmetrisation `w ↦ φ w + φ (-w)` of a smooth bump centred at `0`. -/
noncomputable def symBump (φ : ContDiffBump (0 : ℝ)) (w : ℝ) : ℝ := φ w + φ (-w)

theorem symBump_smooth (φ : ContDiffBump (0 : ℝ)) : ContDiff ℝ (⊤ : ℕ∞) (symBump φ) :=
  φ.contDiff.add (φ.contDiff.comp contDiff_neg)

theorem symBump_even (φ : ContDiffBump (0 : ℝ)) (w : ℝ) : symBump φ (-w) = symBump φ w := by
  unfold symBump; rw [neg_neg, add_comm]

theorem bump_zero_of (φ : ContDiffBump (0 : ℝ)) {w : ℝ} (h : φ.rOut ≤ |w|) : φ w = 0 := by
  apply φ.zero_of_le_dist
  rw [Real.dist_eq, sub_zero]; exact h

theorem symBump_zero_of (φ : ContDiffBump (0 : ℝ)) {w : ℝ} (h : φ.rOut ≤ |w|) :
    symBump φ w = 0 := by
  unfold symBump
  rw [bump_zero_of φ h, bump_zero_of φ (by rwa [abs_neg])]; ring

theorem symBump_nonneg (φ : ContDiffBump (0 : ℝ)) (w : ℝ) : 0 ≤ symBump φ w :=
  add_nonneg φ.nonneg φ.nonneg

theorem symBump_pos (φ : ContDiffBump (0 : ℝ)) {w : ℝ} (h : |w| < φ.rOut) : 0 < symBump φ w := by
  unfold symBump
  have : 0 < φ w := φ.pos_of_mem_ball (by rw [Metric.mem_ball, Real.dist_eq, sub_zero]; exact h)
  linarith [φ.nonneg (x := -w)]

theorem symBump_cont (φ : ContDiffBump (0 : ℝ)) : Continuous (symBump φ) :=
  (symBump_smooth φ).continuous

theorem symBump_cs (φ : ContDiffBump (0 : ℝ)) : HasCompactSupport (symBump φ) :=
  HasCompactSupport.intro (isCompact_closedBall (0 : ℝ) φ.rOut) fun w hw => by
    apply symBump_zero_of
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, not_le] at hw
    exact hw.le

theorem symBump_poleInt (φ : ContDiffBump (0 : ℝ)) :
    Integrable (fun w => symBump φ w * Real.exp (-w / 2)) :=
  ((symBump_cont φ).mul (by fun_prop)).integrable_of_hasCompactSupport (symBump_cs φ).mul_right

theorem symBump_pole_pos (φ : ContDiffBump (0 : ℝ)) : 0 < poleMoment (symBump φ) := by
  unfold poleMoment
  refine Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (x := 0)
    ((symBump_cont φ).mul (by fun_prop)) (symBump_cs φ).mul_right
    (fun w => mul_nonneg (symBump_nonneg φ w) (Real.exp_pos _).le) ?_
  exact (mul_pos (symBump_pos φ (by simpa using φ.rOut_pos)) (Real.exp_pos _)).ne'

/-! ## The two bumps at radius `a` and the photon-free combination -/

/-- Bump centred at `0` with radii `a/2 < a`. -/
noncomputable def bumpOut {a : ℝ} (ha : 0 < a) : ContDiffBump (0 : ℝ) :=
  ⟨a / 2, a, by positivity, by linarith⟩

/-- Bump centred at `0` with radii `a/4 < a/2`. -/
noncomputable def bumpIn {a : ℝ} (ha : 0 < a) : ContDiffBump (0 : ℝ) :=
  ⟨a / 4, a / 2, by positivity, by linarith⟩

/-- The photon-free combination `M(ψ₂)·ψ₁ − M(ψ₁)·ψ₂` of the two symmetrised bumps. -/
noncomputable def narrowG {a : ℝ} (ha : 0 < a) (w : ℝ) : ℝ :=
  poleMoment (symBump (bumpIn ha)) * symBump (bumpOut ha) w
    - poleMoment (symBump (bumpOut ha)) * symBump (bumpIn ha) w

theorem narrowG_zero_of {a : ℝ} (ha : 0 < a) {w : ℝ} (h : a ≤ |w|) : narrowG ha w = 0 := by
  unfold narrowG
  rw [symBump_zero_of (bumpOut ha) (by simpa [bumpOut] using h),
    symBump_zero_of (bumpIn ha) (by simp only [bumpIn]; linarith)]
  ring

theorem narrowG_cont {a : ℝ} (ha : 0 < a) : Continuous (narrowG ha) :=
  (continuous_const.mul (symBump_cont _)).sub (continuous_const.mul (symBump_cont _))

theorem narrowG_cs {a : ℝ} (ha : 0 < a) : HasCompactSupport (narrowG ha) :=
  HasCompactSupport.intro (isCompact_closedBall (0 : ℝ) a) fun w hw => by
    apply narrowG_zero_of
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, not_le] at hw
    exact hw.le

theorem narrowG_window {a : ℝ} (ha : 0 < a) : IsWindow (Real.exp (2 * a)) (narrowG ha) := by
  refine ⟨?_, ?_, fun w hw => narrowG_zero_of ha ?_⟩
  · exact (contDiff_const.mul (symBump_smooth _)).sub (contDiff_const.mul (symBump_smooth _))
  · intro w; unfold narrowG; rw [symBump_even, symBump_even]
  · rw [Real.log_exp] at hw; linarith

theorem narrowG_pole {a : ℝ} (ha : 0 < a) : poleMoment (narrowG ha) = 0 := by
  unfold poleMoment narrowG
  have e : ∀ w : ℝ,
      (poleMoment (symBump (bumpIn ha)) * symBump (bumpOut ha) w
        - poleMoment (symBump (bumpOut ha)) * symBump (bumpIn ha) w) * Real.exp (-w / 2)
      = poleMoment (symBump (bumpIn ha)) * (symBump (bumpOut ha) w * Real.exp (-w / 2))
        - poleMoment (symBump (bumpOut ha)) * (symBump (bumpIn ha) w * Real.exp (-w / 2)) := by
    intro w; ring
  simp_rw [e]
  rw [integral_sub ((symBump_poleInt _).const_mul _) ((symBump_poleInt _).const_mul _),
    integral_const_mul, integral_const_mul]
  unfold poleMoment; ring

theorem narrowG_int_pos {a : ℝ} (ha : 0 < a) : 0 < ∫ w, narrowG ha w ^ 2 := by
  refine Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (x := 3 * a / 4)
    ((narrowG_cont ha).pow 2) ?_ (fun w => sq_nonneg _) ?_
  · exact (narrowG_cs ha).comp_left (g := fun t : ℝ => t ^ 2) (by simp)
  · have habs : |3 * a / 4| = 3 * a / 4 := abs_of_pos (by positivity)
    have h0 : symBump (bumpIn ha) (3 * a / 4) = 0 :=
      symBump_zero_of _ (by simp only [bumpIn]; rw [habs]; linarith)
    have h1 : 0 < symBump (bumpOut ha) (3 * a / 4) :=
      symBump_pos _ (by simp only [bumpOut]; rw [habs]; linarith)
    have hval : narrowG ha (3 * a / 4)
        = poleMoment (symBump (bumpIn ha)) * symBump (bumpOut ha) (3 * a / 4) := by
      unfold narrowG; rw [h0]; ring
    rw [hval]
    exact pow_ne_zero 2 (mul_pos (symBump_pole_pos _) h1).ne'

/-- Narrow photon-free windows exist: for every a > 0 a nonzero window of level e^{2a} (support in [−a, a]) with zero pole moment. -/
theorem exists_narrow_photonFree {a : ℝ} (ha : 0 < a) :
    ∃ g : ℝ → ℝ, IsWindow (Real.exp (2 * a)) g ∧ poleMoment g = 0 ∧ 0 < ∫ w, g w ^ 2 :=
  ⟨narrowG ha, narrowG_window ha, narrowG_pole ha, narrowG_int_pos ha⟩

/-- Cauchy–Schwarz on [−a, a]. -/
theorem sq_integral_abs_le {a : ℝ} (ha : 0 < a) {g : ℝ → ℝ} (hg : Continuous g)
    (hsupp : ∀ w, a < |w| → g w = 0) : (∫ w, |g w|) ^ 2 ≤ 2 * a * ∫ w, g w ^ 2 := by
  set I := ∫ w, |g w| with hIdef
  set J := ∫ w, g w ^ 2 with hJdef
  have hout : ∀ w, w ∉ Set.Icc (-a) a → g w = 0 := by
    intro w hw
    apply hsupp
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at hw
    rcases hw with hw | hw
    · rw [abs_of_neg (by linarith)]; linarith
    · rw [abs_of_pos (by linarith)]; exact hw
  have hI : ∫ w in Set.Icc (-a) a, |g w| = I :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun w hw => by rw [hout w hw, abs_zero]
  have hJ : ∫ w in Set.Icc (-a) a, g w ^ 2 = J :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun w hw => by
      rw [hout w hw]; ring
  have hint1 : IntegrableOn (fun w => |g w|) (Set.Icc (-a) a) :=
    hg.abs.continuousOn.integrableOn_Icc
  have hint2 : IntegrableOn (fun w => g w ^ 2) (Set.Icc (-a) a) :=
    (hg.pow 2).continuousOn.integrableOn_Icc
  have key : 0 ≤ ∫ w in Set.Icc (-a) a, (2 * a * |g w| - I) ^ 2 :=
    setIntegral_nonneg measurableSet_Icc fun w _ => sq_nonneg _
  have e : ∀ w, (2 * a * |g w| - I) ^ 2
      = ((2 * a) ^ 2 * g w ^ 2 - (2 * (2 * a) * I) * |g w|) + I ^ 2 := by
    intro w
    have : |g w| ^ 2 = g w ^ 2 := sq_abs _
    linear_combination (2 * a) ^ 2 * this
  have hvol : volume.real (Set.Icc (-a) a) = 2 * a := by
    rw [Real.volume_real_Icc_of_le (by linarith)]; ring
  have expand : ∫ w in Set.Icc (-a) a, (2 * a * |g w| - I) ^ 2
      = (2 * a) ^ 2 * J - 2 * (2 * a) * I * I + 2 * a * I ^ 2 := by
    simp_rw [e]
    have i2 : IntegrableOn (fun w => (2 * a) ^ 2 * g w ^ 2) (Set.Icc (-a) a) :=
      hint2.const_mul _
    have i1 : IntegrableOn (fun w => 2 * (2 * a) * I * |g w|) (Set.Icc (-a) a) :=
      hint1.const_mul _
    have i12 : IntegrableOn (fun w => (2 * a) ^ 2 * g w ^ 2 - 2 * (2 * a) * I * |g w|)
        (Set.Icc (-a) a) := i2.sub i1
    have i0 : IntegrableOn (fun _ : ℝ => I ^ 2) (Set.Icc (-a) a) :=
      integrableOn_const measure_Icc_lt_top.ne
    rw [integral_add i12 i0, integral_sub i2 i1, integral_const_mul, integral_const_mul,
      setIntegral_const, hI, hJ, hvol, smul_eq_mul]
  rw [expand] at key
  have h2 : 0 ≤ 2 * a * (2 * a * J - I ^ 2) := by nlinarith
  have := (mul_nonneg_iff_of_pos_left (by positivity : (0 : ℝ) < 2 * a)).mp h2
  linarith

/-! ## Fricke visibility: the energy estimate -/

theorem isWindow_mono' {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) {g : ℝ → ℝ} (hg : IsWindow x g) : IsWindow y g :=
  ⟨hg.smooth, hg.even, fun w hw => hg.support w (lt_of_le_of_lt (by have := Real.log_le_log hx hxy; linarith) hw)⟩

theorem hasCompactSupport_of_vanish {r : ℝ} {f : ℝ → ℝ} (hf : ∀ w, r < |w| → f w = 0) : HasCompactSupport f :=
  HasCompactSupport.intro (isCompact_Icc (a := -r) (b := r)) fun w hw => hf w (lt_of_not_ge fun h => hw (abs_le.mp h))

theorem integrable_sq_of_window {x : ℝ} {g : ℝ → ℝ} (hg : IsWindow x g) : Integrable (fun w => g w ^ 2) :=
  (hg.smooth.continuous.pow 2).integrable_of_hasCompactSupport
    (hasCompactSupport_of_vanish (r := Real.log x / 2) fun w hw => by simp [hg.support w hw])

theorem integrable_abs_of_window {x : ℝ} {g : ℝ → ℝ} (hg : IsWindow x g) : Integrable (fun w => |g w|) :=
  hg.smooth.continuous.abs.integrable_of_hasCompactSupport
    (hasCompactSupport_of_vanish (r := Real.log x / 2) fun w hw => by simp [hg.support w hw])

/-- Near `0` the Fricke defect is `−g`. -/
theorem defect_eq_neg {p : ℕ} {a : ℝ} (hL : 4 * a ≤ Real.log p) (ha : 0 < a) {g : ℝ → ℝ}
    (hsupp : ∀ w, a < |w| → g w = 0) {w : ℝ} (hw : |w| ≤ a) : (heckeW p g - g) w = -g w := by
  simp only [Pi.sub_apply, heckeW]
  obtain ⟨hw1, hw2⟩ := abs_le.mp hw
  have h1 : g (w + Real.log p) = 0 := hsupp _ (by rw [lt_abs]; left; linarith)
  have h2 : g (w - Real.log p) = 0 := hsupp _ (by rw [lt_abs]; right; linarith)
  rw [h1, h2]; ring

/-- The defect carries at least the `L²` mass of `g`. -/
theorem integral_sq_le_defect {p : ℕ} {a : ℝ} (hL : 4 * a ≤ Real.log p) (ha : 0 < a) {g : ℝ → ℝ}
    (hsupp : ∀ w, a < |w| → g w = 0) (hu : Integrable (fun w => (heckeW p g - g) w ^ 2)) :
    ∫ w, g w ^ 2 ≤ ∫ w, (heckeW p g - g) w ^ 2 := by
  have h1 : ∫ w, g w ^ 2 = ∫ w in Set.Icc (-a) a, g w ^ 2 := by
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun w hw => ?_).symm
    have : a < |w| := by
      exact lt_of_not_ge fun h => hw (abs_le.mp h)
    rw [hsupp w this]; ring
  have h2 : ∫ w in Set.Icc (-a) a, g w ^ 2 = ∫ w in Set.Icc (-a) a, (heckeW p g - g) w ^ 2 := by
    refine setIntegral_congr_fun measurableSet_Icc fun w hw => ?_
    rw [defect_eq_neg hL ha hsupp (abs_le.mpr hw)]; ring
  rw [h1, h2]
  exact setIntegral_le_integral hu (Filter.Eventually.of_forall fun w => sq_nonneg _)

/-- `∫ |heckeW_p g − g| ≤ (2√p + 1) ∫ |g|`. -/
theorem integral_abs_defect_le {x : ℝ} {g : ℝ → ℝ} (hg : IsWindow x g) (p : ℕ) :
    ∫ w, |(heckeW p g - g) w| ≤ (2 * Real.sqrt p + 1) * ∫ w, |g w| := by
  have hg1 := integrable_abs_of_window hg
  have hA : Integrable (fun w => |g (w + Real.log p)|) := hg1.comp_add_right (Real.log p)
  have hB : Integrable (fun w => |g (w - Real.log p)|) := hg1.comp_sub_right (Real.log p)
  have hbound : ∀ w, |(heckeW p g - g) w| ≤
      Real.sqrt p * |g (w + Real.log p)| + Real.sqrt p * |g (w - Real.log p)| + |g w| := by
    intro w
    simp only [Pi.sub_apply, heckeW]
    have hs : 0 ≤ Real.sqrt p := Real.sqrt_nonneg _
    calc |Real.sqrt p * (g (w + Real.log p) + g (w - Real.log p)) - g w|
        ≤ |Real.sqrt p * (g (w + Real.log p) + g (w - Real.log p))| + |g w| := abs_sub _ _
      _ ≤ Real.sqrt p * |g (w + Real.log p)| + Real.sqrt p * |g (w - Real.log p)| + |g w| := by
        rw [abs_mul, abs_of_nonneg hs]
        nlinarith [abs_add_le (g (w + Real.log p)) (g (w - Real.log p))]
  have hA' : Integrable (fun w => Real.sqrt p * |g (w + Real.log p)|) := hA.const_mul _
  have hB' : Integrable (fun w => Real.sqrt p * |g (w - Real.log p)|) := hB.const_mul _
  have hAB : Integrable (fun w => Real.sqrt p * |g (w + Real.log p)| + Real.sqrt p * |g (w - Real.log p)|) :=
    hA'.add hB'
  have hsum : Integrable (fun w => Real.sqrt p * |g (w + Real.log p)| + Real.sqrt p * |g (w - Real.log p)| + |g w|) :=
    hAB.add hg1
  have hu : Integrable (fun w => |(heckeW p g - g) w|) := by
    refine Integrable.mono' hsum ?_ ?_
    · have hc : Continuous (heckeW p g - g) := by
        unfold heckeW
        exact ((continuous_const.mul ((hg.smooth.continuous.comp (continuous_id.add continuous_const)).add
          (hg.smooth.continuous.comp (continuous_id.sub continuous_const))))).sub hg.smooth.continuous
      exact hc.abs.aestronglyMeasurable
    · exact Filter.Eventually.of_forall fun w => by rw [Real.norm_eq_abs, abs_abs]; exact hbound w
  calc ∫ w, |(heckeW p g - g) w|
      ≤ ∫ w, (Real.sqrt p * |g (w + Real.log p)| + Real.sqrt p * |g (w - Real.log p)| + |g w|) :=
        integral_mono hu hsum hbound
    _ = (2 * Real.sqrt p + 1) * ∫ w, |g w| := by
        rw [integral_add hAB hg1, integral_add hA' hB',
          integral_const_mul, integral_const_mul,
          integral_add_right_eq_self (fun w => |g w|) (Real.log p),
          integral_sub_right_eq_self (fun w => |g w|) (Real.log p)]
        ring

/-- The trivial bound `|ĥ(τ)| ≤ ∫ |h|`. -/
theorem abs_cosTransform_le {x : ℝ} {h : ℝ → ℝ} (hh : IsWindow x h) (τ : ℝ) :
    |cosTransform h τ| ≤ ∫ w, |h w| := by
  unfold cosTransform
  calc |∫ w, h w * Real.cos (τ * w)| ≤ ∫ w, |h w * Real.cos (τ * w)| := abs_integral_le_integral_abs
    _ ≤ ∫ w, |h w| := by
      refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun w => abs_nonneg _)
        (integrable_abs_of_window hh) (Filter.Eventually.of_forall fun w => ?_)
      show |h w * Real.cos (τ * w)| ≤ |h w|
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)

/-- The low-frequency energy is at most `T (∫ |h|)²`. -/
theorem Len_le {x : ℝ} {h : ℝ → ℝ} (hh : IsWindow x h) {T : ℝ} (hT : 0 < T) :
    Len T h ≤ T * (∫ w, |h w|) ^ 2 := by
  unfold Len
  have hint : IntegrableOn (fun τ => cosTransform h τ ^ 2) (Set.Ioc 0 T) :=
    (RH.Thesis.CC.integrable_cosTransform_sq hh).integrableOn
  calc ∫ τ in Set.Ioc (0:ℝ) T, cosTransform h τ ^ 2 ≤ ∫ τ in Set.Ioc (0:ℝ) T, (∫ w, |h w|) ^ 2 := by
        refine setIntegral_mono_on hint (integrableOn_const (by simp) ) measurableSet_Ioc fun τ _ => ?_
        have h1 := abs_cosTransform_le hh τ
        have h0 : 0 ≤ |cosTransform h τ| := abs_nonneg _
        calc cosTransform h τ ^ 2 = |cosTransform h τ| ^ 2 := (sq_abs _).symm
          _ ≤ (∫ w, |h w|) ^ 2 := pow_le_pow_left₀ h0 h1 2
    _ = T * (∫ w, |h w|) ^ 2 := by
        rw [setIntegral_const, Real.volume_real_Ioc_of_le hT.le, sub_zero, smul_eq_mul]

/-- Energy split: `∫_{τ>0} ĥ² = Len T h + Uen T h`. -/
theorem energy_split {x : ℝ} {h : ℝ → ℝ} (hh : IsWindow x h) {T : ℝ} (hT : 0 < T) :
    ∫ τ in Set.Ioi (0:ℝ), cosTransform h τ ^ 2 = Len T h + Uen T h := by
  unfold Len Uen
  have hc := RH.Thesis.CC.integrable_cosTransform_sq hh
  rw [← Set.Ioc_union_Ioi_eq_Ioi hT.le, setIntegral_union _ measurableSet_Ioi hc.integrableOn hc.integrableOn]
  exact Set.disjoint_left.mpr fun τ h1 h2 => absurd h1.2 (not_le.mpr h2)

/-- **Fricke visibility holds.** For every prime `p` there is a photon-free window `g` at level `x = e^(2 + 2 log p)`, with
`heckeW_p g` a window at level `x`, and `weilForm x (heckeW_p g − g) ≥ ½ ∫ (heckeW_p g − g)² > 0`. The window is a bump
of half-width `a ≤ log p / 4`, so near `0` the defect is `−g` and carries at least `∫ g²`; its transform is at most
`(2√p + 1) ∫ |g|` in size, so below a cutoff `T` its energy is at most `T (2√p + 1)² 2a ∫ (heckeW_p g − g)²`, which is
small for `a` small; above `T` the archimedean kernel dominates the prime sum (`weilForm_ge_energy`, `T` chosen so that
`mLow x T = 1`), and Plancherel turns the high-frequency energy into `π ∫ (heckeW_p g − g)²` minus the low part.
Proof path: the natural Hodge route; the analytic input that makes its open input false. -/
theorem frickeVisible : FrickeVisible := by
  intro p hp
  set L := Real.log p with hLdef
  have hL : 0 < L := Real.log_pos (by exact_mod_cast hp.one_lt)
  set x : ℝ := Real.exp (2 + 2 * L) with hxdef
  have hx1 : 1 < x := by rw [hxdef, ← Real.exp_zero]; exact Real.exp_lt_exp.mpr (by linarith)
  set S := Sx x with hSdef
  have hS : 0 ≤ S := Sx_nonneg x
  set T : ℝ := 2 * Real.exp (2 * (6.39 + 2 * S)) with hTdef
  have hT : 0 < T := by positivity
  have hmLow : mLow x T = 1 := by
    unfold mLow
    rw [hTdef, mul_div_cancel_left₀ _ (two_ne_zero), Real.log_exp]
    ring
  set C : ℝ := (2 * Real.sqrt p + 1) ^ 2 with hCdef
  have hC : 0 < C := by positivity
  set s : ℝ := 6.39 + 2 * S with hsdef
  have hs : 0 < s := by positivity
  set a : ℝ := min (min 1 (L / 4)) (Real.pi / (4 * s * T * C)) with hadef
  have ha : 0 < a := lt_min (lt_min one_pos (by positivity)) (by positivity)
  have ha1 : a ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have haL : 4 * a ≤ L := by
    have : a ≤ L / 4 := (min_le_left _ _).trans (min_le_right _ _)
    linarith
  have hasmall : a ≤ Real.pi / (4 * s * T * C) := min_le_right _ _
  obtain ⟨g, hg0, hgM, hgpos⟩ := exists_narrow_photonFree ha
  have hsupp : ∀ w, a < |w| → g w = 0 := fun w hw => hg0.support w (by rw [Real.log_exp]; linarith)
  have hgx : IsWindow x g := isWindow_mono' (Real.exp_pos _) (Real.exp_le_exp.mpr (by linarith)) hg0
  have hhx : IsWindow x (heckeW p g) := by
    refine isWindow_heckeW p hg0 ?_
    rw [Real.log_exp, hxdef, Real.log_exp]; linarith
  have hux : IsWindow x (heckeW p g - g) := RH.Companion.isWindow_sub hhx hgx
  have huM : poleMoment (heckeW p g - g) = 0 := by
    rw [RH.Companion.poleMoment_sub hhx hgx, poleMoment_heckeW p hp.pos hgx, hgM]; ring
  refine ⟨x, g, hx1, hgx, hgM, hhx, ne_of_gt ?_⟩
  set u := heckeW p g - g with hudef
  -- the three estimates
  have hE := weilForm_ge_energy hux huM hT
  have hP := RH.Thesis.Base.plancherel_window hux
  rw [energy_split hux hT] at hP
  have hLen := Len_le hux hT
  have hAbs := integral_abs_defect_le hgx p
  have hCSg := sq_integral_abs_le ha hg0.smooth.continuous hsupp
  have hmass := integral_sq_le_defect haL ha hsupp (integrable_sq_of_window hux)
  have hLen0 : 0 ≤ Len T u := setIntegral_nonneg measurableSet_Ioc fun τ _ => sq_nonneg _
  have hAbs0 : 0 ≤ ∫ w, |u w| := integral_nonneg fun w => abs_nonneg _
  have hg10 : 0 ≤ ∫ w, |g w| := integral_nonneg fun w => abs_nonneg _
  -- Len ≤ T C 2a ∫u²
  have hLen2 : Len T u ≤ T * C * (2 * a) * ∫ w, u w ^ 2 := by
    have h1 : (∫ w, |u w|) ^ 2 ≤ C * (∫ w, |g w|) ^ 2 := by
      rw [hCdef, ← mul_pow]
      exact pow_le_pow_left₀ hAbs0 hAbs 2
    calc Len T u ≤ T * (∫ w, |u w|) ^ 2 := hLen
      _ ≤ T * (C * (2 * a * ∫ w, g w ^ 2)) := by
          apply mul_le_mul_of_nonneg_left _ hT.le
          exact h1.trans (mul_le_mul_of_nonneg_left hCSg hC.le)
      _ ≤ T * C * (2 * a) * ∫ w, u w ^ 2 := by
          have : 0 ≤ T * C * (2 * a) := by positivity
          nlinarith
  have hkey : T * C * (2 * a) * s ≤ Real.pi / 2 := by
    have h := mul_le_mul_of_nonneg_left hasmall (show 0 ≤ T * C * 2 * s by positivity)
    have hne : 4 * s * T * C ≠ 0 := by positivity
    calc T * C * (2 * a) * s = T * C * 2 * s * a := by ring
      _ ≤ T * C * 2 * s * (Real.pi / (4 * s * T * C)) := h
      _ = Real.pi / 2 := by field_simp; ring
  have hkappa : kappa x = s - 1 := by unfold kappa; rw [hsdef]; ring
  have hpi : 0 < Real.pi := Real.pi_pos
  have hU2 : 0 < ∫ w, u w ^ 2 := lt_of_lt_of_le hgpos hmass
  -- W(u) ≥ (1/π)(π U2 − s Len) ≥ U2 / 2
  rw [hmLow, hkappa] at hE
  have hUen : Uen T u = Real.pi * (∫ w, u w ^ 2) - Len T u := by linarith
  rw [hUen] at hE
  have hsLen : s * Len T u ≤ Real.pi / 2 * ∫ w, u w ^ 2 := by
    calc s * Len T u ≤ s * (T * C * (2 * a) * ∫ w, u w ^ 2) := mul_le_mul_of_nonneg_left hLen2 hs.le
      _ = (T * C * (2 * a) * s) * ∫ w, u w ^ 2 := by ring
      _ ≤ Real.pi / 2 * ∫ w, u w ^ 2 := mul_le_mul_of_nonneg_right hkey hU2.le
  have hlow : (1 / 2) * ∫ w, u w ^ 2 ≤ weilForm x u := by
    refine le_trans ?_ hE
    have : (1 / Real.pi) * (1 * (Real.pi * (∫ w, u w ^ 2) - Len T u) - (s - 1) * Len T u)
        = (∫ w, u w ^ 2) - (1 / Real.pi) * (s * Len T u) := by
      field_simp; ring
    rw [this]
    have : (1 / Real.pi) * (s * Len T u) ≤ (1 / 2) * ∫ w, u w ^ 2 := by
      rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hpi]
      nlinarith
    linarith
  linarith

/-- **The window realisation tower does not exist**: `windowRealisation_tower_statement`, the open input of the natural
Hodge route, is false.
Proof path: the natural Hodge route; it closes that route as stated. -/
theorem windowRealisation_tower_false : ¬ windowRealisation_tower_statement :=
  not_windowRealisation_tower frickeVisible

end RH.RealisationNoGo
