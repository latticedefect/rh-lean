/-
`FarGhost` from the kernel of `ξ` (`GhostHalf.lean`'s named input, discharged).

The sealed kernel-overlap files (`Vendor/Whole/Nov17/`, namespace `RH.Connections.NullWindow`) give: the kernel `Φ` of
`ξ` (`xiKernel`), whose transform is `ξ` (`kernelTransform`); its cut `Φ_X` (`xiCut X`), a window of level `e^{2(X+1)}`;
the whole-line form `weilBInf`; `weilBInf (xiCut X) h → 0` for every window `h` (`weilBInf_xiCut_tendsto_zero`);
convolution by a window moves across the form (`weilBInf_mol`); and the mollified cuts `ρ ⋆ Φ_X` are nearly null with an
explicit rate (`nearNull_mol_xiCut`).

Here, for one fixed bump `ρ` with positive pole moment and `g_X = ρ ⋆ Φ_X`:
* the pole moment of `g_X` tends to `M₀(ρ) · M₀(Φ)`, and `M₀(Φ) = ξ(0) ≠ 0`;
* `weilBInf g_X g_X → 0` (near-nullity against `g_X` itself, normalised in `L²`);
* `weilBInf g_X w → 0` for every window `w`.
So a multiple of `g_X`, at a high enough level, is a ghost for any given pole-free window: `farGhost`.
With `GhostHalf.lean`: Mathlib's `RiemannHypothesis` holds exactly when the pole-free Weil form has no negative plane at
any level (`riemannHypothesis_iff_noNegPlane`), with no hypothesis.
-/
import GhostHalf
import Vendor.Whole.Nov17.CutOverlap
import Theorems.Thm_RH_RungRoute_xi_zero_ne_zero

set_option linter.unusedSectionVars false

open MeasureTheory Set Filter Topology
open RH.Thesis RH.ConnectWeil RH.Connections.NullWindow
open scoped ArithmeticFunction

namespace RH.Door1

/-! ### Windows -/

/-- A window has compact support. Proof path: the Hodge-index route in count form; an integrability fact used for the
kernel's cuts. -/
theorem window_hasCompactSupport' {y : ℝ} {g : ℝ → ℝ} (hg : IsWindow y g) : HasCompactSupport g :=
  HasCompactSupport.intro (isCompact_Icc (a := -(Real.log y / 2)) (b := Real.log y / 2)) fun w hw => by
    apply hg.support
    by_contra hcon
    push Not at hcon
    exact hw (abs_le.mp hcon)

/-- A window is integrable. Proof path: the Hodge-index route in count form; used to move a mollifier across the
whole-line form. -/
theorem window_integrable' {y : ℝ} {g : ℝ → ℝ} (hg : IsWindow y g) : Integrable g :=
  hg.smooth.continuous.integrable_of_hasCompactSupport (window_hasCompactSupport' hg)

/-! ### Door 1's form and the whole-line form -/

/-- On two windows of level `x` the record's two polarised level forms agree. Proof path: the Hodge-index route in
count form; it joins Door 1's `Bq` to the whole-line form of the kernel files. -/
theorem weilBilin_eq_weilB {x : ℝ} {g h : ℝ → ℝ} (hg : IsWindow x g) (hh : IsWindow x h) :
    weilBilin x g h = weilB x g h := by
  unfold weilBilin weilB archBilin primeBilin
  have hc : ∀ n : ℕ, crossAutocorr h g (Real.log (n : ℝ)) = crossAutocorr g h (Real.log (n : ℝ)) :=
    fun n => crossAutocorr_comm hh.even hg.even _
  simp only [hc]
  have hs : ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, Λ n / Real.sqrt (n : ℝ) *
        (crossAutocorr g h (Real.log (n : ℝ)) + crossAutocorr g h (Real.log (n : ℝ)))
      = 2 * ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, Λ n / Real.sqrt (n : ℝ) * crossAutocorr g h (Real.log (n : ℝ)) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun n _ => by ring
  rw [hs]

/-- On two windows of a level `Y > 1`, Door 1's pole-free bilinear form is the whole-line form minus the pole term.
Proof path: the Hodge-index route in count form; it turns limits of the whole-line form into statements about `Bq`. -/
theorem Bq_eq_weilBInf {Y : ℝ} (hY : 1 < Y) {g h : ℝ → ℝ} (hg : IsWindow Y g) (hh : IsWindow Y h) :
    Bq Y g h = weilBInf g h - 2 * poleMoment g * poleMoment h := by
  rw [weilBInf_eq_weilB hY le_rfl hg.support hh.support, ← weilBilin_eq_weilB hg hh]
  unfold weilBilin Bq
  ring

/-! ### A bump with positive pole moment; the kernel's pole moment -/

/-- There is a window of a level `≥ 1` with positive pole moment. Proof path: the Hodge-index route in count form; the
mollifier of the kernel's cuts. -/
theorem exists_window_poleMoment_pos :
    ∃ (yρ : ℝ) (ρ : ℝ → ℝ), 1 ≤ yρ ∧ IsWindow yρ ρ ∧ 0 < poleMoment ρ := by
  obtain ⟨φ, hφ⟩ : ∃ φ : ContDiffBump (0 : ℝ), φ.rOut = 2 := ⟨⟨1, 2, zero_lt_one, one_lt_two⟩, rfl⟩
  have hw : IsWindow (Real.exp (2 * φ.rOut)) (φ.normed volume) := isWindow_normed φ
  refine ⟨_, _, ?_, hw, ?_⟩
  · exact Real.one_le_exp (by rw [hφ]; norm_num)
  · have hint := int_pole hw
    have h1 : ∫ v, φ.normed volume v * Real.exp (-1) ≤ ∫ v, φ.normed volume v * Real.exp (-v / 2) := by
      refine integral_mono (φ.integrable_normed.mul_const _) hint fun v => ?_
      by_cases hv : v ∈ Function.support (φ.normed volume)
      · rw [φ.support_normed_eq, hφ, Metric.mem_ball, Real.dist_eq, sub_zero] at hv
        have hv' := abs_lt.mp hv
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (φ.nonneg_normed v)
      · have h0 : φ.normed volume v = 0 := by simpa [Function.mem_support] using hv
        simp [h0]
    rw [integral_mul_const, φ.integral_normed] at h1
    have := Real.exp_pos (-1)
    unfold poleMoment
    linarith

/-- The pole moment of the kernel of `ξ` is not zero: it is `ξ(0)`. Proof path: the Hodge-index route in count form;
it keeps the ghost's pole moment away from zero. -/
theorem poleMoment_xiKernel_ne_zero : poleMoment xiKernel ≠ 0 := by
  intro h0
  have hk := kernelTransform (-1 / 2 : ℂ)
  have hpt : ∀ u : ℝ, (xiKernel u : ℂ) * Complex.exp ((-1 / 2 : ℂ) * (u : ℂ))
      = ((xiKernel u * Real.exp (-u / 2) : ℝ) : ℂ) := by
    intro u
    push_cast
    congr 2
    ring
  simp_rw [hpt] at hk
  rw [integral_complex_ofReal] at hk
  have hk' : ((poleMoment xiKernel : ℝ) : ℂ) = RH.Thesis.Xi.xi (1 / 2 + (-1 / 2 : ℂ)) := hk
  rw [h0] at hk'
  have hz : (1 / 2 + (-1 / 2 : ℂ)) = 0 := by norm_num
  rw [hz] at hk'
  exact RH.RungRoute.xi_zero_ne_zero (by rw [← hk']; simp)

/-! ### The square of a window -/

/-- The square of a window is integrable. Proof path: the Hodge-index route in count form; the `L²` size of a
mollified cut. -/
theorem window_sq_integrable {y : ℝ} {g : ℝ → ℝ} (hg : IsWindow y g) : Integrable fun w => g w ^ 2 :=
  (hg.smooth.continuous.pow 2).integrable_of_hasCompactSupport
    (HasCompactSupport.intro (isCompact_Icc (a := -(Real.log y / 2)) (b := Real.log y / 2)) fun w hw => by
      have h0 : g w = 0 := hg.support w (by
        by_contra hcon
        push Not at hcon
        exact hw (abs_le.mp hcon))
      simp [h0])

/-- A window with nonzero pole moment has positive `L²` norm. Proof path: the Hodge-index route in count form; it
lets a mollified cut be normalised in `L²`. -/
theorem integral_sq_pos_of_poleMoment_ne_zero {y : ℝ} {g : ℝ → ℝ} (hg : IsWindow y g)
    (hM : poleMoment g ≠ 0) : 0 < ∫ w, g w ^ 2 := by
  have hnn : 0 ≤ ∫ w, g w ^ 2 := integral_nonneg fun w => sq_nonneg _
  rcases hnn.lt_or_eq with h | h
  · exact h
  · exfalso
    have h0 : (fun w => g w ^ 2) =ᵐ[volume] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun w => sq_nonneg (g w)) (window_sq_integrable hg)).mp h.symm
    apply hM
    unfold poleMoment
    have h1 : (fun w => g w * Real.exp (-w / 2)) =ᵐ[volume] 0 := by
      filter_upwards [h0] with w hw
      have hg0 : g w = 0 := by simpa using hw
      simp [hg0]
    rw [integral_congr_ae h1]
    simp

/-- A window of level `y ≥ 1` bounded by `B` has `∫ g² ≤ B² log y`. Proof path: the Hodge-index route in count form;
the growth of the `L²` norm of the mollified cuts. -/
theorem integral_sq_le_of_bound {y : ℝ} (hy : 1 ≤ y) {g : ℝ → ℝ} (hg : IsWindow y g) {B : ℝ}
    (hB : ∀ w, |g w| ≤ B) : ∫ w, g w ^ 2 ≤ B ^ 2 * Real.log y := by
  have ha : 0 ≤ Real.log y / 2 := by have := Real.log_nonneg hy; linarith
  have hle : ∀ w, g w ^ 2 ≤
      Set.indicator (Icc (-(Real.log y / 2)) (Real.log y / 2)) (fun _ => B ^ 2) w := by
    intro w
    by_cases hw : w ∈ Icc (-(Real.log y / 2)) (Real.log y / 2)
    · rw [Set.indicator_of_mem hw]
      have := abs_le.mp (hB w)
      exact sq_le_sq' (by linarith) (by linarith)
    · rw [Set.indicator_of_notMem hw]
      have h0 : g w = 0 := hg.support w (by
        by_contra hcon
        push Not at hcon
        exact hw (abs_le.mp hcon))
      simp [h0]
  have hind : Integrable
      (Set.indicator (Icc (-(Real.log y / 2)) (Real.log y / 2)) (fun _ : ℝ => B ^ 2)) :=
    (integrableOn_const (hs := measure_Icc_lt_top.ne)).integrable_indicator measurableSet_Icc
  calc ∫ w, g w ^ 2
      ≤ ∫ w, Set.indicator (Icc (-(Real.log y / 2)) (Real.log y / 2)) (fun _ => B ^ 2) w :=
        integral_mono (window_sq_integrable hg) hind hle
    _ = B ^ 2 * Real.log y := by
        rw [integral_indicator_const _ measurableSet_Icc, Measure.real, Real.volume_Icc,
          ENNReal.toReal_ofReal (by linarith), smul_eq_mul]
        ring

/-! ### Near-nullity against the window itself -/

/-- A window of level `Y > 1` that is null up to `ε` against unit `L²` functions of its own level has
`|weilBInf g g| ≤ ε · (∫ g²)^{1/2}`. Proof path: the Hodge-index route in count form; it turns the sealed near-nullity of
the mollified cuts into the vanishing of their own form. -/
theorem abs_weilBInf_self_le_of_nearNull {Y : ℝ} (hY : 1 < Y) {g : ℝ → ℝ} (hg : IsWindow Y g) {ε : ℝ}
    (hnn : NearNull Y ε g) (hpos : 0 < ∫ w, g w ^ 2) :
    |weilBInf g g| ≤ ε * Real.sqrt (∫ w, g w ^ 2) := by
  obtain ⟨I, hI⟩ : ∃ I : ℝ, I = ∫ w, g w ^ 2 := ⟨_, rfl⟩
  rw [← hI] at hpos ⊢
  have hsqrt : 0 < Real.sqrt I := Real.sqrt_pos.mpr hpos
  obtain ⟨s, hs1⟩ : ∃ s : ℝ, s * Real.sqrt I = 1 := ⟨(Real.sqrt I)⁻¹, inv_mul_cancel₀ hsqrt.ne'⟩
  have hsI : s ^ 2 * I = 1 := by
    have h2 : Real.sqrt I ^ 2 = I := Real.sq_sqrt hpos.le
    calc s ^ 2 * I = (s * Real.sqrt I) ^ 2 := by rw [mul_pow, h2]
      _ = 1 := by rw [hs1]; norm_num
  have hθw : IsWindow Y (fun w => s * g w + 0 * g w) := isWindow_lin2 hg hg s 0
  have hθint : ∫ w, (s * g w + 0 * g w) ^ 2 = 1 := by
    have hfun : (fun w => (s * g w + 0 * g w) ^ 2) = fun w => s ^ 2 * g w ^ 2 := by funext w; ring
    rw [hfun, integral_const_mul, ← hI, hsI]
  have hθL : MemLp (fun w => s * g w + 0 * g w) 2 volume :=
    hθw.smooth.continuous.memLp_of_hasCompactSupport (window_hasCompactSupport' hθw)
  have h1 := hnn _ hθL hθw.even hθw.support hθint
  have hval : weilBInf g (fun w => s * g w + 0 * g w) = s * weilBInf g g := by
    have hB := Bq_eq_weilBInf hY hθw hg
    have hB' := Bq_eq_weilBInf hY hg hg
    have hlin := Bq_lin_left Y hg hg hg s 0
    have hM : poleMoment (fun w => s * g w + 0 * g w) = s * poleMoment g := by
      unfold poleMoment
      have hfun : (fun w => (s * g w + 0 * g w) * Real.exp (-w / 2))
          = fun w => s * (g w * Real.exp (-w / 2)) := by funext w; ring
      rw [hfun, integral_const_mul]
    rw [hM] at hB
    rw [weilBInf_comm g (fun w => s * g w + 0 * g w)]
    linear_combination (-1 : ℝ) * hB + hlin + s * hB'
  rw [hval] at h1
  have hW : weilBInf g g = Real.sqrt I * (s * weilBInf g g) := by
    rw [← mul_assoc, mul_comm (Real.sqrt I) s, hs1, one_mul]
  rw [hW, abs_mul, abs_of_pos hsqrt, mul_comm]
  exact mul_le_mul_of_nonneg_right h1 hsqrt.le

/-! ### The mollified cuts of the kernel -/

section Cuts

variable {yρ : ℝ} {ρ : ℝ → ℝ}

/-- The mollified cut `ρ ⋆ Φ_X` is a window of level `yρ · e^{2(X+1)}`. Proof path: the Hodge-index route in count
form; the ghost is a multiple of this window. -/
theorem isWindow_molCut (hyρ : 1 ≤ yρ) (hρ : IsWindow yρ ρ) {X : ℝ} (hX : 0 ≤ X) :
    IsWindow (yρ * Real.exp (2 * (X + 1))) (mol ρ (xiCut X)) := by
  have hc := xiCut_isWindow hX
  exact isWindow_mol (by linarith) (Real.exp_pos _) hρ hc.even hc.support
    (xiCut_integrable X).locallyIntegrable

/-- The pole moment of the mollified cut is the product of the pole moments. -/
theorem poleMoment_molCut (hρ : IsWindow yρ ρ) {X : ℝ} (hX : 0 ≤ X) :
    poleMoment (mol ρ (xiCut X)) = poleMoment ρ * poleMoment (xiCut X) :=
  poleMoment_mol ρ (xiCut X) (int_pole hρ) (int_pole (xiCut_isWindow hX))

/-- The pole moments of the mollified cuts tend to `M₀(ρ) · M₀(Φ)`. Proof path: the Hodge-index route in count form;
the ghost keeps a pole moment away from zero. -/
theorem poleMoment_molCut_tendsto (hρ : IsWindow yρ ρ) :
    Tendsto (fun X : ℝ => poleMoment (mol ρ (xiCut X))) atTop
      (𝓝 (poleMoment ρ * poleMoment xiKernel)) := by
  have h := poleMoment_xiCut_tendsto.const_mul (poleMoment ρ)
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with X hX
  exact (poleMoment_molCut hρ hX).symm

/-- The whole-line form of the mollified cuts against a fixed window tends to 0. Proof path: the Hodge-index route in
count form; the ghost is nearly orthogonal to any given window. -/
theorem weilBInf_molCut_tendsto_zero (hyρ : 1 ≤ yρ) (hρ : IsWindow yρ ρ) {x : ℝ} (hx : 1 < x)
    {w : ℝ → ℝ} (hw : IsWindow x w) :
    Tendsto (fun X : ℝ => weilBInf (mol ρ (xiCut X)) w) atTop (𝓝 0) := by
  have hmw : IsWindow (yρ * x) (mol ρ w) :=
    isWindow_mol (by linarith) (by linarith) hρ hw.even hw.support (window_integrable' hw).locallyIntegrable
  have hlev : 1 < yρ * x := lt_of_lt_of_le hx (le_mul_of_one_le_left (by linarith) hyρ)
  have h := weilBInf_xiCut_tendsto_zero hlev hmw
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with X hX
  exact (weilBInf_mol hρ (xiCut_isWindow hX) (window_integrable' hw) hw.support).symm

/-- The whole-line form of the mollified cuts on themselves tends to 0. Proof path: the Hodge-index route in count
form; with the pole moment it makes the pole-free form of the ghost negative. -/
theorem weilBInf_molCut_self_tendsto_zero (hyρ : 1 ≤ yρ) (hρ : IsWindow yρ ρ)
    (hm : poleMoment ρ * poleMoment xiKernel ≠ 0) :
    Tendsto (fun X : ℝ => weilBInf (mol ρ (xiCut X)) (mol ρ (xiCut X))) atTop (𝓝 0) := by
  obtain ⟨C, hC0, hC⟩ := nearNull_mol_xiCut hyρ hρ
  obtain ⟨R, hR⟩ := window_bounded hρ
  have hR0 : 0 ≤ R := (abs_nonneg _).trans (hR 0)
  have hM0 : 0 ≤ ∫ u, |xiKernel u| := integral_nonneg fun _ => abs_nonneg _
  have hL : 0 ≤ Real.log yρ := Real.log_nonneg hyρ
  have hpm : ∀ᶠ X in atTop, poleMoment (mol ρ (xiCut X)) ≠ 0 :=
    (poleMoment_molCut_tendsto hρ).eventually_ne hm
  have hbound : ∀ᶠ X in atTop, ‖weilBInf (mol ρ (xiCut X)) (mol ρ (xiCut X))‖ ≤
      (C * (R * ∫ u, |xiKernel u|) / 2 * Real.exp (3 * Real.log yρ / 2 + 3)) *
        ((2 * X + (Real.log yρ + 3)) ^ 2 * Real.exp (-X)) := by
    filter_upwards [hpm, eventually_ge_atTop (0 : ℝ)] with X hne hX
    have hg := isWindow_molCut hyρ hρ hX
    have hexp1 : 1 < Real.exp (2 * (X + 1)) := Real.one_lt_exp_iff.mpr (by linarith)
    have hY : 1 < yρ * Real.exp (2 * (X + 1)) :=
      lt_of_lt_of_le hexp1 (le_mul_of_one_le_left (Real.exp_pos _).le hyρ)
    have hT : Real.log (yρ * Real.exp (2 * (X + 1))) = Real.log yρ + 2 * (X + 1) := by
      rw [Real.log_mul (by linarith) (Real.exp_pos _).ne', Real.log_exp]
    have hnn := hC (yρ * Real.exp (2 * (X + 1))) X hY hX
    have hpos := integral_sq_pos_of_poleMoment_ne_zero hg hne
    have h1 := abs_weilBInf_self_le_of_nearNull hY hg hnn hpos
    have hsup : ∀ w, |mol ρ (xiCut X) w| ≤ R * ∫ u, |xiKernel u| := fun w =>
      (abs_mol_le hR (xiCut_integrable X) w).trans
        (mul_le_mul_of_nonneg_left
          (integral_mono (xiCut_integrable X).abs xiKernel_integrable.abs (abs_xiCut_le X)) hR0)
    have hI := integral_sq_le_of_bound hY.le hg hsup
    rw [hT] at hI h1
    have hB0 : 0 ≤ R * ∫ u, |xiKernel u| := mul_nonneg hR0 hM0
    have hT0 : 0 ≤ Real.log yρ + 2 * (X + 1) := by linarith
    have hsqrt : Real.sqrt (∫ w, mol ρ (xiCut X) w ^ 2) ≤
        (R * ∫ u, |xiKernel u|) * (Real.log yρ + 2 * (X + 1) + 1) := by
      rw [Real.sqrt_le_iff]
      refine ⟨mul_nonneg hB0 (by linarith), hI.trans ?_⟩
      have : Real.log yρ + 2 * (X + 1) ≤ (Real.log yρ + 2 * (X + 1) + 1) ^ 2 := by nlinarith
      calc (R * ∫ u, |xiKernel u|) ^ 2 * (Real.log yρ + 2 * (X + 1))
          ≤ (R * ∫ u, |xiKernel u|) ^ 2 * (Real.log yρ + 2 * (X + 1) + 1) ^ 2 :=
            mul_le_mul_of_nonneg_left this (sq_nonneg _)
        _ = ((R * ∫ u, |xiKernel u|) * (Real.log yρ + 2 * (X + 1) + 1)) ^ 2 := by ring
    have hexp : Real.exp (3 * ((Real.log yρ + 2 * (X + 1)) / 2) - 4 * X)
        = Real.exp (3 * Real.log yρ / 2 + 3) * Real.exp (-X) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [hexp] at h1
    have hε0 : 0 ≤ C * ((Real.log yρ + 2 * (X + 1)) / 2 + 1 / 2) *
        (Real.exp (3 * Real.log yρ / 2 + 3) * Real.exp (-X)) :=
      mul_nonneg (mul_nonneg hC0 (by linarith)) (mul_pos (Real.exp_pos _) (Real.exp_pos _)).le
    rw [Real.norm_eq_abs]
    calc |weilBInf (mol ρ (xiCut X)) (mol ρ (xiCut X))|
        ≤ C * ((Real.log yρ + 2 * (X + 1)) / 2 + 1 / 2) *
            (Real.exp (3 * Real.log yρ / 2 + 3) * Real.exp (-X)) *
            Real.sqrt (∫ w, mol ρ (xiCut X) w ^ 2) := h1
      _ ≤ C * ((Real.log yρ + 2 * (X + 1)) / 2 + 1 / 2) *
            (Real.exp (3 * Real.log yρ / 2 + 3) * Real.exp (-X)) *
            ((R * ∫ u, |xiKernel u|) * (Real.log yρ + 2 * (X + 1) + 1)) :=
          mul_le_mul_of_nonneg_left hsqrt hε0
      _ = (C * (R * ∫ u, |xiKernel u|) / 2 * Real.exp (3 * Real.log yρ / 2 + 3)) *
            ((2 * X + (Real.log yρ + 3)) ^ 2 * Real.exp (-X)) := by ring
  refine squeeze_zero_norm' hbound ?_
  have h2 := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2
  have h1 := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
  have h0 := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 0
  have hsum := (((h2.const_mul 4).add ((h1.const_mul (4 * (Real.log yρ + 3))).add
    (h0.const_mul ((Real.log yρ + 3) ^ 2)))).const_mul
      (C * (R * ∫ u, |xiKernel u|) / 2 * Real.exp (3 * Real.log yρ / 2 + 3)))
  simp only [mul_zero, add_zero] at hsum
  exact hsum.congr fun X => by ring

end Cuts

/-! ### The ghost -/

/-- **`FarGhost` holds.** For every pole-free window `w` of a level `x > 1` and every `ε > 0` there are a level
`y ≥ x` and a window `e` of level `y` with `Aq y e ≤ −1` and `|Bq y e w| < ε`: a multiple of a mollified cut of the
kernel of `ξ`. Proof path: the Hodge-index route in count form; it discharges the named input of the count door. -/
theorem farGhost : FarGhost := by
  obtain ⟨yρ, ρ, hyρ, hρ, hMρ⟩ := exists_window_poleMoment_pos
  obtain ⟨m₀, hm₀⟩ : ∃ m₀ : ℝ, m₀ = poleMoment ρ * poleMoment xiKernel := ⟨_, rfl⟩
  have hm : poleMoment ρ * poleMoment xiKernel ≠ 0 := mul_ne_zero hMρ.ne' poleMoment_xiKernel_ne_zero
  have hm0 : m₀ ≠ 0 := by rw [hm₀]; exact hm
  have habs : 0 < |m₀| := abs_pos.mpr hm0
  intro x hx w hw hMw ε hε
  have e1 : ∀ᶠ X in atTop, |poleMoment (mol ρ (xiCut X)) - m₀| < |m₀| / 4 := by
    have h := Metric.tendsto_nhds.mp (poleMoment_molCut_tendsto hρ) (|m₀| / 4) (by positivity)
    filter_upwards [h] with X hX
    rw [Real.dist_eq, ← hm₀] at hX
    exact hX
  have e2 : ∀ᶠ X in atTop, |weilBInf (mol ρ (xiCut X)) (mol ρ (xiCut X))| < m₀ ^ 2 / 2 := by
    have h := Metric.tendsto_nhds.mp (weilBInf_molCut_self_tendsto_zero hyρ hρ hm) (m₀ ^ 2 / 2) (by positivity)
    filter_upwards [h] with X hX
    rw [Real.dist_eq, sub_zero] at hX
    exact hX
  have e3 : ∀ᶠ X in atTop, |weilBInf (mol ρ (xiCut X)) w| < ε * |m₀| / 2 := by
    have h := Metric.tendsto_nhds.mp (weilBInf_molCut_tendsto_zero hyρ hρ hx hw) (ε * |m₀| / 2) (by positivity)
    filter_upwards [h] with X hX
    rw [Real.dist_eq, sub_zero] at hX
    exact hX
  have e5 : ∀ᶠ X in atTop, (0 : ℝ) ≤ X ∧ x ≤ yρ * Real.exp (2 * (X + 1)) := by
    filter_upwards [eventually_ge_atTop (0 : ℝ), eventually_ge_atTop (Real.log x)] with X h0 hlog
    refine ⟨h0, ?_⟩
    have h1 : x ≤ Real.exp (2 * (X + 1)) := by
      calc x = Real.exp (Real.log x) := (Real.exp_log (by linarith)).symm
        _ ≤ Real.exp (2 * (X + 1)) := Real.exp_le_exp.mpr (by linarith)
    exact h1.trans (le_mul_of_one_le_left (Real.exp_pos _).le hyρ)
  obtain ⟨X, h1, h2, h3, hX0, h5⟩ := (e1.and (e2.and (e3.and e5))).exists
  have hg := isWindow_molCut hyρ hρ hX0
  have hY : 1 < yρ * Real.exp (2 * (X + 1)) := lt_of_lt_of_le hx h5
  have hwY : IsWindow (yρ * Real.exp (2 * (X + 1))) w :=
    RH.EisChain.isWindow_mono (hy := hx) (hyx := h5) (hg := hw)
  have hA : Aq (yρ * Real.exp (2 * (X + 1))) (mol ρ (xiCut X))
      = weilBInf (mol ρ (xiCut X)) (mol ρ (xiCut X))
        - 2 * poleMoment (mol ρ (xiCut X)) * poleMoment (mol ρ (xiCut X)) := Bq_eq_weilBInf hY hg hg
  have hBw := Bq_eq_weilBInf hY hg hwY
  rw [hMw] at hBw
  generalize poleMoment (mol ρ (xiCut X)) = m at h1 hA hBw
  generalize weilBInf (mol ρ (xiCut X)) (mol ρ (xiCut X)) = W at h2 hA
  generalize weilBInf (mol ρ (xiCut X)) w = V at h3 hBw
  have hc2 : (2 / |m₀|) ^ 2 * m₀ ^ 2 = 4 := by
    rw [div_pow, sq_abs]
    field_simp
    norm_num
  refine ⟨yρ * Real.exp (2 * (X + 1)), h5, fun v => (2 / |m₀|) * mol ρ (xiCut X) v + 0 * mol ρ (xiCut X) v,
    isWindow_lin2 hg hg _ _, ?_, ?_⟩
  · rw [Aq_lin2 _ hg hg (2 / |m₀|) 0, hA]
    have hmabs : 3 / 4 * |m₀| ≤ |m| := by
      have := abs_sub_abs_le_abs_sub m₀ m
      rw [abs_sub_comm] at this
      linarith
    have hmsq : 9 / 16 * m₀ ^ 2 ≤ m * m := by
      have h9 : (3 / 4 * |m₀|) ^ 2 ≤ |m| ^ 2 := pow_le_pow_left₀ (by positivity) hmabs 2
      rw [sq_abs, mul_pow, sq_abs] at h9
      nlinarith
    have hWlt : W < m₀ ^ 2 / 2 := (abs_lt.mp h2).2
    have hin : W - 2 * m * m ≤ -(5 / 8) * m₀ ^ 2 := by nlinarith
    have hstep : (2 / |m₀|) ^ 2 * (W - 2 * m * m) ≤ (2 / |m₀|) ^ 2 * (-(5 / 8) * m₀ ^ 2) :=
      mul_le_mul_of_nonneg_left hin (sq_nonneg _)
    nlinarith
  · rw [Bq_lin_left _ hg hg hwY (2 / |m₀|) 0, hBw]
    have hval : 2 / |m₀| * (V - 2 * m * 0) + 0 * (V - 2 * m * 0) = 2 / |m₀| * V := by ring
    rw [hval, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 / |m₀|)]
    calc 2 / |m₀| * |V| < 2 / |m₀| * (ε * |m₀| / 2) :=
          mul_lt_mul_of_pos_left h3 (by positivity)
      _ = ε := by field_simp

/-! ### The count door, with no hypothesis left but the count -/

/-- If the pole-free Weil form has no negative plane at any level `y > 1`, Mathlib's `RiemannHypothesis` holds. Proof
path: the door of the Hodge-index route in count form; its one hypothesis is the count, at most one negative direction
at every level. -/
theorem riemannHypothesis_of_noNegPlane (hN : ∀ y : ℝ, 1 < y → NoNegPlane y y) :
    _root_.RiemannHypothesis :=
  riemannHypothesis_of_noNegPlane_of_farGhost farGhost hN

/-- Mathlib's `RiemannHypothesis` holds exactly when the pole-free Weil form has no negative plane at any level
`y > 1`. Proof path: the Hodge-index route in count form; it states the route's open input as the count. -/
theorem riemannHypothesis_iff_noNegPlane :
    _root_.RiemannHypothesis ↔ ∀ y : ℝ, 1 < y → NoNegPlane y y :=
  riemannHypothesis_iff_noNegPlane_of_farGhost farGhost

end RH.Door1

#print axioms RH.Door1.Bq_eq_weilBInf
#print axioms RH.Door1.poleMoment_xiKernel_ne_zero
#print axioms RH.Door1.exists_window_poleMoment_pos
#print axioms RH.Door1.abs_weilBInf_self_le_of_nearNull
#print axioms RH.Door1.weilBInf_molCut_self_tendsto_zero
#print axioms RH.Door1.farGhost
#print axioms RH.Door1.riemannHypothesis_of_noNegPlane
#print axioms RH.Door1.riemannHypothesis_iff_noNegPlane
