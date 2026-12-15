-- MOVED from intake/raw/plans_2026-11-21/widen_ricci/ZeroScaling.lean@b75b7a677 (whole file, raw).
import Vendor.Whole.Nov21.WidenRicci.WidenRicci
import Vendor.Whole.Nov05.EFBridge
import Definitions.Def_RH_Thesis_Hadamard

/-!
# ZeroScaling: the flow moves every zero about the middle `½`

Tom, 2026-11-21: "but alwasy moves towards time... even antimatter moves towards time the nut is just flipped", "compress
that time spial down the frieke involution, the swap the middle is 1/2", "the orbits get schurnk the the pole is just left",
"yes" (join the off-line pair's term to the Ricci flow).

The record's explicit formula on windows (`RH.EFBridge.weilForm_eq_onLine_add_offLine`, `offLineSum_eq`) writes the level-`x`
form of a window as the zero side: `Σ_{on-line} m_ρ ĝ(γ)² + Σ_{off-line} m_ρ (A_g(ρ)² − B_g(ρ)²)`, with
`A = ∫ g cosh(δt) cos(γt)`, `B = ∫ g sinh(δt) sin(γt)`, `δ = Re ρ − ½`.

* **The move.** `scaleAbout λ ρ = ½ + λ(ρ − ½)`: the dilation of the zero `ρ` about the middle. `scaleAbout_re_sub`,
  `scaleAbout_im`: `δ ↦ λδ`, `γ ↦ λγ`. `scaleAbout_re_eq_half_iff`: on-line zeros stay on the line and off-line zeros stay off.
  `scaleAbout_swap`: it commutes with the swap `ρ ↦ 1 − ρ`, whose fixed line is the middle. `scaleAbout_mul`: moves compose,
  so the path's moves multiply to `log N / log 3` (`prod_stepDilation`). `scaleAbout_zero`: compressed all the way, every zero
  is at `½`, the orbits shrunk. `scaleAbout_one`: the pole `1` moves to `½ + λ/2`.
* **The transforms.** `cosTransform_dilate`, `coshPart_dilate`, `sinhPart_dilate`: for the dilated window `h(·/λ)`, the
  transforms at `ρ` are `λ` times those of `h` at the moved zero `scaleAbout λ ρ`.
* **The zero side.** `isWindow_dilate`: `h(·/λ)` is a window at level `x^λ`. `weilForm_dilate_zeros`: the level-`x^λ` form of
  `h(·/λ)` is `λ²` times the zero side of `h` with every zero moved to `scaleAbout λ ρ`: on-line zeros at heights `λγ`, each
  off-line pair pushed out to `½ ± λδ` in both partners (the mirror moves with it, the sign of `δ` flipped).
  `weilForm_succ_eq_moved`: at `λ = λ_n`, the level-`(n+1)` form of a level-`(n+1)` window `g` is `λ_n²` times the zero side
  of the level-`n` window `g(λ_n ·)` with the zeros moved by `λ_n`.

The widening step therefore asks whether the zero side of a level-`n` window stays nonnegative when every zero is moved
outward from the middle by `λ_n > 1`. On-line zeros only speed up; each off-line pair is pushed out in both partners. OPEN,
the live path's input.
-/

set_option autoImplicit false

noncomputable section

namespace RH.WidenRicci

open RH.Thesis RH.Thesis.Xi MeasureTheory

/-- The dilation of a zero about the middle: `½ + λ(ρ − ½)`. -/
def scaleAbout (lam : ℝ) (ρ : ℂ) : ℂ := 1 / 2 + (lam : ℂ) * (ρ - 1 / 2)

theorem scaleAbout_re_sub (lam : ℝ) (ρ : ℂ) : (scaleAbout lam ρ).re - 1 / 2 = lam * (ρ.re - 1 / 2) := by
  simp [scaleAbout]

theorem scaleAbout_im (lam : ℝ) (ρ : ℂ) : (scaleAbout lam ρ).im = lam * ρ.im := by
  simp [scaleAbout]

/-- **On-line zeros stay on the line, off-line zeros stay off.** -/
theorem scaleAbout_re_eq_half_iff {lam : ℝ} (hl : lam ≠ 0) (ρ : ℂ) :
    (scaleAbout lam ρ).re = 1 / 2 ↔ ρ.re = 1 / 2 := by
  have h := scaleAbout_re_sub lam ρ
  constructor
  · intro e
    have : lam * (ρ.re - 1 / 2) = 0 := by linarith
    rcases mul_eq_zero.1 this with h0 | h0
    · exact absurd h0 hl
    · linarith
  · intro e; rw [e] at h; simp at h; linarith

/-- **The move commutes with the swap** `ρ ↦ 1 − ρ`. -/
theorem scaleAbout_swap (lam : ℝ) (ρ : ℂ) : scaleAbout lam (1 - ρ) = 1 - scaleAbout lam ρ := by
  unfold scaleAbout; ring

/-- **Moves compose.** -/
theorem scaleAbout_mul (a b : ℝ) (ρ : ℂ) : scaleAbout a (scaleAbout b ρ) = scaleAbout (a * b) ρ := by
  unfold scaleAbout; push_cast; ring

/-- **Compressed all the way, every zero is at the middle.** -/
theorem scaleAbout_zero (ρ : ℂ) : scaleAbout 0 ρ = 1 / 2 := by
  simp [scaleAbout]

/-- **The pole moves to `½ + λ/2`.** -/
theorem scaleAbout_one (lam : ℝ) : scaleAbout lam 1 = 1 / 2 + (lam : ℂ) / 2 := by
  unfold scaleAbout; ring

/-- **The cosine transform of the dilated window.** -/
theorem cosTransform_dilate {lam : ℝ} (hl : 0 < lam) (g : ℝ → ℝ) (τ : ℝ) :
    cosTransform (fun w => g (w / lam)) τ = lam * cosTransform g (lam * τ) := by
  unfold cosTransform
  have key : (fun w => g (w / lam) * Real.cos (τ * w)) =
      fun w => (fun u => g u * Real.cos (lam * τ * u)) (w / lam) := by
    funext w; congr 2; field_simp
  rw [key]
  have := MeasureTheory.Measure.integral_comp_div (fun u => g u * Real.cos (lam * τ * u)) lam
  rw [abs_of_pos hl, smul_eq_mul] at this
  exact this

/-- **The cosh part of the dilated window is the cosh part of the window at the moved zero.** -/
theorem coshPart_dilate {lam : ℝ} (hl : 0 < lam) (g : ℝ → ℝ) (ρ : ℂ) :
    RH.EFBridge.coshPart (fun w => g (w / lam)) ρ = lam * RH.EFBridge.coshPart g (scaleAbout lam ρ) := by
  unfold RH.EFBridge.coshPart
  rw [scaleAbout_re_sub, scaleAbout_im]
  have key : (fun t => g (t / lam) * (Real.cosh ((ρ.re - 1 / 2) * t) * Real.cos (ρ.im * t))) =
      fun t => (fun u => g u * (Real.cosh (lam * (ρ.re - 1 / 2) * u) * Real.cos (lam * ρ.im * u))) (t / lam) := by
    funext t; congr 3 <;> field_simp
  rw [key]
  have := MeasureTheory.Measure.integral_comp_div
    (fun u => g u * (Real.cosh (lam * (ρ.re - 1 / 2) * u) * Real.cos (lam * ρ.im * u))) lam
  rw [abs_of_pos hl, smul_eq_mul] at this
  exact this

/-- **The sinh part of the dilated window is the sinh part of the window at the moved zero.** -/
theorem sinhPart_dilate {lam : ℝ} (hl : 0 < lam) (g : ℝ → ℝ) (ρ : ℂ) :
    RH.EFBridge.sinhPart (fun w => g (w / lam)) ρ = lam * RH.EFBridge.sinhPart g (scaleAbout lam ρ) := by
  unfold RH.EFBridge.sinhPart
  rw [scaleAbout_re_sub, scaleAbout_im]
  have key : (fun t => g (t / lam) * (Real.sinh ((ρ.re - 1 / 2) * t) * Real.sin (ρ.im * t))) =
      fun t => (fun u => g u * (Real.sinh (lam * (ρ.re - 1 / 2) * u) * Real.sin (lam * ρ.im * u))) (t / lam) := by
    funext t; congr 3 <;> field_simp
  rw [key]
  have := MeasureTheory.Measure.integral_comp_div
    (fun u => g u * (Real.sinh (lam * (ρ.re - 1 / 2) * u) * Real.sin (lam * ρ.im * u))) lam
  rw [abs_of_pos hl, smul_eq_mul] at this
  exact this

/-- **The dilated window is a window at level `x^λ`.** -/
theorem isWindow_dilate {x lam : ℝ} (hx : 0 < x) (hl : 0 < lam) {h : ℝ → ℝ} (hh : IsWindow x h) :
    IsWindow (x ^ lam) (fun w => h (w / lam)) := by
  refine ⟨hh.smooth.comp (contDiff_id.div_const lam), fun w => ?_, fun w hw => ?_⟩
  · simp only [neg_div]; exact hh.even _
  · apply hh.support
    rw [Real.log_rpow hx] at hw
    rw [abs_div, abs_of_pos hl, lt_div_iff₀ hl]
    linarith

theorem swap3 (a l c : ℝ) : a * (l * c) ^ 2 = l ^ 2 * (a * c ^ 2) := by ring

theorem swap4 (d l A B : ℝ) : d * ((l * A) ^ 2 - (l * B) ^ 2) = l ^ 2 * (d * (A ^ 2 - B ^ 2)) := by ring

/-- **The flow moves every zero about the middle.** For `x > 1`, `λ > 0` and a level-`x` window `h`, the level-`x^λ` form
of `h(·/λ)` is `λ²` times the zero side of `h` with every zero `ρ` moved to `scaleAbout λ ρ`. -/
theorem weilForm_dilate_zeros {x lam : ℝ} (hx : 1 < x) (hl : 0 < lam) {h : ℝ → ℝ} (hh : IsWindow x h) :
    weilForm (x ^ lam) (fun w => h (w / lam)) =
      lam ^ 2 * ((∑' u : XiZeros, (if u.val.re = 1 / 2 then (xiDivisor u.val : ℝ) else 0) *
          cosTransform h (lam * u.val.im) ^ 2) +
        ∑' u : XiZeros, if u.val.re = 1 / 2 then 0 else (xiDivisor u.val : ℝ) *
          (RH.EFBridge.coshPart h (scaleAbout lam u.val) ^ 2 - RH.EFBridge.sinhPart h (scaleAbout lam u.val) ^ 2)) := by
  have hxl : 1 < x ^ lam := Real.one_lt_rpow hx hl
  have hw := isWindow_dilate (by linarith) hl hh
  have e := RH.EFBridge.weilForm_eq_onLine_add_offLine hxl hw
  rw [RH.EFBridge.offLineSum_eq hw] at e
  rw [e, mul_add, ← tsum_mul_left, ← tsum_mul_left]
  congr 1
  · refine tsum_congr fun u => ?_
    rw [cosTransform_dilate hl]; exact swap3 _ _ _
  · refine tsum_congr fun u => ?_
    split_ifs
    · ring
    · rw [coshPart_dilate hl, sinhPart_dilate hl]; exact swap4 _ _ _ _

theorem rpow_stepDilation {n : ℕ} (hn : 2 ≤ n) : (n : ℝ) ^ stepDilation n = (n : ℝ) + 1 := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hlog := log_pos_of_two_le hn
  rw [Real.rpow_def_of_pos hn0, stepDilation, mul_comm, div_mul_cancel₀ _ hlog.ne', Real.exp_log (by linarith)]

/-- **The widening step's form, with the zeros moved.** For `n ≥ 2` and a level-`(n+1)` window `g`, the level-`(n+1)` form
of `g` is `λ_n²` times the zero side of the level-`n` window `g(λ_n ·)` with every zero moved to `scaleAbout λ_n ρ`. -/
theorem weilForm_succ_eq_moved {n : ℕ} (hn : 2 ≤ n) {g : ℝ → ℝ} (hg : IsWindow ((n : ℝ) + 1) g) :
    weilForm ((n : ℝ) + 1) g =
      stepDilation n ^ 2 * ((∑' u : XiZeros, (if u.val.re = 1 / 2 then (xiDivisor u.val : ℝ) else 0) *
          cosTransform (fun w => g (stepDilation n * w)) (stepDilation n * u.val.im) ^ 2) +
        ∑' u : XiZeros, if u.val.re = 1 / 2 then 0 else (xiDivisor u.val : ℝ) *
          (RH.EFBridge.coshPart (fun w => g (stepDilation n * w)) (scaleAbout (stepDilation n) u.val) ^ 2 -
            RH.EFBridge.sinhPart (fun w => g (stepDilation n * w)) (scaleAbout (stepDilation n) u.val) ^ 2)) := by
  have hl := stepDilation_pos hn
  have hx : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have e := weilForm_dilate_zeros hx hl (isWindow_compress hn hg)
  rw [rpow_stepDilation hn] at e
  have hg' : (fun w => g (stepDilation n * (w / stepDilation n))) = g := by
    funext w; congr 1; field_simp
  rw [hg'] at e
  exact e

/-- **The edge term vanishes**: a level-`x` window's halves meet at one point at the full width `log x`, so
`A_g(log x) = 0`. -/
theorem autocorr_edge_eq_zero {x : ℝ} {g : ℝ → ℝ} (hg : IsWindow x g) : autocorr g (Real.log x) = 0 := by
  unfold autocorr
  apply MeasureTheory.integral_eq_zero_of_ae
  have hsub : {w | ¬ (g w * g (w + Real.log x) = (0 : ℝ → ℝ) w)} ⊆ {-(Real.log x / 2)} := by
    intro w hw
    simp only [Set.mem_setOf_eq, Pi.zero_apply] at hw
    have h1 : g w ≠ 0 := left_ne_zero_of_mul hw
    have h2 : g (w + Real.log x) ≠ 0 := right_ne_zero_of_mul hw
    have a1 : |w| ≤ Real.log x / 2 := by
      by_contra h; exact h1 (hg.support w (lt_of_not_ge h))
    have a2 : |w + Real.log x| ≤ Real.log x / 2 := by
      by_contra h; exact h2 (hg.support _ (lt_of_not_ge h))
    rw [abs_le] at a1 a2
    rw [Set.mem_singleton_iff]
    linarith [a1.1, a2.2]
  exact MeasureTheory.ae_iff.2 (measure_mono_null hsub (measure_singleton _))

/-- **The comb at `n + 1` is the comb at `n`** on a level-`(n+1)` window. -/
theorem primeComb_succ_eq {n : ℕ} {g : ℝ → ℝ} (hg : IsWindow ((n : ℝ) + 1) g) :
    primeComb ((n : ℝ) + 1) g = primeComb (n : ℝ) g := by
  unfold primeComb
  have e : ((n : ℝ) + 1) = ((n + 1 : ℕ) : ℝ) := by push_cast; ring
  rw [e, Nat.floor_natCast, Nat.floor_natCast, Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 1)]
  have h0 : autocorr g (Real.log ((n + 1 : ℕ) : ℝ)) = 0 := by
    rw [← e]; exact autocorr_edge_eq_zero hg
  rw [h0, mul_zero, add_zero]

theorem weilForm_succ_eq {n : ℕ} {g : ℝ → ℝ} (hg : IsWindow ((n : ℝ) + 1) g) :
    weilForm ((n : ℝ) + 1) g = weilForm (n : ℝ) g := by
  unfold weilForm; rw [primeComb_succ_eq hg]

/-- **The widening step's form, with the zeros moved.** For `n ≥ 2` and a level-`(n+1)` window `g`, the form the live path
asks about, `W_n(g)`, is `λ_n²` times the zero side of the level-`n` window `g(λ_n ·)` with every zero moved to
`scaleAbout λ_n ρ`. -/
theorem weilForm_eq_moved {n : ℕ} (hn : 2 ≤ n) {g : ℝ → ℝ} (hg : IsWindow ((n : ℝ) + 1) g) :
    weilForm (n : ℝ) g =
      stepDilation n ^ 2 * ((∑' u : XiZeros, (if u.val.re = 1 / 2 then (xiDivisor u.val : ℝ) else 0) *
          cosTransform (fun w => g (stepDilation n * w)) (stepDilation n * u.val.im) ^ 2) +
        ∑' u : XiZeros, if u.val.re = 1 / 2 then 0 else (xiDivisor u.val : ℝ) *
          (RH.EFBridge.coshPart (fun w => g (stepDilation n * w)) (scaleAbout (stepDilation n) u.val) ^ 2 -
            RH.EFBridge.sinhPart (fun w => g (stepDilation n * w)) (scaleAbout (stepDilation n) u.val) ^ 2)) :=
  (weilForm_succ_eq hg).symm.trans (weilForm_succ_eq_moved hn hg)

/-- **The live path's step on the zero side.** For `n ≥ 2` the widening step at level `n` holds exactly when, for every
level-`(n+1)` window `g` with zero pole moment, the zero side of `g(λ_n ·)` with every zero moved out from the middle by `λ_n`
is nonnegative. -/
theorem widen_iff_moved {n : ℕ} (hn : 2 ≤ n) :
    (∀ g : ℝ → ℝ, IsWindow ((n : ℝ) + 1) g → poleMoment g = 0 → 0 ≤ weilForm (n : ℝ) g) ↔
      ∀ g : ℝ → ℝ, IsWindow ((n : ℝ) + 1) g → poleMoment g = 0 →
        0 ≤ (∑' u : XiZeros, (if u.val.re = 1 / 2 then (xiDivisor u.val : ℝ) else 0) *
            cosTransform (fun w => g (stepDilation n * w)) (stepDilation n * u.val.im) ^ 2) +
          ∑' u : XiZeros, if u.val.re = 1 / 2 then 0 else (xiDivisor u.val : ℝ) *
            (RH.EFBridge.coshPart (fun w => g (stepDilation n * w)) (scaleAbout (stepDilation n) u.val) ^ 2 -
              RH.EFBridge.sinhPart (fun w => g (stepDilation n * w)) (scaleAbout (stepDilation n) u.val) ^ 2) := by
  have hl2 : 0 < stepDilation n ^ 2 := pow_pos (stepDilation_pos hn) 2
  refine forall_congr' fun g => forall_congr' fun hg => forall_congr' fun _ => ?_
  rw [weilForm_eq_moved hn hg]
  exact mul_nonneg_iff_of_pos_left hl2

end RH.WidenRicci

end

#print axioms RH.WidenRicci.scaleAbout_re_eq_half_iff
#print axioms RH.WidenRicci.scaleAbout_swap
#print axioms RH.WidenRicci.scaleAbout_mul
#print axioms RH.WidenRicci.coshPart_dilate
#print axioms RH.WidenRicci.sinhPart_dilate
#print axioms RH.WidenRicci.isWindow_dilate
#print axioms RH.WidenRicci.weilForm_dilate_zeros
#print axioms RH.WidenRicci.weilForm_succ_eq_moved
#print axioms RH.WidenRicci.autocorr_edge_eq_zero
#print axioms RH.WidenRicci.weilForm_succ_eq
#print axioms RH.WidenRicci.weilForm_eq_moved
#print axioms RH.WidenRicci.widen_iff_moved
