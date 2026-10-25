import RHClose.LambdaWeld
import RHClose.BudgetLeastStrip
import RiemannHypothesis.HurwitzZeros

/-!
# RHClose.StripZeros — the strip class is the zero strip; `WaveClose`'s two targets, exactly

* `abs_im_le_of_stripApprox` — **Hurwitz for strips**: a nonzero entire limit of real polynomials with roots in
  `|Im| ≤ Δ` has its zeros in `|Im| ≤ Δ` (the `Δ = 0` assembly `HurwitzZeros.im_eq_zero_of_limit`, generalized;
  core `zero_in_closedBall_eventually`).
* **`stripApprox_Xi_line_iff`** — `StripApprox Δ Xi_line ↔` every zero of `Xi_line` has `|Im| ≤ Δ` (`0 ≤ Δ`).
  The `→` is Hurwitz; the `←` is today's Laguerre–Pólya bridge on `H 0 = c·Xi_line`. The kernel's older
  `XiStripApprox.stripApprox_half_Xi_line` is the case `Δ = ½`.
* **`target2_iff`** — `WaveClose.stripApprox_lt_half`'s statement holds iff some `Δ < ½` bounds `|Re ρ − ½|` over
  every nontrivial zero: a uniform zero-free strip. `lambda_lt_eighth_of_target2`: it would give `Λ < ⅛`.
* **`target1_iff_rh`** — `WaveClose.waveAvg_realRooted_all`'s statement is RH. The `→` is
  `WaveDoor.rh_of_waveAvg_realRooted_all`; the `←` runs RH → `StripApprox 0 Xi_line` → de Bruijn's Theorem 3, with
  `waveAvg a Xi_line (0) = 2ξ(½ − a) ≠ 0` under RH.

These replace the [READ] arguments in `WaveClose.lean`'s comments with kernel theorems: Target 1 is RH itself, and
Target 2 is precisely a fixed-width zero-free strip. Neither `sorry` is filled.
Stands on `RiemannHypothesis/HurwitzZeros.lean`, `RHClose/HadamardStripGeneral.lean`, `RHClose/TransformGrowth.lean`,
`RHClose/LambdaWeld.lean`, `RHClose/WaveDoor.lean`, `RHClose/StripApproxAlgebra.lean`.
-/

namespace RHClose.StripZeros

open Complex Polynomial
open RHClose.WaveDoor RHClose.StripApproxAlgebra RHClose.DeBruijnNewman RHClose.DeBruijnStrip
open RHClose.TransformGrowth RHClose.HadamardStripGeneral RHClose.LambdaWeld
open RiemannHypothesis.LeeYangBridge RiemannHypothesis.HurwitzZeros

noncomputable section

/-- **Hurwitz for strips.** A nonzero entire limit of real polynomials with roots in `|Im| ≤ Δ` has
all its zeros in `|Im| ≤ Δ`. -/
theorem abs_im_le_of_stripApprox {Δ : ℝ} {f : ℂ → ℂ} (hf : Differentiable ℂ f) (hf0 : f ≠ 0)
    (h : StripApprox Δ f) {z₀ : ℂ} (hz₀ : f z₀ = 0) : |z₀.im| ≤ Δ := by
  obtain ⟨p, hroots, hconv⟩ := h
  obtain ⟨r₀, hr₀, hnz⟩ := isolatedZero_radius hf hf0 hz₀
  by_contra hgt
  push_neg at hgt
  set ε : ℝ := |z₀.im| - Δ with hεdef
  have hεpos : 0 < ε := by rw [hεdef]; linarith
  set r : ℝ := min (ε / 2) (r₀ / 2) with hrdef
  have hrpos : 0 < r := lt_min (half_pos hεpos) (half_pos hr₀)
  have hrr₀ : r < r₀ := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hr₀)
  have hrε : r < ε := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hεpos)
  have hev := zero_in_closedBall_eventually
    (f := fun k z => aeval z (p k)) (fun k => RHClose.BudgetLeastStrip.aeval_differentiable (p k))
    hf hconv hrpos hrr₀ hz₀ hnz
  obtain ⟨k, w, hw, hwz⟩ := hev.exists
  have hwΔ : |w.im| ≤ Δ := hroots k w hwz
  have hdist : |z₀.im| - |w.im| ≤ dist w z₀ := by
    rw [dist_comm, dist_eq_norm]
    calc |z₀.im| - |w.im| ≤ |z₀.im - w.im| := abs_sub_abs_le_abs_sub _ _
      _ = |(z₀ - w).im| := by rw [Complex.sub_im]
      _ ≤ ‖z₀ - w‖ := Complex.abs_im_le_norm _
  linarith

theorem Xi_line_ne_zero : Xi_line ≠ 0 := by
  intro h
  have := Xi_line_at_I_div_two
  rw [h] at this
  norm_num at this

/-- **The strip class of `Xi_line` is exactly its zero strip.** -/
theorem stripApprox_Xi_line_iff {Δ : ℝ} (hΔ : 0 ≤ Δ) :
    StripApprox Δ Xi_line ↔ ∀ z : ℂ, Xi_line z = 0 → |z.im| ≤ Δ := by
  refine ⟨fun h z hz => abs_im_le_of_stripApprox Xi_line_differentiable Xi_line_ne_zero h hz,
    fun h => ?_⟩
  obtain ⟨c, hc0, hc⟩ := H_zero_eq_real_mul_XiLine
  have hcC : (c : ℂ) ≠ 0 := by exact_mod_cast hc0
  have hH : ∀ z : ℂ, H 0 z = 0 → |z.im| ≤ Δ := by
    intro z hz
    rw [hc] at hz
    exact h z ((mul_eq_zero.mp hz).resolve_left hcC)
  have hsH : StripApprox Δ (H 0) :=
    stripApprox_of_zeros_in_strip (E := growthH 0) (fun s => H_conj 0 s) hΔ hH
  have hmul := stripApprox_mul (stripApprox_const Δ hΔ c⁻¹) hsH
  convert hmul using 1
  funext z
  rw [hc]
  push_cast
  field_simp

/-- **`WaveClose`'s Target 2 is exactly a uniform zero-free strip.** -/
theorem target2_iff :
    (∃ Δ : ℝ, 0 ≤ Δ ∧ Δ < 1 / 2 ∧ StripApprox Δ Xi_line) ↔
      ∃ Δ : ℝ, 0 ≤ Δ ∧ Δ < 1 / 2 ∧
        ∀ ρ : ℂ, RiemannHypothesis.IsNontrivialZero ρ → |ρ.re - 1 / 2| ≤ Δ := by
  have hdict : ∀ Δ : ℝ, (∀ z : ℂ, Xi_line z = 0 → |z.im| ≤ Δ) ↔
      ∀ ρ : ℂ, RiemannHypothesis.IsNontrivialZero ρ → |ρ.re - 1 / 2| ≤ Δ := by
    intro Δ
    constructor
    · intro h ρ hρ
      set z : ℂ := -I * (ρ - 1 / 2) with hz
      have hρz : (1 : ℂ) / 2 + z * I = ρ := by
        rw [hz]; ring_nf; rw [I_sq]; ring
      have hXi : Xi_line z = 0 := by
        unfold Xi_line; rw [hρz]; exact (RiemannHypothesis.Xi.xi_zero_iff ρ).mpr hρ
      have hb := h z hXi
      have him : z.im = -(ρ.re - 1 / 2) := by
        rw [hz]; simp
      rw [him, abs_neg] at hb
      exact hb
    · intro h z hz
      have hnt := (RiemannHypothesis.Xi.xi_zero_iff _).mp hz
      have hb := h _ hnt
      have hre : (1 / 2 + z * I).re - 1 / 2 = -z.im := by simp
      rw [hre, abs_neg] at hb
      exact hb
  constructor
  · rintro ⟨Δ, h0, hlt, hs⟩
    exact ⟨Δ, h0, hlt, (hdict Δ).mp ((stripApprox_Xi_line_iff h0).mp hs)⟩
  · rintro ⟨Δ, h0, hlt, hz⟩
    exact ⟨Δ, h0, hlt, (stripApprox_Xi_line_iff h0).mpr ((hdict Δ).mpr hz)⟩

/-- Target 2 moves the de Bruijn–Newman constant strictly below `⅛`. -/
theorem lambda_lt_eighth_of_target2 (h : ∃ Δ : ℝ, 0 ≤ Δ ∧ Δ < 1 / 2 ∧ StripApprox Δ Xi_line) :
    Lambda < 1 / 8 := by
  obtain ⟨Δ, h0, hlt, hz⟩ := target2_iff.mp h
  have hΛ := lambda_le_of_zeros_near_line h0 hz
  have : Δ ^ 2 < (1 / 2) ^ 2 := by nlinarith
  linarith

/-- `Xi_line` is even (the functional equation `ξ(1 − s) = ξ(s)` at `s = ½ + tI`). -/
theorem Xi_line_neg (t : ℂ) : Xi_line (-t) = Xi_line t := by
  show RiemannHypothesis.Xi.xi (1 / 2 + (-t) * I) = RiemannHypothesis.Xi.xi (1 / 2 + t * I)
  have heq : (1 : ℂ) / 2 + (-t) * I = 1 - (1 / 2 + t * I) := by ring
  rw [heq]
  unfold RiemannHypothesis.Xi.xi
  rw [completedRiemannZeta₀_one_sub]
  ring

/-- **`WaveClose`'s Target 1 is exactly RH** (the header's prose claim, now a theorem). -/
theorem target1_iff_rh :
    (∀ a : ℝ, 0 < a → ∀ z : ℂ, waveAvg a Xi_line z = 0 → z.im = 0) ↔
      RiemannHypothesis.RiemannHypothesis := by
  refine ⟨rh_of_waveAvg_realRooted_all, fun hRH a ha z hz => ?_⟩
  have hs : StripApprox 0 Xi_line := (stripApprox_Xi_line_iff le_rfl).mpr (fun w hw => by
    have hre := hRH _ ((RiemannHypothesis.Xi.xi_zero_iff _).mp hw)
    have : (1 / 2 + w * I).re = 1 / 2 - w.im := by simp; ring
    rw [this] at hre
    have hw0 : w.im = 0 := by linarith
    rw [hw0, abs_zero])
  refine waveAvg_realRooted_of_stripApprox le_rfl ha.le Xi_line_differentiable ?_ hs z hz
  intro h0
  have h00 := congrFun h0 0
  simp only [waveAvg, zero_add, zero_sub, Pi.zero_apply] at h00
  rw [Xi_line_neg] at h00
  have hx : Xi_line ((a : ℂ) * I) = 0 := by linear_combination h00 / 2
  have hre := hRH _ ((RiemannHypothesis.Xi.xi_zero_iff _).mp hx)
  have : (1 / 2 + (a : ℂ) * I * I).re = 1 / 2 - a := by simp; ring
  rw [this] at hre
  linarith

end

end RHClose.StripZeros
