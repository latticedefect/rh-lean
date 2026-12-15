-- MOVED from intake/raw/plans_2026-11-21/widen_ricci/WidenRicci.lean@b75b7a677 (whole file, raw).
import Theorems.Thm_RH_Hammer_WidenHammer_weilForm_step_eq
import Definitions.Def_RH_Widen_WidenHammer

/-!
# WidenRicci: the widening step as a Ricci flow with the primes held rigid

Tom, 2026-11-21: "widen core is the dilation under compression", "its when time start getting dilated and the coupling dies
the coordination lowers", "but its relativity.. the ricci flow is the what we spectral gemoetrically".

The live path's open statement `RH.Stitch.TransferStep.widen_core_ge_three` asks, from photon-free positivity at level `n`,
for `0 ≤ W_n(g)` on every level-`(n+1)` window `g` with zero pole moment. The record writes it as a dilation
(`RH.Hammer.WidenHammer.weilForm_step_eq`): with `λ = log(n+1)/log n` and `h = g(λ·)`,
`W_n(g) = λ · ((1/π) ∫ ĥ(u)² k(u/λ) du − 2 Σ Λ(m) m^{−½} A_h(log m/λ))`.

* **The dilation.** `stepDilation n = λ_n`, `one_lt_stepDilation`; the steps multiply to the whole path,
  `prod_stepDilation`: `∏_{3 ≤ k < N} λ_k = log N / log 3`.
* **The window.** `isWindow_compress`: `h = g(λ·)` is a level-`n` window, the domain of photon-free positivity at level `n`.
  `moment_compress_eq_zero`: its photon leg vanishes at the flowed rate, `∫ h(u) e^{−λu/2} du = 0`.
* **The Ricci flow.** On a hyperbolic surface the flow is `g(t) = (1 + 2t) g₀`, dividing every Laplace eigenvalue by `1 + 2t`;
  `ricciTime λ = (λ² − 1)/2` is the time of the dilation `λ` (`one_add_two_ricciTime`), `ricciEigen_dilation`:
  `(¼ + u²)/(1 + 2t) = 1/(4λ²) + (u/λ)²`. `ricciTime_path`: the whole path to level `N` is the time with
  `1 + 2T = (log N / log 3)²`.
* **The photon's leg.** `poleOp_dilate`: the pole operator `−d²/dw² + ¼` on the dilated window is the Ricci-flowed operator
  (`λ⁻²` times) plus the mass `(1 − λ⁻²)/4`, the shift that moves the photon leg to the rate `λ`.
* **The step at Ricci time.** `weilForm_step_ricci`, `widen_iff_ricci`: the widening step at level `n` is the sign of
  `(1/π) ∫ ĥ(u)² k(u/√(1 + 2t)) du − 2 Σ Λ(m) m^{−½} A_h(log m/√(1 + 2t))` at `t = ricciTime λ_n`, on level-`n` windows `h`
  with the flowed photon leg zero. The archimedean kernel is read at the flowed spectral parameter (`arch_drop`: it weakens);
  the primes keep their weights `Λ(m) m^{−½}` and sit at `log m` divided by the dilation. Under a flow of everything the
  form would only be rescaled; the step is the defect between the flowed metric and the rigid primes, OPEN, the live path's
  input (`RH.Hammer.WidenHammer.widen_iff_dilation`).
-/

set_option autoImplicit false

noncomputable section

namespace RH.WidenRicci

open RH.Thesis RH.Thesis.Fib MeasureTheory

/-- The dilation of the widening step at level `n`: `λ_n = log(n+1)/log n`. -/
def stepDilation (n : ℕ) : ℝ := Real.log ((n : ℝ) + 1) / Real.log n

theorem log_pos_of_two_le {n : ℕ} (hn : 2 ≤ n) : 0 < Real.log (n : ℝ) :=
  Real.log_pos (by exact_mod_cast (show 1 < n by omega))

theorem one_lt_stepDilation {n : ℕ} (hn : 2 ≤ n) : 1 < stepDilation n := by
  unfold stepDilation
  have h0 := log_pos_of_two_le hn
  rw [one_lt_div h0]
  exact Real.log_lt_log (by exact_mod_cast (show 0 < n by omega)) (by linarith)

theorem stepDilation_pos {n : ℕ} (hn : 2 ≤ n) : 0 < stepDilation n := lt_trans one_pos (one_lt_stepDilation hn)

/-- **The steps multiply to the whole path**: `∏_{3 ≤ k < N} λ_k = log N / log 3`. -/
theorem prod_stepDilation {N : ℕ} (hN : 3 ≤ N) :
    ∏ k ∈ Finset.Ico 3 N, stepDilation k = Real.log N / Real.log 3 := by
  induction N, hN using Nat.le_induction with
  | base => simp [div_self (Real.log_pos (by norm_num : (1 : ℝ) < 3)).ne']
  | succ N hN ih =>
    rw [Finset.prod_Ico_succ_top hN, ih]
    unfold stepDilation
    have hN0 : Real.log (N : ℝ) ≠ 0 := (log_pos_of_two_le (by omega)).ne'
    push_cast
    field_simp

/-- The Ricci time of a dilation `λ` on a hyperbolic surface: `g(t) = (1 + 2t) g₀` with `1 + 2t = λ²`. -/
def ricciTime (lam : ℝ) : ℝ := (lam ^ 2 - 1) / 2

theorem one_add_two_ricciTime (lam : ℝ) : 1 + 2 * ricciTime lam = lam ^ 2 := by
  unfold ricciTime; ring

/-- The hyperbolic Ricci flow at time `t` divides a Laplace eigenvalue `μ` by `1 + 2t`. -/
def ricciEigen (t μ : ℝ) : ℝ := μ / (1 + 2 * t)

/-- **The dilation is the flow on the spectrum**: `(¼ + u²)/(1 + 2t) = 1/(4λ²) + (u/λ)²` at `t = ricciTime λ`. -/
theorem ricciEigen_dilation (lam u : ℝ) (hl : lam ≠ 0) :
    ricciEigen (ricciTime lam) (1 / 4 + u ^ 2) = 1 / (4 * lam ^ 2) + (u / lam) ^ 2 := by
  unfold ricciEigen
  rw [one_add_two_ricciTime]
  field_simp

theorem ricciTime_step_pos {n : ℕ} (hn : 2 ≤ n) : 0 < ricciTime (stepDilation n) := by
  unfold ricciTime
  have := one_lt_stepDilation hn
  nlinarith

/-- **The whole path to level `N` is one flow**: `1 + 2T = (log N / log 3)²`. -/
theorem ricciTime_path {N : ℕ} (hN : 3 ≤ N) :
    1 + 2 * ricciTime (∏ k ∈ Finset.Ico 3 N, stepDilation k) = (Real.log N / Real.log 3) ^ 2 := by
  rw [one_add_two_ricciTime, prod_stepDilation hN]

/-- **The compressed window is a level-`n` window**: `h = g(λ_n ·)` for `g` a level-`(n+1)` window. -/
theorem isWindow_compress {n : ℕ} (hn : 2 ≤ n) {g : ℝ → ℝ} (hg : IsWindow ((n : ℝ) + 1) g) :
    IsWindow (n : ℝ) (fun w => g (stepDilation n * w)) := by
  have hl := stepDilation_pos hn
  have hlog := log_pos_of_two_le hn
  refine ⟨hg.smooth.comp (contDiff_const.mul contDiff_id), fun w => ?_, fun w hw => ?_⟩
  · simp only [mul_neg]; exact hg.even _
  · apply hg.support
    rw [abs_mul, abs_of_pos hl]
    have e : Real.log ((n : ℝ) + 1) = stepDilation n * Real.log n := by
      unfold stepDilation; field_simp
    rw [e]
    nlinarith

/-- **The photon leg at the flowed rate**: `poleMoment g = 0` gives `∫ g(λw) e^{−λw/2} dw = 0`. -/
theorem moment_compress_eq_zero (lam : ℝ) {g : ℝ → ℝ} (hM : poleMoment g = 0) :
    ∫ w, g (lam * w) * Real.exp (-(lam * w) / 2) = 0 := by
  have := MeasureTheory.Measure.integral_comp_mul_left (fun w => g w * Real.exp (-w / 2)) lam
  rw [this]
  unfold poleMoment at hM
  rw [hM, smul_zero]

/-- The pole operator with mass `c`: `−h'' + c h`; the photon's leg is `c = ¼`. -/
def poleOp (c : ℝ) (h : ℝ → ℝ) (w : ℝ) : ℝ := -(deriv (deriv h) w) + c * h w

theorem deriv_dilate (lam : ℝ) {h : ℝ → ℝ} (hh : Differentiable ℝ h) :
    deriv (fun w => h (w / lam)) = fun w => deriv h (w / lam) / lam := by
  funext w
  have hd : HasDerivAt (fun w => w / lam) (1 / lam) w := (hasDerivAt_id w).div_const lam
  have := ((hh (w / lam)).hasDerivAt.comp w hd).deriv
  change deriv (h ∘ fun w => w / lam) w = _
  rw [this]
  ring

/-- **The dilated photon leg is the Ricci-flowed leg plus a mass**: on `h(·/λ)`,
`−d²/dw² + ¼ = λ⁻²(−d²/du² + ¼) + (1 − λ⁻²)/4`, read at `u = w/λ`. -/
theorem poleOp_dilate {lam : ℝ} (hl : lam ≠ 0) {h : ℝ → ℝ} (hh : ContDiff ℝ 2 h) (w : ℝ) :
    poleOp (1 / 4) (fun w => h (w / lam)) w =
      lam⁻¹ ^ 2 * poleOp (1 / 4) h (w / lam) + (1 - lam⁻¹ ^ 2) / 4 * h (w / lam) := by
  have h1 : Differentiable ℝ h := hh.differentiable (by norm_num)
  have h2 : Differentiable ℝ (deriv h) := (hh.iterate_deriv' 1 1).differentiable (by norm_num)
  have e1 := deriv_dilate lam h1
  have e2 : deriv (fun w => deriv h (w / lam) / lam) = fun w => deriv (deriv h) (w / lam) / lam / lam := by
    funext v
    have := congrFun (deriv_dilate lam h2) v
    rw [show (fun w => deriv h (w / lam) / lam) = fun w => (fun w => deriv h (w / lam)) w * lam⁻¹ by
      funext x; ring]
    rw [deriv_mul_const_field, this]
    ring
  unfold poleOp
  rw [e1, e2]
  field_simp
  ring

/-- **The widening step at Ricci time.** For `n ≥ 2`, a level-`(n+1)` window `g` with zero pole moment, `λ = λ_n`,
`t = ricciTime λ` and `h = g(λ·)`: `W_n(g) = λ · ((1/π) ∫ ĥ(u)² k(u/√(1 + 2t)) du − 2 combAt λ (n+1) h)`. -/
theorem weilForm_step_ricci (n : ℕ) (hn : 2 ≤ n) (g : ℝ → ℝ) (hg : IsWindow ((n : ℝ) + 1) g) (hM : poleMoment g = 0) :
    weilForm (n : ℝ) g = stepDilation n *
      ((1 / Real.pi) * (∫ u in Set.Ioi (0 : ℝ), cosTransform (fun w => g (stepDilation n * w)) u ^ 2 *
          archKernel (u / Real.sqrt (1 + 2 * ricciTime (stepDilation n))))
        - 2 * RH.Thesis.Fib.combAt (stepDilation n) ((n : ℝ) + 1) (fun w => g (stepDilation n * w))) := by
  have hs : Real.sqrt (1 + 2 * ricciTime (stepDilation n)) = stepDilation n := by
    rw [one_add_two_ricciTime, Real.sqrt_sq (stepDilation_pos hn).le]
  rw [hs]
  exact RH.Hammer.WidenHammer.weilForm_step_eq n hn g hg hM

/-- **The live path's step is the sign of the flowed bracket.** For `n ≥ 2`, the widening step at level `n` holds exactly when
the bracket at Ricci time `ricciTime λ_n` is nonnegative on every level-`(n+1)` window with zero pole moment. -/
theorem widen_iff_ricci (n : ℕ) (hn : 2 ≤ n) :
    (∀ g : ℝ → ℝ, IsWindow ((n : ℝ) + 1) g → poleMoment g = 0 → 0 ≤ weilForm (n : ℝ) g) ↔
      ∀ g : ℝ → ℝ, IsWindow ((n : ℝ) + 1) g → poleMoment g = 0 →
        0 ≤ (1 / Real.pi) * (∫ u in Set.Ioi (0 : ℝ), cosTransform (fun w => g (stepDilation n * w)) u ^ 2 *
              archKernel (u / Real.sqrt (1 + 2 * ricciTime (stepDilation n))))
          - 2 * RH.Thesis.Fib.combAt (stepDilation n) ((n : ℝ) + 1) (fun w => g (stepDilation n * w)) := by
  have hl := stepDilation_pos hn
  refine forall_congr' fun g => forall_congr' fun hg => forall_congr' fun hM => ?_
  rw [weilForm_step_ricci n hn g hg hM]
  exact mul_nonneg_iff_of_pos_left hl

end RH.WidenRicci

end

#print axioms RH.WidenRicci.one_lt_stepDilation
#print axioms RH.WidenRicci.prod_stepDilation
#print axioms RH.WidenRicci.ricciEigen_dilation
#print axioms RH.WidenRicci.ricciTime_path
#print axioms RH.WidenRicci.isWindow_compress
#print axioms RH.WidenRicci.moment_compress_eq_zero
#print axioms RH.WidenRicci.poleOp_dilate
#print axioms RH.WidenRicci.weilForm_step_ricci
#print axioms RH.WidenRicci.widen_iff_ricci
