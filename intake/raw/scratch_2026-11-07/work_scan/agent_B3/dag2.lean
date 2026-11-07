import Scan.plans_2026_11_05.line_count.Wire
import Theorems
import Vendor
open RH.Thesis RH.Thesis.Xi Complex MeasureTheory
-- IN_DAG evidence: intake statement closed by the sealed theorem
theorem chk_xi_one_sub : ∀ s : ℂ, xi (1 - s) = xi s := RH.Thesis.Reflection.xi_one_sub
theorem chk_zero_ne_zero : ∀ u : XiZeros, u.val ≠ 0 := RH.Thesis.Xi.xiZero_ne_zero
theorem chk_summable : Summable (fun u : XiZeros => 1 / ‖u.val‖ ^ 2) := RH.Thesis.Xi.xiZeros_summable_inv_sq
theorem chk_order : ∀ ρ : ℂ, analyticOrderAt xi ρ ≠ ⊤ := RH.Thesis.Xi.xi_analyticOrderAt_ne_top
theorem chk_xi_zero : xi 0 = 1 / 2 := RH.Thesis.Xi.xi_zero
theorem chk_int_cos : ∀ {x : ℝ} {g : ℝ → ℝ}, IsWindow x g → ∀ τ : ℝ, Integrable (fun w => g w * Real.cos (τ * w)) := @RH.ConnectWeil.int_cos
theorem chk_mul : ∀ {x : ℝ} {g : ℝ → ℝ}, IsWindow x g → ∀ {h : ℝ → ℝ}, Continuous h → Integrable (fun t => g t * h t) := @RH.Thesis.CC.integrable_mul_cont
theorem chk_odd : ∀ {f : ℝ → ℝ}, (∀ t, f (-t) = -f t) → ∫ t, f t = 0 := @RH.WeilParity.integral_odd
-- the Wire/Poisson names resolve to the same kinds of statements
#check @RH.Plans.Hammer.NaturalOfMeasure.integrable_window_cos
