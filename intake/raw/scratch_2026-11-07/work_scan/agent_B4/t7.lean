import Scan.plans_2026_11_05.hammer.GalerkinStep
example {a b c t : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) (hb : b ^ 2 ≤ a * c) :
    0 ≤ c * t ^ 2 + 2 * b * t + a := by
  have := RH.Plans.Hammer.GalerkinStep.schur_two (m := c) (c := a) (β := -b) (x := t) (y := 1) hc ha (by nlinarith)
  nlinarith [this]
