import Definitions.Def_DeBruijnNewman_Dobner_Saddle

theorem DeBruijnNewman.Dobner.gammaFactor_local_linearization
    (a b : ℝ) (hab : a < b) :
    ∃ C Y : ℝ, 0 < C ∧ 1 ≤ Y ∧
      ∀ s z : ℂ, a ≤ s.re → s.re ≤ b → Y ≤ s.im →
        1 ≤ z.im → ‖z - s‖ ≤ 2 * DeBruijnNewman.Dobner.mellinWindow s.im →
          ‖DeBruijnNewman.Dobner.gammaLinearError s z‖ ≤
            C / s.im * (1 + ‖z - s‖) ^ 3 *
              Real.exp (‖z - s‖ ^ 2 / s.im) := by sorry

