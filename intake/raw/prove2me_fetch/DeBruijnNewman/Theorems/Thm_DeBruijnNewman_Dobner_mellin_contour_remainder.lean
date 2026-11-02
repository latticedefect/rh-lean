import Definitions.Def_DeBruijnNewman_Dobner_Saddle

theorem DeBruijnNewman.Dobner.mellin_contour_remainder
    (t : ℝ) (ht : t < 0) (a b : ℝ) (hab : a < b) (n : ℕ) :
    ∃ C Y : ℝ, 0 < C ∧ 1 ≤ Y ∧
      ∀ s : ℂ, a ≤ s.re → s.re ≤ b → Y ≤ s.im →
        ‖(DeBruijnNewman.Dobner.mellinTerm t s n -
            DeBruijnNewman.Dobner.centralMellinTerm t s n) /
              DeBruijnNewman.Dobner.gammaT t s‖ ≤
          C * Real.exp (-(s.im ^ (4 / 3 : ℝ)) / (40 * |t|)) := by sorry

