import Definitions.Def_DeBruijnNewman_Dobner_Mellin

theorem DeBruijnNewman.Dobner.mellin_mode_approximation (t : ℝ) (ht : t < 0)
    (a b : ℝ) (hab : a < b) (n : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ Y : ℝ, ∀ s : ℂ, a ≤ s.re → s.re ≤ b → Y ≤ s.im →
      ‖DeBruijnNewman.Dobner.normalizedMellinTerm t s n
        - DeBruijnNewman.Dobner.zetaTerm t s n‖ < ε := by sorry

