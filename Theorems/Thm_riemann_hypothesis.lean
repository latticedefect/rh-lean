-- prove2.me theorem 126a7fca-f65c-4a98-8783-2f7061db0298 (riemann_hypothesis), env Mathlib 777aaa6; statement verbatim
import Mathlib

theorem riemann_hypothesis :
    ∀ s : ℂ, riemannZeta s = 0 →
      (¬∃ n : ℕ, s = -2 * (↑n + 1)) →
      s ≠ 1 →
      s.re = 1 / 2 := by
  sorry
