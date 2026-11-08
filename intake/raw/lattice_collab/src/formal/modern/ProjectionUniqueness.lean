import LogarithmicProjection

open Finset ArithmeticFunction

namespace DesertRoot

/-- On every finite integer prefix, convolution by a coefficient function
normalized at one determines all projection coefficients uniquely. No
analytic series, inverse, or nonvanishing domain is assumed. -/
theorem convolution_prefix_unique {a b c : ArithmeticFunction ℝ} {K : ℕ}
    (ha : a 1 = 1)
    (he : ∀ n, n ≤ K → (a * b) n = (a * c) n) :
    ∀ n, n ≤ K → b n = c n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases hn0 : n = 0
    · subst n
      simp
    have hmem : (1, n) ∈ n.divisorsAntidiagonal :=
      Nat.mem_divisorsAntidiagonal.mpr ⟨by simp, hn0⟩
    have hexpand (f : ArithmeticFunction ℝ) :
        (a * f) n =
          (∑ ab ∈ n.divisorsAntidiagonal.erase (1, n), a ab.1 * f ab.2) + f n := by
      rw [ArithmeticFunction.mul_apply, ← Finset.sum_erase_add _ _ hmem]
      simp only [ha, one_mul]
    have hsum :
        (∑ ab ∈ n.divisorsAntidiagonal.erase (1, n), a ab.1 * b ab.2) =
          ∑ ab ∈ n.divisorsAntidiagonal.erase (1, n), a ab.1 * c ab.2 := by
      apply Finset.sum_congr rfl
      intro ab hab
      have hne := (Finset.mem_erase.mp hab).1
      have hp := Nat.mem_divisorsAntidiagonal.mp (Finset.mem_erase.mp hab).2
      have hp0 : ab.1 * ab.2 ≠ 0 := by rw [hp.1]; exact hn0
      have hfirstpos : 0 < ab.1 := Nat.pos_of_ne_zero (left_ne_zero_of_mul hp0)
      have hsecondpos : 0 < ab.2 := Nat.pos_of_ne_zero (right_ne_zero_of_mul hp0)
      have hfirstne : ab.1 ≠ 1 := by
        intro hf
        have hs : ab.2 = n := by simpa only [hf, one_mul] using hp.1
        exact hne (Prod.ext hf hs)
      have hfirsttwo : 2 ≤ ab.1 := by omega
      have hsecondlt : ab.2 < n := by
        have hm := Nat.mul_le_mul_right ab.2 hfirsttwo
        nlinarith [hp.1]
      rw [ih ab.2 hsecondlt (le_trans hsecondlt.le hn)]
    have heq := he n hn
    rw [hexpand b, hexpand c, hsum] at heq
    exact add_left_cancel heq

end DesertRoot
