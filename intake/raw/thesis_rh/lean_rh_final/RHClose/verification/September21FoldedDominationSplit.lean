import RHClose.verification.September21KernelDominationThreshold

/-!
The folded two-variable domination splits into two one-variable ones.

Product-to-sum gives

    4 cosh (a/2) cosh (b/2) = 2 cosh ((a+b)/2) + 2 cosh ((a-b)/2),

and `foldedCandidate a b = candidateKernel |a-b| + candidateKernel (a+b)`.
Since `cosh` is even, the comparison therefore follows termwise from the
one-variable bound `2 cosh (u/2) ≤ candidateKernel u` applied at `u = a+b`
and at `u = |a-b|`.

With the threshold of `September21KernelDominationThreshold`, the folded
domination holds whenever `a + b` is below the plastic-number threshold,
`a ≠ b` (the diagonal is excluded because `candidateKernel 0` is a division
by zero).

This settles the worst case on the square: it is the SUM `a + b`, not the
corner `b = 0`. It is the folded pointwise comparison only — not the Pólya
gap and not RH.
-/

namespace RHClose.Verification.FoldedDominationSplit

open RHClose.PolyaKernelComparisonObstruction
open RHClose.Verification.KernelDominationThreshold

/-- **Product-to-sum for the `cosh` side.** -/
theorem four_cosh_mul (a b : ℝ) :
    4 * Real.cosh (a / 2) * Real.cosh (b / 2) =
      2 * Real.cosh ((a + b) / 2) + 2 * Real.cosh ((a - b) / 2) := by
  have hadd : Real.cosh ((a + b) / 2) =
      Real.cosh (a / 2) * Real.cosh (b / 2) +
        Real.sinh (a / 2) * Real.sinh (b / 2) := by
    rw [show (a + b) / 2 = a / 2 + b / 2 by ring, Real.cosh_add]
  have hsub : Real.cosh ((a - b) / 2) =
      Real.cosh (a / 2) * Real.cosh (b / 2) -
        Real.sinh (a / 2) * Real.sinh (b / 2) := by
    rw [show (a - b) / 2 = a / 2 - b / 2 by ring, Real.cosh_sub]
  rw [hadd, hsub]; ring

/-- **The split.** Both one-variable slices imply the folded comparison. -/
theorem folded_domination_of_slices {a b : ℝ}
    (hsum : 2 * Real.cosh ((a + b) / 2) ≤ candidateKernel (a + b))
    (hdiff : 2 * Real.cosh (|a - b| / 2) ≤ candidateKernel |a - b|) :
    4 * Real.cosh (a / 2) * Real.cosh (b / 2) ≤ foldedCandidate a b := by
  have hcosh : Real.cosh (|a - b| / 2) = Real.cosh ((a - b) / 2) := by
    rcases abs_cases (a - b) with ⟨h, _⟩ | ⟨h, _⟩
    · rw [h]
    · rw [h, show -(a - b) / 2 = -((a - b) / 2) by ring, Real.cosh_neg]
  rw [four_cosh_mul, foldedCandidate]
  rw [hcosh] at hdiff
  linarith

/-- **The worst case on the square is the sum.** Below the threshold in
`a + b`, with `a ≠ b`, the folded domination holds. -/
theorem folded_domination_of_sum_le_fifth {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hne : a ≠ b) (hsum : a + b ≤ 1 / 5) :
    4 * Real.cosh (a / 2) * Real.cosh (b / 2) ≤ foldedCandidate a b := by
  have hdpos : 0 < |a - b| := abs_pos.mpr (sub_ne_zero.mpr hne)
  have hdle : |a - b| ≤ a + b := by
    rcases abs_cases (a - b) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> linarith
  have hspos : 0 < a + b := lt_of_lt_of_le hdpos hdle
  exact folded_domination_of_slices
    (two_cosh_le_candidateKernel_of_le_fifth hspos hsum)
    (two_cosh_le_candidateKernel_of_le_fifth hdpos (le_trans hdle hsum))

end RHClose.Verification.FoldedDominationSplit

#print axioms RHClose.Verification.FoldedDominationSplit.four_cosh_mul
#print axioms RHClose.Verification.FoldedDominationSplit.folded_domination_of_slices
#print axioms RHClose.Verification.FoldedDominationSplit.folded_domination_of_sum_le_fifth
