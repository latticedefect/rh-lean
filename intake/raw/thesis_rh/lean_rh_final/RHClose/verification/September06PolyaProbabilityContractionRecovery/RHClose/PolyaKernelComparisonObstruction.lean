import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic

/-!
# An exact obstruction to a folded Pólya-kernel shortcut

Selected-file and guarded MCP verification receipts are tracked in
`POLYA-PROBABILITY-CONTRACTION-2026-09-06.md` and its acceptance manifest.

This file tests only the proposed pointwise sufficient comparison

`K(|a-b|) + K(a+b) >= 4 cosh(a/2) cosh(b/2)`.

The analytic function `candidateKernel` is defined explicitly here.  Its
identification with the series kernel in the weighted Pólya energy is not a
claim of this file.  The counterexample therefore rules out this particular
pointwise shortcut, not the integrated Pólya gap and not RH.

Corpus search: `RHClose/GraphCasimir.lean` supplies the existing exp/log/cosh
calculation pattern (`cosh_half_log`); `RHClose/PhiAsymptoticObstruction.lean`
uses the same `Real.cosh_eq`, `Real.exp_nat_mul`, and `Real.exp_log` APIs.  No
existing declaration for this folded-kernel comparison was found under
`kernel`, `folded`, `cosh`, or `pointwise` in `RHClose/`, `ClassicalRH/`,
`RiemannHypothesis/`, the sibling number-theory corpus, or the vendored
Sphere-Packing-Lean corpus.
-/

namespace RHClose.PolyaKernelComparisonObstruction

noncomputable section

/-- The elementary positive-shift kernel proposed for the direct comparison. -/
def candidateKernel (u : ℝ) : ℝ :=
  Real.exp (-u / 2) / (1 - Real.exp (-2 * u))

/-- The kernel obtained by folding an even function to the positive half-line. -/
def foldedCandidate (a b : ℝ) : ℝ :=
  candidateKernel |a - b| + candidateKernel (a + b)

theorem logTwo_pos : 0 < Real.log (2 : ℝ) := by
  exact Real.log_pos (by norm_num)

theorem candidateKernel_two_logTwo :
    candidateKernel (2 * Real.log (2 : ℝ)) = 8 / 15 := by
  have hn : Real.exp (-(2 * Real.log (2 : ℝ)) / 2) = (1 / 2 : ℝ) := by
    rw [show -(2 * Real.log (2 : ℝ)) / 2 = -Real.log 2 by ring,
      Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    norm_num
  have hd : Real.exp (-2 * (2 * Real.log (2 : ℝ))) = (1 / 16 : ℝ) := by
    rw [show -2 * (2 * Real.log (2 : ℝ)) = -(4 * Real.log 2) by ring,
      Real.exp_neg, show (4 : ℝ) * Real.log 2 = (4 : ℕ) * Real.log 2 by norm_num,
      Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    norm_num
  rw [candidateKernel, hn, hd]
  norm_num

theorem candidateKernel_six_logTwo :
    candidateKernel (6 * Real.log (2 : ℝ)) = 512 / 4095 := by
  have hn : Real.exp (-(6 * Real.log (2 : ℝ)) / 2) = (1 / 8 : ℝ) := by
    rw [show -(6 * Real.log (2 : ℝ)) / 2 = -(3 * Real.log 2) by ring,
      Real.exp_neg, show (3 : ℝ) * Real.log 2 = (3 : ℕ) * Real.log 2 by norm_num,
      Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    norm_num
  have hd : Real.exp (-2 * (6 * Real.log (2 : ℝ))) = (1 / 4096 : ℝ) := by
    rw [show -2 * (6 * Real.log (2 : ℝ)) = -(12 * Real.log 2) by ring,
      Real.exp_neg, show (12 : ℝ) * Real.log 2 = (12 : ℕ) * Real.log 2 by norm_num,
      Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    norm_num
  rw [candidateKernel, hn, hd]
  norm_num

theorem cosh_logTwo : Real.cosh (Real.log (2 : ℝ)) = 5 / 4 := by
  rw [Real.cosh_eq, Real.exp_log (by norm_num : (0 : ℝ) < 2), Real.exp_neg,
    Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  norm_num

theorem cosh_two_logTwo : Real.cosh (2 * Real.log (2 : ℝ)) = 17 / 8 := by
  have hp : Real.exp (2 * Real.log (2 : ℝ)) = (4 : ℝ) := by
    rw [show (2 : ℝ) * Real.log 2 = (2 : ℕ) * Real.log 2 by norm_num,
      Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    norm_num
  rw [Real.cosh_eq, hp, Real.exp_neg, hp]
  norm_num

theorem foldedCandidate_interior_value :
    foldedCandidate (4 * Real.log (2 : ℝ)) (2 * Real.log (2 : ℝ)) = 2696 / 4095 := by
  have habs : |4 * Real.log (2 : ℝ) - 2 * Real.log 2| = 2 * Real.log 2 := by
    rw [abs_of_pos]
    · ring
    · linarith [logTwo_pos]
  rw [foldedCandidate, habs,
    show 4 * Real.log (2 : ℝ) + 2 * Real.log 2 = 6 * Real.log 2 by ring,
    candidateKernel_two_logTwo, candidateKernel_six_logTwo]
  norm_num

theorem productKernel_interior_value :
    4 * Real.cosh ((4 * Real.log (2 : ℝ)) / 2) *
        Real.cosh ((2 * Real.log (2 : ℝ)) / 2) = 85 / 8 := by
  rw [show (4 * Real.log (2 : ℝ)) / 2 = 2 * Real.log 2 by ring,
    show (2 * Real.log (2 : ℝ)) / 2 = Real.log 2 by ring,
    cosh_two_logTwo, cosh_logTwo]
  norm_num

/-- The proposed folded pointwise domination fails at a strictly interior pair
`a>b>0`.  This says nothing by itself about an integrated spectral gap. -/
theorem not_folded_pointwise_domination :
    ¬ ∀ a b : ℝ, 0 < b → b < a →
      4 * Real.cosh (a / 2) * Real.cosh (b / 2) ≤ foldedCandidate a b := by
  intro h
  have hw := h (4 * Real.log (2 : ℝ)) (2 * Real.log (2 : ℝ))
    (by linarith [logTwo_pos]) (by linarith [logTwo_pos])
  rw [foldedCandidate_interior_value, productKernel_interior_value] at hw
  norm_num at hw

#print axioms candidateKernel
#print axioms foldedCandidate
#print axioms logTwo_pos
#print axioms candidateKernel_two_logTwo
#print axioms candidateKernel_six_logTwo
#print axioms cosh_logTwo
#print axioms cosh_two_logTwo
#print axioms foldedCandidate_interior_value
#print axioms productKernel_interior_value
#print axioms not_folded_pointwise_domination

end

end RHClose.PolyaKernelComparisonObstruction
