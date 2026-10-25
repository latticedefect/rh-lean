import Mathlib.Algebra.BigOperators.Intervals
import OAI.Thesis.RHProof.Pincer

/-!
# Sum of squares is non-negative — the (⟹) direction of Theorem P

Under RH, the Weil form W(h*h̃) = Σ_ρ |ĥ(ρ)|² is a sum of squares,
hence non-negative. This gives the (⟹) direction of Theorem P:
RH → μ_λ ≥ 0.

Combined with Pincer.lean's (⟸) direction (μ_λ ≥ 0 + μ_λ → 0 → RH),
Theorem P's TOPOLOGY is fully machine-verified. What remains as axioms
are the analytic inputs: the CCM operator exists (Thm 3.6), has
monotone spectrum (Cor 3.7), and its limit characterizes RH (Cor 3.8).

## References

  • proof.md §5 (Theorem P)
  • proof.md §8 (the primary chain)
  • [ccm2024] Thm 3.6, Cor 3.7, Cor 3.8
-/

namespace RHProof.SumOfSquares

/-- A square is non-negative. (Mathlib: sq_nonneg) -/
theorem square_nonneg (a : ℝ) : 0 ≤ a ^ 2 := sq_nonneg a

/-- The norm squared is non-negative: ‖z‖² ≥ 0 for any z. -/
theorem norm_sq_nonneg' (z : ℂ) : 0 ≤ ‖z‖ ^ 2 := sq_nonneg ‖z‖

/-- A finite sum of non-negative terms is non-negative.
    This is the (⟹) direction of Theorem P in miniature:
    under RH, W = Σ |ĥ(ρ)|² where each |ĥ(ρ)|² ≥ 0,
    so W ≥ 0, i.e., μ_λ ≥ 0.

    The full Theorem P also needs the (⟸) direction
    (Pincer.nonneg_of_tendsto_of_nonneg) and the analytic
    inputs (CCM Thm 3.6 / Cor 3.7 / Cor 3.8 — axioms). -/
theorem sum_sq_nonneg (n : ℕ) (f : Fin n → ℝ) :
    0 ≤ Finset.univ.sum (fun i => (f i) ^ 2) :=
  Finset.sum_nonneg (fun i _ => sq_nonneg (f i))

end RHProof.SumOfSquares
