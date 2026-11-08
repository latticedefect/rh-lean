import UnitPairBridge
import CorrelationDecay

noncomputable section
namespace DesertOctavian.V200

/-- One constant controls every actual original ordered noncollision pair,
for every positive shell and both signs of real height. -/
theorem actual_pairOverlap_uniform_decay :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (hn : 1 ≤ n) (i j : ShellIndex n),
      ¬ clockCollision i.1 j.1 → ∀ t : ℝ, 1 ≤ |t| →
        ‖pairOverlap n hn t i j‖ ≤
          C * ((n : ℝ) ^ 16 / |t|) ^ (1 / 7681 : ℝ) := by
  obtain ⟨C, hC, h⟩ := V198.actual_outerCorrelation_uniform_decay
  refine ⟨C, hC, ?_⟩
  intro n hn i j hij t ht
  have hbound := h n hn 1 (by omega) bI (shellConjEquiv n i) j
    (unit_outerProfile_nonmatch n hn i j hij) t ht
  rw [outerCorrelation_eq_pairOverlap n hn 1 (by omega) bI preservingProfile_bI,
    shellConjEquiv_involutive] at hbound
  simpa only [Nat.cast_one, one_pow, one_mul] using hbound

end DesertOctavian.V200
