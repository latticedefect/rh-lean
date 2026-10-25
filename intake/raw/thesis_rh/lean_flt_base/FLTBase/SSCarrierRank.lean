import FLTBase.SSCarrier

/-!
# Uniform normalized rank of the concrete supersingular carrier

The Deuring class-number count in SSCarrier gives a constant bound on
the rank after the Brandt mass normalization. This is the exact rank
input of RHClose's Ward dominated moving-packet limit.
-/

namespace RHClose.SSCarrier

noncomputable section

theorem ssH_normalized_le_eight (q : ℕ) [Fact q.Prime]
    (hq5 : 5 ≤ q) :
    (12 / ((q : ℝ) - 1)) * (ssH q : ℝ) ≤ 8 := by
  have hnat : 12 * ssH q ≤ q + 24 := by
    rw [ssH_eq q hq5]
    split_ifs <;> omega
  have hreal : (12 : ℝ) * ssH q ≤ (q : ℝ) + 24 := by
    exact_mod_cast hnat
  have hqR : (5 : ℝ) ≤ q := by exact_mod_cast hq5
  have hden : 0 < (q : ℝ) - 1 := by linarith
  have hform : (12 / ((q : ℝ) - 1)) * ssH q =
      12 * ssH q / ((q : ℝ) - 1) := by ring
  rw [hform, div_le_iff₀ hden]
  linarith

theorem towerSeq_normalized_rank_le_eight (k : ℕ) :
    (12 / (((lvl k : ℕ) : ℝ) - 1)) * (ssH (lvl k) : ℝ) ≤ 8 :=
  ssH_normalized_le_eight (lvl k) (five_le_lvl k)

end
end RHClose.SSCarrier

#print axioms RHClose.SSCarrier.ssH_normalized_le_eight
#print axioms RHClose.SSCarrier.towerSeq_normalized_rank_le_eight
