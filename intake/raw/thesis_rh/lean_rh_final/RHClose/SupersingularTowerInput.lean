import RHClose.InvoluteQToP
import RHClose.BrandtVEdgeTrace
import RHClose.TwistedVFixedPairLimit

/-!
# EXTERNAL INPUT: the supersingular Brandt tower, stubbed at Lean 4.28

`lean_flt_base/FLTBase/SSCarrier.lean` (Lean 4.33, FLT `aa2d8b34`) constructs `tower q` and `metric q` from FLT's
`vertexHecke` on the supersingular points at every prime `q ≥ 5`, with no `sorry`; its 4.33 compile is unfinished.
Tom 2026-09-27: put `sorry` where it comes from. Two labelled holes:
* `tower`, `metric` — the FLT construction (Brandt/Deuring/Eichler);
* `ss_fixedPair_limit` — for fixed teeth the normalized V class error on this tower tends to `0` (a consequence of
  the Eichler trace formula for the supersingular module; supplied by neither FLT nor this tree).
Proved here: the class-number count `ssH`, the level sequence, cofinality, nonemptiness, the rank bound.
Every downstream `sorryAx` must retain this label.
-/

namespace RHClose.SSCarrier

open Filter RHClose.InvoluteQToP

/-- The number of supersingular classes at a prime `q ≥ 5` (Deuring–Eichler). -/
def ssH (q : ℕ) : ℕ := q / 12 + (if q % 3 = 2 then 1 else 0) + (if q % 4 = 3 then 1 else 0)

theorem ssH_pos {q : ℕ} (hq : q.Prime) (hq5 : 5 ≤ q) : 0 < ssH q := by
  unfold ssH
  by_cases h : 12 ≤ q
  · have : 1 ≤ q / 12 := (Nat.le_div_iff_mul_le (by norm_num)).2 (by omega)
    omega
  · interval_cases q <;> first | decide | (norm_num at hq)

noncomputable section

/-- **EXTERNAL INPUT (labelled `sorry`).** The FLT supersingular Brandt tower (`FLTBase.SSCarrier.tower`). -/
def tower (q : ℕ) [Fact q.Prime] (hq5 : 5 ≤ q) : InvolutedHeckeTower (ssH q) q := sorry

/-- **EXTERNAL INPUT (labelled `sorry`).** Its Eichler metric (`FLTBase.SSCarrier.metric`). -/
def metric (q : ℕ) [Fact q.Prime] (hq5 : 5 ≤ q) : HeckeEichlerMetric (tower q hq5) := sorry

end

/-- The `k`-th level: the least prime `≥ k + 5`. -/
def lvl (k : ℕ) : ℕ := Nat.find (Nat.exists_infinite_primes (k + 5))

theorem lvl_spec (k : ℕ) : k + 5 ≤ lvl k ∧ (lvl k).Prime := Nat.find_spec (Nat.exists_infinite_primes (k + 5))

instance lvl_fact (k : ℕ) : Fact (lvl k).Prime := ⟨(lvl_spec k).2⟩

theorem five_le_lvl (k : ℕ) : 5 ≤ lvl k := by have := (lvl_spec k).1; omega

theorem lvl_tendsto : Tendsto lvl atTop atTop :=
  tendsto_atTop_mono (fun k => le_trans (Nat.le_add_right k 5) (lvl_spec k).1) tendsto_id

noncomputable section

def towerSeq (k : ℕ) : InvolutedHeckeTower (ssH (lvl k)) (lvl k) := tower (lvl k) (five_le_lvl k)

def metricSeq (k : ℕ) : HeckeEichlerMetric (towerSeq k) := metric (lvl k) (five_le_lvl k)

theorem towerSeq_nonempty (k : ℕ) : 0 < ssH (lvl k) := ssH_pos (lvl_spec k).2 (five_le_lvl k)

theorem ssH_normalized_le_eight (q : ℕ) (hq5 : 5 ≤ q) : (12 / ((q : ℝ) - 1)) * (ssH q : ℝ) ≤ 8 := by
  have hnat : 12 * ssH q ≤ q + 24 := by
    unfold ssH
    split_ifs <;> omega
  have hreal : (12 : ℝ) * ssH q ≤ (q : ℝ) + 24 := by exact_mod_cast hnat
  have hqR : (5 : ℝ) ≤ q := by exact_mod_cast hq5
  have hden : 0 < (q : ℝ) - 1 := by linarith
  rw [show (12 / ((q : ℝ) - 1)) * ssH q = 12 * ssH q / ((q : ℝ) - 1) by ring, div_le_iff₀ hden]
  linarith

theorem towerSeq_normalized_rank_le_eight (k : ℕ) :
    (12 / (((lvl k : ℕ) : ℝ) - 1)) * (ssH (lvl k) : ℝ) ≤ 8 :=
  ssH_normalized_le_eight (lvl k) (five_le_lvl k)

/-- **EXTERNAL INPUT (labelled `sorry`).** Fixed-pair class-error limit on the actual tower. -/
theorem ss_fixedPair_limit : ∀ i j : ℕ × ℕ,
    i ∈ RHClose.TwistedVFixedPairLimit.ValidTooth → j ∈ RHClose.TwistedVFixedPairLimit.ValidTooth →
    Tendsto (fun k => RHClose.BrandtVEdgeTrace.vClassError (towerSeq k) i.1 j.1 i.2 j.2) atTop (nhds 0) := by
  sorry

end
end RHClose.SSCarrier

#print axioms RHClose.SSCarrier.towerSeq_nonempty
#print axioms RHClose.SSCarrier.towerSeq_normalized_rank_le_eight
#print axioms RHClose.SSCarrier.lvl_tendsto
