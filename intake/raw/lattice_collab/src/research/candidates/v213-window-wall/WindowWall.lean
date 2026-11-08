import MixedGate
import OffProfileGateDecay
import OriginalBaseline

/-! V213 scoped WALL, not progress on the signed bound.
On every polylogarithmic cutoff window `2 ≤ X ≤ (log t)^a`, at all large positive
heights, the unchanged V176 mixed reader equals `V159.c_id` times the unchanged
original Mangoldt gate up to the bounded error `M + η`: `M` is the V175/V176
arithmetic remainder constant (independent of `a`, `η`, `X`, `t`) and `η` is the
V199 window decay of the literal off-profile gate. With the strictly negative
baseline of V201, a lower bound for `mixedGate` and a signed upper bound for
`originalMangoldtGate` on such windows are therefore interchangeable up to
`M + η`. Nothing here bounds either side: no signed estimate, growing-height
statement or RH implication is asserted. -/
noncomputable section
namespace DesertOctavian.V213

/-- Real-number core: a bounded remainder after removing a small term `o`
bounds the remainder before removing it. -/
theorem abs_sub_le_of_split (m g o c M η : ℝ)
    (hM : |m - c * g - o| ≤ M) (hη : |o| ≤ η) :
    |m - c * g| ≤ M + η := by
  have h1 := abs_le.mp hM
  have h2 := abs_le.mp hη
  exact abs_le.mpr ⟨by linarith [h1.1, h2.1], by linarith [h1.2, h2.2]⟩

/-- Pointwise lower-to-upper transfer: with `c < 0`, a lower bound `-l ≤ m`
and `|m - c g| ≤ M + η` give `g ≤ (l + M + η)/(-c)`. -/
theorem upper_of_lower (m g c l M η : ℝ) (hc : c < 0)
    (hB : |m - c * g| ≤ M + η) (hl : -l ≤ m) :
    g ≤ (l + M + η) / (-c) := by
  have hpos : 0 < -c := neg_pos.mpr hc
  rw [le_div_iff₀ hpos]
  have h1 := (abs_le.mp hB).2
  have he : g * -c = -(c * g) := by ring
  rw [he]
  linarith

/-- Pointwise upper-to-lower transfer: with `c < 0`, an upper bound `g ≤ u`
and `|m - c g| ≤ M + η` give `c u - (M + η) ≤ m`. -/
theorem lower_of_upper (m g c u M η : ℝ) (hc : c < 0)
    (hB : |m - c * g| ≤ M + η) (hu : g ≤ u) :
    c * u - (M + η) ≤ m := by
  have hcu : c * u ≤ c * g := mul_le_mul_of_nonpos_left hu hc.le
  have h1 := (abs_le.mp hB).1
  linarith

/-- (1) Window equivalence of the actual mixed reader with the signed original
gate: one constant `M ≥ 0` for every window exponent `a > 0` and every `η > 0`,
uniformly over all cutoffs `2 ≤ X ≤ (log t)^a` at all heights `t ≥ T > 1`. -/
theorem actual_mixedGate_window_equivalence :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ a : ℝ, 0 < a → ∀ η : ℝ, 0 < η →
      ∃ T : ℝ, 1 < T ∧ ∀ t : ℝ, T ≤ t → ∀ X : ℝ, 2 ≤ X → X ≤ (Real.log t)^a →
        |V176.mixedGate X t - V159.c_id * originalMangoldtGate X t| ≤ M + η := by
  obtain ⟨M, hM, hb⟩ := V176.mixedGate_arithmetic_remainder_bound
  refine ⟨M, hM, ?_⟩
  intro a ha η hη
  obtain ⟨T, hT, hw⟩ := V199.actual_offProfileGate_uniform_polylog_decay a ha η hη
  exact ⟨T, hT, fun t ht X hX hXa =>
    abs_sub_le_of_split _ _ _ _ _ _ (hb X hX t) (hw t ht X hX hXa)⟩

/-- (2) Two-way window corollary with the same `M` and, for each `a`, `η`, the
same `T` as in (1): (a) a window lower bound `-L t ≤ mixedGate X t` gives the
signed original upper bound `originalMangoldtGate X t ≤ (L t + M + η)/(-c_id)`;
(b) a window upper bound `originalMangoldtGate X t ≤ U t` gives the mixed lower
bound `c_id * U t - (M + η) ≤ mixedGate X t`. Neither bound is supplied here. -/
theorem actual_mixedGate_window_two_way :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ a : ℝ, 0 < a → ∀ η : ℝ, 0 < η →
      ∃ T : ℝ, 1 < T ∧
        (∀ t : ℝ, T ≤ t → ∀ X : ℝ, 2 ≤ X → X ≤ (Real.log t)^a →
          |V176.mixedGate X t - V159.c_id * originalMangoldtGate X t| ≤ M + η) ∧
        (∀ L : ℝ → ℝ,
          (∀ t : ℝ, T ≤ t → ∀ X : ℝ, 2 ≤ X → X ≤ (Real.log t)^a →
            -L t ≤ V176.mixedGate X t) →
          ∀ t : ℝ, T ≤ t → ∀ X : ℝ, 2 ≤ X → X ≤ (Real.log t)^a →
            originalMangoldtGate X t ≤ (L t + M + η) / (-V159.c_id)) ∧
        (∀ U : ℝ → ℝ,
          (∀ t : ℝ, T ≤ t → ∀ X : ℝ, 2 ≤ X → X ≤ (Real.log t)^a →
            originalMangoldtGate X t ≤ U t) →
          ∀ t : ℝ, T ≤ t → ∀ X : ℝ, 2 ≤ X → X ≤ (Real.log t)^a →
            V159.c_id * U t - (M + η) ≤ V176.mixedGate X t) := by
  obtain ⟨M, hM, hb⟩ := actual_mixedGate_window_equivalence
  refine ⟨M, hM, fun a ha η hη => ?_⟩
  obtain ⟨T, hT, hw⟩ := hb a ha η hη
  refine ⟨T, hT, hw, ?_, ?_⟩
  · intro L hL t ht X hX hXa
    exact upper_of_lower _ _ _ _ _ _ V201.actual_c_id_neg
      (hw t ht X hX hXa) (hL t ht X hX hXa)
  · intro U hU t ht X hX hXa
    exact lower_of_upper _ _ _ _ _ _ V201.actual_c_id_neg
      (hw t ht X hX hXa) (hU t ht X hX hXa)

end DesertOctavian.V213
