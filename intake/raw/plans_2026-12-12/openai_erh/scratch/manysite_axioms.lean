import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Defs

/-!
# Many sites: OpenAI's direct-sum law prices a sum of blocks near its largest block

OpenAI's `Price W v` (`Price/Defs.lean`, ported unchanged) adds a direct-sum law to the scalar and tensor laws of `FlexPrice`.
A sum of blocks on the sites `s` is priced by the LogSumExp `soft (W s)` of the blocks' prices, and `W {a} = 0` at a single
site. Here:

- `soft_zero`, `le_soft`, `soft_le`: at width `0` the LogSumExp is the maximum. At width `w ≥ 0` it lies between the largest
  price `M` and `M + w log n`.
- `price_blocks_singleton`: at one site, a sum of blocks costs exactly its largest block.
- `price_blocks_le`, `le_price_blocks`: on sites `s`, a sum of `n` blocks costs at least its largest block and at most that
  plus `W(s) log n`.
- `integer_sum_exceeds_max`: the archimedean size of an integer has no such law. `|1 + 1| = 2` costs `log 2` more than its
  largest term.

This is where LevelZ's integer auxiliaries lose (`OneSitePrice.lean`: LevelZ is the one-site case). An integer built as a sum
of `n` terms pays `log n` at the archimedean place. A tensor whose terms are blocks on nearby sites pays `W(s) log n`, which is
zero at one site.
-/

set_option autoImplicit false

noncomputable section

namespace RH.OpenAIERH.Tensor

open OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Tensor

/-- Their `expBot` is nonnegative. -/
theorem expBot_nonneg (x : WithBot ℝ) : 0 ≤ expBot x := by
  cases x using WithBot.recBotCoe with
  | bot => exact le_rfl
  | coe x => exact (Real.exp_pos x).le

/-- Their `expBot` of a real `x` is `exp x`. -/
theorem expBot_coe (x : ℝ) : expBot (x : WithBot ℝ) = Real.exp x := rfl

/-- Their `scaleBot a` of a real `x` is `a * x`. -/
theorem scaleBot_coe (a x : ℝ) : scaleBot a (x : WithBot ℝ) = ((a * x : ℝ) : WithBot ℝ) := rfl

/-- Their `scaleBot a` sends `⊥` to `⊥`. -/
theorem scaleBot_bot (a : ℝ) : scaleBot a ⊥ = ⊥ := rfl

/-- At width `0`, their LogSumExp is the maximum. -/
theorem soft_zero {I : Type*} [Fintype I] (c : I → WithBot ℝ) : soft 0 c = Finset.univ.sup c := by
  unfold soft
  exact if_pos rfl

/-- Their LogSumExp at width `w ≥ 0` is at least every price it combines. -/
theorem le_soft {I : Type*} [Fintype I] {w : ℝ} (hw : 0 ≤ w) (c : I → WithBot ℝ) (i : I) : c i ≤ soft w c := by
  by_cases hw0 : w = 0
  · subst hw0
    rw [soft_zero]
    exact Finset.le_sup (f := c) (Finset.mem_univ i)
  unfold soft
  rw [if_neg hw0]
  cases hci : c i using WithBot.recBotCoe with
  | bot => exact bot_le
  | coe x =>
    have hle : Real.exp (w⁻¹ * x) ≤ ∑ j, expBot (scaleBot w⁻¹ (c j)) := by
      have hterm : expBot (scaleBot w⁻¹ (c i)) = Real.exp (w⁻¹ * x) := by
        rw [hci, scaleBot_coe, expBot_coe]
      rw [← hterm]
      exact Finset.single_le_sum (f := fun j => expBot (scaleBot w⁻¹ (c j)))
        (fun j _ => expBot_nonneg _) (Finset.mem_univ i)
    have hpos : 0 < ∑ j, expBot (scaleBot w⁻¹ (c j)) := lt_of_lt_of_le (Real.exp_pos _) hle
    rw [logBot, if_neg hpos.ne', scaleBot_coe, WithBot.coe_le_coe]
    have hlog : w⁻¹ * x ≤ Real.log (∑ j, expBot (scaleBot w⁻¹ (c j))) := by
      rw [← Real.log_exp (w⁻¹ * x)]
      exact Real.log_le_log (Real.exp_pos _) hle
    calc x = w * (w⁻¹ * x) := by field_simp
      _ ≤ w * Real.log (∑ j, expBot (scaleBot w⁻¹ (c j))) := mul_le_mul_of_nonneg_left hlog hw

/-- Their LogSumExp at width `w ≥ 0` of `n` prices, each at most `M`, is at most `M + w log n`. -/
theorem soft_le {I : Type*} [Fintype I] [Nonempty I] {w : ℝ} (hw : 0 ≤ w) (c : I → WithBot ℝ) (M : ℝ)
    (hM : ∀ i, c i ≤ (M : WithBot ℝ)) : soft w c ≤ ((M + w * Real.log (Fintype.card I) : ℝ) : WithBot ℝ) := by
  by_cases hw0 : w = 0
  · subst hw0
    rw [soft_zero, zero_mul, add_zero]
    exact Finset.sup_le (fun i _ => hM i)
  unfold soft
  rw [if_neg hw0]
  have hterm : ∀ i, expBot (scaleBot w⁻¹ (c i)) ≤ Real.exp (w⁻¹ * M) := by
    intro i
    have hi := hM i
    cases hci : c i using WithBot.recBotCoe with
    | bot => rw [scaleBot_bot]; exact (Real.exp_pos _).le
    | coe x =>
      rw [hci, WithBot.coe_le_coe] at hi
      rw [scaleBot_coe, expBot_coe]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hi (inv_nonneg.mpr hw))
  have hsum : ∑ i, expBot (scaleBot w⁻¹ (c i)) ≤ (Fintype.card I : ℝ) * Real.exp (w⁻¹ * M) := by
    calc ∑ i, expBot (scaleBot w⁻¹ (c i)) ≤ ∑ _i : I, Real.exp (w⁻¹ * M) :=
          Finset.sum_le_sum (fun i _ => hterm i)
      _ = (Fintype.card I : ℝ) * Real.exp (w⁻¹ * M) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  by_cases h0 : ∑ i, expBot (scaleBot w⁻¹ (c i)) = 0
  · rw [logBot, if_pos h0, scaleBot_bot]
    exact bot_le
  · have hpos : 0 < ∑ i, expBot (scaleBot w⁻¹ (c i)) :=
      lt_of_le_of_ne (Finset.sum_nonneg (fun i _ => expBot_nonneg _)) (Ne.symm h0)
    have hn : (0 : ℝ) < Fintype.card I := by exact_mod_cast Fintype.card_pos
    have hlog : Real.log (∑ i, expBot (scaleBot w⁻¹ (c i))) ≤ Real.log (Fintype.card I) + w⁻¹ * M := by
      calc Real.log (∑ i, expBot (scaleBot w⁻¹ (c i)))
          ≤ Real.log ((Fintype.card I : ℝ) * Real.exp (w⁻¹ * M)) := Real.log_le_log hpos hsum
        _ = Real.log (Fintype.card I) + w⁻¹ * M := by
          rw [Real.log_mul hn.ne' (Real.exp_pos _).ne', Real.log_exp]
    rw [logBot, if_neg h0, scaleBot_coe, WithBot.coe_le_coe]
    calc w * Real.log (∑ i, expBot (scaleBot w⁻¹ (c i)))
        ≤ w * (Real.log (Fintype.card I) + w⁻¹ * M) := mul_le_mul_of_nonneg_left hlog hw
      _ = M + w * Real.log (Fintype.card I) := by field_simp; ring

/-- **One site.** For a price `P` and blocks `T i` whose layout lives at the single site `a`, the price of `Σ T i` is the
largest price of a block. -/
theorem price_blocks_singleton {S K : Type} [Field K] {W : Finset S → ℝ} {v : AbsoluteValue K ℝ} (P : Price W v)
    {X I : Type} [Finite X] [Fintype I] {a : S} {L : Layout S X} {T : I → X → K} (hL : L.supp ⊆ ({a} : Finset S))
    (hT : IsBlock {a} L T) : P.val L (∑ i, T i) = Finset.univ.sup (fun i => P.val L (T i)) := by
  rw [P.direct (Finset.singleton_nonempty a) hL hT, P.width_singleton a, soft_zero]

/-- **Many sites, the upper bound.** For blocks `T i` on the sites `s`, each priced at most `M`, the price of `Σ T i` is at
most `M + W(s) log n`, `n` the number of blocks. -/
theorem price_blocks_le {S K : Type} [Field K] {W : Finset S → ℝ} {v : AbsoluteValue K ℝ} (P : Price W v)
    {X I : Type} [Finite X] [Fintype I] [Nonempty I] {s : Finset S} {L : Layout S X} {T : I → X → K}
    (hs : s.Nonempty) (hL : L.supp ⊆ s) (hT : IsBlock s L T) (M : ℝ) (hM : ∀ i, P.val L (T i) ≤ (M : WithBot ℝ)) :
    P.val L (∑ i, T i) ≤ ((M + W s * Real.log (Fintype.card I) : ℝ) : WithBot ℝ) := by
  rw [P.direct hs hL hT]
  exact soft_le (P.width_nonneg s hs) _ M hM

/-- **Many sites, the lower bound.** A sum of blocks costs at least each block. -/
theorem le_price_blocks {S K : Type} [Field K] {W : Finset S → ℝ} {v : AbsoluteValue K ℝ} (P : Price W v)
    {X I : Type} [Finite X] [Fintype I] {s : Finset S} {L : Layout S X} {T : I → X → K}
    (hs : s.Nonempty) (hL : L.supp ⊆ s) (hT : IsBlock s L T) (i : I) : P.val L (T i) ≤ P.val L (∑ j, T j) := by
  rw [P.direct hs hL hT]
  exact le_soft (P.width_nonneg s hs) (fun j => P.val L (T j)) i

/-- **The integer has no such law.** At the archimedean place the sum `1 + 1` costs `log 2` more than its largest term. -/
theorem integer_sum_exceeds_max :
    Real.log |(1 : ℝ) + 1| = max (Real.log |(1 : ℝ)|) (Real.log |(1 : ℝ)|) + Real.log 2 := by
  norm_num

end RH.OpenAIERH.Tensor
#print axioms RH.OpenAIERH.Tensor.soft_zero
#print axioms RH.OpenAIERH.Tensor.le_soft
#print axioms RH.OpenAIERH.Tensor.soft_le
#print axioms RH.OpenAIERH.Tensor.price_blocks_singleton
#print axioms RH.OpenAIERH.Tensor.price_blocks_le
#print axioms RH.OpenAIERH.Tensor.le_price_blocks
#print axioms RH.OpenAIERH.Tensor.integer_sum_exceeds_max
#print axioms RH.OpenAIERH.Tensor.expBot_nonneg
