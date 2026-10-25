import RiemannHypothesis.PaymentFG

/-!
# Probe: the zero-entry reading of `envelope_teeth_data`

Reading under test: across one tooth step `marginT (log n) ≤ marginT (log (n+1))`,
the NEW tooth `n+1` enters with ZERO weight because
`autocorr (mirrorMode x hx) (log x) = 0` — the mirror mode's autocorrelation at
lag = full support width vanishes (disjoint supports; the bump vanishes AT
distance = rOut via `zero_of_le_dist`, so even the boundary lag is exactly zero).

If it holds, the tooth step reduces to a FIXED-tooth-set (`Icc 1 n`) between-teeth
domination — the F2a shape (`model_smooth_growth_domination` mod `sign_ineq`) —
plus one anchor value.
-/

open MeasureTheory RiemannHypothesis RiemannHypothesis.Payment
open RiemannHypothesis.PaymentEnvelope RiemannHypothesis.EnvelopeDecomposition
open ArithmeticFunction

namespace RiemannHypothesis.PaymentTeeth

/-! ## Piece 0 (PROVED): the zero-entry — the mirror autocorr vanishes at lag `log x` -/

/-- Pointwise: the shifted product of the mirror mode by its full support width is
identically zero (disjoint supports; bump zero at distance = rOut). -/
lemma mirrorMode_prod_shift_zero (x : ℝ) (hx : 1 < x) (w : ℝ) :
    mirrorMode x hx w * mirrorMode x hx (w + Real.log x) = 0 := by
  have hL : 0 < Real.log x := Real.log_pos hx
  simp only [mirrorMode]
  by_cases h : Real.log x / 2 ≤ |w|
  · -- |w| ≥ log x / 2 : the first bump vanishes
    have hb : mirrorBump x hx w = 0 := by
      refine (mirrorBump x hx).zero_of_le_dist ?_
      rw [Real.dist_eq, sub_zero]; exact h
    rw [hb]; ring
  · -- |w| < log x / 2 : the shifted bump vanishes
    push_neg at h
    have hlo : -(Real.log x / 2) < w := (abs_lt.mp h).1
    have h3 : (0 : ℝ) < w + Real.log x := by linarith
    have hb : mirrorBump x hx (w + Real.log x) = 0 := by
      refine (mirrorBump x hx).zero_of_le_dist ?_
      show Real.log x / 2 ≤ dist (w + Real.log x) 0
      rw [Real.dist_eq, sub_zero, abs_of_pos h3]; linarith
    rw [hb]; ring

/-- **PROVED (the zero-entry).** The mirror mode's autocorrelation at lag equal to
its full support width `log x` is exactly zero. (The generic
`autocorr_eq_zero_of_window` needs STRICT `log x < |t|`; this boundary case is
specific to the mirror mode's `zero_of_le_dist` support.) -/
lemma autocorr_mirrorMode_log_self (x : ℝ) (hx : 1 < x) :
    autocorr (mirrorMode x hx) (Real.log x) = 0 := by
  unfold autocorr
  have key : (fun w => mirrorMode x hx w * mirrorMode x hx (w + Real.log x))
      = fun _ => (0 : ℝ) := by
    funext w; exact mirrorMode_prod_shift_zero x hx w
  rw [key]; simp

/-! ## Piece 1 (PROVED): the fixed-tooth-set margin and the two identifications -/

/-- The margin with the comb frozen to the FIXED tooth set `Icc 1 n` (the teeth
`≤ e^{log n}`), the smooth part still moving with `L`. Between the teeth `log n`
and `log (n+1)` this is the honest "old teeth + smooth" function. -/
noncomputable def marginFixed (n : ℕ) (L : ℝ) (hx : 1 < Real.exp L) : ℝ :=
  smoothPart L hx
    - 2 * ∑ m ∈ Finset.Icc 1 n,
        ArithmeticFunction.vonMangoldt m / Real.sqrt m
          * autocorr (mirrorMode (Real.exp L) hx) (Real.log m)

/-- **PROVED.** At the tooth `L = log n` the real margin IS the fixed-tooth-set
margin (the floor `⌊e^{log n}⌋₊ = n` already selects exactly `Icc 1 n`). -/
lemma marginT_eq_marginFixed_left (n : ℕ) (hn : 1 ≤ n)
    (hxn : 1 < Real.exp (Real.log (n : ℝ))) :
    marginT (Real.log (n : ℝ)) = marginFixed n (Real.log (n : ℝ)) hxn := by
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hfloor : ⌊Real.exp (Real.log (n : ℝ))⌋₊ = n := by
    rw [Real.exp_log hnpos, Nat.floor_natCast]
  rw [marginT_eq _ hxn, mirrorMargin'_eq, combPart_eq]
  simp only [marginFixed]
  rw [hfloor]

/-- **PROVED (uses the zero-entry).** At the NEXT tooth `L = log (n+1)` the real
margin equals the SAME fixed-tooth-set margin: the floor jumps to `n+1`, but the
new tooth `n+1` enters with autocorrelation `autocorr (mirrorMode (n+1)) (log(n+1)) = 0`,
so it contributes nothing — the comb is still just `Icc 1 n`. -/
lemma marginT_eq_marginFixed_right (n : ℕ) (hn : 1 ≤ n)
    (hxn1 : 1 < Real.exp (Real.log ((n : ℝ) + 1))) :
    marginT (Real.log ((n : ℝ) + 1)) = marginFixed n (Real.log ((n : ℝ) + 1)) hxn1 := by
  have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hfloor : ⌊Real.exp (Real.log ((n : ℝ) + 1))⌋₊ = n + 1 := by
    rw [Real.exp_log hpos,
      show ((n : ℝ) + 1) = ((n + 1 : ℕ) : ℝ) by push_cast; ring, Nat.floor_natCast]
  rw [marginT_eq _ hxn1, mirrorMargin'_eq, combPart_eq, hfloor,
    Finset.sum_Icc_succ_top (show 1 ≤ n + 1 by omega)]
  -- the new tooth term vanishes by the zero-entry
  have harg : Real.log ((n + 1 : ℕ) : ℝ) = Real.log (Real.exp (Real.log ((n : ℝ) + 1))) := by
    rw [Real.log_exp]; push_cast; ring_nf
  have hzero : ArithmeticFunction.vonMangoldt (n + 1) / Real.sqrt ((n + 1 : ℕ) : ℝ)
      * autocorr (mirrorMode (Real.exp (Real.log ((n : ℝ) + 1))) hxn1)
          (Real.log ((n + 1 : ℕ) : ℝ)) = 0 := by
    rw [harg, autocorr_mirrorMode_log_self, mul_zero]
  rw [hzero, add_zero]
  simp only [marginFixed]

/-! ## Piece 2 (PROVED): the reduction of `envelope_teeth_data` -/

/-- The honest analytic content of F2b, restated in the shape the zero-entry
exposes: on a FIXED tooth set `Icc 1 n` (all teeth `≤ log n`), the smooth part's
growth over `[log n, log(n+1)]` dominates the comb's growth. This is the
`Icc`-fixed real analogue of `EnvelopeDecomposition.smooth_growth_domination`
and, on the sharp closed-form model, exactly
`RiemannHypothesis.PaymentFG.model_smooth_growth_domination` (proved modulo `RiemannHypothesis.PaymentFG.sign_ineq`). No
tooth sits in the OPEN interval `(log n, log(n+1))`, and the endpoint tooth
`n+1` contributes zero — so the strict-gap obstruction of the `Ioc` version is
gone. -/
def BetweenTeethDomination (n₀ : ℕ) : Prop :=
  ∀ n : ℕ, n₀ ≤ n →
    ∀ (hxn : 1 < Real.exp (Real.log (n : ℝ)))
      (hxn1 : 1 < Real.exp (Real.log ((n : ℝ) + 1))),
      marginFixed n (Real.log (n : ℝ)) hxn ≤ marginFixed n (Real.log ((n : ℝ) + 1)) hxn1

/-- **PROVED — THE REDUCTION.** `envelope_teeth_data` follows from ONE anchor value
plus the fixed-tooth-set between-teeth domination. The tooth step
`marginT (log n) ≤ marginT (log (n+1))` is discharged entirely by the zero-entry:
both endpoints equal the fixed-tooth-set margin, whose monotonicity is `hdom`. -/
theorem envelope_teeth_data_of
    (n₀ : ℕ) (c : ℝ) (hc : 0 < c) (hn₀ : 2 ≤ n₀)
    (hanchor : c ≤ marginT (Real.log (n₀ : ℝ)))
    (hdom : BetweenTeethDomination n₀) :
    ∃ (n₀ : ℕ) (c : ℝ), 0 < c ∧ 2 ≤ n₀ ∧
      c ≤ marginT (Real.log n₀) ∧
      (∀ n : ℕ, n₀ ≤ n → marginT (Real.log n) ≤ marginT (Real.log (n + 1))) := by
  refine ⟨n₀, c, hc, hn₀, hanchor, ?_⟩
  intro n hn
  have hn2 : 2 ≤ n := le_trans hn₀ hn
  have hn1 : 1 ≤ n := by omega
  have hxn : 1 < Real.exp (Real.log (n : ℝ)) :=
    Real.one_lt_exp_iff.mpr (Real.log_pos (by exact_mod_cast (show 1 < n by omega)))
  have hxn1 : 1 < Real.exp (Real.log ((n : ℝ) + 1)) :=
    Real.one_lt_exp_iff.mpr (Real.log_pos (by
      have : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
      linarith))
  rw [marginT_eq_marginFixed_left n hn1 hxn, marginT_eq_marginFixed_right n hn1 hxn1]
  exact hdom n hn hxn hxn1

/-! ## Piece 3: the two remaining analytic facts (STUCK, exact statements) -/

/-- **STUCK (F2b anchor — ONE measured point).** The margin clears a positive floor
at some base tooth `n₀ ≥ 2`. This is `script 171`'s measured value (local minimum
`≈ 0.62` at `L ≈ 10`); the closed-form elementary anchor lives on the sharp model
(`RiemannHypothesis.PaymentFG.poleSharp`, `RiemannHypothesis.PaymentFG.combTerm` at `L = log n₀`), the real margin's
arch block being the non-elementary digamma integral. -/
lemma anchor_data : ∃ (n₀ : ℕ) (c : ℝ), 0 < c ∧ 2 ≤ n₀ ∧ c ≤ marginT (Real.log (n₀ : ℝ)) := by
  -- MODEL-LAYER F2b piece (2026-07-05 reconciliation): the real anchor lives in
  -- EnvelopeDecomposition.envelope_teeth_data (:169), the live leaf. This is the
  -- sharp-model decomposition (script 175: model layer ≠ real route). Kept.
  sorry

/-- **STUCK (F2b between-teeth core = shared `sign_ineq`).** The fixed-tooth-set
domination for the real margin. On the sharp model this is
`RiemannHypothesis.PaymentFG.model_smooth_growth_domination` modulo `RiemannHypothesis.PaymentFG.sign_ineq`. -/
lemma between_teeth_domination (n₀ : ℕ) : BetweenTeethDomination n₀ := by
  -- MODEL-LAYER F2b piece (2026-07-05 reconciliation): shares PaymentFG.sign_ineq
  -- (the sharp model). The live real-margin route is EnvelopeDecomposition's
  -- smooth_growth_domination (:130). Kept as the model route; not the live leaf.
  sorry

/-- **ASSEMBLED — the `EnvelopeDecomposition.envelope_teeth_data` statement**, proved
from exactly the two named analytic facts above via the zero-entry reduction. -/
theorem envelope_teeth_data :
    ∃ (n₀ : ℕ) (c : ℝ), 0 < c ∧ 2 ≤ n₀ ∧
      c ≤ marginT (Real.log n₀) ∧
      (∀ n : ℕ, n₀ ≤ n → marginT (Real.log n) ≤ marginT (Real.log (n + 1))) := by
  obtain ⟨n₀, c, hc, hn₀, hanchor⟩ := anchor_data
  exact envelope_teeth_data_of n₀ c hc hn₀ hanchor (between_teeth_domination n₀)

end RiemannHypothesis.PaymentTeeth
