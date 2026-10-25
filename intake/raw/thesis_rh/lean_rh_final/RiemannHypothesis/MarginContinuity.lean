import RiemannHypothesis.EnvelopeDecomposition

/-!
PROBE: feasibility of `marginT_continuousOn_Icc`.
Two questions:
 (A) Is the statement TRUE at teeth? -> prove autocorr(mirrorMode x)(log x) = 0.
 (B) Is block (i) (poleMoment continuity in L) tractable via ContDiff.contDiffBump?
-/

namespace ProbeMarginCont

open MeasureTheory RiemannHypothesis RiemannHypothesis.Payment

/-- (A) The tooth term vanishes: at lag exactly `log x`, the mirror mode's
autocorrelation is zero (the taper vanishes at the box edge `±(log x)/2`, so the
two shifted copies never overlap on positive measure). This is what makes
`marginT` continuous across teeth `L = log k`. -/
theorem autocorr_mirrorMode_at_boundary (x : ℝ) (hx : 1 < x) :
    autocorr (mirrorMode x hx) (Real.log x) = 0 := by
  have hL : 0 < Real.log x := Real.log_pos hx
  unfold autocorr
  have key : (fun w => mirrorMode x hx w * mirrorMode x hx (w + Real.log x))
      = fun _ => (0 : ℝ) := by
    funext w
    unfold mirrorMode
    by_cases hw : Real.log x / 2 ≤ |w|
    · -- outer: first factor's bump is 0
      have hz : mirrorBump x hx w = 0 := by
        refine (mirrorBump x hx).zero_of_le_dist ?_
        show Real.log x / 2 ≤ dist w 0
        rw [Real.dist_eq, sub_zero]; exact hw
      rw [hz]; ring
    · -- inner: |w| < L/2 ⟹ w+L > L/2 ⟹ second factor's bump is 0
      push_neg at hw
      have hwlow : -(Real.log x / 2) < w := (abs_lt.mp hw).1
      have hz : mirrorBump x hx (w + Real.log x) = 0 := by
        refine (mirrorBump x hx).zero_of_le_dist ?_
        show Real.log x / 2 ≤ dist (w + Real.log x) 0
        rw [Real.dist_eq, sub_zero]
        have hpos : 0 < w + Real.log x := by linarith
        rw [abs_of_pos hpos]; linarith
      rw [hz]; ring
  rw [key]; simp

end ProbeMarginCont

namespace ProbeBlockI

open MeasureTheory RiemannHypothesis RiemannHypothesis.Payment
open RiemannHypothesis.EnvelopeDecomposition

/-- (B) Linchpin test for block (i): a TOTAL clamped bump family, continuous in L,
agreeing with `mirrorBump (exp L)` on `[a,b]`. Validates that
`ContDiff.contDiffBump` supplies the bump's parameter-continuity. -/
noncomputable def bumpFam (a : ℝ) (ha : 0 < a) (L : ℝ) : ContDiffBump (0 : ℝ) :=
  ⟨max (a / 4) (L / 2 - min (L / 4) (3 / 20)), max (a / 2) (L / 2),
    lt_of_lt_of_le (by positivity) (le_max_left _ _),
    by
      rcases le_or_gt (L / 2 - min (L / 4) (3 / 20)) (a / 4) with h | h
      · rw [max_eq_left h]
        exact lt_of_lt_of_le (by linarith) (le_max_left _ _)
      · rw [max_eq_right h.le]
        have hLpos : 0 < L := by
          by_contra hle; push_neg at hle
          have : min (L / 4) (3 / 20 : ℝ) = L / 4 := min_eq_left (by linarith)
          rw [this] at h; linarith
        have hmin : 0 < min (L / 4) (3 / 20 : ℝ) := lt_min (by linarith) (by norm_num)
        exact lt_of_lt_of_le (by linarith) (le_max_right _ _)⟩

/-- The clamped family's coercion is continuous jointly (hence in L for fixed w). -/
example (a : ℝ) (ha : 0 < a) (w : ℝ) :
    Continuous (fun L => bumpFam a ha L w) := by
  have hcenter : ContDiff ℝ 0 (fun _ : ℝ => (0 : ℝ)) := contDiff_const
  have hrIn : ContDiff ℝ 0 (fun L => (bumpFam a ha L).rIn) :=
    contDiff_zero.mpr (by unfold bumpFam; fun_prop)
  have hrOut : ContDiff ℝ 0 (fun L => (bumpFam a ha L).rOut) :=
    contDiff_zero.mpr (by unfold bumpFam; fun_prop)
  have hg : ContDiff ℝ 0 (fun _ : ℝ => w) := contDiff_const
  exact (ContDiff.contDiffBump (n := 0) hcenter hrIn hrOut hg).continuous

end ProbeBlockI

namespace ProbeBlockIII

open MeasureTheory RiemannHypothesis RiemannHypothesis.Payment
open RiemannHypothesis.EnvelopeDecomposition
open scoped ArithmeticFunction

/-- The load-bearing term-vanishing fact for (C). -/
theorem comb_term_zero_past_window (L : ℝ) (hx : 1 < Real.exp L) (n : ℕ)
    (hn : ⌊Real.exp L⌋₊ < n) :
    Λ n / Real.sqrt (n : ℝ) * autocorr (mirrorMode (Real.exp L) hx) (Real.log n) = 0 := by
  have hwin : IsWindow (Real.exp L) (mirrorMode (Real.exp L) hx) :=
    isWindow_mirrorMode (Real.exp L) hx
  have hnpos : 0 < n := lt_of_le_of_lt (Nat.zero_le _) hn
  have hnexp : (Real.exp L : ℝ) < n := by
    have h1 : Real.exp L < (⌊Real.exp L⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
    have h2 : (⌊Real.exp L⌋₊ : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hlogn : Real.log (Real.exp L) < Real.log n :=
    Real.log_lt_log (Real.exp_pos L) hnexp
  have hlt : Real.log (Real.exp L) < |Real.log (n : ℝ)| := by
    have hnge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnpos
    rw [abs_of_nonneg (Real.log_nonneg hnge1)]
    exact hlogn
  rw [autocorr_eq_zero_of_window (Real.exp L) hx (mirrorMode (Real.exp L) hx) hwin
    (Real.log n) hlt, mul_zero]

/-- (C) Block (iii): the floor jump is a RED HERRING. On `[a,b]` the comb sum
equals a FIXED-length sum (up to `N = ⌊exp b⌋`), because every term with
`n > ⌊exp L⌋` already vanishes (`autocorr` past the window is zero). Hence
`combPart` is a finite sum of continuous functions — no floor discontinuity. -/
theorem combSum_eq_fixed (a b : ℝ) (L : ℝ) (hL : L ∈ Set.Icc a b)
    (hx : 1 < Real.exp L) :
    ∑ n ∈ Finset.Icc 1 ⌊Real.exp L⌋₊,
        Λ n / Real.sqrt (n : ℝ) * autocorr (mirrorMode (Real.exp L) hx) (Real.log n)
      = ∑ n ∈ Finset.Icc 1 ⌊Real.exp b⌋₊,
        Λ n / Real.sqrt (n : ℝ) * autocorr (mirrorMode (Real.exp L) hx) (Real.log n) := by
  have hLb : L ≤ b := hL.2
  have hsub : Finset.Icc 1 ⌊Real.exp L⌋₊ ⊆ Finset.Icc 1 ⌊Real.exp b⌋₊ :=
    Finset.Icc_subset_Icc_right (Nat.floor_le_floor (Real.exp_le_exp.mpr hLb))
  refine Finset.sum_subset hsub (fun n hn hnL => ?_)
  have h1n : 1 ≤ n := (Finset.mem_Icc.mp hn).1
  have hgt : ⌊Real.exp L⌋₊ < n := by
    rcases Nat.lt_or_ge ⌊Real.exp L⌋₊ n with h | h
    · exact h
    · exact absurd (Finset.mem_Icc.mpr ⟨h1n, h⟩) hnL
  exact comb_term_zero_past_window L hx n hgt

end ProbeBlockIII
