import OneSidedProjectedMellin
import NonnegativeMellinBoundary
import RealZetaNonvanishing
import ProjectedMultiplierIntegral
import ProjectedHolomorphicRH

/-!
V305 composition. Release acceptance requires a fresh combined build,
transitive axiom audit and independent review.

The only arithmetic premise is the literal one-sided two-width bound
`OneSidedProjectedTwoWidthBound sigma` with `sigma = 1 ∨ sigma = -1`.
No absolute bound on the reader is assumed anywhere in this file.

Layout: this file contains both the Y-continuation argument (nonnegative tail
amplitude, entire relation, Supplier A boundary theorem, transfer back to the
signed reader, holomorphy of the product continuation on `Re s > 1/2`) and the
final endpoint, which mirrors V298 `ProjectedRH.lean` with the H-free
`hG` and `hseries` premises.

The `-- UNCERTAIN` annotations preserve draft-stage elaboration notes;
the frozen development source compiled successfully before this release stage.
-/

noncomputable section
open Complex Filter Topology Set MeasureTheory Asymptotics

namespace DesertTargetAudit.V305
open V298 V298.Continuum V298.Mellin

/-! ### A real-valued copy of the cut reader -/

/-- The cut reader as a real function; `cutY w x` is its complex cast. -/
def cutYReal (w x : ℝ) : ℝ := if 1 < x then Y x w else 0

theorem cutY_eq_ofReal_cutYReal (w x : ℝ) : cutY w x = (cutYReal w x : ℂ) := by
  by_cases hx : 1 < x
  · rw [cutY_eq hx, cutYReal, if_pos hx]
  · rw [cutY_eq_zero (not_lt.mp hx), cutYReal, if_neg hx, Complex.ofReal_zero]

/-- Measurable real functions bounded on every left ray are locally integrable. -/
theorem locallyIntegrable_of_abs_le_on_Iic {f : ℝ → ℝ} (hm : Measurable f)
    (hb : ∀ R : ℝ, ∃ B : ℝ, ∀ x : ℝ, x ≤ R → |f x| ≤ B) : LocallyIntegrable f := by
  intro x
  obtain ⟨B, hB⟩ := hb (x + 1)
  refine ⟨Metric.ball x 1, Metric.ball_mem_nhds x one_pos, ?_⟩
  refine Measure.integrableOn_of_bounded (M := B) ?_ hm.aestronglyMeasurable ?_
  · rw [Real.volume_ball]
    exact ENNReal.ofReal_ne_top
  · apply ae_restrict_of_forall_mem measurableSet_ball
    intro y hy
    rw [Real.norm_eq_abs]
    apply hB
    have ht := Metric.mem_ball.mp hy
    rw [Real.dist_eq] at ht
    linarith [(abs_lt.mp ht).2]

theorem locallyIntegrable_cutYReal {w : ℝ} (hw1 : 1 ≤ w) :
    LocallyIntegrable (cutYReal w) := by
  refine locallyIntegrable_of_abs_le_on_Iic ?_ ?_
  · exact Measurable.ite measurableSet_Ioi (measurable_Y w) measurable_const
  · intro R
    obtain ⟨B, _, hB⟩ := cutY_bound hw1 R
    refine ⟨B, fun x hxR => ?_⟩
    have hx := hB x hxR
    rwa [cutY_eq_ofReal_cutYReal, Complex.norm_real, Real.norm_eq_abs] at hx

/-- The reader transform is literally Supplier A's tail transform of the real
cut reader; no integrability is used, since both sides vanish on `(0, 1]`. -/
theorem mellinReader_eq_tailMellin_cutYReal (w : ℝ) (s : ℂ) :
    mellinReader w s = tailMellin (cutYReal w) s := by
  have hexp : (1 / 2 : ℂ) - s - 1 = -s - (1 / 2 : ℂ) := by ring
  have hfun : (fun t : ℝ => (t : ℂ) ^ ((1 / 2 : ℂ) - s - 1) • cutY w t) =
      (Ioi (1 : ℝ)).indicator
        (fun x : ℝ => (x : ℂ) ^ (-s - (1 / 2 : ℂ)) * (cutYReal w x : ℂ)) := by
    funext t
    by_cases ht : 1 < t
    · rw [Set.indicator_of_mem (show t ∈ Ioi (1 : ℝ) from ht), cutY_eq_ofReal_cutYReal,
        smul_eq_mul, hexp]
    · rw [Set.indicator_of_notMem (show t ∉ Ioi (1 : ℝ) from ht),
        cutY_eq_zero (not_lt.mp ht), smul_zero]
  have hsub : Ioi (1 : ℝ) ⊆ Ioi 0 := Ioi_subset_Ioi zero_le_one
  calc mellinReader w s = ∫ t : ℝ in Ioi 0, (t : ℂ) ^ ((1 / 2 : ℂ) - s - 1) • cutY w t := rfl
    _ = ∫ t : ℝ in Ioi 0, (Ioi (1 : ℝ)).indicator
          (fun x : ℝ => (x : ℂ) ^ (-s - (1 / 2 : ℂ)) * (cutYReal w x : ℂ)) t := by
        rw [hfun]
    _ = ∫ x : ℝ in Ioi 1, (x : ℂ) ^ (-s - (1 / 2 : ℂ)) * (cutYReal w x : ℂ) := by
        rw [setIntegral_indicator measurableSet_Ioi, Set.inter_eq_right.mpr hsub]

theorem integrableOn_cutYReal_of_mellinConvergent {w : ℝ} {s : ℂ}
    (hc : MellinConvergent (cutY w) ((1 / 2 : ℂ) - s)) :
    IntegrableOn (fun x : ℝ => (x : ℂ) ^ (-s - (1 / 2 : ℂ)) * (cutYReal w x : ℂ))
      (Ioi 1) := by
  have hexp : (1 / 2 : ℂ) - s - 1 = -s - (1 / 2 : ℂ) := by ring
  have hc' : IntegrableOn (fun t : ℝ => (t : ℂ) ^ ((1 / 2 : ℂ) - s - 1) • cutY w t)
      (Ioi 0) := hc
  refine (hc'.mono_set (Ioi_subset_Ioi zero_le_one)).congr_fun ?_ measurableSet_Ioi
  intro x _
  show (x : ℂ) ^ ((1 / 2 : ℂ) - s - 1) • cutY w x =
    (x : ℂ) ^ (-s - (1 / 2 : ℂ)) * (cutYReal w x : ℂ)
  rw [cutY_eq_ofReal_cutYReal, smul_eq_mul, hexp]

/-- Signed holomorphy of the reader from Mellin convergence on a half-plane,
via Supplier A's signed interface (no sign hypothesis). -/
theorem differentiableOn_mellinReader_of_mellinConvergent {w : ℝ} (hw1 : 1 ≤ w) (b : ℝ)
    (hconv : ∀ s : ℂ, b < s.re → MellinConvergent (cutY w) ((1 / 2 : ℂ) - s)) :
    DifferentiableOn ℂ (mellinReader w) {s : ℂ | b < s.re} := by
  have heq : mellinReader w = tailMellin (cutYReal w) :=
    funext (mellinReader_eq_tailMellin_cutYReal w)
  rw [heq]
  exact differentiableOn_tailMellin_of_integrable (cutYReal w) b
    ((locallyIntegrable_cutYReal hw1).locallyIntegrableOn _)
    (fun s hs => integrableOn_cutYReal_of_mellinConvergent (hconv s hs))

/-! ### The nonnegative one-sided tail amplitude -/

/-- `h(x) = C x^ε - sigma Y_w(x)` for `x ≥ A`, and `0` below `A`. -/
def oneSidedTail (sigma C ε A w : ℝ) (x : ℝ) : ℝ :=
  if A ≤ x then C * x ^ ε - sigma * Y x w else 0

theorem oneSidedTail_nonneg {sigma C ε A w : ℝ}
    (hbound : ∀ x : ℝ, A ≤ x → sigma * Y x w ≤ C * x ^ ε) (x : ℝ) :
    0 ≤ oneSidedTail sigma C ε A w x := by
  unfold oneSidedTail
  split_ifs with hx
  · linarith [hbound x hx]
  · exact le_rfl

theorem locallyIntegrable_oneSidedTail {sigma C ε A w : ℝ} (hw1 : 1 ≤ w) (hε : 0 ≤ ε)
    (hA1 : 1 < A) : LocallyIntegrable (oneSidedTail sigma C ε A w) := by
  refine locallyIntegrable_of_abs_le_on_Iic ?_ ?_
  · have hf : Measurable (fun x : ℝ => C * x ^ ε - sigma * Y x w) :=
      (measurable_const.mul (measurable_id'.pow_const ε)).sub
        ((measurable_Y w).const_mul sigma)
    -- UNCERTAIN: unification of `{a | A ≤ a}` with `Ici A` (same pattern as V298
    -- `measurable_cutY` with `measurableSet_Ioi`).
    exact Measurable.ite measurableSet_Ici hf measurable_const
  · intro R
    obtain ⟨B, hB0, hB⟩ := cutY_bound hw1 R
    refine ⟨|C| * |R| ^ ε + |sigma| * B, fun x hxR => ?_⟩
    have hnn : 0 ≤ |C| * |R| ^ ε + |sigma| * B :=
      add_nonneg (mul_nonneg (abs_nonneg C) (Real.rpow_nonneg (abs_nonneg R) ε))
        (mul_nonneg (abs_nonneg sigma) hB0)
    by_cases hx : A ≤ x
    · have hx1 : 1 < x := lt_of_lt_of_le hA1 hx
      have hx0 : 0 < x := by linarith
      have hY : |Y x w| ≤ B := by
        have h0 := hB x hxR
        rwa [cutY_eq hx1, Complex.norm_real, Real.norm_eq_abs] at h0
      have hp : x ^ ε ≤ |R| ^ ε :=
        Real.rpow_le_rpow hx0.le (hxR.trans (le_abs_self R)) hε
      have hp0 : 0 ≤ x ^ ε := Real.rpow_nonneg hx0.le ε
      have h1 : |C * x ^ ε| ≤ |C| * |R| ^ ε := by
        rw [abs_mul, abs_of_nonneg hp0]
        exact mul_le_mul_of_nonneg_left hp (abs_nonneg C)
      have h2 : |sigma * Y x w| ≤ |sigma| * B := by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left hY (abs_nonneg sigma)
      rw [oneSidedTail, if_pos hx]
      obtain ⟨h1a, h1b⟩ := abs_le.mp h1
      obtain ⟨h2a, h2b⟩ := abs_le.mp h2
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    · rw [oneSidedTail, if_neg hx, abs_zero]
      exact hnn

/-! ### The exact power tail -/

theorem tail_cpow_mul_rpow {ε b x : ℝ} (hb : b = 1 / 2 + ε) (hx : 0 < x) (s : ℂ) :
    (x : ℂ) ^ (-s - (1 / 2 : ℂ)) * ((x ^ ε : ℝ) : ℂ) = (x : ℂ) ^ ((b : ℂ) - s - 1) := by
  rw [Complex.ofReal_cpow hx.le,
    ← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hx.ne')]
  congr 1
  rw [hb]
  push_cast
  ring

theorem integrableOn_Ici_tailPower {ε b A : ℝ} (hb : b = 1 / 2 + ε) (hA0 : 0 < A)
    {s : ℂ} (hbs : b < s.re) :
    IntegrableOn (fun x : ℝ => (x : ℂ) ^ (-s - (1 / 2 : ℂ)) * ((x ^ ε : ℝ) : ℂ))
      (Ici A) := by
  have ha : ((b : ℂ) - s - 1).re < -1 := by
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.one_re]
    linarith
  have hI : IntegrableOn (fun x : ℝ => (x : ℂ) ^ ((b : ℂ) - s - 1)) (Ici A) :=
    (integrableOn_Ioi_cpow_of_lt ha hA0).congr_set_ae Ioi_ae_eq_Ici.symm
  refine hI.congr_fun ?_ measurableSet_Ici
  intro x hx
  exact (tail_cpow_mul_rpow hb (lt_of_lt_of_le hA0 hx) s).symm

/-- `∫_{x ≥ A} x^(ε - s - 1/2) dx = A^(b - s) / (s - b)` for `Re s > b = 1/2 + ε`. -/
theorem integral_Ici_tailPower {ε b A : ℝ} (hb : b = 1 / 2 + ε) (hA0 : 0 < A)
    {s : ℂ} (hbs : b < s.re) :
    (∫ x : ℝ in Ici A, (x : ℂ) ^ (-s - (1 / 2 : ℂ)) * ((x ^ ε : ℝ) : ℂ)) =
      (A : ℂ) ^ ((b : ℂ) - s) / (s - b) := by
  have ha : ((b : ℂ) - s - 1).re < -1 := by
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.one_re]
    linarith
  calc (∫ x : ℝ in Ici A, (x : ℂ) ^ (-s - (1 / 2 : ℂ)) * ((x ^ ε : ℝ) : ℂ))
      = ∫ x : ℝ in Ici A, (x : ℂ) ^ ((b : ℂ) - s - 1) :=
        setIntegral_congr_fun measurableSet_Ici
          (fun x hx => tail_cpow_mul_rpow hb (lt_of_lt_of_le hA0 hx) s)
    _ = ∫ x : ℝ in Ioi A, (x : ℂ) ^ ((b : ℂ) - s - 1) := integral_Ici_eq_integral_Ioi
    _ = -(A : ℂ) ^ ((b : ℂ) - s - 1 + 1) / ((b : ℂ) - s - 1 + 1) :=
        integral_Ioi_cpow_of_lt ha hA0
    _ = (A : ℂ) ^ ((b : ℂ) - s) / (s - b) := by
        rw [show (b : ℂ) - s - 1 + 1 = (b : ℂ) - s by ring, neg_div, ← div_neg, neg_sub]

/-! ### Tail integrand algebra -/

theorem tail_integrand_eq_indicator (sigma C ε A w : ℝ) (s : ℂ) :
    (fun x : ℝ => (x : ℂ) ^ (-s - (1 / 2 : ℂ)) * (oneSidedTail sigma C ε A w x : ℂ)) =
      (Ici A).indicator (fun x : ℝ =>
        (x : ℂ) ^ (-s - (1 / 2 : ℂ)) * ((C * x ^ ε - sigma * Y x w : ℝ) : ℂ)) := by
  funext x
  by_cases hx : A ≤ x
  · rw [Set.indicator_of_mem (show x ∈ Ici A from hx), oneSidedTail, if_pos hx]
  · rw [Set.indicator_of_notMem (show x ∉ Ici A from hx), oneSidedTail, if_neg hx,
      Complex.ofReal_zero, mul_zero]

theorem tail_integrand_split (sigma C ε w : ℝ) (s : ℂ) :
    (fun x : ℝ => (x : ℂ) ^ (-s - (1 / 2 : ℂ)) * ((C * x ^ ε - sigma * Y x w : ℝ) : ℂ)) =
      fun x : ℝ => (C : ℂ) * ((x : ℂ) ^ (-s - (1 / 2 : ℂ)) * ((x ^ ε : ℝ) : ℂ)) -
        (sigma : ℂ) * ((x : ℂ) ^ (-s - (1 / 2 : ℂ)) * (Y x w : ℂ)) := by
  funext x
  rw [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_mul]
  ring

/-- The tail amplitude converges wherever the signed tail of `Y` does, for `Re s > b`. -/
theorem integrableOn_oneSidedTail_of_Ytail {sigma C ε A b w : ℝ} (hA1 : 1 < A)
    (hb : b = 1 / 2 + ε) {s : ℂ} (hbs : b < s.re)
    (hY : IntegrableOn (fun x : ℝ => (x : ℂ) ^ (-s - (1 / 2 : ℂ)) * (Y x w : ℂ)) (Ici A)) :
    IntegrableOn (fun x : ℝ => (x : ℂ) ^ (-s - (1 / 2 : ℂ)) *
      (oneSidedTail sigma C ε A w x : ℂ)) (Ioi 1) := by
  have hA0 : 0 < A := by linarith
  have hpow := integrableOn_Ici_tailPower (ε := ε) hb hA0 hbs
  have hg : IntegrableOn (fun x : ℝ => (x : ℂ) ^ (-s - (1 / 2 : ℂ)) *
      ((C * x ^ ε - sigma * Y x w : ℝ) : ℂ)) (Ici A) := by
    rw [tail_integrand_split sigma C ε w s]
    exact Integrable.sub (Integrable.const_mul hpow (C : ℂ))
      (Integrable.const_mul hY (sigma : ℂ))
  rw [tail_integrand_eq_indicator sigma C ε A w s]
  exact ((integrable_indicator_iff measurableSet_Ici).mpr hg).integrableOn

/-- Exact tail transform: `C A^(b-s)/(s-b) - sigma ∫_{x ≥ A} x^(-s-1/2) Y_w(x) dx`. -/
theorem tailMellin_oneSidedTail_eq {sigma C ε A b w : ℝ} (hA1 : 1 < A)
    (hb : b = 1 / 2 + ε) {s : ℂ} (hbs : b < s.re)
    (hY : IntegrableOn (fun x : ℝ => (x : ℂ) ^ (-s - (1 / 2 : ℂ)) * (Y x w : ℂ)) (Ici A)) :
    tailMellin (oneSidedTail sigma C ε A w) s =
      (C : ℂ) * ((A : ℂ) ^ ((b : ℂ) - s) / (s - b)) -
        (sigma : ℂ) * ∫ x : ℝ in Ici A, (x : ℂ) ^ (-s - (1 / 2 : ℂ)) * (Y x w : ℂ) := by
  have hA0 : 0 < A := by linarith
  have hpow := integrableOn_Ici_tailPower (ε := ε) hb hA0 hbs
  have hsub : Ici A ⊆ Ioi (1 : ℝ) := Ici_subset_Ioi.mpr hA1
  show (∫ x : ℝ in Ioi 1, (x : ℂ) ^ (-s - (1 / 2 : ℂ)) *
    (oneSidedTail sigma C ε A w x : ℂ)) = _
  -- UNCERTAIN: the two `integral_const_mul` rewrites are expected to hit the
  -- `C` and `sigma` terms in either order.
  rw [tail_integrand_eq_indicator sigma C ε A w s, setIntegral_indicator measurableSet_Ici,
    Set.inter_eq_right.mpr hsub, tail_integrand_split sigma C ε w s,
    integral_sub (Integrable.const_mul hpow (C : ℂ)) (Integrable.const_mul hY (sigma : ℂ)),
    integral_const_mul, integral_const_mul, integral_Ici_tailPower hb hA0 hbs]

/-! ### Splitting the reader at the fixed cutoff `A` -/

theorem cutY_integrand_split (w : ℝ) {A : ℝ} (hA1 : 1 < A) (s : ℂ) :
    (fun t : ℝ => (t : ℂ) ^ ((1 / 2 : ℂ) - s - 1) • cutY w t) =
      fun t : ℝ => (t : ℂ) ^ ((1 / 2 : ℂ) - s - 1) • compactCutY w A t +
        (Ici A).indicator (fun x : ℝ => (x : ℂ) ^ (-s - (1 / 2 : ℂ)) * (Y x w : ℂ)) t := by
  have hexp : (1 / 2 : ℂ) - s - 1 = -s - (1 / 2 : ℂ) := by ring
  funext t
  by_cases ht : A ≤ t
  · have ht1 : 1 < t := lt_of_lt_of_le hA1 ht
    have hc0 : compactCutY w A t = 0 :=
      Set.indicator_of_notMem (show t ∉ Iio A from not_lt.mpr ht) _
    rw [hc0, smul_zero, zero_add, Set.indicator_of_mem (show t ∈ Ici A from ht),
      cutY_eq ht1, smul_eq_mul, hexp]
  · have hc : compactCutY w A t = cutY w t :=
      Set.indicator_of_mem (show t ∈ Iio A from not_le.mp ht) _
    rw [hc, Set.indicator_of_notMem (show t ∉ Ici A from ht), add_zero]

theorem mellinConvergent_cutY_of_Ytail {w A : ℝ} (hw1 : 1 ≤ w) (hA1 : 1 < A) {s : ℂ}
    (hY : IntegrableOn (fun x : ℝ => (x : ℂ) ^ (-s - (1 / 2 : ℂ)) * (Y x w : ℂ)) (Ici A)) :
    MellinConvergent (cutY w) ((1 / 2 : ℂ) - s) := by
  have hcomp : IntegrableOn
      (fun t : ℝ => (t : ℂ) ^ ((1 / 2 : ℂ) - s - 1) • compactCutY w A t) (Ioi 0) :=
    mellinConvergent_compactCutY hw1 A s
  have hind : IntegrableOn ((Ici A).indicator
      (fun x : ℝ => (x : ℂ) ^ (-s - (1 / 2 : ℂ)) * (Y x w : ℂ))) (Ioi 0) :=
    ((integrable_indicator_iff measurableSet_Ici).mpr hY).integrableOn
  show IntegrableOn (fun t : ℝ => (t : ℂ) ^ ((1 / 2 : ℂ) - s - 1) • cutY w t) (Ioi 0)
  rw [cutY_integrand_split w hA1 s]
  exact Integrable.add hcomp hind

/-- `mellinReader = J + (literal tail at A)`, with `J = compactJ`. -/
theorem mellinReader_eq_compactJ_add_Ytail {w A : ℝ} (hw1 : 1 ≤ w) (hA1 : 1 < A) {s : ℂ}
    (hY : IntegrableOn (fun x : ℝ => (x : ℂ) ^ (-s - (1 / 2 : ℂ)) * (Y x w : ℂ)) (Ici A)) :
    mellinReader w s = mellin (compactCutY w A) ((1 / 2 : ℂ) - s) +
      ∫ x : ℝ in Ici A, (x : ℂ) ^ (-s - (1 / 2 : ℂ)) * (Y x w : ℂ) := by
  have hsub : Ici A ⊆ Ioi (0 : ℝ) := Ici_subset_Ioi.mpr (by linarith)
  have hcomp : IntegrableOn
      (fun t : ℝ => (t : ℂ) ^ ((1 / 2 : ℂ) - s - 1) • compactCutY w A t) (Ioi 0) :=
    mellinConvergent_compactCutY hw1 A s
  have hind : IntegrableOn ((Ici A).indicator
      (fun x : ℝ => (x : ℂ) ^ (-s - (1 / 2 : ℂ)) * (Y x w : ℂ))) (Ioi 0) :=
    ((integrable_indicator_iff measurableSet_Ici).mpr hY).integrableOn
  calc mellinReader w s = ∫ t : ℝ in Ioi 0, (t : ℂ) ^ ((1 / 2 : ℂ) - s - 1) • cutY w t := rfl
    _ = ∫ t : ℝ in Ioi 0, ((t : ℂ) ^ ((1 / 2 : ℂ) - s - 1) • compactCutY w A t +
          (Ici A).indicator
            (fun x : ℝ => (x : ℂ) ^ (-s - (1 / 2 : ℂ)) * (Y x w : ℂ)) t) := by
        rw [cutY_integrand_split w hA1 s]
    _ = (∫ t : ℝ in Ioi 0, (t : ℂ) ^ ((1 / 2 : ℂ) - s - 1) • compactCutY w A t) +
          ∫ t : ℝ in Ioi 0, (Ici A).indicator
            (fun x : ℝ => (x : ℂ) ^ (-s - (1 / 2 : ℂ)) * (Y x w : ℂ)) t :=
        integral_add hcomp hind
    _ = (∫ t : ℝ in Ioi 0, (t : ℂ) ^ ((1 / 2 : ℂ) - s - 1) • compactCutY w A t) +
          ∫ x : ℝ in Ici A, (x : ℂ) ^ (-s - (1 / 2 : ℂ)) * (Y x w : ℂ) := by
        rw [setIntegral_indicator measurableSet_Ici, Set.inter_eq_right.mpr hsub]

theorem integrableOn_Ytail_of_mellinConvergent {w A : ℝ} (hA1 : 1 < A) {s : ℂ}
    (hc : MellinConvergent (cutY w) ((1 / 2 : ℂ) - s)) :
    IntegrableOn (fun x : ℝ => (x : ℂ) ^ (-s - (1 / 2 : ℂ)) * (Y x w : ℂ)) (Ici A) := by
  have hexp : (1 / 2 : ℂ) - s - 1 = -s - (1 / 2 : ℂ) := by ring
  have hc' : IntegrableOn (fun t : ℝ => (t : ℂ) ^ ((1 / 2 : ℂ) - s - 1) • cutY w t)
      (Ioi 0) := hc
  refine (hc'.mono_set (Ici_subset_Ioi.mpr (by linarith : (0 : ℝ) < A))).congr_fun ?_
    measurableSet_Ici
  intro x hx
  have hx1 : 1 < x := lt_of_lt_of_le hA1 hx
  show (x : ℂ) ^ ((1 / 2 : ℂ) - s - 1) • cutY w x =
    (x : ℂ) ^ (-s - (1 / 2 : ℂ)) * (Y x w : ℂ)
  rw [cutY_eq hx1, smul_eq_mul, hexp]

/-- Transfer back to the signed reader. On `x ≥ A`, exactly
`Y = sigma (C x^ε - h)` because `sigma^2 = 1`; no absolute bound is used. -/
theorem integrableOn_Ytail_of_oneSidedTail {sigma C ε A b w : ℝ}
    (hsigma : sigma = 1 ∨ sigma = -1) (hA1 : 1 < A) (hb : b = 1 / 2 + ε)
    {s : ℂ} (hbs : b < s.re)
    (hamp : IntegrableOn (fun x : ℝ => (x : ℂ) ^ (-s - (1 / 2 : ℂ)) *
      (oneSidedTail sigma C ε A w x : ℂ)) (Ioi 1)) :
    IntegrableOn (fun x : ℝ => (x : ℂ) ^ (-s - (1 / 2 : ℂ)) * (Y x w : ℂ)) (Ici A) := by
  have hA0 : 0 < A := by linarith
  have hsig2 : (sigma : ℂ) ^ 2 = 1 := by
    rcases hsigma with rfl | rfl <;> norm_num
  have hpow := integrableOn_Ici_tailPower (ε := ε) hb hA0 hbs
  have hI : IntegrableOn (fun x : ℝ => (sigma : ℂ) *
      ((C : ℂ) * ((x : ℂ) ^ (-s - (1 / 2 : ℂ)) * ((x ^ ε : ℝ) : ℂ)) -
        (x : ℂ) ^ (-s - (1 / 2 : ℂ)) * (oneSidedTail sigma C ε A w x : ℂ))) (Ici A) :=
    Integrable.const_mul (Integrable.sub (Integrable.const_mul hpow (C : ℂ))
      (hamp.mono_set (Ici_subset_Ioi.mpr hA1))) (sigma : ℂ)
  refine hI.congr_fun ?_ measurableSet_Ici
  intro x hx
  have hxA : A ≤ x := hx
  show (sigma : ℂ) *
      ((C : ℂ) * ((x : ℂ) ^ (-s - (1 / 2 : ℂ)) * ((x ^ ε : ℝ) : ℂ)) -
        (x : ℂ) ^ (-s - (1 / 2 : ℂ)) * (oneSidedTail sigma C ε A w x : ℂ)) =
    (x : ℂ) ^ (-s - (1 / 2 : ℂ)) * (Y x w : ℂ)
  rw [oneSidedTail, if_pos hxA, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_mul]
  linear_combination ((x : ℂ) ^ (-s - (1 / 2 : ℂ)) * (Y x w : ℂ)) * hsig2

/-! ### The entire functions `P` and `Q` -/

/-- `P(s) = (s - b) Z(s)`. -/
def oneSidedP (b : ℝ) (z : ℂ) : ℂ := (z - (b : ℂ)) * Generations.zetaReg z

/-- `Q(s) = C A^(b-s) Z(s) + sigma (s-b) [M(s) Z'(s) + Z(s) (M(s) S(s) + c(s) + J(s))]`,
with `M(s) = integralMultiplier w (s-1)`, `c = correction w` (including `n = 1`)
and `J(s) = mellin (compactCutY w A) (1/2 - s)`. -/
def oneSidedQ (sigma C A b w : ℝ) (z : ℂ) : ℂ :=
  (C : ℂ) * (A : ℂ) ^ ((b : ℂ) - z) * Generations.zetaReg z +
    (sigma : ℂ) * (z - (b : ℂ)) *
      (integralMultiplier w (z - 1) * deriv Generations.zetaReg z +
        Generations.zetaReg z * (integralMultiplier w (z - 1) * Generations.zetaSing z +
          correction w z + mellin (compactCutY w A) ((1 / 2 : ℂ) - z)))

theorem differentiable_oneSidedP (b : ℝ) : Differentiable ℂ (oneSidedP b) := by
  have key := ((differentiable_id : Differentiable ℂ (id : ℂ → ℂ)).sub_const (b : ℂ)).mul
    Generations.differentiable_zetaReg
  exact key

theorem differentiable_oneSidedQ {sigma C A b w : ℝ} (hw1 : 1 ≤ w) (hA0 : 0 < A) :
    Differentiable ℂ (oneSidedQ sigma C A b w) := by
  have hA : (A : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hA0.ne'
  have hid : Differentiable ℂ (id : ℂ → ℂ) := differentiable_id
  have hApow : Differentiable ℂ (fun z : ℂ => (A : ℂ) ^ ((b : ℂ) - z)) :=
    ((differentiable_const (b : ℂ)).sub hid).const_cpow (Or.inl hA)
  have hM : Differentiable ℂ (fun z : ℂ => integralMultiplier w (z - 1)) :=
    (differentiable_integralMultiplier hw1).comp (hid.sub_const (1 : ℂ))
  have hZ := Generations.differentiable_zetaReg
  have hZ' : Differentiable ℂ (deriv Generations.zetaReg) := fun z =>
    (Generations.differentiable_zetaReg.analyticAt z).deriv.differentiableAt
  have hS := Generations.differentiable_zetaSing
  have hc := differentiable_correction w
  have hJ := differentiable_compactJ hw1 A
  have hlin : Differentiable ℂ (fun z : ℂ => z - (b : ℂ)) := hid.sub_const (b : ℂ)
  have hCc : Differentiable ℂ (fun _ : ℂ => (C : ℂ)) := differentiable_const _
  have hsc : Differentiable ℂ (fun _ : ℂ => (sigma : ℂ)) := differentiable_const _
  have key := ((hCc.mul hApow).mul hZ).add
    ((hsc.mul hlin).mul ((hM.mul hZ').add (hZ.mul (((hM.mul hS).add hc).add hJ))))
  exact key

/-- Supplier B gives `P(r) ≠ 0` for every real `r > b > 0`. -/
theorem oneSidedP_ofReal_ne_zero {b r : ℝ} (hb0 : 0 < b) (hr : b < r) :
    oneSidedP b (r : ℂ) ≠ 0 := by
  rw [oneSidedP]
  refine mul_ne_zero ?_ (zetaReg_ne_zero_of_pos_real (by linarith))
  rw [sub_ne_zero]
  exact_mod_cast hr.ne'

/-- The entire relation `P * tailMellin h = Q` on the initial half-plane, from the
H-free Fubini identity and `Z' = -Z (S + F)`. -/
theorem oneSided_entire_relation {sigma C ε A b w : ℝ} (hw : w = 2 ∨ w = 4)
    (hA1 : 1 < A) (hb : b = 1 / 2 + ε) {s : ℂ} (hs2 : 2 < s.re) (hbs : b < s.re) :
    oneSidedP b s * tailMellin (oneSidedTail sigma C ε A w) s =
      oneSidedQ sigma C A b w s := by
  have hw1 : 1 ≤ w := by rcases hw with rfl | rfl <;> norm_num
  have hconv : MellinConvergent (cutY w) ((1 / 2 : ℂ) - s) :=
    mellinConvergent_cutY_initial hw (by linarith)
  have hY := integrableOn_Ytail_of_mellinConvergent (w := w) hA1 hconv
  have htail := tailMellin_oneSidedTail_eq (sigma := sigma) (C := C) hA1 hb hbs hY
  have hsplit := mellinReader_eq_compactJ_add_Ytail hw1 hA1 hY
  have hc : IntegrableOn
      (fun x : ℝ => (x : ℂ) ^ ((1 / 2 : ℂ) - s - 1) * cutY w x) (Ioi 0) := by
    simpa only [MellinConvergent, smul_eq_mul] using hconv
  have hG := productContinuation_eq_LSeries_of_integrable hw (by linarith : 1 < s.re) hc
  have hprod : productContinuation w s = mellinReader w s + correction w s := rfl
  have hZ' := Generations.deriv_zetaReg (show 1 < s.re by linarith)
  have hsb : s - (b : ℂ) ≠ 0 := by
    intro h0
    have h1 := congrArg Complex.re h0
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.zero_re] at h1
    linarith
  have hdiv : (s - (b : ℂ)) * ((A : ℂ) ^ ((b : ℂ) - s) / (s - (b : ℂ))) =
      (A : ℂ) ^ ((b : ℂ) - s) :=
    mul_div_cancel₀ _ hsb
  have hT : (∫ x : ℝ in Ici A, (x : ℂ) ^ (-s - (1 / 2 : ℂ)) * (Y x w : ℂ)) =
      integralMultiplier w (s - 1) * (LSeries Generations.vonM s - LSeries 1 s) -
        correction w s - mellin (compactCutY w A) ((1 / 2 : ℂ) - s) := by
    linear_combination hG - hprod - hsplit
  rw [oneSidedP, oneSidedQ, htail, hZ', hT]
  linear_combination ((C : ℂ) * Generations.zetaReg s) * hdiv

/-! ### Y-continuation -/

/-- Each width's reader is Mellin convergent at every `Re s > 1/2`. -/
theorem mellinConvergent_cutY_of_oneSided (sigma : ℝ) (hsigma : sigma = 1 ∨ sigma = -1)
    (h : OneSidedProjectedTwoWidthBound sigma) {w : ℝ} (hw : w = 2 ∨ w = 4)
    {s : ℂ} (hs : 1 / 2 < s.re) :
    MellinConvergent (cutY w) ((1 / 2 : ℂ) - s) := by
  have hw1 : 1 ≤ w := by rcases hw with rfl | rfl <;> norm_num
  obtain ⟨ε, hε, hεs⟩ : ∃ ε : ℝ, 0 < ε ∧ 1 / 2 + ε < s.re :=
    ⟨(s.re - 1 / 2) / 2, by linarith, by linarith⟩
  obtain ⟨b, hb⟩ : ∃ b : ℝ, b = 1 / 2 + ε := ⟨_, rfl⟩
  obtain ⟨r0, hr0⟩ : ∃ r0 : ℝ, r0 = max 2 (b + 1) := ⟨_, rfl⟩
  have hr2 : 2 ≤ r0 := by rw [hr0]; exact le_max_left _ _
  have hbr : b + 1 ≤ r0 := by rw [hr0]; exact le_max_right _ _
  have hbs : b < s.re := by rw [hb]; exact hεs
  have hb0 : 0 < b := by rw [hb]; linarith
  obtain ⟨C, A, _hC, hA, hbound⟩ := oneSided_Y_bound hsigma h hε hw
  have hA1 : 1 < A := by linarith
  have hA0 : 0 < A := by linarith
  have hr0re : b < (r0 : ℂ).re := by rw [Complex.ofReal_re]; linarith
  have hinit : IntegrableOn (fun x : ℝ => (x : ℂ) ^ (-(r0 : ℂ) - (1 / 2 : ℂ)) *
      (oneSidedTail sigma C ε A w x : ℂ)) (Ioi 1) :=
    integrableOn_oneSidedTail_of_Ytail hA1 hb hr0re
      (integrableOn_Ytail_of_mellinConvergent hA1
        (mellinConvergent_cutY_initial hw (by rw [Complex.ofReal_re]; linarith)))
  have hint := nonnegative_mellin_integrable_of_entire_relation
    (oneSidedTail sigma C ε A w) (oneSidedP b) (oneSidedQ sigma C A b w) b r0
    ((locallyIntegrable_oneSidedTail hw1 hε.le hA1).locallyIntegrableOn _)
    (fun x _ => oneSidedTail_nonneg hbound x)
    (differentiable_oneSidedP b) (differentiable_oneSidedQ hw1 hA0)
    (fun r hr => oneSidedP_ofReal_ne_zero hb0 hr) hinit
    (fun z hz => oneSided_entire_relation hw hA1 hb
      (by linarith [le_max_right b r0]) (by linarith [le_max_left b r0]))
  exact mellinConvergent_cutY_of_Ytail hw1 hA1
    (integrableOn_Ytail_of_oneSidedTail hsigma hA1 hb hbs (hint s hbs))

theorem differentiableOn_productContinuation_of_oneSided (sigma : ℝ)
    (hsigma : sigma = 1 ∨ sigma = -1) (h : OneSidedProjectedTwoWidthBound sigma)
    {w : ℝ} (hw : w = 2 ∨ w = 4) :
    DifferentiableOn ℂ (productContinuation w) {s : ℂ | 1 / 2 < s.re} := by
  have hw1 : 1 ≤ w := by rcases hw with rfl | rfl <;> norm_num
  have hR : DifferentiableOn ℂ (mellinReader w) {s : ℂ | 1 / 2 < s.re} :=
    differentiableOn_mellinReader_of_mellinConvergent hw1 (1 / 2)
      (fun s hs => mellinConvergent_cutY_of_oneSided sigma hsigma h hw hs)
  exact hR.add (differentiable_correction w).differentiableOn

/-! ### Endpoint -/

/-- The literal one-sided projected two-width bound, for either fixed sign,
implies mathlib's `RiemannHypothesis`. -/
theorem riemannHypothesis_of_oneSidedProjectedTwoWidthBound (sigma : ℝ)
    (hsigma : sigma = 1 ∨ sigma = -1) (h : OneSidedProjectedTwoWidthBound sigma) :
    RiemannHypothesis := by
  let widths := {w : ℝ // w = 2 ∨ w = 4}
  apply riemannHypothesis_of_multiplier_continuations
    (M := fun w : widths => fun s => Continuum.M w.1 (s - 1))
    (G := fun w : widths => productContinuation w.1)
  · intro w
    exact ((Continuum.differentiable_M w.property).comp
      (differentiable_id.sub_const (1 : ℂ))).differentiableOn
  · intro w
    exact differentiableOn_productContinuation_of_oneSided sigma hsigma h w.property
  · intro w s hs
    have hc : IntegrableOn
        (fun x : ℝ => (x : ℂ) ^ ((1 / 2 : ℂ) - s - 1) * cutY w.1 x) (Ioi 0) := by
      simpa only [MellinConvergent, smul_eq_mul] using
        mellinConvergent_cutY_of_oneSided sigma hsigma h w.property
          (by linarith : 1 / 2 < s.re)
    simpa only [Mellin.integralMultiplier, Continuum.M] using
      productContinuation_eq_LSeries_of_integrable w.property hs hc
  · intro s hs hne
    have hre : (-1 : ℝ) / 2 < (s - 1).re := by
      simp only [Complex.sub_re, Complex.one_re]
      linarith
    by_cases htwo : Continuum.M 2 (s - 1) = 0
    · refine ⟨⟨4, Or.inr rfl⟩, ?_⟩
      intro hfour
      have hz := Continuum.common_zero hre htwo hfour
      exact hne (sub_eq_zero.mp hz)
    · exact ⟨⟨2, Or.inl rfl⟩, htwo⟩

end DesertTargetAudit.V305
