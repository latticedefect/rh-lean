import Mathlib.Analysis.Calculus.LogDerivUniformlyOn
import Mathlib.Analysis.Normed.Module.MultipliableUniformlyOn
import RiemannHypothesis.Xi

/-!
# RHClose.HadamardGeneral — the Hadamard layer for any entire function of order-one growth

`RiemannHypothesis/Hadamard.lean` proves `ξ(s) = e^{A+Bs} ∏_ρ ((1 − s/ρ)e^{s/ρ})^{m_ρ}` and its log-derivative form. Its
proof uses exactly four facts about `ξ`: it is entire, `ξ(0) ≠ 0`, the growth `‖ξ s‖ ≤ exp(C‖s‖ log‖s‖)` for `‖s‖ ≥ 2`, and the
Jensen zero count that growth gives. This file is that proof with `ξ` replaced by any `E : GrowthEntire` carrying those
hypotheses (2026-09-23): the file was transformed mechanically (`xi ↦ E.F`, the four definitions take `E`), the Jensen count
`Xi.xi_zeroCount_of_growth` is re-proved with `log ‖F 0‖` in place of `log ½` (`zeroCount`), and the two uses of the base
point `2` (a non-zero of `ξ` by the strip) are moved to the base point `0` (`E.ne_zero`). Names are kept from the source file
so the correspondence is line by line; `hadamard_factorization` and `hadamard_logDeriv` are the public statements.

Uses: the Laguerre–Pólya bridge `RHClose.HadamardStripGeneral` (zeros in a strip ⟹ `StripApprox`), hence de Bruijn's Lemma 3
bridge for the budget transforms and the `RealRootedTimes ⊆ ApproxTimes` inclusion for `H t`.

Stands on: `RiemannHypothesis/Hadamard.lean` (the proof, transcribed), `RiemannHypothesis/Xi.lean` (`xi_zeroCount_of_growth`,
transcribed), Mathlib (`MeromorphicOn.circleAverage_log_norm`, `MultipliableLocallyUniformlyOn`, `logDeriv_tprod_eq_tsum`,
Borel–Carathéodory).
-/

namespace RHClose.HadamardGeneral

/-- An entire function with `F 0 ≠ 0` and growth `exp(C‖s‖ log ‖s‖)`: the hypotheses under which the
Hadamard layer of `RiemannHypothesis/Hadamard.lean` (written for `ξ`) holds verbatim. -/
structure GrowthEntire where
  F : ℂ → ℂ
  differentiable : Differentiable ℂ F
  ne_zero : F 0 ≠ 0
  growth : ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, 2 ≤ ‖s‖ → ‖F s‖ ≤ Real.exp (C * ‖s‖ * Real.log ‖s‖)

variable {E : GrowthEntire}

/-- **The zero count from Jensen** (after `Xi.xi_zeroCount_of_growth`): the divisor of `E.F` on the
ball of radius `R ≥ 2` sums to `O(R log R)`. `log ‖F 0‖` replaces `ξ`'s `log ½`. -/
theorem zeroCount (E : GrowthEntire) :
    ∃ C : ℝ, 0 < C ∧ ∀ R : ℝ, 2 ≤ R →
      (∑ᶠ u, ((MeromorphicOn.divisor E.F (Metric.closedBall 0 R)) u : ℝ))
        ≤ C * R * Real.log R := by
  obtain ⟨C₀, hC₀pos, hC₀⟩ := E.growth
  have hlog2 : (0:ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  set L : ℝ := |Real.log ‖E.F 0‖| with hLdef
  have hL0 : 0 ≤ L := abs_nonneg _
  refine ⟨(4 * C₀ + L / (2 * Real.log 2) + 1/2) / Real.log 2, div_pos (by positivity) hlog2,
    fun R hR => ?_⟩
  have hRpos : (0:ℝ) < R := by linarith
  have hR2pos : (0:ℝ) < 2 * R := by linarith
  have hR2ne : (2 * R : ℝ) ≠ 0 := ne_of_gt hR2pos
  have habs2R : |(2 * R : ℝ)| = 2 * R := abs_of_pos hR2pos
  have hxiAnalyticAll : ∀ s : Set ℂ, AnalyticOnNhd ℂ E.F s :=
    fun s z _ => E.differentiable.analyticAt z
  have hJensen := MeromorphicOn.circleAverage_log_norm hR2ne
    (hxiAnalyticAll (Metric.closedBall (0:ℂ) |2 * R|)).meromorphicOn
  rw [habs2R] at hJensen
  have htrailing : meromorphicTrailingCoeffAt E.F 0 = E.F 0 :=
    (E.differentiable.analyticAt 0).meromorphicTrailingCoeffAt_of_ne_zero E.ne_zero
  rw [htrailing] at hJensen
  set D : ℂ → ℤ := ⇑(MeromorphicOn.divisor E.F (Metric.closedBall (0:ℂ) (2 * R))) with hDdef
  have hDfin : (Function.support D).Finite :=
    (MeromorphicOn.divisor E.F (Metric.closedBall (0:ℂ) (2 * R))).finiteSupport
      (isCompact_closedBall 0 (2 * R))
  have hCount := countingFunction_finsum_eq_finsum_add (c := (0:ℂ)) (R := 2 * R) (D := D)
    hR2ne hDfin
  simp only [zero_sub, norm_neg] at hJensen hCount
  rw [← hCount] at hJensen
  have hgrowthCircle : Real.circleAverage (fun x => Real.log ‖E.F x‖) 0 (2 * R)
      ≤ C₀ * (2 * R) * Real.log (2 * R) := by
    apply Real.circleAverage_mono_on_of_le_circle
    · exact circleIntegrable_log_norm_meromorphicOn
        (hxiAnalyticAll (Metric.sphere (0:ℂ) |2 * R|)).meromorphicOn
    · intro x hx
      simp only [Metric.mem_sphere, Complex.dist_eq, sub_zero, habs2R] at hx
      have hxnorm : (2:ℝ) ≤ ‖x‖ := by rw [hx]; linarith
      have hbound := hC₀ x hxnorm
      rw [hx] at hbound
      rcases eq_or_lt_of_le (norm_nonneg (E.F x)) with heq | hpos
      · rw [← heq, Real.log_zero]
        have hlog2Rnn : (0:ℝ) ≤ Real.log (2 * R) := Real.log_nonneg (by linarith)
        exact mul_nonneg (mul_nonneg hC₀pos.le hR2pos.le) hlog2Rnn
      · calc Real.log ‖E.F x‖
            ≤ Real.log (Real.exp (C₀ * (2 * R) * Real.log (2 * R))) :=
              Real.log_le_log hpos hbound
          _ = C₀ * (2 * R) * Real.log (2 * R) := Real.log_exp _
  have hLneg : -Real.log ‖E.F 0‖ ≤ L := by rw [hLdef]; exact neg_le_abs _
  have hSumBound : (∑ᶠ u, (D u : ℝ) * (Real.log (2 * R) - Real.log ‖u‖))
      ≤ C₀ * (2 * R) * Real.log (2 * R) + L := by
    linarith [hJensen, hgrowthCircle]
  have hDnonneg : ∀ u : ℂ, (0:ℤ) ≤ D u :=
    fun u => MeromorphicOn.AnalyticOnNhd.divisor_nonneg
      (hxiAnalyticAll (Metric.closedBall (0:ℂ) (2 * R))) u
  have hrestrict : (MeromorphicOn.divisor E.F (Metric.closedBall (0:ℂ) (2 * R))).restrict
      (Metric.closedBall_subset_closedBall (show R ≤ 2 * R by linarith))
        = MeromorphicOn.divisor E.F (Metric.closedBall (0:ℂ) R) :=
    MeromorphicOn.divisor_restrict (hxiAnalyticAll (Metric.closedBall (0:ℂ) (2 * R))).meromorphicOn
      (Metric.closedBall_subset_closedBall (show R ≤ 2 * R by linarith))
  have hpointwise : ∀ u : ℂ,
      Real.log 2 * ((MeromorphicOn.divisor E.F (Metric.closedBall (0:ℂ) R)) u : ℝ)
        ≤ (D u : ℝ) * (Real.log (2 * R) - Real.log ‖u‖) := by
    intro u
    have hDu_nonneg : (0:ℝ) ≤ (D u : ℝ) := by exact_mod_cast hDnonneg u
    by_cases hu : ‖u‖ ≤ R
    · have huR : u ∈ Metric.closedBall (0:ℂ) R := by simpa using hu
      have heqD : ((MeromorphicOn.divisor E.F (Metric.closedBall (0:ℂ) R)) u : ℝ) = (D u : ℝ) := by
        rw [← hrestrict, Function.locallyFinsuppWithin.restrict_apply]
        simp [huR, hDdef]
      rw [heqD]
      have hloguleR : Real.log ‖u‖ ≤ Real.log R := by
        rcases eq_or_lt_of_le (norm_nonneg u) with h0 | h0
        · rw [← h0, Real.log_zero]
          linarith [Real.log_nonneg (show (1:ℝ) ≤ R by linarith)]
        · exact Real.log_le_log h0 hu
      have hsplit : Real.log (2 * R) = Real.log 2 + Real.log R :=
        Real.log_mul (by norm_num) (by linarith)
      have hge : Real.log 2 ≤ Real.log (2 * R) - Real.log ‖u‖ := by
        rw [hsplit]; linarith [hloguleR]
      calc Real.log 2 * (D u : ℝ)
          ≤ (Real.log (2 * R) - Real.log ‖u‖) * (D u : ℝ) :=
            mul_le_mul_of_nonneg_right hge hDu_nonneg
        _ = (D u : ℝ) * (Real.log (2 * R) - Real.log ‖u‖) := mul_comm _ _
    · push_neg at hu
      have huR : u ∉ Metric.closedBall (0:ℂ) R := by simpa using hu
      have heq0 : ((MeromorphicOn.divisor E.F (Metric.closedBall (0:ℂ) R)) u : ℝ) = 0 := by
        rw [(MeromorphicOn.divisor E.F (Metric.closedBall (0:ℂ) R)).apply_eq_zero_of_notMem huR]
        norm_num
      rw [heq0, mul_zero]
      by_cases hu2 : u ∈ Metric.closedBall (0:ℂ) (2 * R)
      · have hnorm2R : ‖u‖ ≤ 2 * R := by simpa using hu2
        have hloguleR2 : Real.log ‖u‖ ≤ Real.log (2 * R) := by
          rcases eq_or_lt_of_le (norm_nonneg u) with h0 | h0
          · rw [← h0, Real.log_zero]
            linarith [Real.log_nonneg (show (1:ℝ) ≤ 2 * R by linarith)]
          · exact Real.log_le_log h0 hnorm2R
        exact mul_nonneg hDu_nonneg (by linarith)
      · have hD0 : D u = 0 :=
          (MeromorphicOn.divisor E.F (Metric.closedBall (0:ℂ) (2 * R))).apply_eq_zero_of_notMem hu2
        have hD0' : (D u : ℝ) = 0 := by exact_mod_cast hD0
        simp [hD0']
  have hsupp2 : (Function.support
      (fun u => (D u : ℝ) * (Real.log (2 * R) - Real.log ‖u‖))).Finite := by
    apply hDfin.subset
    intro u hu
    simp only [Function.mem_support, ne_eq] at hu ⊢
    intro hcon
    apply hu
    rw [hcon]
    simp
  have hsupp1 : (Function.support (fun u => Real.log 2 *
      ((MeromorphicOn.divisor E.F (Metric.closedBall (0:ℂ) R)) u : ℝ))).Finite := by
    apply hsupp2.subset
    intro u hu
    simp only [Function.mem_support, ne_eq] at hu ⊢
    intro hcon
    apply hu
    have hfnonneg : (0:ℝ) ≤ Real.log 2 *
        ((MeromorphicOn.divisor E.F (Metric.closedBall (0:ℂ) R)) u : ℝ) :=
      mul_nonneg hlog2.le (by exact_mod_cast
        (MeromorphicOn.AnalyticOnNhd.divisor_nonneg (hxiAnalyticAll _) u))
    have hle := hpointwise u
    rw [hcon] at hle
    exact le_antisymm hle hfnonneg
  have hlog2T_le0 : Real.log 2 *
      (∑ᶠ u, ((MeromorphicOn.divisor E.F (Metric.closedBall (0:ℂ) R)) u : ℝ))
      ≤ C₀ * (2 * R) * Real.log (2 * R) + L := by
    calc Real.log 2 * (∑ᶠ u, ((MeromorphicOn.divisor E.F (Metric.closedBall (0:ℂ) R)) u : ℝ))
        = ∑ᶠ u, Real.log 2 * ((MeromorphicOn.divisor E.F (Metric.closedBall (0:ℂ) R)) u : ℝ) :=
          mul_finsum _ _
      _ ≤ ∑ᶠ u, (D u : ℝ) * (Real.log (2 * R) - Real.log ‖u‖) :=
          finsum_le_finsum' hsupp1 hsupp2 hpointwise
      _ ≤ C₀ * (2 * R) * Real.log (2 * R) + L := hSumBound
  have hab : Real.log 2 ≤ Real.log R := Real.log_le_log (by norm_num) hR
  have hstep1 : 2 * C₀ * R * Real.log 2 ≤ 2 * C₀ * R * Real.log R :=
    mul_le_mul_of_nonneg_left hab (by positivity)
  have hRlogRge : 2 * Real.log 2 ≤ R * Real.log R :=
    mul_le_mul hR hab hlog2.le hRpos.le
  have hsplit2R : Real.log (2 * R) = Real.log 2 + Real.log R :=
    Real.log_mul (by norm_num) (by linarith)
  rw [hsplit2R] at hlog2T_le0
  have hLabs : L ≤ L / (2 * Real.log 2) * (R * Real.log R) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    nlinarith [hRlogRge, hL0]
  have hfin : Real.log 2 * (∑ᶠ u, ((MeromorphicOn.divisor E.F (Metric.closedBall (0:ℂ) R)) u : ℝ))
      ≤ (4 * C₀ + L / (2 * Real.log 2) + 1/2) * (R * Real.log R) := by
    nlinarith [hlog2T_le0, hstep1, hRlogRge, hLabs]
  have hringeq : (4 * C₀ + L / (2 * Real.log 2) + 1/2) / Real.log 2 * R * Real.log R
      = (4 * C₀ + L / (2 * Real.log 2) + 1/2) * (R * Real.log R) / Real.log 2 := by ring
  rw [hringeq]
  exact (le_div_iff₀ hlog2).mpr (by nlinarith [hfin])


open Complex

/-- The divisor of ξ on all of ℂ: `(xiDivisor E) u` is the multiplicity of `u`
as a zero of ξ (and `0` off the zero set). ξ is entire, so this is
`MeromorphicOn.divisor` on `Set.univ`. -/
noncomputable def xiDivisor (E : GrowthEntire) : ℂ → ℤ :=
  ⇑(MeromorphicOn.divisor E.F Set.univ)

/-- The zero set of ξ as a type — by `xi_zero_iff` these are exactly the
nontrivial zeros of ζ. Multiplicity is carried by `(xiDivisor E)`, never
assumed `1`. -/
def XiZeros (E : GrowthEntire) : Type := {u : ℂ // E.F u = 0}

/-- The genus-1 elementary factor `E₁(s/u) = (1 − s/u)·e^{s/u}`, raised to
the zero's multiplicity. -/
noncomputable def xiFactor (E : GrowthEntire) (u : (XiZeros E)) (s : ℂ) : ℂ :=
  ((1 - s / (u.val : ℂ)) * cexp (s / (u.val : ℂ))) ^ ((xiDivisor E) u.val).toNat

/-- ξ is nonvanishing on some ball at the origin (`ξ(0) = ½` and continuity);
hence every zero has norm `≥ r₀ > 0`. -/
lemma exists_xi_zeroFree_ball : ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ z : ℂ, ‖z‖ < r₀ → E.F z ≠ 0 := by
  have h : ∀ᶠ z in nhds (0 : ℂ), E.F z ≠ 0 :=
    (E.differentiable.continuous.continuousAt).eventually_ne E.ne_zero
  rw [Metric.eventually_nhds_iff] at h
  obtain ⟨ε, hε, hb⟩ := h
  exact ⟨ε, hε, fun z hz => hb (by simpa [dist_zero_right] using hz)⟩

/-- **The count bridge**: any finite set of zeros of ξ inside the closed ball of
radius `R ≥ 2` has cardinality at most the divisor sum over that ball — each
genuine zero contributes order `≥ 1` to the divisor (`ξ` is analytic, not
identically zero since `ξ(0) = ½`), and the divisor of an analytic function is
nonnegative. Combined with the `(zeroCount E)` bound, the count is `≤ C·R·log R`. -/
lemma card_le_of_zeros_in_ball {C : ℝ}
    (hCount : ∀ R : ℝ, 2 ≤ R →
      (∑ᶠ u, ((MeromorphicOn.divisor E.F (Metric.closedBall 0 R)) u : ℝ))
        ≤ C * R * Real.log R)
    {R : ℝ} (hR : 2 ≤ R) (G : Finset ℂ)
    (hGz : ∀ z ∈ G, E.F z = 0) (hGR : ∀ z ∈ G, ‖z‖ ≤ R) :
    (G.card : ℝ) ≤ C * R * Real.log R := by
  have hmero : MeromorphicOn E.F (Metric.closedBall (0 : ℂ) R) :=
    fun z _ => (E.differentiable.analyticAt z).meromorphicAt
  set D := MeromorphicOn.divisor E.F (Metric.closedBall (0 : ℂ) R) with hD
  have hDfin : (Function.support ⇑D).Finite :=
    D.finiteSupport (isCompact_closedBall 0 R)
  -- each zero in the ball has divisor value ≥ 1
  have hone : ∀ z ∈ G, 1 ≤ D z := by
    intro z hz
    have hzball : z ∈ Metric.closedBall (0 : ℂ) R :=
      mem_closedBall_zero_iff.mpr (hGR z hz)
    have hA : AnalyticAt ℂ E.F z := E.differentiable.analyticAt z
    -- the analytic order at z is not ⊤ (else ξ ≡ 0 near z, hence everywhere by the
    -- identity theorem, contradicting ξ(0) = ½)
    have hne_top : analyticOrderAt E.F z ≠ ⊤ := by
      intro htop
      have hev : E.F =ᶠ[nhds z] 0 := analyticOrderAt_eq_top.mp htop
      have hall : Set.EqOn E.F 0 Set.univ :=
        AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero
          (fun w _ => E.differentiable.analyticAt w) isPreconnected_univ
          (Set.mem_univ z) hev
      have h0 := hall (Set.mem_univ (0 : ℂ))
      exact E.ne_zero h0
    -- and not 0 (z IS a zero)
    have hne_zero : analyticOrderAt E.F z ≠ 0 :=
      analyticOrderAt_ne_zero.mpr ⟨hA, hGz z hz⟩
    obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp hne_top
    have hn1 : 1 ≤ n := by
      rcases Nat.eq_zero_or_pos n with h0 | h1
      · exact absurd (by rw [← hn, h0]; rfl) hne_zero
      · exact h1
    have hDz : D z = (n : ℤ) := by
      rw [hD, MeromorphicOn.divisor_apply hmero hzball, hA.meromorphicOrderAt_eq, ← hn]
      rfl
    rw [hDz]
    exact_mod_cast hn1
  -- divisor values are nonnegative everywhere (ξ analytic)
  have hnonneg : ∀ z : ℂ, 0 ≤ (D z : ℝ) := by
    intro z
    by_cases hzball : z ∈ Metric.closedBall (0 : ℂ) R
    · rw [hD, MeromorphicOn.divisor_apply hmero hzball]
      have := (E.differentiable.analyticAt z).meromorphicOrderAt_nonneg
      exact_mod_cast WithTop.untop₀_nonneg.mpr this
    · simp [hD, MeromorphicOn.divisor_def, hzball]
  -- G sits inside the divisor's support
  have hsub : G ⊆ hDfin.toFinset := by
    intro z hz
    rw [Set.Finite.mem_toFinset, Function.mem_support]
    intro h0
    have := hone z hz
    omega
  -- assemble: card ≤ Σ_G D ≤ Σ_support D = finsum ≤ C·R·log R
  have hfs : (∑ᶠ u, ((D u : ℤ) : ℝ)) = ∑ z ∈ hDfin.toFinset, ((D z : ℤ) : ℝ) := by
    have hsupp : (Function.support fun u => ((D u : ℤ) : ℝ)) = Function.support ⇑D := by
      ext u; simp
    exact finsum_eq_sum_of_support_subset _
      (by rw [hsupp, Set.Finite.coe_toFinset])
  calc (G.card : ℝ) = ∑ _z ∈ G, (1 : ℝ) := by simp
    _ ≤ ∑ z ∈ G, ((D z : ℤ) : ℝ) := by
        refine Finset.sum_le_sum fun z hz => ?_
        exact_mod_cast hone z hz
    _ ≤ ∑ z ∈ hDfin.toFinset, ((D z : ℤ) : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun z _ _ => hnonneg z
    _ = ∑ᶠ u, ((D u : ℤ) : ℝ) := hfs.symm
    _ ≤ C * R * Real.log R := hCount R hR

/-- Every genuine zero of ξ inside the closed ball of radius `R` carries ball-divisor
value `≥ 1` (analytic order neither `0` nor `⊤`, the latter by the identity theorem
against `ξ(0) = ½`). -/
lemma one_le_ball_divisor {R : ℝ} {z : ℂ} (hz : E.F z = 0) (hzR : ‖z‖ ≤ R) :
    1 ≤ MeromorphicOn.divisor E.F (Metric.closedBall 0 R) z := by
  have hmero : MeromorphicOn E.F (Metric.closedBall (0 : ℂ) R) :=
    fun w _ => (E.differentiable.analyticAt w).meromorphicAt
  have hzball : z ∈ Metric.closedBall (0 : ℂ) R := mem_closedBall_zero_iff.mpr hzR
  have hA : AnalyticAt ℂ E.F z := E.differentiable.analyticAt z
  have hne_top : analyticOrderAt E.F z ≠ ⊤ := by
    intro htop
    have hev : E.F =ᶠ[nhds z] 0 := analyticOrderAt_eq_top.mp htop
    have hall : Set.EqOn E.F 0 Set.univ :=
      AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero
        (fun w _ => E.differentiable.analyticAt w) isPreconnected_univ
        (Set.mem_univ z) hev
    have h0 := hall (Set.mem_univ (0 : ℂ))
    exact E.ne_zero h0
  have hne_zero : analyticOrderAt E.F z ≠ 0 := analyticOrderAt_ne_zero.mpr ⟨hA, hz⟩
  obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp hne_top
  have hn1 : 1 ≤ n := by
    rcases Nat.eq_zero_or_pos n with h0 | h1
    · exact absurd (by rw [← hn, h0]; rfl) hne_zero
    · exact h1
  have hDz : MeromorphicOn.divisor E.F (Metric.closedBall 0 R) z = (n : ℤ) := by
    rw [MeromorphicOn.divisor_apply hmero hzball, hA.meromorphicOrderAt_eq, ← hn]
    rfl
  rw [hDz]
  exact_mod_cast hn1

/-- `(xiDivisor E)` agrees with the ball divisor at points of the ball (both are the
meromorphic order). -/
lemma xiDivisor_eq_ball_divisor {R : ℝ} {z : ℂ} (hzR : ‖z‖ ≤ R) :
    (xiDivisor E) z = MeromorphicOn.divisor E.F (Metric.closedBall 0 R) z := by
  have hmero : MeromorphicOn E.F (Metric.closedBall (0 : ℂ) R) :=
    fun w _ => (E.differentiable.analyticAt w).meromorphicAt
  have hmeroU : MeromorphicOn E.F (Set.univ : Set ℂ) :=
    fun w _ => (E.differentiable.analyticAt w).meromorphicAt
  rw [xiDivisor, MeromorphicOn.divisor_apply hmeroU (Set.mem_univ z),
    MeromorphicOn.divisor_apply hmero (mem_closedBall_zero_iff.mpr hzR)]

/-- **The mass bridge** (the multiplicity-weighted count): the divisor mass of any
finite set of zeros of ξ in the ball of radius `R ≥ 2` is `≤ C·R·log R`. -/
lemma divisorSum_le_of_zeros_in_ball {C : ℝ}
    (hCount : ∀ R : ℝ, 2 ≤ R →
      (∑ᶠ u, ((MeromorphicOn.divisor E.F (Metric.closedBall 0 R)) u : ℝ))
        ≤ C * R * Real.log R)
    {R : ℝ} (hR : 2 ≤ R) (G : Finset ℂ)
    (hGz : ∀ z ∈ G, E.F z = 0) (hGR : ∀ z ∈ G, ‖z‖ ≤ R) :
    (∑ z ∈ G, ((MeromorphicOn.divisor E.F (Metric.closedBall 0 R)) z : ℝ))
      ≤ C * R * Real.log R := by
  have hmero : MeromorphicOn E.F (Metric.closedBall (0 : ℂ) R) :=
    fun w _ => (E.differentiable.analyticAt w).meromorphicAt
  set D := MeromorphicOn.divisor E.F (Metric.closedBall (0 : ℂ) R) with hD
  have hDfin : (Function.support ⇑D).Finite :=
    D.finiteSupport (isCompact_closedBall 0 R)
  have hnonneg : ∀ z : ℂ, 0 ≤ (D z : ℝ) := by
    intro z
    by_cases hzball : z ∈ Metric.closedBall (0 : ℂ) R
    · rw [hD, MeromorphicOn.divisor_apply hmero hzball]
      have := (E.differentiable.analyticAt z).meromorphicOrderAt_nonneg
      exact_mod_cast WithTop.untop₀_nonneg.mpr this
    · simp [hD, MeromorphicOn.divisor_def, hzball]
  have hsub : G ⊆ hDfin.toFinset := by
    intro z hz
    rw [Set.Finite.mem_toFinset, Function.mem_support]
    intro h0
    have := (one_le_ball_divisor (E := E)) (hGz z hz) (hGR z hz)
    rw [← hD] at this
    omega
  have hfs : (∑ᶠ u, ((D u : ℤ) : ℝ)) = ∑ z ∈ hDfin.toFinset, ((D z : ℤ) : ℝ) := by
    have hsupp : (Function.support fun u => ((D u : ℤ) : ℝ)) = Function.support ⇑D := by
      ext u; simp
    exact finsum_eq_sum_of_support_subset _
      (by rw [hsupp, Set.Finite.coe_toFinset])
  calc (∑ z ∈ G, ((D z : ℤ) : ℝ))
      ≤ ∑ z ∈ hDfin.toFinset, ((D z : ℤ) : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun z _ _ => hnonneg z
    _ = ∑ᶠ u, ((D u : ℤ) : ℝ) := hfs.symm
    _ ≤ C * R * Real.log R := hCount R hR

/-- Zeros of ξ in any ball form a finite set (they inject into the ball divisor's
finite support). -/
lemma xiZeros_finite_norm_le (R : ℝ) : {u : (XiZeros E) | ‖u.val‖ ≤ R}.Finite := by
  set R' : ℝ := max R 0 with hR'def
  have hDfin :=
    (MeromorphicOn.divisor E.F (Metric.closedBall (0 : ℂ) R')).finiteSupport
      (isCompact_closedBall 0 R')
  have himg : Subtype.val '' {u : (XiZeros E) | ‖u.val‖ ≤ R}
      ⊆ Function.support ⇑(MeromorphicOn.divisor E.F (Metric.closedBall (0 : ℂ) R')) := by
    rintro z ⟨u, hu, rfl⟩
    rw [Function.mem_support]
    intro h0
    have h1 := (one_le_ball_divisor (E := E)) u.property
      (le_trans hu (le_max_left R 0) : ‖u.val‖ ≤ R')
    omega
  exact Set.Finite.of_finite_image (hDfin.subset himg) Subtype.val_injective.injOn

/-- **Step 3a — square-summability of ξ's zeros.** Fill: every partial sum is
uniformly bounded (`summable_of_sum_le`): bucket the zeros by
`σ(u) = Nat.log 2 ⌊‖u‖⌋₊`, so `1/‖u‖² ≤ B·(1/4)^σ` (`B = 1 + 1/r₀²` from the
zero-free ball) while the bucket-`n` count is `≤ C·2^(n+1)·(n+1)·log 2` by the
count bridge at `R = 2^(n+1)`; the resulting series `Σ (n+1)·(1/2)^n` converges. -/
theorem xiZeros_summable_inv_sq :
    Summable (fun u : (XiZeros E) => 1 / ‖u.val‖ ^ 2) := by
  classical
  obtain ⟨C, hCpos, hCount⟩ := (zeroCount E)
  obtain ⟨r₀, hr₀pos, hr₀⟩ := (exists_xi_zeroFree_ball (E := E))
  have hnorm_ge : ∀ u : (XiZeros E), r₀ ≤ ‖u.val‖ := by
    intro u
    by_contra h
    push_neg at h
    exact hr₀ u.val h u.property
  set B : ℝ := 1 + 1 / r₀ ^ 2 with hBdef
  have hB1 : (1 : ℝ) ≤ B := by
    have : (0 : ℝ) ≤ 1 / r₀ ^ 2 := by positivity
    rw [hBdef]; linarith
  have hBpos : (0 : ℝ) < B := lt_of_lt_of_le one_pos hB1
  set σf : (XiZeros E) → ℕ := fun u => Nat.log 2 ⌊‖u.val‖⌋₊ with hσdef
  -- pointwise domination: 1/‖u‖² ≤ B·(1/4)^σ
  have hpoint : ∀ u : (XiZeros E), 1 / ‖u.val‖ ^ 2 ≤ B * (1/4 : ℝ) ^ σf u := by
    intro u
    rcases Nat.eq_zero_or_pos (σf u) with h0 | h1
    · rw [h0, pow_zero, mul_one]
      calc 1 / ‖u.val‖ ^ 2 ≤ 1 / r₀ ^ 2 := by
            apply one_div_le_one_div_of_le (by positivity)
            exact pow_le_pow_left₀ hr₀pos.le (hnorm_ge u) 2
        _ ≤ B := by
            have : (0 : ℝ) ≤ 1 := zero_le_one
            rw [hBdef]; linarith
    · have h1' : 0 < Nat.log 2 ⌊‖u.val‖⌋₊ := h1
      have hfl_ne : ⌊‖u.val‖⌋₊ ≠ 0 := by
        intro hfl
        rw [hfl, Nat.log_zero_right] at h1'
        exact absurd h1' (lt_irrefl 0)
      have h2σ : (2 : ℝ) ^ σf u ≤ ‖u.val‖ := by
        have hnat : (2 : ℕ) ^ Nat.log 2 ⌊‖u.val‖⌋₊ ≤ ⌊‖u.val‖⌋₊ :=
          Nat.pow_log_le_self 2 hfl_ne
        calc (2 : ℝ) ^ σf u = ((2 ^ Nat.log 2 ⌊‖u.val‖⌋₊ : ℕ) : ℝ) := by push_cast; rfl
          _ ≤ (⌊‖u.val‖⌋₊ : ℝ) := by exact_mod_cast hnat
          _ ≤ ‖u.val‖ := Nat.floor_le (norm_nonneg _)
      have h4σ : (4 : ℝ) ^ σf u ≤ ‖u.val‖ ^ 2 := by
        calc (4 : ℝ) ^ σf u = ((2 : ℝ) ^ σf u) ^ 2 := by
              rw [← pow_mul, mul_comm (σf u) 2, pow_mul]; norm_num
          _ ≤ ‖u.val‖ ^ 2 := pow_le_pow_left₀ (by positivity) h2σ 2
      calc 1 / ‖u.val‖ ^ 2 ≤ 1 / (4 : ℝ) ^ σf u :=
            one_div_le_one_div_of_le (by positivity) h4σ
        _ = (1/4 : ℝ) ^ σf u := by rw [one_div_pow]
        _ ≤ B * (1/4 : ℝ) ^ σf u := le_mul_of_one_le_left (by positivity) hB1
  -- bucket-n zeros have norm ≤ 2^(n+1)
  have hbucket : ∀ u : (XiZeros E), ‖u.val‖ ≤ (2 : ℝ) ^ (σf u + 1) := by
    intro u
    have h1 : ‖u.val‖ < ⌊‖u.val‖⌋₊ + 1 := Nat.lt_floor_add_one _
    have h2 : ⌊‖u.val‖⌋₊ + 1 ≤ 2 ^ (Nat.log 2 ⌊‖u.val‖⌋₊ + 1) := by
      have := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) ⌊‖u.val‖⌋₊
      omega
    calc ‖u.val‖ ≤ ((⌊‖u.val‖⌋₊ + 1 : ℕ) : ℝ) := by push_cast; linarith
      _ ≤ ((2 ^ (Nat.log 2 ⌊‖u.val‖⌋₊ + 1) : ℕ) : ℝ) := by exact_mod_cast h2
      _ = (2 : ℝ) ^ (σf u + 1) := by push_cast; rfl
  -- the comparison series Σ (n+1)(1/2)^n
  have hser : Summable (fun n : ℕ => ((n : ℝ) + 1) * (1/2 : ℝ) ^ n) := by
    have h1 : Summable (fun n : ℕ => (n : ℝ) ^ 1 * (1/2 : ℝ) ^ n) :=
      summable_pow_mul_geometric_of_norm_lt_one 1 (by rw [Real.norm_eq_abs]; norm_num)
    have h2 : Summable (fun n : ℕ => (1/2 : ℝ) ^ n) :=
      summable_geometric_of_lt_one (by norm_num) (by norm_num)
    have h3 := h1.add h2
    simpa [add_mul, pow_one] using h3
  set T : ℝ := ∑' n : ℕ, ((n : ℝ) + 1) * (1/2 : ℝ) ^ n with hTdef
  have hT0 : 0 ≤ T := by
    rw [hTdef]
    exact tsum_nonneg fun n => by positivity
  -- every finite partial sum is uniformly bounded
  apply summable_of_sum_le (c := B * (2 * C * Real.log 2 * T)) (by intro u; positivity)
  intro F
  have hcomp : (∑ u ∈ F, (1/4 : ℝ) ^ σf u)
      = ∑ n ∈ F.image σf, ((F.filter fun u => σf u = n).card : ℝ) * (1/4 : ℝ) ^ n := by
    rw [Finset.sum_comp]
    exact Finset.sum_congr rfl fun n _ => nsmul_eq_mul _ _
  have hbucketcount : ∀ n ∈ F.image σf,
      ((F.filter fun u => σf u = n).card : ℝ)
        ≤ C * (2 : ℝ) ^ (n + 1) * ((n : ℝ) + 1) * Real.log 2 := by
    intro n _
    have hR2 : (2 : ℝ) ≤ (2 : ℝ) ^ (n + 1) := by
      calc (2 : ℝ) = 2 ^ 1 := (pow_one 2).symm
        _ ≤ 2 ^ (n + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    have hcard : ((F.filter fun u => σf u = n).card : ℝ)
        = (((F.filter fun u => σf u = n).image Subtype.val).card : ℝ) := by
      rw [Finset.card_image_of_injective _ Subtype.val_injective]
    rw [hcard]
    have hle := (card_le_of_zeros_in_ball (E := E)) hCount hR2
      ((F.filter fun u => σf u = n).image Subtype.val)
      (by
        intro z hz
        obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hz
        exact u.property)
      (by
        intro z hz
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hz
        have hb := hbucket u
        rw [(Finset.mem_filter.mp hu).2] at hb
        exact hb)
    calc (((F.filter fun u => σf u = n).image Subtype.val).card : ℝ)
        ≤ C * (2 : ℝ) ^ (n + 1) * Real.log ((2 : ℝ) ^ (n + 1)) := hle
      _ = C * (2 : ℝ) ^ (n + 1) * ((n : ℝ) + 1) * Real.log 2 := by
          rw [Real.log_pow]; push_cast; ring
  calc ∑ u ∈ F, 1 / ‖u.val‖ ^ 2
      ≤ ∑ u ∈ F, B * (1/4 : ℝ) ^ σf u := Finset.sum_le_sum fun u _ => hpoint u
    _ = B * ∑ n ∈ F.image σf, ((F.filter fun u => σf u = n).card : ℝ) * (1/4 : ℝ) ^ n := by
        rw [← Finset.mul_sum, hcomp]
    _ ≤ B * ∑ n ∈ F.image σf,
          (C * (2 : ℝ) ^ (n + 1) * ((n : ℝ) + 1) * Real.log 2) * (1/4 : ℝ) ^ n := by
        apply mul_le_mul_of_nonneg_left _ hBpos.le
        exact Finset.sum_le_sum fun n hn =>
          mul_le_mul_of_nonneg_right (hbucketcount n hn) (by positivity)
    _ = B * ∑ n ∈ F.image σf, (2 * C * Real.log 2) * (((n : ℝ) + 1) * (1/2 : ℝ) ^ n) := by
        congr 1
        refine Finset.sum_congr rfl fun n _ => ?_
        have h24 : (2 : ℝ) ^ (n + 1) * (1/4 : ℝ) ^ n = 2 * (1/2 : ℝ) ^ n := by
          rw [pow_succ, show ((1/2 : ℝ)) ^ n = (2 * (1/4 : ℝ)) ^ n by norm_num, mul_pow]
          ring
        calc (C * (2 : ℝ) ^ (n + 1) * ((n : ℝ) + 1) * Real.log 2) * (1/4 : ℝ) ^ n
            = C * Real.log 2 * ((n : ℝ) + 1) * ((2 : ℝ) ^ (n + 1) * (1/4 : ℝ) ^ n) := by ring
          _ = C * Real.log 2 * ((n : ℝ) + 1) * (2 * (1/2 : ℝ) ^ n) := by rw [h24]
          _ = (2 * C * Real.log 2) * (((n : ℝ) + 1) * (1/2 : ℝ) ^ n) := by ring
    _ = B * (2 * C * Real.log 2) * ∑ n ∈ F.image σf, (((n : ℝ) + 1) * (1/2 : ℝ) ^ n) := by
        rw [← Finset.mul_sum]; ring
    _ ≤ B * (2 * C * Real.log 2) * T := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        rw [hTdef]
        exact hser.sum_le_tsum _ (fun n _ => by positivity)
    _ = B * (2 * C * Real.log 2 * T) := by ring

/-- The divisor is nonnegative at every point (ξ is analytic). -/
lemma xiDivisor_nonneg (z : ℂ) : (0 : ℝ) ≤ ((xiDivisor E) z : ℝ) := by
  have hmero : MeromorphicOn E.F (Set.univ : Set ℂ) :=
    fun w _ => (E.differentiable.analyticAt w).meromorphicAt
  rw [xiDivisor, MeromorphicOn.divisor_apply hmero (Set.mem_univ z)]
  have := (E.differentiable.analyticAt z).meromorphicOrderAt_nonneg
  exact_mod_cast WithTop.untop₀_nonneg.mpr this

/-- **The single-zero multiplicity bound**: `m_ρ ≤ C·(‖ρ‖+2)·log(‖ρ‖+2)` —
the mass bridge applied to the singleton. -/
lemma xiDivisor_le_of_count {C : ℝ}
    (hCount : ∀ R : ℝ, 2 ≤ R →
      (∑ᶠ u, ((MeromorphicOn.divisor E.F (Metric.closedBall 0 R)) u : ℝ))
        ≤ C * R * Real.log R)
    (u : (XiZeros E)) :
    ((xiDivisor E) u.val : ℝ) ≤ C * (‖u.val‖ + 2) * Real.log (‖u.val‖ + 2) := by
  have hn0 : (0 : ℝ) ≤ ‖u.val‖ := norm_nonneg _
  have hR : (2 : ℝ) ≤ ‖u.val‖ + 2 := by linarith
  have hb := (divisorSum_le_of_zeros_in_ball (E := E)) hCount hR {u.val}
    (by intro z hz; rw [Finset.mem_singleton] at hz; rw [hz]; exact u.property)
    (by intro z hz; rw [Finset.mem_singleton] at hz; rw [hz]; linarith)
  rw [Finset.sum_singleton] at hb
  rwa [(xiDivisor_eq_ball_divisor (E := E)) (by linarith : ‖u.val‖ ≤ ‖u.val‖ + 2)]

/-- **The weighted square-summability** — multiplicities included:
`Σ_ρ m_ρ/‖ρ‖² < ∞`. Same bucket comparison as `(xiZeros_summable_inv_sq (E := E))`, with
each bucket's divisor MASS (not cardinality) bounded by the mass bridge — this
is what the M-test for the exponentiated factors actually consumes. -/
theorem xiZeros_summable_divisor_inv_sq :
    Summable (fun u : (XiZeros E) => ((xiDivisor E) u.val : ℝ) / ‖u.val‖ ^ 2) := by
  classical
  obtain ⟨C, hCpos, hCount⟩ := (zeroCount E)
  obtain ⟨r₀, hr₀pos, hr₀⟩ := (exists_xi_zeroFree_ball (E := E))
  have hnorm_ge : ∀ u : (XiZeros E), r₀ ≤ ‖u.val‖ := by
    intro u
    by_contra h
    push_neg at h
    exact hr₀ u.val h u.property
  set B : ℝ := 1 + 1 / r₀ ^ 2 with hBdef
  have hB1 : (1 : ℝ) ≤ B := by
    have : (0 : ℝ) ≤ 1 / r₀ ^ 2 := by positivity
    rw [hBdef]; linarith
  have hBpos : (0 : ℝ) < B := lt_of_lt_of_le one_pos hB1
  set σf : (XiZeros E) → ℕ := fun u => Nat.log 2 ⌊‖u.val‖⌋₊ with hσdef
  have hpoint : ∀ u : (XiZeros E), 1 / ‖u.val‖ ^ 2 ≤ B * (1/4 : ℝ) ^ σf u := by
    intro u
    rcases Nat.eq_zero_or_pos (σf u) with h0 | h1
    · rw [h0, pow_zero, mul_one]
      calc 1 / ‖u.val‖ ^ 2 ≤ 1 / r₀ ^ 2 := by
            apply one_div_le_one_div_of_le (by positivity)
            exact pow_le_pow_left₀ hr₀pos.le (hnorm_ge u) 2
        _ ≤ B := by rw [hBdef]; linarith
    · have h1' : 0 < Nat.log 2 ⌊‖u.val‖⌋₊ := h1
      have hfl_ne : ⌊‖u.val‖⌋₊ ≠ 0 := by
        intro hfl
        rw [hfl, Nat.log_zero_right] at h1'
        exact absurd h1' (lt_irrefl 0)
      have h2σ : (2 : ℝ) ^ σf u ≤ ‖u.val‖ := by
        have hnat : (2 : ℕ) ^ Nat.log 2 ⌊‖u.val‖⌋₊ ≤ ⌊‖u.val‖⌋₊ :=
          Nat.pow_log_le_self 2 hfl_ne
        calc (2 : ℝ) ^ σf u = ((2 ^ Nat.log 2 ⌊‖u.val‖⌋₊ : ℕ) : ℝ) := by push_cast; rfl
          _ ≤ (⌊‖u.val‖⌋₊ : ℝ) := by exact_mod_cast hnat
          _ ≤ ‖u.val‖ := Nat.floor_le (norm_nonneg _)
      have h4σ : (4 : ℝ) ^ σf u ≤ ‖u.val‖ ^ 2 := by
        calc (4 : ℝ) ^ σf u = ((2 : ℝ) ^ σf u) ^ 2 := by
              rw [← pow_mul, mul_comm (σf u) 2, pow_mul]; norm_num
          _ ≤ ‖u.val‖ ^ 2 := pow_le_pow_left₀ (by positivity) h2σ 2
      calc 1 / ‖u.val‖ ^ 2 ≤ 1 / (4 : ℝ) ^ σf u :=
            one_div_le_one_div_of_le (by positivity) h4σ
        _ = (1/4 : ℝ) ^ σf u := by rw [one_div_pow]
        _ ≤ B * (1/4 : ℝ) ^ σf u := le_mul_of_one_le_left (by positivity) hB1
  have hbucket : ∀ u : (XiZeros E), ‖u.val‖ ≤ (2 : ℝ) ^ (σf u + 1) := by
    intro u
    have h1 : ‖u.val‖ < ⌊‖u.val‖⌋₊ + 1 := Nat.lt_floor_add_one _
    have h2 : ⌊‖u.val‖⌋₊ + 1 ≤ 2 ^ (Nat.log 2 ⌊‖u.val‖⌋₊ + 1) := by
      have := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) ⌊‖u.val‖⌋₊
      omega
    calc ‖u.val‖ ≤ ((⌊‖u.val‖⌋₊ + 1 : ℕ) : ℝ) := by push_cast; linarith
      _ ≤ ((2 ^ (Nat.log 2 ⌊‖u.val‖⌋₊ + 1) : ℕ) : ℝ) := by exact_mod_cast h2
      _ = (2 : ℝ) ^ (σf u + 1) := by push_cast; rfl
  have hser : Summable (fun n : ℕ => ((n : ℝ) + 1) * (1/2 : ℝ) ^ n) := by
    have h1 : Summable (fun n : ℕ => (n : ℝ) ^ 1 * (1/2 : ℝ) ^ n) :=
      summable_pow_mul_geometric_of_norm_lt_one 1 (by rw [Real.norm_eq_abs]; norm_num)
    have h2 : Summable (fun n : ℕ => (1/2 : ℝ) ^ n) :=
      summable_geometric_of_lt_one (by norm_num) (by norm_num)
    have h3 := h1.add h2
    simpa [add_mul, pow_one] using h3
  set T : ℝ := ∑' n : ℕ, ((n : ℝ) + 1) * (1/2 : ℝ) ^ n with hTdef
  apply summable_of_sum_le (c := B * (2 * C * Real.log 2 * T))
    (by intro u; have := (xiDivisor_nonneg (E := E)) u.val; positivity)
  intro F
  -- the bucket MASS bound at R = 2^(n+1)
  have hmass : ∀ n : ℕ,
      (∑ u ∈ F.filter (fun u => σf u = n), ((xiDivisor E) u.val : ℝ))
        ≤ C * (2 : ℝ) ^ (n + 1) * ((n : ℝ) + 1) * Real.log 2 := by
    intro n
    have hR2 : (2 : ℝ) ≤ (2 : ℝ) ^ (n + 1) := by
      calc (2 : ℝ) = 2 ^ 1 := (pow_one 2).symm
        _ ≤ 2 ^ (n + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    have hnorm_mem : ∀ u ∈ F.filter (fun u => σf u = n), ‖u.val‖ ≤ (2 : ℝ) ^ (n + 1) := by
      intro u hu
      have hb := hbucket u
      rw [(Finset.mem_filter.mp hu).2] at hb
      exact hb
    have himg : (∑ u ∈ F.filter (fun u => σf u = n), ((xiDivisor E) u.val : ℝ))
        = ∑ z ∈ (F.filter (fun u => σf u = n)).image Subtype.val,
            ((MeromorphicOn.divisor E.F (Metric.closedBall 0 ((2 : ℝ) ^ (n + 1)))) z : ℝ) := by
      rw [Finset.sum_image (fun a _ b _ h => Subtype.val_injective h)]
      refine Finset.sum_congr rfl fun u hu => ?_
      rw [(xiDivisor_eq_ball_divisor (E := E)) (hnorm_mem u hu)]
    rw [himg]
    calc (∑ z ∈ (F.filter (fun u => σf u = n)).image Subtype.val,
            ((MeromorphicOn.divisor E.F (Metric.closedBall 0 ((2 : ℝ) ^ (n + 1)))) z : ℝ))
        ≤ C * (2 : ℝ) ^ (n + 1) * Real.log ((2 : ℝ) ^ (n + 1)) := by
          apply (divisorSum_le_of_zeros_in_ball (E := E)) hCount hR2
          · intro z hz
            obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hz
            exact u.property
          · intro z hz
            obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hz
            exact hnorm_mem u hu
      _ = C * (2 : ℝ) ^ (n + 1) * ((n : ℝ) + 1) * Real.log 2 := by
          rw [Real.log_pow]; push_cast; ring
  calc ∑ u ∈ F, ((xiDivisor E) u.val : ℝ) / ‖u.val‖ ^ 2
      ≤ ∑ u ∈ F, ((xiDivisor E) u.val : ℝ) * (B * (1/4 : ℝ) ^ σf u) := by
        refine Finset.sum_le_sum fun u _ => ?_
        rw [div_eq_mul_one_div]
        exact mul_le_mul_of_nonneg_left (hpoint u) ((xiDivisor_nonneg (E := E)) u.val)
    _ = ∑ n ∈ F.image σf, ∑ u ∈ F.filter (fun u => σf u = n),
          ((xiDivisor E) u.val : ℝ) * (B * (1/4 : ℝ) ^ σf u) :=
        (Finset.sum_fiberwise_of_maps_to (fun u hu => Finset.mem_image_of_mem σf hu) _).symm
    _ = ∑ n ∈ F.image σf, (B * (1/4 : ℝ) ^ n) *
          ∑ u ∈ F.filter (fun u => σf u = n), ((xiDivisor E) u.val : ℝ) := by
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun u hu => ?_
        rw [(Finset.mem_filter.mp hu).2]
        ring
    _ ≤ ∑ n ∈ F.image σf, (B * (1/4 : ℝ) ^ n) *
          (C * (2 : ℝ) ^ (n + 1) * ((n : ℝ) + 1) * Real.log 2) := by
        refine Finset.sum_le_sum fun n _ => ?_
        exact mul_le_mul_of_nonneg_left (hmass n) (by positivity)
    _ = ∑ n ∈ F.image σf, (B * (2 * C * Real.log 2)) * (((n : ℝ) + 1) * (1/2 : ℝ) ^ n) := by
        refine Finset.sum_congr rfl fun n _ => ?_
        have h24 : (2 : ℝ) ^ (n + 1) * (1/4 : ℝ) ^ n = 2 * (1/2 : ℝ) ^ n := by
          rw [pow_succ, show ((1/2 : ℝ)) ^ n = (2 * (1/4 : ℝ)) ^ n by norm_num, mul_pow]
          ring
        calc (B * (1/4 : ℝ) ^ n) * (C * (2 : ℝ) ^ (n + 1) * ((n : ℝ) + 1) * Real.log 2)
            = B * C * Real.log 2 * ((n : ℝ) + 1) * ((2 : ℝ) ^ (n + 1) * (1/4 : ℝ) ^ n) := by
              ring
          _ = B * C * Real.log 2 * ((n : ℝ) + 1) * (2 * (1/2 : ℝ) ^ n) := by rw [h24]
          _ = (B * (2 * C * Real.log 2)) * (((n : ℝ) + 1) * (1/2 : ℝ) ^ n) := by ring
    _ = (B * (2 * C * Real.log 2)) * ∑ n ∈ F.image σf, (((n : ℝ) + 1) * (1/2 : ℝ) ^ n) := by
        rw [Finset.mul_sum]
    _ ≤ (B * (2 * C * Real.log 2)) * T := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        rw [hTdef]
        exact hser.sum_le_tsum _ (fun n _ => by positivity)
    _ = B * (2 * C * Real.log 2 * T) := by ring

/-- The genus-1 factor is quadratically close to `1`: `‖(1−z)e^z − 1‖ ≤ 3‖z‖²`
for `‖z‖ ≤ 1` — the keystone's Taylor estimate transposed
(`(1−z)e^z = (1+u)e^{−u}` at `u = −z`; same two Mathlib bounds). -/
lemma norm_E1_sub_one_le {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖(1 - z) * Complex.exp z - 1‖ ≤ 3 * ‖z‖ ^ 2 := by
  have hfac : (1 - z) * Complex.exp z - 1
      = (Complex.exp z - 1 - z) - z * (Complex.exp z - 1) := by ring
  have h1 : ‖Complex.exp z - 1 - z‖ ≤ ‖z‖ ^ 2 := Complex.norm_exp_sub_one_sub_id_le hz
  have h2 : ‖Complex.exp z - 1‖ ≤ 2 * ‖z‖ := Complex.norm_exp_sub_one_le hz
  calc ‖(1 - z) * Complex.exp z - 1‖
      = ‖(Complex.exp z - 1 - z) - z * (Complex.exp z - 1)‖ := by rw [hfac]
    _ ≤ ‖Complex.exp z - 1 - z‖ + ‖z * (Complex.exp z - 1)‖ := norm_sub_le _ _
    _ = ‖Complex.exp z - 1 - z‖ + ‖z‖ * ‖Complex.exp z - 1‖ := by rw [norm_mul]
    _ ≤ ‖z‖ ^ 2 + ‖z‖ * (2 * ‖z‖) := by gcongr
    _ = 3 * ‖z‖ ^ 2 := by ring

/-- Powers stay quadratically close to `1`: if `‖a − 1‖ ≤ δ` then
`‖a^m − 1‖ ≤ m·δ·(1+δ)^m` (geometric-sum identity + termwise bounds). -/
lemma norm_pow_sub_one_le' {a : ℂ} {δ : ℝ} (hδ0 : 0 ≤ δ) (ha : ‖a - 1‖ ≤ δ) (m : ℕ) :
    ‖a ^ m - 1‖ ≤ m * δ * (1 + δ) ^ m := by
  have hnorm_a : ‖a‖ ≤ 1 + δ := by
    calc ‖a‖ = ‖(a - 1) + 1‖ := by ring_nf
      _ ≤ ‖a - 1‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
      _ ≤ δ + 1 := by rw [norm_one]; linarith
      _ = 1 + δ := by ring
  have hgeom : a ^ m - 1 = (a - 1) * ∑ k ∈ Finset.range m, a ^ k := by
    rw [← geom_sum_mul, mul_comm]
  rw [hgeom, norm_mul]
  have hsum : ‖∑ k ∈ Finset.range m, a ^ k‖ ≤ m * (1 + δ) ^ m := by
    calc ‖∑ k ∈ Finset.range m, a ^ k‖ ≤ ∑ k ∈ Finset.range m, ‖a ^ k‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _k ∈ Finset.range m, (1 + δ) ^ m := by
          refine Finset.sum_le_sum fun k hk => ?_
          rw [norm_pow]
          calc ‖a‖ ^ k ≤ (1 + δ) ^ k := pow_le_pow_left₀ (norm_nonneg a) hnorm_a k
            _ ≤ (1 + δ) ^ m := pow_le_pow_right₀ (by linarith)
                (Finset.mem_range.mp hk).le
      _ = m * (1 + δ) ^ m := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  calc ‖a - 1‖ * ‖∑ k ∈ Finset.range m, a ^ k‖ ≤ δ * (m * (1 + δ) ^ m) :=
        mul_le_mul ha hsum (norm_nonneg _) hδ0
    _ = m * δ * (1 + δ) ^ m := by ring

/-- **Step 3b — the product over ξ's zeros converges locally uniformly on
ℂ.** Fill route: `‖E₁(z) − 1‖ ≤ C‖z‖²` on compacts + S3a via the M-test;
the worked patterns are the keystone's `multipliable_weierstrass` and the
corpus's `multipliableLocallyUniformlyOn_eta`. -/
theorem xiFactor_multipliableLocallyUniformlyOn :
    MultipliableLocallyUniformlyOn (fun u : (XiZeros E) => (xiFactor E) u) Set.univ := by
  classical
  obtain ⟨C, hCpos, hCount⟩ := (zeroCount E)
  have hfun : (fun u : (XiZeros E) => (xiFactor E) u)
      = fun u : (XiZeros E) => fun s => 1 + ((xiFactor E) u s - 1) := by
    funext u s; ring
  rw [hfun]
  refine ⟨fun s => ∏' u : (XiZeros E), (1 + ((xiFactor E) u s - 1)), ?_⟩
  apply hasProdLocallyUniformlyOn_of_forall_compact isOpen_univ
  intro K _hKsub hcK
  -- a norm radius for the compact
  obtain ⟨r, hr⟩ := hcK.isBounded.subset_closedBall 0
  set R : ℝ := max r 1 with hRdef
  have hRpos : (0 : ℝ) < R := lt_of_lt_of_le one_pos (le_max_right r 1)
  have hKR : ∀ x ∈ K, ‖x‖ ≤ R := by
    intro x hx
    have := hr hx
    rw [Metric.mem_closedBall, dist_zero_right] at this
    exact le_trans this (le_max_left r 1)
  -- the weight and its summability
  set W : ℝ := 3 * R ^ 2 * Real.exp (12 * C * R ^ 2) with hWdef
  have hWpos : 0 < W := by rw [hWdef]; positivity
  have hsum : Summable (fun u : (XiZeros E) => W * (((xiDivisor E) u.val : ℝ) / ‖u.val‖ ^ 2)) :=
    (xiZeros_summable_divisor_inv_sq (E := E)).mul_left W
  set N : ℝ := max (2 * R) 2 with hNdef
  refine Summable.hasProdUniformlyOn_one_add hcK hsum ?_ ?_
  · -- the cofinite M-test bound: fails only on the finitely many zeros with ‖u‖ ≤ N
    rw [Filter.eventually_cofinite]
    apply Set.Finite.subset ((xiZeros_finite_norm_le (E := E)) N)
    intro u hu
    simp only [Set.mem_setOf_eq] at hu ⊢
    by_contra hN
    push_neg at hN
    apply hu
    intro x hx
    have hNu : N ≤ ‖u.val‖ := hN.le
    have hu2 : (2 : ℝ) ≤ ‖u.val‖ := le_trans (le_max_right (2 * R) 2) hNu
    have huR : 2 * R ≤ ‖u.val‖ := le_trans (le_max_left (2 * R) 2) hNu
    have hu0 : (0 : ℝ) < ‖u.val‖ := lt_of_lt_of_le two_pos hu2
    -- ‖x/u‖ ≤ 1/2 ≤ 1 and the E₁ estimate
    have hxu : ‖x / u.val‖ ≤ 1 := by
      rw [norm_div, div_le_one hu0]
      calc ‖x‖ ≤ R := hKR x hx
        _ ≤ 2 * R := by linarith
        _ ≤ ‖u.val‖ := huR
    set δ : ℝ := 3 * R ^ 2 / ‖u.val‖ ^ 2 with hδdef
    have hδ0 : 0 ≤ δ := by rw [hδdef]; positivity
    have hδb : ‖(1 - x / u.val) * Complex.exp (x / u.val) - 1‖ ≤ δ := by
      calc ‖(1 - x / u.val) * Complex.exp (x / u.val) - 1‖
          ≤ 3 * ‖x / u.val‖ ^ 2 := norm_E1_sub_one_le hxu
        _ ≤ δ := by
            rw [hδdef, norm_div, div_pow]
            have : ‖x‖ ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (norm_nonneg x) (hKR x hx) 2
            rw [mul_div_assoc]
            gcongr
    set m : ℕ := ((xiDivisor E) u.val).toNat with hmdef
    have hZnn : (0 : ℤ) ≤ (xiDivisor E) u.val := by exact_mod_cast (xiDivisor_nonneg (E := E)) u.val
    have hmcast : ((m : ℤ) : ℝ) = ((xiDivisor E) u.val : ℝ) := by
      rw [hmdef, Int.toNat_of_nonneg hZnn]
    -- multiplicity ratio bound: m/‖u‖² ≤ 4C
    have hmb : (m : ℝ) ≤ 4 * C * ‖u.val‖ ^ 2 := by
      have hlog : Real.log (‖u.val‖ + 2) ≤ 2 * ‖u.val‖ := by
        calc Real.log (‖u.val‖ + 2) ≤ (‖u.val‖ + 2) - 1 :=
              Real.log_le_sub_one_of_pos (by linarith)
          _ ≤ 2 * ‖u.val‖ := by linarith
      have hlognn : 0 ≤ Real.log (‖u.val‖ + 2) := Real.log_nonneg (by linarith)
      have hple : ‖u.val‖ + 2 ≤ 2 * ‖u.val‖ := by linarith
      calc (m : ℝ) = ((xiDivisor E) u.val : ℝ) := by exact_mod_cast hmcast
        _ ≤ C * (‖u.val‖ + 2) * Real.log (‖u.val‖ + 2) := (xiDivisor_le_of_count (E := E)) hCount u
        _ = C * ((‖u.val‖ + 2) * Real.log (‖u.val‖ + 2)) := by ring
        _ ≤ C * ((2 * ‖u.val‖) * (2 * ‖u.val‖)) := by
            apply mul_le_mul_of_nonneg_left _ hCpos.le
            exact mul_le_mul hple hlog hlognn (by linarith)
        _ = 4 * C * ‖u.val‖ ^ 2 := by ring
    -- exponent control: (1+δ)^m ≤ exp(12CR²)
    have hexp : (1 + δ) ^ m ≤ Real.exp (12 * C * R ^ 2) := by
      calc (1 + δ) ^ m ≤ Real.exp δ ^ m :=
            pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp δ]) m
        _ = Real.exp (m * δ) := (Real.exp_nat_mul δ m).symm
        _ ≤ Real.exp (12 * C * R ^ 2) := by
            apply Real.exp_le_exp.mpr
            have hmd : (m : ℝ) * δ = 3 * R ^ 2 * ((m : ℝ) / ‖u.val‖ ^ 2) := by
              rw [hδdef]; field_simp
            rw [hmd]
            calc 3 * R ^ 2 * ((m : ℝ) / ‖u.val‖ ^ 2) ≤ 3 * R ^ 2 * (4 * C) := by
                  apply mul_le_mul_of_nonneg_left _ (by positivity)
                  rw [div_le_iff₀ (by positivity)]
                  linarith [hmb]
              _ = 12 * C * R ^ 2 := by ring
    -- assemble the factor bound
    have hfactor : (xiFactor E) u x
        = ((1 - x / u.val) * Complex.exp (x / u.val)) ^ m := rfl
    calc ‖(xiFactor E) u x - 1‖
        = ‖((1 - x / u.val) * Complex.exp (x / u.val)) ^ m - 1‖ := by rw [hfactor]
      _ ≤ m * δ * (1 + δ) ^ m := norm_pow_sub_one_le' hδ0 hδb m
      _ ≤ m * δ * Real.exp (12 * C * R ^ 2) := by
          apply mul_le_mul_of_nonneg_left hexp (by positivity)
      _ = (3 * R ^ 2 * ((m : ℝ) / ‖u.val‖ ^ 2)) * Real.exp (12 * C * R ^ 2) := by
          rw [hδdef]; field_simp
      _ = W * ((m : ℝ) / ‖u.val‖ ^ 2) := by rw [hWdef]; ring
      _ = W * (((xiDivisor E) u.val : ℝ) / ‖u.val‖ ^ 2) := by
          congr 1
          rw [show ((m : ℝ)) = ((xiDivisor E) u.val : ℝ) by exact_mod_cast hmcast]
  · -- continuity of each factor on K
    intro u
    apply Continuous.continuousOn
    unfold xiFactor
    fun_prop

/-- The Hadamard product over ξ's zeros. -/
noncomputable def xiProduct (E : GrowthEntire) (s : ℂ) : ℂ :=
  ∏' u : (XiZeros E), (xiFactor E) u s

/-- Zeros of ξ are nonzero (ξ(0) = ½). -/
lemma xiZero_ne_zero (u : (XiZeros E)) : u.val ≠ 0 := by
  intro h
  have := u.property
  rw [h] at this
  exact E.ne_zero this

/-- The linear factor is nonzero off the zero: `s ≠ u ⟹ 1 − s/u ≠ 0`. -/
lemma one_sub_div_ne_zero (u : (XiZeros E)) {s : ℂ} (hsu : s ≠ u.val) :
    (1 : ℂ) - s / u.val ≠ 0 := by
  intro h
  apply hsu
  rw [sub_eq_zero, eq_comm, div_eq_one_iff_eq ((xiZero_ne_zero (E := E)) u)] at h
  exact h

/-- Each factor is entire. -/
lemma xiFactor_differentiable (u : (XiZeros E)) : Differentiable ℂ ((xiFactor E) u) := by
  unfold xiFactor
  fun_prop

/-- The factor vanishes only at its own zero: for `s ≠ u`, `(xiFactor E) u s ≠ 0`. -/
lemma xiFactor_ne_zero (u : (XiZeros E)) {s : ℂ} (hsu : s ≠ u.val) : (xiFactor E) u s ≠ 0 := by
  unfold xiFactor
  apply pow_ne_zero
  exact mul_ne_zero ((one_sub_div_ne_zero (E := E)) u hsu) (Complex.exp_ne_zero _)

/-- The pointwise tail bound (the S3b estimate at a single point): beyond the
threshold `max (2(‖s‖+1)) 2`, `‖(xiFactor E) u s − 1‖ ≤ W·m_u/‖u‖²`. -/
lemma xiFactor_sub_one_bound (s : ℂ) :
    ∃ W : ℝ, 0 < W ∧ ∀ u : (XiZeros E), max (2 * (‖s‖ + 1)) 2 ≤ ‖u.val‖ →
      ‖(xiFactor E) u s - 1‖ ≤ W * (((xiDivisor E) u.val : ℝ) / ‖u.val‖ ^ 2) := by
  classical
  obtain ⟨C, hCpos, hCount⟩ := (zeroCount E)
  set R : ℝ := ‖s‖ + 1 with hRdef
  have hRpos : (0 : ℝ) < R := by positivity
  refine ⟨3 * R ^ 2 * Real.exp (12 * C * R ^ 2), by positivity, fun u hNu => ?_⟩
  have hu2 : (2 : ℝ) ≤ ‖u.val‖ := le_trans (le_max_right (2 * R) 2) hNu
  have huR : 2 * R ≤ ‖u.val‖ := le_trans (le_max_left (2 * R) 2) hNu
  have hu0 : (0 : ℝ) < ‖u.val‖ := lt_of_lt_of_le two_pos hu2
  have hxu : ‖s / u.val‖ ≤ 1 := by
    rw [norm_div, div_le_one hu0]
    calc ‖s‖ ≤ R := by rw [hRdef]; linarith
      _ ≤ 2 * R := by linarith
      _ ≤ ‖u.val‖ := huR
  set δ : ℝ := 3 * R ^ 2 / ‖u.val‖ ^ 2 with hδdef
  have hδ0 : 0 ≤ δ := by rw [hδdef]; positivity
  have hδb : ‖(1 - s / u.val) * Complex.exp (s / u.val) - 1‖ ≤ δ := by
    calc ‖(1 - s / u.val) * Complex.exp (s / u.val) - 1‖
        ≤ 3 * ‖s / u.val‖ ^ 2 := norm_E1_sub_one_le hxu
      _ ≤ δ := by
          rw [hδdef, norm_div, div_pow, mul_div_assoc]
          gcongr
          rw [hRdef]
          linarith [norm_nonneg s]
  set m : ℕ := ((xiDivisor E) u.val).toNat with hmdef
  have hZnn : (0 : ℤ) ≤ (xiDivisor E) u.val := by exact_mod_cast (xiDivisor_nonneg (E := E)) u.val
  have hmcast : ((m : ℤ) : ℝ) = ((xiDivisor E) u.val : ℝ) := by
    rw [hmdef, Int.toNat_of_nonneg hZnn]
  have hmb : (m : ℝ) ≤ 4 * C * ‖u.val‖ ^ 2 := by
    have hlog : Real.log (‖u.val‖ + 2) ≤ 2 * ‖u.val‖ := by
      calc Real.log (‖u.val‖ + 2) ≤ (‖u.val‖ + 2) - 1 :=
            Real.log_le_sub_one_of_pos (by linarith)
        _ ≤ 2 * ‖u.val‖ := by linarith
    have hlognn : 0 ≤ Real.log (‖u.val‖ + 2) := Real.log_nonneg (by linarith)
    have hple : ‖u.val‖ + 2 ≤ 2 * ‖u.val‖ := by linarith
    calc (m : ℝ) = ((xiDivisor E) u.val : ℝ) := by exact_mod_cast hmcast
      _ ≤ C * (‖u.val‖ + 2) * Real.log (‖u.val‖ + 2) := (xiDivisor_le_of_count (E := E)) hCount u
      _ = C * ((‖u.val‖ + 2) * Real.log (‖u.val‖ + 2)) := by ring
      _ ≤ C * ((2 * ‖u.val‖) * (2 * ‖u.val‖)) := by
          apply mul_le_mul_of_nonneg_left _ hCpos.le
          exact mul_le_mul hple hlog hlognn (by linarith)
      _ = 4 * C * ‖u.val‖ ^ 2 := by ring
  have hexp : (1 + δ) ^ m ≤ Real.exp (12 * C * R ^ 2) := by
    calc (1 + δ) ^ m ≤ Real.exp δ ^ m :=
          pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp δ]) m
      _ = Real.exp (m * δ) := (Real.exp_nat_mul δ m).symm
      _ ≤ Real.exp (12 * C * R ^ 2) := by
          apply Real.exp_le_exp.mpr
          have hmd : (m : ℝ) * δ = 3 * R ^ 2 * ((m : ℝ) / ‖u.val‖ ^ 2) := by
            rw [hδdef]; field_simp
          rw [hmd]
          calc 3 * R ^ 2 * ((m : ℝ) / ‖u.val‖ ^ 2) ≤ 3 * R ^ 2 * (4 * C) := by
                apply mul_le_mul_of_nonneg_left _ (by positivity)
                rw [div_le_iff₀ (by positivity)]
                linarith [hmb]
            _ = 12 * C * R ^ 2 := by ring
  have hfactor : (xiFactor E) u s
      = ((1 - s / u.val) * Complex.exp (s / u.val)) ^ m := rfl
  calc ‖(xiFactor E) u s - 1‖
      = ‖((1 - s / u.val) * Complex.exp (s / u.val)) ^ m - 1‖ := by rw [hfactor]
    _ ≤ m * δ * (1 + δ) ^ m := norm_pow_sub_one_le' hδ0 hδb m
    _ ≤ m * δ * Real.exp (12 * C * R ^ 2) := by
        apply mul_le_mul_of_nonneg_left hexp (by positivity)
    _ = (3 * R ^ 2 * ((m : ℝ) / ‖u.val‖ ^ 2)) * Real.exp (12 * C * R ^ 2) := by
        rw [hδdef]; field_simp
    _ = (3 * R ^ 2 * Real.exp (12 * C * R ^ 2)) * ((m : ℝ) / ‖u.val‖ ^ 2) := by ring
    _ = (3 * R ^ 2 * Real.exp (12 * C * R ^ 2)) * (((xiDivisor E) u.val : ℝ) / ‖u.val‖ ^ 2) := by
        rw [show ((m : ℝ)) = (((xiDivisor E) u.val : ℤ) : ℝ) from by exact_mod_cast hmcast]

/-- The pointwise summability of the factor deviations. -/
lemma xiFactor_sub_one_summable (s : ℂ) :
    Summable (fun u : (XiZeros E) => ‖(xiFactor E) u s - 1‖) := by
  obtain ⟨W, hWpos, hbound⟩ := (xiFactor_sub_one_bound (E := E)) s
  apply Summable.of_norm_bounded_eventually
    (g := fun u : (XiZeros E) => W * (((xiDivisor E) u.val : ℝ) / ‖u.val‖ ^ 2))
    ((xiZeros_summable_divisor_inv_sq (E := E)).mul_left W)
  rw [Filter.eventually_cofinite]
  apply Set.Finite.subset ((xiZeros_finite_norm_le (E := E)) (max (2 * (‖s‖ + 1)) 2))
  intro u hu
  simp only [Set.mem_setOf_eq] at hu ⊢
  by_contra hN
  push_neg at hN
  apply hu
  rw [Real.norm_of_nonneg (norm_nonneg _)]
  exact hbound u hN.le

/-- The product is entire (locally uniform limit of finite products; the η pattern). -/
lemma xiProduct_differentiable : Differentiable ℂ (xiProduct E) := by
  intro z
  refine (((xiFactor_multipliableLocallyUniformlyOn (E := E)).hasProdLocallyUniformlyOn.differentiableOn
    ?_ isOpen_univ z (Set.mem_univ z)).differentiableAt
    (isOpen_univ.mem_nhds (Set.mem_univ z)))
  filter_upwards with F
  simpa [Finset.prod_fn] using
    DifferentiableOn.finset_prod (fun u _ => ((xiFactor_differentiable (E := E)) u).differentiableOn)

/-- Off the zero set the product does not vanish. -/
lemma xiProduct_ne_zero {s : ℂ} (hs : E.F s ≠ 0) : (xiProduct E) s ≠ 0 := by
  have hne : ∀ u : (XiZeros E), s ≠ u.val := fun u h => hs (h ▸ u.property)
  have hrw : (xiProduct E) s = ∏' u : (XiZeros E), (1 + ((xiFactor E) u s - 1)) := by
    unfold xiProduct
    congr 1
    funext u
    ring
  rw [hrw]
  apply tprod_one_add_ne_zero_of_summable
  · intro u
    have h1 : (1 : ℂ) + ((xiFactor E) u s - 1) = (xiFactor E) u s := by ring
    rw [h1]
    exact (xiFactor_ne_zero (E := E)) u (hne u)
  · exact (xiFactor_sub_one_summable (E := E)) s

/-- The per-factor log-derivative: `logDeriv (E₁(·/u)^m) s = m·(1/(s−u) + 1/u)`. -/
lemma logDeriv_xiFactor (u : (XiZeros E)) {s : ℂ} (hsu : s ≠ u.val) :
    logDeriv ((xiFactor E) u) s = ((xiDivisor E) u.val : ℂ) * (1 / (s - u.val) + 1 / u.val) := by
  have hu0 : (u.val : ℂ) ≠ 0 := (xiZero_ne_zero (E := E)) u
  have hZnn : (0 : ℤ) ≤ (xiDivisor E) u.val := by exact_mod_cast (xiDivisor_nonneg (E := E)) u.val
  set m : ℕ := ((xiDivisor E) u.val).toNat with hmdef
  have hmcast : ((m : ℤ) : ℂ) = ((xiDivisor E) u.val : ℂ) := by
    rw [hmdef, Int.toNat_of_nonneg hZnn]
  -- the base factor and its derivative
  set g : ℂ → ℂ := fun z => (1 - z / u.val) * Complex.exp (z / u.val) with hgdef
  have hgs : g s ≠ 0 :=
    mul_ne_zero ((one_sub_div_ne_zero (E := E)) u hsu) (Complex.exp_ne_zero _)
  have hg' : HasDerivAt g (-(s / u.val ^ 2) * Complex.exp (s / u.val)) s := by
    have h1 : HasDerivAt (fun z : ℂ => 1 - z / u.val) (-(1 / u.val)) s := by
      simpa using ((hasDerivAt_id s).div_const (u.val : ℂ)).const_sub 1
    have h2 : HasDerivAt (fun z : ℂ => Complex.exp (z / u.val))
        (Complex.exp (s / u.val) * (1 / u.val)) s := by
      simpa using (Complex.hasDerivAt_exp (s / u.val)).comp s
        ((hasDerivAt_id s).div_const (u.val : ℂ))
    have := h1.mul h2
    convert this using 1
    field_simp
    ring
  -- logDeriv of the m-th power
  have hpow : HasDerivAt (fun z => g z ^ m) (m * g s ^ (m - 1) * (-(s / u.val ^ 2)
      * Complex.exp (s / u.val))) s := hg'.pow m
  have hxifac : (xiFactor E) u = fun z => g z ^ m := rfl
  rw [hxifac, logDeriv, Pi.div_apply, hpow.deriv]
  rcases Nat.eq_zero_or_pos m with hm0 | hmpos
  · -- m = 0: both sides vanish
    have hd0 : (((xiDivisor E) u.val : ℤ) : ℂ) = 0 := by rw [← hmcast, hm0]; norm_num
    rw [hm0, hd0]
    simp
  · -- m ≥ 1: cancel g^{m−1}, then close the field algebra
    have hexp_ne : Complex.exp (s / u.val) ≠ 0 := Complex.exp_ne_zero _
    have hsub : (1 : ℂ) - s / u.val ≠ 0 := (one_sub_div_ne_zero (E := E)) u hsu
    have hms : g s ^ m = g s ^ (m - 1) * g s := by
      rw [← pow_succ, Nat.sub_add_cancel hmpos]
    have hnum : (m : ℂ) * g s ^ (m - 1) * (-(s / u.val ^ 2) * Complex.exp (s / u.val))
        = g s ^ (m - 1) * ((m : ℂ) * (-(s / u.val ^ 2) * Complex.exp (s / u.val))) := by
      ring
    rw [hnum, hms, mul_div_mul_left _ _ (pow_ne_zero _ hgs), ← hmcast]
    have hgexp : g s = (1 - s / u.val) * Complex.exp (s / u.val) := rfl
    rw [hgexp]
    have hsu' : s - u.val ≠ 0 := sub_ne_zero.mpr hsu
    have hx : -s + (u.val : ℂ) ≠ 0 := by
      intro h
      exact hsu' (by linear_combination -h)
    push_cast
    field_simp
    linear_combination ((m : ℂ) * s) * mul_inv_cancel₀ hx

/-- **The engine half of S4′** — the log-derivative of the Hadamard product is the
zero sum, at every point off the zero set (`logDeriv_tprod_eq_tsum`'s fourth fire;
the summability rides `Σ m_ρ/‖ρ‖²` since `1/(s−ρ) + 1/ρ = s/(ρ(s−ρ))`). -/
lemma logDeriv_xiProduct {s : ℂ} (hs : E.F s ≠ 0) :
    logDeriv (xiProduct E) s
      = ∑' u : (XiZeros E), (((xiDivisor E) u.val : ℂ) * (1 / (s - u.val) + 1 / u.val)) := by
  classical
  have hne : ∀ u : (XiZeros E), s ≠ u.val := fun u h => hs (h ▸ u.property)
  -- summability of the log-derivative terms
  have hm : Summable (fun u : (XiZeros E) => logDeriv ((xiFactor E) u) s) := by
    apply Summable.congr _ (fun u => ((logDeriv_xiFactor (E := E)) u (hne u)).symm)
    -- Summable m·(1/(s−u)+1/u), bounded eventually by 2‖s‖·m/‖u‖²
    apply Summable.of_norm_bounded_eventually
      (g := fun u : (XiZeros E) => (2 * ‖s‖) * (((xiDivisor E) u.val : ℝ) / ‖u.val‖ ^ 2))
      ((xiZeros_summable_divisor_inv_sq (E := E)).mul_left (2 * ‖s‖))
    rw [Filter.eventually_cofinite]
    apply Set.Finite.subset ((xiZeros_finite_norm_le (E := E)) (2 * ‖s‖ + 2))
    intro u hu
    simp only [Set.mem_setOf_eq] at hu ⊢
    by_contra hN
    push_neg at hN
    apply hu
    have hu0 : (0 : ℝ) < ‖u.val‖ := by linarith [norm_nonneg s]
    have hsu' : (s : ℂ) - u.val ≠ 0 := sub_ne_zero.mpr (hne u)
    have hu0' : (u.val : ℂ) ≠ 0 := (xiZero_ne_zero (E := E)) u
    -- collapse the two fractions and bound
    have hcollapse : (1 / (s - u.val) + 1 / u.val) = s / (u.val * (s - u.val)) := by
      field_simp
      ring
    have hlower : ‖u.val‖ / 2 ≤ ‖s - u.val‖ := by
      have h1 : ‖s - u.val‖ ≥ ‖u.val‖ - ‖s‖ := by
        calc ‖s - u.val‖ = ‖u.val - s‖ := by rw [norm_sub_rev]
          _ ≥ ‖u.val‖ - ‖s‖ := norm_sub_norm_le _ _
      linarith [hN.le]
    have hZnn : (0 : ℝ) ≤ ((xiDivisor E) u.val : ℝ) := (xiDivisor_nonneg (E := E)) u.val
    calc ‖((xiDivisor E) u.val : ℂ) * (1 / (s - u.val) + 1 / u.val)‖
        = ((xiDivisor E) u.val : ℝ) * ‖(1 / (s - u.val) + 1 / u.val)‖ := by
          rw [norm_mul]
          congr 1
          rw [show (((xiDivisor E) u.val : ℤ) : ℂ) = ((((xiDivisor E) u.val : ℤ) : ℝ) : ℂ) by push_cast; rfl,
            Complex.norm_real, Real.norm_of_nonneg hZnn]
      _ = ((xiDivisor E) u.val : ℝ) * (‖s‖ / (‖u.val‖ * ‖s - u.val‖)) := by
          rw [hcollapse, norm_div, norm_mul]
      _ ≤ ((xiDivisor E) u.val : ℝ) * (‖s‖ / (‖u.val‖ * (‖u.val‖ / 2))) := by
          apply mul_le_mul_of_nonneg_left _ hZnn
          apply div_le_div_of_nonneg_left (norm_nonneg s) (by positivity)
          exact mul_le_mul_of_nonneg_left hlower (norm_nonneg _)
      _ = (2 * ‖s‖) * (((xiDivisor E) u.val : ℝ) / ‖u.val‖ ^ 2) := by
          field_simp
  -- fire the engine
  have h := logDeriv_tprod_eq_tsum (s := Set.univ) isOpen_univ (Set.mem_univ s)
    (f := fun u : (XiZeros E) => (xiFactor E) u)
    (fun u => (xiFactor_ne_zero (E := E)) u (hne u))
    (fun u => ((xiFactor_differentiable (E := E)) u).differentiableOn)
    hm
    (xiFactor_multipliableLocallyUniformlyOn (E := E))
    ((xiProduct_ne_zero (E := E)) hs)
  have h2 : logDeriv (xiProduct E) s = ∑' u : (XiZeros E), logDeriv ((xiFactor E) u) s := h
  rw [h2]
  exact tsum_congr fun u => (logDeriv_xiFactor (E := E)) u (hne u)

-- ── Stage 2 bricks: the product's local structure at each zero ──
/-- Pointwise multipliability of the factors at every point. -/
lemma xiFactor_multipliable (s : ℂ) : Multipliable (fun u : (XiZeros E) => (xiFactor E) u s) := by
  have h := Complex.multipliable_one_add_of_summable ((xiFactor_sub_one_summable (E := E)) s).of_norm
  exact h.congr fun u => by ring

set_option maxHeartbeats 800000 in
/-- The product splits off any single factor. -/
lemma xiProduct_split (u₀ : (XiZeros E)) (s : ℂ) :
    (xiProduct E) s = (xiFactor E) u₀ s
      * ∏' u : ({u₀}ᶜ : Set (XiZeros E)), (xiFactor E) u.val s := by
  have hms : Multipliable ((fun u : (XiZeros E) => (xiFactor E) u s) ∘ (↑) :
      ({u₀} : Set (XiZeros E)) → ℂ) := by
    haveI : Finite ({u₀} : Set (XiZeros E)) := (Set.finite_singleton u₀).to_subtype
    exact Multipliable.of_finite
  have hmc : Multipliable ((fun u : (XiZeros E) => (xiFactor E) u s) ∘ (↑) :
      ({u₀}ᶜ : Set (XiZeros E)) → ℂ) := by
    have hnorm := ((xiFactor_sub_one_summable (E := E)) s).subtype (({u₀}ᶜ : Set (XiZeros E)))
    have h2 : Summable (fun v : ({u₀}ᶜ : Set (XiZeros E)) => (xiFactor E) v.val s - 1) :=
      hnorm.of_norm
    have h := Complex.multipliable_one_add_of_summable h2
    exact h.congr fun v => by simp only [Function.comp_apply]; ring
  have h := Multipliable.tprod_mul_tprod_compl (f := fun u : (XiZeros E) => (xiFactor E) u s) hms hmc
  calc (xiProduct E) s = ∏' u : (XiZeros E), (xiFactor E) u s := rfl
    _ = (∏' u : ({u₀} : Set (XiZeros E)), (xiFactor E) u.val s)
        * ∏' u : ({u₀}ᶜ : Set (XiZeros E)), (xiFactor E) u.val s := h.symm
    _ = (xiFactor E) u₀ s * ∏' u : ({u₀}ᶜ : Set (XiZeros E)), (xiFactor E) u.val s := by
        rw [show (∏' u : ({u₀} : Set (XiZeros E)), (xiFactor E) u.val s) = (xiFactor E) u₀ s from
          tprod_singleton u₀ (fun u : (XiZeros E) => (xiFactor E) u s)]

/-- The complementary product does not vanish at the omitted zero. -/
lemma xiProduct_rest_ne_zero (u₀ : (XiZeros E)) :
    (∏' u : ({u₀}ᶜ : Set (XiZeros E)), (xiFactor E) u.val u₀.val) ≠ 0 := by
  have hrw : (∏' u : ({u₀}ᶜ : Set (XiZeros E)), (xiFactor E) u.val u₀.val)
      = ∏' u : ({u₀}ᶜ : Set (XiZeros E)), (1 + ((xiFactor E) u.val u₀.val - 1)) := by
    exact tprod_congr fun u => by ring
  rw [hrw]
  apply tprod_one_add_ne_zero_of_summable
  · intro u
    have hvne : u.val ≠ u₀ := fun h => u.property (Set.mem_singleton_iff.mpr h)
    have hne : u₀.val ≠ u.val.val := (Subtype.val_injective.ne hvne).symm
    have h1 : (1 : ℂ) + ((xiFactor E) u.val u₀.val - 1) = (xiFactor E) u.val u₀.val := by ring
    rw [h1]
    exact (xiFactor_ne_zero (E := E)) u.val hne
  · have hs := ((xiFactor_sub_one_summable (E := E)) u₀.val).subtype ({u₀}ᶜ : Set (XiZeros E))
    exact hs.congr fun u => rfl

/-- The omitted factor in explicit unit form: `(xiFactor E) u₀ s = (s−u₀)^m · unit(s)^m`. -/
lemma xiFactor_eq_pow_mul_unit (u₀ : (XiZeros E)) (s : ℂ) :
    (xiFactor E) u₀ s = (s - u₀.val) ^ ((xiDivisor E) u₀.val).toNat
      * ((-1 / u₀.val) * Complex.exp (s / u₀.val)) ^ ((xiDivisor E) u₀.val).toNat := by
  unfold xiFactor
  rw [← mul_pow]
  congr 1
  have hu := (xiZero_ne_zero (E := E)) u₀
  field_simp
  ring

/-- The S3b M-test, generalized to an arbitrary subfamily of zeros: the product over
any `S : Set (XiZeros E)` converges locally uniformly on ℂ. -/
theorem xiFactor_multipliableLocallyUniformlyOn_subtype (S : Set (XiZeros E)) :
    MultipliableLocallyUniformlyOn (fun v : S => (xiFactor E) v.val) Set.univ := by
  classical
  obtain ⟨C, hCpos, hCount⟩ := (zeroCount E)
  have hfun : (fun v : S => (xiFactor E) v.val)
      = fun v : S => fun s => 1 + ((xiFactor E) v.val s - 1) := by
    funext v s; ring
  rw [hfun]
  refine ⟨fun s => ∏' v : S, (1 + ((xiFactor E) v.val s - 1)), ?_⟩
  apply hasProdLocallyUniformlyOn_of_forall_compact isOpen_univ
  intro K _hKsub hcK
  obtain ⟨r, hr⟩ := hcK.isBounded.subset_closedBall 0
  set R : ℝ := max r 1 with hRdef
  have hRpos : (0 : ℝ) < R := lt_of_lt_of_le one_pos (le_max_right r 1)
  have hKR : ∀ x ∈ K, ‖x‖ ≤ R := by
    intro x hx
    have := hr hx
    rw [Metric.mem_closedBall, dist_zero_right] at this
    exact le_trans this (le_max_left r 1)
  set W : ℝ := 3 * R ^ 2 * Real.exp (12 * C * R ^ 2) with hWdef
  have hsum : Summable (fun v : S => W * (((xiDivisor E) v.val.val : ℝ) / ‖v.val.val‖ ^ 2)) := by
    have h0 := ((xiZeros_summable_divisor_inv_sq (E := E)).mul_left W).subtype S
    exact h0.congr fun v => rfl
  set N : ℝ := max (2 * R) 2 with hNdef
  refine Summable.hasProdUniformlyOn_one_add hcK hsum ?_ ?_
  · -- cofinite M-test bound on the subfamily
    rw [Filter.eventually_cofinite]
    have hfin : {v : S | ‖v.val.val‖ ≤ N}.Finite := by
      have h1 : {v : S | ‖v.val.val‖ ≤ N}
          = Subtype.val ⁻¹' {u : (XiZeros E) | ‖u.val‖ ≤ N} := rfl
      rw [h1]
      exact ((xiZeros_finite_norm_le (E := E)) N).preimage Subtype.val_injective.injOn
    apply Set.Finite.subset hfin
    intro v hv
    simp only [Set.mem_setOf_eq] at hv ⊢
    by_contra hN
    push_neg at hN
    apply hv
    intro x hx
    have hNu : N ≤ ‖v.val.val‖ := hN.le
    have hu2 : (2 : ℝ) ≤ ‖v.val.val‖ := le_trans (le_max_right (2 * R) 2) hNu
    have huR : 2 * R ≤ ‖v.val.val‖ := le_trans (le_max_left (2 * R) 2) hNu
    have hu0 : (0 : ℝ) < ‖v.val.val‖ := lt_of_lt_of_le two_pos hu2
    have hxu : ‖x / v.val.val‖ ≤ 1 := by
      rw [norm_div, div_le_one hu0]
      calc ‖x‖ ≤ R := hKR x hx
        _ ≤ 2 * R := by linarith
        _ ≤ ‖v.val.val‖ := huR
    set δ : ℝ := 3 * R ^ 2 / ‖v.val.val‖ ^ 2 with hδdef
    have hδ0 : 0 ≤ δ := by rw [hδdef]; positivity
    have hδb : ‖(1 - x / v.val.val) * Complex.exp (x / v.val.val) - 1‖ ≤ δ := by
      calc ‖(1 - x / v.val.val) * Complex.exp (x / v.val.val) - 1‖
          ≤ 3 * ‖x / v.val.val‖ ^ 2 := norm_E1_sub_one_le hxu
        _ ≤ δ := by
            rw [hδdef, norm_div, div_pow, mul_div_assoc]
            gcongr
            exact hKR x hx
    set m : ℕ := ((xiDivisor E) v.val.val).toNat with hmdef
    have hZnn : (0 : ℤ) ≤ (xiDivisor E) v.val.val := by exact_mod_cast (xiDivisor_nonneg (E := E)) v.val.val
    have hmcast : ((m : ℤ) : ℝ) = ((xiDivisor E) v.val.val : ℝ) := by
      rw [hmdef, Int.toNat_of_nonneg hZnn]
    have hmb : (m : ℝ) ≤ 4 * C * ‖v.val.val‖ ^ 2 := by
      have hlog : Real.log (‖v.val.val‖ + 2) ≤ 2 * ‖v.val.val‖ := by
        calc Real.log (‖v.val.val‖ + 2) ≤ (‖v.val.val‖ + 2) - 1 :=
              Real.log_le_sub_one_of_pos (by linarith)
          _ ≤ 2 * ‖v.val.val‖ := by linarith
      have hlognn : 0 ≤ Real.log (‖v.val.val‖ + 2) := Real.log_nonneg (by linarith)
      have hple : ‖v.val.val‖ + 2 ≤ 2 * ‖v.val.val‖ := by linarith
      calc (m : ℝ) = ((xiDivisor E) v.val.val : ℝ) := by exact_mod_cast hmcast
        _ ≤ C * (‖v.val.val‖ + 2) * Real.log (‖v.val.val‖ + 2) :=
            (xiDivisor_le_of_count (E := E)) hCount v.val
        _ = C * ((‖v.val.val‖ + 2) * Real.log (‖v.val.val‖ + 2)) := by ring
        _ ≤ C * ((2 * ‖v.val.val‖) * (2 * ‖v.val.val‖)) := by
            apply mul_le_mul_of_nonneg_left _ hCpos.le
            exact mul_le_mul hple hlog hlognn (by linarith)
        _ = 4 * C * ‖v.val.val‖ ^ 2 := by ring
    have hexp : (1 + δ) ^ m ≤ Real.exp (12 * C * R ^ 2) := by
      calc (1 + δ) ^ m ≤ Real.exp δ ^ m :=
            pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp δ]) m
        _ = Real.exp (m * δ) := (Real.exp_nat_mul δ m).symm
        _ ≤ Real.exp (12 * C * R ^ 2) := by
            apply Real.exp_le_exp.mpr
            have hmd : (m : ℝ) * δ = 3 * R ^ 2 * ((m : ℝ) / ‖v.val.val‖ ^ 2) := by
              rw [hδdef]; field_simp
            rw [hmd]
            calc 3 * R ^ 2 * ((m : ℝ) / ‖v.val.val‖ ^ 2) ≤ 3 * R ^ 2 * (4 * C) := by
                  apply mul_le_mul_of_nonneg_left _ (by positivity)
                  rw [div_le_iff₀ (by positivity)]
                  linarith [hmb]
              _ = 12 * C * R ^ 2 := by ring
    have hfactor : (xiFactor E) v.val x
        = ((1 - x / v.val.val) * Complex.exp (x / v.val.val)) ^ m := rfl
    calc ‖(xiFactor E) v.val x - 1‖
        = ‖((1 - x / v.val.val) * Complex.exp (x / v.val.val)) ^ m - 1‖ := by rw [hfactor]
      _ ≤ m * δ * (1 + δ) ^ m := norm_pow_sub_one_le' hδ0 hδb m
      _ ≤ m * δ * Real.exp (12 * C * R ^ 2) := by
          apply mul_le_mul_of_nonneg_left hexp (by positivity)
      _ = (3 * R ^ 2 * ((m : ℝ) / ‖v.val.val‖ ^ 2)) * Real.exp (12 * C * R ^ 2) := by
          rw [hδdef]; field_simp
      _ = W * ((m : ℝ) / ‖v.val.val‖ ^ 2) := by rw [hWdef]; ring
      _ = W * (((xiDivisor E) v.val.val : ℝ) / ‖v.val.val‖ ^ 2) := by
          rw [show ((m : ℝ)) = (((xiDivisor E) v.val.val : ℤ) : ℝ) from by exact_mod_cast hmcast]
  · intro v
    apply Continuous.continuousOn
    unfold xiFactor
    fun_prop

/-- The complementary product is entire. -/
lemma xiProduct_rest_differentiable (u₀ : (XiZeros E)) :
    Differentiable ℂ (fun s => ∏' v : ({u₀}ᶜ : Set (XiZeros E)), (xiFactor E) v.val s) := by
  intro z
  have hM := (xiFactor_multipliableLocallyUniformlyOn_subtype (E := E)) ({u₀}ᶜ : Set (XiZeros E))
  refine ((hM.hasProdLocallyUniformlyOn.differentiableOn
    ?_ isOpen_univ z (Set.mem_univ z)).differentiableAt
    (isOpen_univ.mem_nhds (Set.mem_univ z)))
  filter_upwards with F
  simpa [Finset.prod_fn] using
    DifferentiableOn.finset_prod
      (fun v _ => ((xiFactor_differentiable (E := E)) v.val).differentiableOn)

/-- ξ is not locally identically zero anywhere (identity theorem against ξ(0) = ½). -/
lemma xi_analyticOrderAt_ne_top (z : ℂ) : analyticOrderAt E.F z ≠ ⊤ := by
  intro htop
  have hev : E.F =ᶠ[nhds z] 0 := analyticOrderAt_eq_top.mp htop
  have hall : Set.EqOn E.F 0 Set.univ :=
    AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (fun w _ => E.differentiable.analyticAt w) isPreconnected_univ
      (Set.mem_univ z) hev
  have h0 := hall (Set.mem_univ (0 : ℂ))
  exact E.ne_zero h0

/-- **ξ's local factorization at each zero**: `ξ =ᶠ (s−u₀)^m • A` with `A` analytic
and nonvanishing at `u₀`, where `m = (xiDivisor E) u₀` — the divisor IS the local order. -/
lemma xi_locally_eq_pow_smul (u₀ : (XiZeros E)) :
    ∃ A : ℂ → ℂ, AnalyticAt ℂ A u₀.val ∧ A u₀.val ≠ 0 ∧
      ∀ᶠ s in nhds u₀.val, E.F s = (s - u₀.val) ^ ((xiDivisor E) u₀.val).toNat • A s := by
  have hA : AnalyticAt ℂ E.F u₀.val := E.differentiable.analyticAt u₀.val
  obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp ((xi_analyticOrderAt_ne_top (E := E)) u₀.val)
  have hmeroU : MeromorphicOn E.F (Set.univ : Set ℂ) :=
    fun w _ => (E.differentiable.analyticAt w).meromorphicAt
  have hdiv : (xiDivisor E) u₀.val = (n : ℤ) := by
    rw [xiDivisor, MeromorphicOn.divisor_apply hmeroU (Set.mem_univ _),
      hA.meromorphicOrderAt_eq, ← hn]
    rfl
  have htn : ((xiDivisor E) u₀.val).toNat = n := by rw [hdiv]; exact Int.toNat_natCast n
  obtain ⟨g, hg, hg0, hev⟩ := (hA.analyticOrderAt_eq_natCast).mp hn.symm
  exact ⟨g, hg, hg0, by rw [htn]; exact hev⟩

/-- **The product's global factorization at each zero, unit exhibited**:
`P(s) = (s−u₀)^m · [unit(s)^m · rest(s)]` for every `s`. -/
lemma xiProduct_eq_pow_mul (u₀ : (XiZeros E)) (s : ℂ) :
    (xiProduct E) s = (s - u₀.val) ^ ((xiDivisor E) u₀.val).toNat
      * (((-1 / u₀.val) * Complex.exp (s / u₀.val)) ^ ((xiDivisor E) u₀.val).toNat
        * ∏' v : ({u₀}ᶜ : Set (XiZeros E)), (xiFactor E) v.val s) := by
  rw [(xiProduct_split (E := E)) u₀ s, (xiFactor_eq_pow_mul_unit (E := E)) u₀ s]
  ring

/-- The product's unit bracket is analytic at the zero. -/
lemma xiProduct_unit_analyticAt (u₀ : (XiZeros E)) :
    AnalyticAt ℂ (fun s => ((-1 / u₀.val) * Complex.exp (s / u₀.val))
        ^ ((xiDivisor E) u₀.val).toNat
      * ∏' v : ({u₀}ᶜ : Set (XiZeros E)), (xiFactor E) v.val s) u₀.val := by
  apply AnalyticAt.mul
  · apply Differentiable.analyticAt
    fun_prop
  · exact ((xiProduct_rest_differentiable (E := E)) u₀).analyticAt u₀.val

/-- The product's unit bracket does not vanish at the zero. -/
lemma xiProduct_unit_ne_zero (u₀ : (XiZeros E)) :
    ((-1 / u₀.val) * Complex.exp (u₀.val / u₀.val)) ^ ((xiDivisor E) u₀.val).toNat
      * (∏' v : ({u₀}ᶜ : Set (XiZeros E)), (xiFactor E) v.val u₀.val) ≠ 0 := by
  apply mul_ne_zero
  · apply pow_ne_zero
    apply mul_ne_zero
    · have := (xiZero_ne_zero (E := E)) u₀
      simp [this]
    · exact Complex.exp_ne_zero _
  · exact (xiProduct_rest_ne_zero (E := E)) u₀

/-- The zero set of ξ is countable (a countable union of the finite ball slices). -/
lemma xiZeroSet_countable : {z : ℂ | E.F z = 0}.Countable := by
  have h : {z : ℂ | E.F z = 0} = ⋃ n : ℕ, Subtype.val '' {u : (XiZeros E) | ‖u.val‖ ≤ n} := by
    ext z
    simp only [Set.mem_setOf_eq, Set.mem_iUnion, Set.mem_image]
    constructor
    · intro hz
      obtain ⟨n, hn⟩ := exists_nat_ge ‖z‖
      exact ⟨n, ⟨z, hz⟩, hn, rfl⟩
    · rintro ⟨n, u, _, rfl⟩
      exact u.property
  rw [h]
  exact Set.countable_iUnion fun n => (((xiZeros_finite_norm_le (E := E)) n).image _).countable

/-- `h = logDeriv ξ − logDeriv P` is born meromorphic. -/
lemma logDeriv_sub_meromorphicOn :
    MeromorphicOn (logDeriv E.F - logDeriv (xiProduct E)) Set.univ := by
  have h1 : MeromorphicOn E.F Set.univ :=
    fun z _ => (E.differentiable.analyticAt z).meromorphicAt
  have h2 : MeromorphicOn (xiProduct E) Set.univ :=
    fun z _ => ((xiProduct_differentiable (E := E)).analyticAt z).meromorphicAt
  exact h1.logDeriv.sub h2.logDeriv

/-- Off the zero set, `h` is analytic. -/
lemma logDeriv_sub_analyticAt {s : ℂ} (hs : E.F s ≠ 0) :
    AnalyticAt ℂ (logDeriv E.F - logDeriv (xiProduct E)) s := by
  have hP := (xiProduct_ne_zero (E := E)) hs
  have h1 : AnalyticAt ℂ (logDeriv E.F) s :=
    ((E.differentiable.analyticAt s).deriv).div (E.differentiable.analyticAt s) hs
  have h2 : AnalyticAt ℂ (logDeriv (xiProduct E)) s :=
    (((xiProduct_differentiable (E := E)).analyticAt s).deriv).div
      ((xiProduct_differentiable (E := E)).analyticAt s) hP
  exact h1.sub h2

/-- The shifted-power log-derivative: `logDeriv ((·−a)^m) s = m/(s−a)` for `s ≠ a`. -/
lemma logDeriv_pow_sub {a s : ℂ} (m : ℕ) (hs : s ≠ a) :
    logDeriv (fun z => (z - a) ^ m) s = m / (s - a) := by
  have hcomp : (fun z : ℂ => (z - a) ^ m) = (· ^ m) ∘ (· - a) := rfl
  rw [hcomp, logDeriv_comp (by fun_prop) (by fun_prop), logDeriv_pow]
  have hd : deriv (· - a) s = 1 := by
    simpa using deriv_sub_const (f := fun z : ℂ => z) (c := a)
  rw [hd, mul_one]

/-- **The pole cancellation**: at every zero, `h` has nonnegative order — the
`m/(s−u₀)` poles of the two log-derivatives cancel through the matching
factorizations. -/
lemma logDeriv_sub_orderAt_nonneg (u₀ : (XiZeros E)) :
    0 ≤ meromorphicOrderAt (logDeriv E.F - logDeriv (xiProduct E)) u₀.val := by
  classical
  obtain ⟨A, hA, hA0, hAev⟩ := (xi_locally_eq_pow_smul (E := E)) u₀
  set m : ℕ := ((xiDivisor E) u₀.val).toNat with hm
  set G : ℂ → ℂ := fun s => ((-1 / u₀.val) * Complex.exp (s / u₀.val)) ^ m
      * ∏' v : ({u₀}ᶜ : Set (XiZeros E)), (xiFactor E) v.val s with hGdef
  have hGan : AnalyticAt ℂ G u₀.val := (xiProduct_unit_analyticAt (E := E)) u₀
  have hG0 : G u₀.val ≠ 0 := (xiProduct_unit_ne_zero (E := E)) u₀
  have hPfun : (xiProduct E) = fun s => (s - u₀.val) ^ m * G s :=
    funext fun s => (xiProduct_eq_pow_mul (E := E)) u₀ s
  have hGdiff : Differentiable ℂ G := by
    rw [hGdef]
    exact (Differentiable.pow (by fun_prop) m).mul ((xiProduct_rest_differentiable (E := E)) u₀)
  have hAev0 : ∀ᶠ s in nhds u₀.val, A s ≠ 0 := hA.continuousAt.eventually_ne hA0
  have hGev0 : ∀ᶠ s in nhds u₀.val, G s ≠ 0 := hGan.continuousAt.eventually_ne hG0
  -- the identity h = logDeriv A − logDeriv G on a punctured neighborhood
  have hkey : (logDeriv E.F - logDeriv (xiProduct E))
      =ᶠ[nhdsWithin u₀.val {u₀.val}ᶜ] (logDeriv A - logDeriv G) := by
    have hAloc : ∀ᶠ s in nhds u₀.val,
        E.F =ᶠ[nhds s] fun z => (z - u₀.val) ^ m • A z := hAev.eventually_nhds
    filter_upwards [nhdsWithin_le_nhds hAloc, nhdsWithin_le_nhds hAev0,
      nhdsWithin_le_nhds hGev0, nhdsWithin_le_nhds hA.eventually_analyticAt,
      self_mem_nhdsWithin] with s hxi hAs hGs hAan hne
    have hsne : s ≠ u₀.val := hne
    have hpow_ne : (s - u₀.val) ^ m ≠ 0 := pow_ne_zero _ (sub_ne_zero.mpr hsne)
    -- ξ side
    have hld_xi : logDeriv E.F s = m / (s - u₀.val) + logDeriv A s := by
      have h1 : logDeriv E.F s = logDeriv (fun z => (z - u₀.val) ^ m • A z) s := by
        unfold logDeriv
        rw [Pi.div_apply, Pi.div_apply, hxi.deriv_eq, hxi.self_of_nhds]
      rw [h1]
      have hsmul : (fun z => (z - u₀.val) ^ m • A z)
          = fun z => (z - u₀.val) ^ m * A z := by
        funext z; rw [smul_eq_mul]
      rw [hsmul, logDeriv_mul s hpow_ne hAs (by fun_prop) hAan.differentiableAt,
        logDeriv_pow_sub m hsne]
    -- P side
    have hld_P : logDeriv (xiProduct E) s = m / (s - u₀.val) + logDeriv G s := by
      rw [hPfun, logDeriv_mul (f := fun z => (z - u₀.val) ^ m) (g := G) s hpow_ne hGs
        (by fun_prop) (hGdiff s), logDeriv_pow_sub m hsne]
    simp only [Pi.sub_apply]
    rw [hld_xi, hld_P]
    ring
  rw [meromorphicOrderAt_congr hkey]
  have han : AnalyticAt ℂ (logDeriv A - logDeriv G) u₀.val := by
    have h1 : AnalyticAt ℂ (logDeriv A) u₀.val := (hA.deriv).div hA hA0
    have h2 : AnalyticAt ℂ (logDeriv G) u₀.val := (hGan.deriv).div hGan hG0
    exact h1.sub h2
  exact han.meromorphicOrderAt_nonneg

/-- `h` has nonnegative order at every point of ℂ. -/
lemma logDeriv_sub_orderAt_nonneg_all (z : ℂ) :
    0 ≤ meromorphicOrderAt (logDeriv E.F - logDeriv (xiProduct E)) z := by
  by_cases hz : E.F z = 0
  · exact (logDeriv_sub_orderAt_nonneg (E := E)) ⟨z, hz⟩
  · exact ((logDeriv_sub_analyticAt (E := E)) hz).meromorphicOrderAt_nonneg

/-- **The entire extension of `logDeriv ξ − logDeriv P`** — the normal-form
representative of the born-meromorphic difference. -/
noncomputable def logDerivDiff (E : GrowthEntire) : ℂ → ℂ :=
  toMeromorphicNFOn (logDeriv E.F - logDeriv (xiProduct E)) Set.univ

/-- The extension is entire (nonnegative divisor ⟺ analytic, on the NF representative). -/
lemma logDerivDiff_analyticOnNhd : AnalyticOnNhd ℂ (logDerivDiff E) Set.univ := by
  unfold logDerivDiff
  have hNF : MeromorphicNFOn
      (toMeromorphicNFOn (logDeriv E.F - logDeriv (xiProduct E)) Set.univ) Set.univ :=
    meromorphicNFOn_toMeromorphicNFOn _ _
  rw [← hNF.divisor_nonneg_iff_analyticOnNhd,
    MeromorphicOn.divisor_of_toMeromorphicNFOn (logDeriv_sub_meromorphicOn (E := E))]
  intro z
  simp only [Function.locallyFinsuppWithin.coe_zero, Pi.zero_apply,
    MeromorphicOn.divisor_apply (logDeriv_sub_meromorphicOn (E := E)) (Set.mem_univ z)]
  exact WithTop.untop₀_nonneg.mpr ((logDeriv_sub_orderAt_nonneg_all (E := E)) z)

/-- Off the zero set, the extension IS the difference of the log-derivatives. -/
lemma logDerivDiff_eq_off_zeros {s : ℂ} (hs : E.F s ≠ 0) :
    (logDerivDiff E) s = logDeriv E.F s - logDeriv (xiProduct E) s := by
  have han := (logDeriv_sub_analyticAt (E := E)) hs
  have h1 := toMeromorphicNFOn_eq_toMeromorphicNFAt_on_nhds
    (logDeriv_sub_meromorphicOn (E := E)) (Set.mem_univ s)
  have h2 : toMeromorphicNFAt (logDeriv E.F - logDeriv (xiProduct E)) s
      = (logDeriv E.F - logDeriv (xiProduct E)) :=
    toMeromorphicNFAt_eq_self.2 han.meromorphicNFAt
  have h3 : (logDerivDiff E) s = toMeromorphicNFAt (logDeriv E.F - logDeriv (xiProduct E)) s s := by
    have := h1.self_of_nhds
    exact this
  rw [h3, h2]
  rfl

/-- The log-derivative of `e^{Bz}` is `B`. -/
lemma logDeriv_exp_mul (B s : ℂ) : logDeriv (fun z => Complex.exp (B * z)) s = B := by
  have h : (fun z : ℂ => Complex.exp (B * z)) = Complex.exp ∘ (fun z => B * z) := rfl
  rw [h, logDeriv_comp (by fun_prop) (by fun_prop)]
  have h1 : logDeriv Complex.exp (B * s) = 1 := by
    rw [logDeriv_apply, Complex.deriv_exp, div_self (Complex.exp_ne_zero _)]
  have h2 : deriv (fun z : ℂ => B * z) s = B := by
    simpa using ((hasDerivAt_id s).const_mul B).deriv
  rw [h1, h2, one_mul]

/-- **S4 given constancy — the assembly.** If the entire extension of
`logDeriv ξ − logDeriv P` is constant, the Hadamard factorization follows:
`logDeriv_eqOn_iff` on the zero-free set hands proportionality, and the identity
theorem extends it to all of ℂ. -/
lemma xi_eq_exp_mul_xiProduct_of_const
    (hconst : ∃ B : ℂ, ∀ s : ℂ, (logDerivDiff E) s = B) :
    ∃ A B : ℂ, ∀ s : ℂ, E.F s = Complex.exp (A + B * s) * (xiProduct E) s := by
  classical
  obtain ⟨B, hB⟩ := hconst
  set U : Set ℂ := {s : ℂ | E.F s ≠ 0} with hUdef
  have hUopen : IsOpen U := by
    rw [hUdef]
    exact E.differentiable.continuous.isOpen_preimage _ isOpen_ne
  have hUconn : IsPreconnected U := by
    have h1 : U = {z : ℂ | E.F z = 0}ᶜ := by
      rw [hUdef]; ext z; simp
    rw [h1]
    have hpath := (xiZeroSet_countable (E := E)).isPathConnected_compl_of_one_lt_rank
      (by rw [Complex.rank_real_complex]; norm_num)
    exact hpath.isConnected.isPreconnected
  set g : ℂ → ℂ := fun s => Complex.exp (B * s) * (xiProduct E) s with hgdef
  have hgd : Differentiable ℂ g := by
    rw [hgdef]
    exact (Differentiable.mul (by fun_prop) (xiProduct_differentiable (E := E)))
  have hfn : ∀ s ∈ U, E.F s ≠ 0 := fun s hs => hs
  have hgn : ∀ s ∈ U, g s ≠ 0 := fun s hs =>
    mul_ne_zero (Complex.exp_ne_zero _) ((xiProduct_ne_zero (E := E)) hs)
  have heq : Set.EqOn (logDeriv E.F) (logDeriv g) U := by
    intro s hs
    have h1 : logDeriv g s = B + logDeriv (xiProduct E) s := by
      rw [hgdef,
        logDeriv_mul (f := fun z => Complex.exp (B * z)) (g := (xiProduct E)) s
          (Complex.exp_ne_zero _) ((xiProduct_ne_zero (E := E)) hs)
          (by fun_prop) ((xiProduct_differentiable (E := E)) s),
        logDeriv_exp_mul]
    have h2 : logDeriv E.F s = (logDerivDiff E) s + logDeriv (xiProduct E) s := by
      rw [(logDerivDiff_eq_off_zeros (E := E)) hs]; ring
    rw [h2, hB s, h1]
  have hiff := logDeriv_eqOn_iff
    (E.differentiable.differentiableOn) (hgd.differentiableOn) hUopen hUconn hgn hfn
  obtain ⟨c, hc0, hcg⟩ := hiff.mp heq
  -- 2 is off the zero set (nontrivial zeros live in the open strip)
  have hU2 : (0 : ℂ) ∈ U := by
    rw [hUdef]
    exact E.ne_zero
  have hev : E.F =ᶠ[nhds 0] (fun s => c * g s) := by
    filter_upwards [hUopen.mem_nhds hU2] with s hs
    simpa [smul_eq_mul] using hcg hs
  have hxian : AnalyticOnNhd ℂ E.F Set.univ := fun z _ => E.differentiable.analyticAt z
  have hcgan : AnalyticOnNhd ℂ (fun s => c * g s) Set.univ := fun z _ =>
    Differentiable.analyticAt (hgd.const_mul c) z
  have hall : Set.EqOn E.F (fun s => c * g s) Set.univ :=
    hxian.eqOn_of_preconnected_of_eventuallyEq hcgan isPreconnected_univ
      (Set.mem_univ 0) hev
  refine ⟨Complex.log c, B, fun s => ?_⟩
  have hs := hall (Set.mem_univ s)
  rw [hs, hgdef]
  rw [Complex.exp_add, Complex.exp_log hc0]
  ring

/-- ξ's meromorphic order at a zero is its divisor. -/
lemma xi_meromorphicOrderAt (u₀ : (XiZeros E)) :
    meromorphicOrderAt E.F u₀.val = (((xiDivisor E) u₀.val).toNat : ℤ) := by
  have hA : AnalyticAt ℂ E.F u₀.val := E.differentiable.analyticAt u₀.val
  obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp ((xi_analyticOrderAt_ne_top (E := E)) u₀.val)
  have hmeroU : MeromorphicOn E.F (Set.univ : Set ℂ) :=
    fun w _ => (E.differentiable.analyticAt w).meromorphicAt
  have hdiv : (xiDivisor E) u₀.val = (n : ℤ) := by
    rw [xiDivisor, MeromorphicOn.divisor_apply hmeroU (Set.mem_univ _),
      hA.meromorphicOrderAt_eq, ← hn]
    rfl
  rw [hA.meromorphicOrderAt_eq, ← hn, hdiv]
  rfl

/-- The shifted power has meromorphic order `m` at its base point. -/
lemma meromorphicOrderAt_pow_sub (a : ℂ) (m : ℕ) :
    meromorphicOrderAt (fun z : ℂ => (z - a) ^ m) a = (m : ℤ) := by
  have hA : AnalyticAt ℂ (fun z : ℂ => (z - a) ^ m) a := by fun_prop
  rw [hA.meromorphicOrderAt_eq]
  have h : analyticOrderAt (fun z : ℂ => (z - a) ^ m) a = (m : ℕ∞) := by
    rw [hA.analyticOrderAt_eq_natCast]
    exact ⟨fun _ => 1, analyticAt_const, one_ne_zero, by
      filter_upwards with z
      simp⟩
  rw [h]
  rfl

/-- The product's meromorphic order at each zero is the divisor. -/
lemma xiProduct_meromorphicOrderAt (u₀ : (XiZeros E)) :
    meromorphicOrderAt (xiProduct E) u₀.val = (((xiDivisor E) u₀.val).toNat : ℤ) := by
  set m : ℕ := ((xiDivisor E) u₀.val).toNat with hm
  set G : ℂ → ℂ := fun s => ((-1 / u₀.val) * Complex.exp (s / u₀.val)) ^ m
      * ∏' v : ({u₀}ᶜ : Set (XiZeros E)), (xiFactor E) v.val s with hGdef
  have hGan : AnalyticAt ℂ G u₀.val := (xiProduct_unit_analyticAt (E := E)) u₀
  have hG0 : G u₀.val ≠ 0 := (xiProduct_unit_ne_zero (E := E)) u₀
  have hPfun : (xiProduct E) = fun s => (s - u₀.val) ^ m * G s :=
    funext fun s => (xiProduct_eq_pow_mul (E := E)) u₀ s
  rw [hPfun]
  have hbridge : (fun s => (s - u₀.val) ^ m * G s)
      = (fun z : ℂ => (z - u₀.val) ^ m) * G := rfl
  rw [hbridge,
    meromorphicOrderAt_mul
      (by fun_prop : AnalyticAt ℂ (fun z : ℂ => (z - u₀.val) ^ m) u₀.val).meromorphicAt
      hGan.meromorphicAt,
    meromorphicOrderAt_pow_sub]
  have hGord : meromorphicOrderAt G u₀.val = 0 := by
    rw [hGan.meromorphicOrderAt_eq]
    have h0 : analyticOrderAt G u₀.val = 0 := by
      rw [analyticOrderAt_eq_zero]
      exact Or.inr hG0
    rw [h0]
    rfl
  rw [hGord, add_zero]

/-- The quotient ξ/P has meromorphic order ZERO at every point. -/
lemma xi_div_xiProduct_orderAt (z : ℂ) :
    meromorphicOrderAt (fun s => E.F s / (xiProduct E) s) z = 0 := by
  have hxA : AnalyticAt ℂ E.F z := E.differentiable.analyticAt z
  have hPA : AnalyticAt ℂ (xiProduct E) z := (xiProduct_differentiable (E := E)).analyticAt z
  have hdiv : (fun s => E.F s / (xiProduct E) s) = fun s => E.F s * ((xiProduct E) s)⁻¹ := by
    funext s; rw [div_eq_mul_inv]
  have hbridge : (fun s => E.F s * ((xiProduct E) s)⁻¹) = E.F * (xiProduct E)⁻¹ := rfl
  rw [hdiv, hbridge, meromorphicOrderAt_mul hxA.meromorphicAt hPA.meromorphicAt.inv,
    meromorphicOrderAt_inv]
  by_cases hz : E.F z = 0
  · rw [(xi_meromorphicOrderAt (E := E)) ⟨z, hz⟩, (xiProduct_meromorphicOrderAt (E := E)) ⟨z, hz⟩]
    simp
  · have h1 : meromorphicOrderAt E.F z = 0 := by
      rw [hxA.meromorphicOrderAt_eq]
      have : analyticOrderAt E.F z = 0 := by
        rw [analyticOrderAt_eq_zero]; exact Or.inr hz
      rw [this]; rfl
    have h2 : meromorphicOrderAt (xiProduct E) z = 0 := by
      rw [hPA.meromorphicOrderAt_eq]
      have : analyticOrderAt (xiProduct E) z = 0 := by
        rw [analyticOrderAt_eq_zero]
        exact Or.inr ((xiProduct_ne_zero (E := E)) hz)
      rw [this]; rfl
    rw [h1, h2]
    simp

/-- The raw quotient is meromorphic. -/
lemma xi_div_xiProduct_meromorphicOn :
    MeromorphicOn (fun s => E.F s / (xiProduct E) s) Set.univ := by
  have h1 : MeromorphicOn E.F Set.univ :=
    fun z _ => (E.differentiable.analyticAt z).meromorphicAt
  have h2 : MeromorphicOn (xiProduct E) Set.univ :=
    fun z _ => ((xiProduct_differentiable (E := E)).analyticAt z).meromorphicAt
  exact h1.div h2

/-- **The Hadamard quotient** — the entire, nowhere-vanishing normal-form
representative of ξ/P. -/
noncomputable def xiQuotient (E : GrowthEntire) : ℂ → ℂ :=
  toMeromorphicNFOn (fun s => E.F s / (xiProduct E) s) Set.univ

/-- The quotient's order is zero everywhere (transported through the NF agreement). -/
lemma xiQuotient_orderAt (z : ℂ) : meromorphicOrderAt (xiQuotient E) z = 0 := by
  have hagree := (xi_div_xiProduct_meromorphicOn (E := E)).toMeromorphicNFOn_eq_self_on_nhdsNE
    (Set.mem_univ z)
  rw [show (xiQuotient E) = toMeromorphicNFOn (fun s => E.F s / (xiProduct E) s) Set.univ from rfl,
    meromorphicOrderAt_congr hagree]
  exact (xi_div_xiProduct_orderAt (E := E)) z

/-- The quotient is entire. -/
lemma xiQuotient_analyticAt (z : ℂ) : AnalyticAt ℂ (xiQuotient E) z := by
  have hNF : MeromorphicNFOn (xiQuotient E) Set.univ := meromorphicNFOn_toMeromorphicNFOn _ _
  have := (hNF (Set.mem_univ z)).meromorphicOrderAt_nonneg_iff_analyticAt
  exact this.mp (by rw [(xiQuotient_orderAt (E := E))])

/-- The quotient never vanishes. -/
lemma xiQuotient_ne_zero (z : ℂ) : (xiQuotient E) z ≠ 0 := by
  have hNF : MeromorphicNFOn (xiQuotient E) Set.univ := meromorphicNFOn_toMeromorphicNFOn _ _
  exact ((hNF (Set.mem_univ z)).meromorphicOrderAt_eq_zero_iff).mp ((xiQuotient_orderAt (E := E)) z)

/-- Off the zero set, the quotient IS ξ/P. -/
lemma xiQuotient_eq_off_zeros {s : ℂ} (hs : E.F s ≠ 0) :
    (xiQuotient E) s = E.F s / (xiProduct E) s := by
  have han : AnalyticAt ℂ (fun z => E.F z / (xiProduct E) z) s := by
    exact (E.differentiable.analyticAt s).div
      ((xiProduct_differentiable (E := E)).analyticAt s) ((xiProduct_ne_zero (E := E)) hs)
  have h1 := toMeromorphicNFOn_eq_toMeromorphicNFAt_on_nhds
    (xi_div_xiProduct_meromorphicOn (E := E)) (Set.mem_univ s)
  have h2 : toMeromorphicNFAt (fun z => E.F z / (xiProduct E) z) s
      = (fun z => E.F z / (xiProduct E) z) :=
    toMeromorphicNFAt_eq_self.2 han.meromorphicNFAt
  have h3 : (xiQuotient E) s = toMeromorphicNFAt (fun z => E.F z / (xiProduct E) z) s s :=
    h1.self_of_nhds
  rw [h3, h2]

/-- `2` is not a zero of ξ (nontrivial zeros live in the open strip). -/
lemma xi_zero_ne_zero : E.F 0 ≠ 0 := E.ne_zero

/-- **(d2) — the wire**: the log-derivative of the Hadamard quotient IS the entire
extension of `logDeriv ξ − logDeriv P` (identity theorem from the zero-free set). -/
lemma logDeriv_xiQuotient_eq : logDeriv (xiQuotient E) = (logDerivDiff E) := by
  have hUopen : IsOpen {s : ℂ | E.F s ≠ 0} :=
    E.differentiable.continuous.isOpen_preimage _ isOpen_ne
  have hlQ : AnalyticOnNhd ℂ (logDeriv (xiQuotient E)) Set.univ := fun z _ =>
    (((xiQuotient_analyticAt (E := E)) z).deriv).div ((xiQuotient_analyticAt (E := E)) z) ((xiQuotient_ne_zero (E := E)) z)
  have hev : logDeriv (xiQuotient E) =ᶠ[nhds 0] (logDerivDiff E) := by
    filter_upwards [hUopen.mem_nhds (xi_zero_ne_zero (E := E))] with s hs
    have hPne := (xiProduct_ne_zero (E := E)) hs
    have hevQ : (xiQuotient E) =ᶠ[nhds s] fun z => E.F z / (xiProduct E) z := by
      filter_upwards [hUopen.mem_nhds hs] with z hz
      exact (xiQuotient_eq_off_zeros (E := E)) hz
    have h1 : logDeriv (xiQuotient E) s = logDeriv (fun z => E.F z / (xiProduct E) z) s := by
      unfold logDeriv
      rw [Pi.div_apply, Pi.div_apply, hevQ.deriv_eq, hevQ.self_of_nhds]
    rw [h1,
      logDeriv_div (f := E.F) (g := (xiProduct E)) s hs hPne
        (E.differentiable s) ((xiProduct_differentiable (E := E)) s),
      (logDerivDiff_eq_off_zeros (E := E)) hs]
  have hall := hlQ.eqOn_of_preconnected_of_eventuallyEq (logDerivDiff_analyticOnNhd (E := E))
    isPreconnected_univ (Set.mem_univ 0) hev
  funext s
  exact hall (Set.mem_univ s)

open Metric

/-- **(d4) — the constancy machine.** Given the growth bound on the Hadamard
quotient (the (d3) estimate), the entire extension of `logDeriv ξ − logDeriv P`
is constant: per ball, Morera's primitive `g` of `H` satisfies `e^g = c·Q` by
`logDeriv_eqOn_iff`, so `Re g = log‖Q‖ + const ≤ C·R·log R`; Borel–Carathéodory
bounds `‖g‖`, the Cauchy estimate kills the second derivative as `R → ∞`, and
`H′ ≡ 0` forces constancy. -/
lemma logDerivDiff_const_of_growth
    (hgrowth : ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, 2 ≤ ‖s‖ →
      ‖(xiQuotient E) s‖ ≤ Real.exp (C * ‖s‖ * Real.log ‖s‖)) :
    ∃ B : ℂ, ∀ s : ℂ, (logDerivDiff E) s = B := by
  classical
  obtain ⟨C, hCpos, hC⟩ := hgrowth
  have hHan : ∀ z : ℂ, AnalyticAt ℂ (logDerivDiff E) z :=
    fun z => (logDerivDiff_analyticOnNhd (E := E)) z (Set.mem_univ z)
  have hHd : Differentiable ℂ (logDerivDiff E) := fun z => (hHan z).differentiableAt
  have hQd : Differentiable ℂ (xiQuotient E) := fun z => ((xiQuotient_analyticAt (E := E)) z).differentiableAt
  -- the compact-head constant: max of log‖Q‖ on the closed 2-ball
  have hlogQcont : Continuous fun z : ℂ => Real.log ‖(xiQuotient E) z‖ := by
    apply Continuous.log (continuous_norm.comp hQd.continuous)
    intro z
    exact norm_ne_zero_iff.mpr ((xiQuotient_ne_zero (E := E)) z)
  obtain ⟨z₂, -, hz₂max⟩ := (isCompact_closedBall (0 : ℂ) 2).exists_isMaxOn
    ⟨0, by simp⟩ hlogQcont.continuousOn
  set K : ℝ := max (Real.log ‖(xiQuotient E) z₂‖) 0 + |Real.log ‖(xiQuotient E) 0‖| + 1 with hKdef
  have hK1 : 1 ≤ K := by
    rw [hKdef]
    have h1 : (0:ℝ) ≤ max (Real.log ‖(xiQuotient E) z₂‖) 0 := le_max_right _ _
    have h2 : (0:ℝ) ≤ |Real.log ‖(xiQuotient E) 0‖| := abs_nonneg _
    linarith
  -- the global log-bound on balls
  have hlogQ : ∀ ρ : ℝ, 2 ≤ ρ → ∀ z : ℂ, ‖z‖ ≤ ρ →
      Real.log ‖(xiQuotient E) z‖ ≤ C * ρ * Real.log ρ + K := by
    intro ρ hρ z hz
    have hρpos : (0:ℝ) < ρ := by linarith
    have hlogρ : (0:ℝ) < Real.log ρ := Real.log_pos (by linarith)
    by_cases h2 : ‖z‖ ≤ 2
    · have hle : Real.log ‖(xiQuotient E) z‖ ≤ Real.log ‖(xiQuotient E) z₂‖ :=
        hz₂max (by simpa [Metric.mem_closedBall, dist_zero_right] using h2)
      have : Real.log ‖(xiQuotient E) z₂‖ ≤ K := by
        rw [hKdef]
        have := le_max_left (Real.log ‖(xiQuotient E) z₂‖) 0
        have h2' : (0:ℝ) ≤ |Real.log ‖(xiQuotient E) 0‖| := abs_nonneg _
        linarith
      have hpos : (0:ℝ) ≤ C * ρ * Real.log ρ := by positivity
      linarith
    · push_neg at h2
      have hb := hC z h2.le
      have hQpos : (0:ℝ) < ‖(xiQuotient E) z‖ := norm_pos_iff.mpr ((xiQuotient_ne_zero (E := E)) z)
      have hle : Real.log ‖(xiQuotient E) z‖ ≤ C * ‖z‖ * Real.log ‖z‖ := by
        calc Real.log ‖(xiQuotient E) z‖
            ≤ Real.log (Real.exp (C * ‖z‖ * Real.log ‖z‖)) :=
              Real.log_le_log hQpos hb
          _ = C * ‖z‖ * Real.log ‖z‖ := Real.log_exp _
      have hmono : C * ‖z‖ * Real.log ‖z‖ ≤ C * ρ * Real.log ρ := by
        have hz1 : (1:ℝ) ≤ ‖z‖ := by linarith
        have hlz : (0:ℝ) ≤ Real.log ‖z‖ := Real.log_nonneg hz1
        have hll : Real.log ‖z‖ ≤ Real.log ρ := Real.log_le_log (by linarith) hz
        have h1 : C * ‖z‖ ≤ C * ρ := by
          apply mul_le_mul_of_nonneg_left hz hCpos.le
        calc C * ‖z‖ * Real.log ‖z‖ ≤ C * ρ * Real.log ‖z‖ :=
              mul_le_mul_of_nonneg_right h1 hlz
          _ ≤ C * ρ * Real.log ρ := by
              apply mul_le_mul_of_nonneg_left hll (by positivity)
      have hKpos : (0:ℝ) ≤ K := by linarith
      linarith
  -- the per-radius derivative bound
  have hcore : ∀ s₀ : ℂ, ∀ R : ℝ, 2 ≤ R → ‖s₀‖ ≤ R →
      ‖deriv (logDerivDiff E) s₀‖ ≤ 2 * (2 * (C * (5*R) * Real.log (5*R) + 2*K + 1)) / R^2 := by
    intro s₀ R hR2 hs₀R
    have hRpos : (0:ℝ) < R := by linarith
    have h5Rpos : (0:ℝ) < 5*R := by linarith
    set M : ℝ := C * (5*R) * Real.log (5*R) + 2*K + 1 with hMdef
    have hMpos : (0:ℝ) < M := by
      rw [hMdef]
      have : (0:ℝ) < Real.log (5*R) := Real.log_pos (by linarith)
      have h1 : (0:ℝ) ≤ C * (5*R) * Real.log (5*R) := by positivity
      linarith
    -- Morera's primitive, normalized at 0
    obtain ⟨g₀, hg₀⟩ := (hHd.differentiableOn :
      DifferentiableOn ℂ (logDerivDiff E) (ball (0:ℂ) (5*R))).isExactOn_ball
    set g : ℂ → ℂ := fun z => g₀ z - g₀ 0 with hgdef
    have hg : ∀ z ∈ ball (0:ℂ) (5*R), HasDerivAt g ((logDerivDiff E) z) z := by
      intro z hz
      simpa [hgdef] using (hg₀ z hz).sub_const (g₀ 0)
    have hg0 : g 0 = 0 := by simp [hgdef]
    have h0mem : (0:ℂ) ∈ ball (0:ℂ) (5*R) := by
      simp only [Metric.mem_ball, dist_zero_right, norm_zero]
      linarith
    -- e^g = c·Q on the ball (logDeriv_eqOn_iff; both log-derivatives are H)
    have hgd : DifferentiableOn ℂ g (ball (0:ℂ) (5*R)) :=
      fun z hz => ((hg z hz).differentiableAt).differentiableWithinAt
    have hexpgd : DifferentiableOn ℂ (fun z => Complex.exp (g z)) (ball (0:ℂ) (5*R)) :=
      fun z hz => (((hg z hz).cexp).differentiableAt).differentiableWithinAt
    have hEqLog : Set.EqOn (logDeriv fun z => Complex.exp (g z)) (logDeriv (xiQuotient E))
        (ball (0:ℂ) (5*R)) := by
      intro z hz
      have hd := (hg z hz).cexp
      have h1 : logDeriv (fun w => Complex.exp (g w)) z = (logDerivDiff E) z := by
        rw [logDeriv_apply, hd.deriv]
        field_simp
      have h2 : logDeriv (xiQuotient E) z = (logDerivDiff E) z := congrFun (logDeriv_xiQuotient_eq (E := E)) z
      rw [h1, h2]
    obtain ⟨c, hc0, hceq⟩ := (logDeriv_eqOn_iff hexpgd hQd.differentiableOn
      isOpen_ball (convex_ball (0:ℂ) (5*R)).isPreconnected
      (fun z _ => (xiQuotient_ne_zero (E := E)) z)
      (fun z _ => Complex.exp_ne_zero _)).mp hEqLog
    -- Re g bound on the ball
    have hReg : Set.MapsTo g (ball (0:ℂ) (5*R)) {z : ℂ | z.re < M} := by
      intro z hz
      simp only [Set.mem_setOf_eq]
      have hzeq := hceq hz
      have h0eq := hceq h0mem
      simp only [Pi.smul_apply, smul_eq_mul] at hzeq h0eq
      rw [hg0, Complex.exp_zero] at h0eq
      -- ‖c‖ from the normalization: 1 = c·Q(0)
      have hnc : ‖c‖ = ‖(xiQuotient E) 0‖⁻¹ := by
        have hQ0 : ‖(xiQuotient E) 0‖ ≠ 0 := norm_ne_zero_iff.mpr ((xiQuotient_ne_zero (E := E)) 0)
        have h1 : ‖c‖ * ‖(xiQuotient E) 0‖ = 1 := by
          rw [← norm_mul, ← h0eq, norm_one]
        field_simp
        linear_combination h1
      have hexpre : Real.exp ((g z).re) = ‖c‖ * ‖(xiQuotient E) z‖ := by
        rw [← Complex.norm_exp, hzeq, norm_mul]
      have hlog : (g z).re = Real.log ‖c‖ + Real.log ‖(xiQuotient E) z‖ := by
        have hcpos : (0:ℝ) < ‖c‖ := norm_pos_iff.mpr hc0
        have hQpos : (0:ℝ) < ‖(xiQuotient E) z‖ := norm_pos_iff.mpr ((xiQuotient_ne_zero (E := E)) z)
        have := congrArg Real.log hexpre
        rwa [Real.log_exp, Real.log_mul hcpos.ne' hQpos.ne'] at this
      have hlogc : Real.log ‖c‖ = - Real.log ‖(xiQuotient E) 0‖ := by
        rw [hnc, Real.log_inv]
      have hzn : ‖z‖ ≤ 5*R := by
        have := mem_ball.mp hz
        rw [dist_zero_right] at this
        linarith
      have hQb := hlogQ (5*R) (by linarith) z hzn
      rw [hlog, hlogc]
      have habs : - Real.log ‖(xiQuotient E) 0‖ ≤ |Real.log ‖(xiQuotient E) 0‖| := neg_le_abs _
      have hKln : |Real.log ‖(xiQuotient E) 0‖| ≤ K := by
        rw [hKdef]
        have := le_max_right (Real.log ‖(xiQuotient E) z₂‖) 0
        linarith [le_max_right (Real.log ‖(xiQuotient E) z₂‖) (0:ℝ)]
      rw [hMdef]
      linarith
    -- Borel–Carathéodory on the ball, then the bound on the sphere around s₀
    have hgball : ∀ z ∈ sphere s₀ R, ‖g z‖ ≤ 2 * M := by
      intro z hz
      have hzn : ‖z‖ ≤ 2*R := by
        have h1 : dist z s₀ = R := mem_sphere.mp hz
        calc ‖z‖ = ‖(z - s₀) + s₀‖ := by ring_nf
          _ ≤ ‖z - s₀‖ + ‖s₀‖ := norm_add_le _ _
          _ = dist z s₀ + ‖s₀‖ := by rw [dist_eq_norm]
          _ ≤ R + R := by rw [h1]; linarith
          _ = 2*R := by ring
      have hzmem : z ∈ ball (0:ℂ) (5*R) := by
        simp only [Metric.mem_ball, dist_zero_right]
        linarith
      have hBC := borelCaratheodory hMpos hgd hReg h5Rpos hzmem
      rw [hg0] at hBC
      simp only [norm_zero, zero_mul, zero_div, add_zero] at hBC
      calc ‖g z‖ ≤ 2 * M * ‖z‖ / (5*R - ‖z‖) := hBC
        _ ≤ 2 * M * (2*R) / (3*R) := by
            apply div_le_div₀ (by positivity)
              (mul_le_mul_of_nonneg_left hzn (by positivity)) (by linarith) (by linarith)
        _ ≤ 2 * M := by
            rw [div_le_iff₀ (by linarith : (0:ℝ) < 3*R)]
            nlinarith [hMpos.le]
    -- the Cauchy estimate at s₀
    have hdcc : DiffContOnCl ℂ g (ball s₀ R) := by
      constructor
      · intro z hz
        apply ((hg z ?_).differentiableAt).differentiableWithinAt
        have h1 : dist z s₀ < R := mem_ball.mp hz
        simp only [Metric.mem_ball, dist_zero_right]
        calc ‖z‖ ≤ ‖z - s₀‖ + ‖s₀‖ := by
              calc ‖z‖ = ‖(z - s₀) + s₀‖ := by ring_nf
                _ ≤ ‖z - s₀‖ + ‖s₀‖ := norm_add_le _ _
          _ < R + R := by
              rw [← dist_eq_norm]
              exact add_lt_add_of_lt_of_le h1 hs₀R
          _ < 5*R := by linarith
      · apply ContinuousOn.mono (s := closedBall s₀ R)
        · intro z hz
          apply ContinuousAt.continuousWithinAt
          apply ((hg z ?_).differentiableAt).continuousAt
          have h1 : dist z s₀ ≤ R := mem_closedBall.mp hz
          simp only [Metric.mem_ball, dist_zero_right]
          calc ‖z‖ ≤ ‖z - s₀‖ + ‖s₀‖ := by
                calc ‖z‖ = ‖(z - s₀) + s₀‖ := by ring_nf
                  _ ≤ ‖z - s₀‖ + ‖s₀‖ := norm_add_le _ _
            _ ≤ R + R := by
                rw [← dist_eq_norm]
                exact add_le_add h1 hs₀R
            _ < 5*R := by linarith
        · exact closure_ball_subset_closedBall
    have hCauchy := norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le 2 hRpos hdcc hgball
    -- iteratedDeriv 2 g s₀ = deriv H s₀
    have hs₀mem : s₀ ∈ ball (0:ℂ) (5*R) := by
      simp only [Metric.mem_ball, dist_zero_right]
      linarith
    have hIter : iteratedDeriv 2 g s₀ = deriv (logDerivDiff E) s₀ := by
      rw [show (2:ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
      apply Filter.EventuallyEq.deriv_eq
      filter_upwards [isOpen_ball.mem_nhds hs₀mem] with z hz
      exact (hg z hz).deriv
    rw [← hIter]
    calc ‖iteratedDeriv 2 g s₀‖ ≤ (2:ℕ).factorial * (2*M) / R^2 := hCauchy
      _ = 2 * (2*M) / R^2 := by norm_num
  -- the limit: deriv H ≡ 0
  have hderiv0 : ∀ s₀ : ℂ, deriv (logDerivDiff E) s₀ = 0 := by
    intro s₀
    have hlim : Filter.Tendsto
        (fun R : ℝ => 2 * (2 * (C * (5*R) * Real.log (5*R) + 2*K + 1)) / R^2)
        Filter.atTop (nhds 0) := by
      have hlog : Filter.Tendsto (fun R : ℝ => Real.log R / R) Filter.atTop (nhds 0) := by
        simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
      have hinv : Filter.Tendsto (fun R : ℝ => 1 / R) Filter.atTop (nhds 0) := by
        simpa [one_div] using tendsto_inv_atTop_zero
      have hinv2 : Filter.Tendsto (fun R : ℝ => 1 / R^2) Filter.atTop (nhds 0) := by
        have h2 := hinv.mul hinv
        rw [mul_zero] at h2
        apply h2.congr
        intro R
        ring
      have hsum : Filter.Tendsto
          (fun R : ℝ => (20*C*Real.log 5) * (1/R) + (20*C) * (Real.log R/R)
            + (4*(2*K+1)) * (1/R^2)) Filter.atTop (nhds 0) := by
        have h1 := hinv.const_mul (20*C*Real.log 5)
        have h2 := hlog.const_mul (20*C)
        have h3 := hinv2.const_mul (4*(2*K+1))
        have := (h1.add h2).add h3
        simpa using this
      apply hsum.congr'
      filter_upwards [Filter.eventually_ge_atTop (1:ℝ)] with R hR
      have hRpos : (0:ℝ) < R := by linarith
      have hlog5R : Real.log (5*R) = Real.log 5 + Real.log R :=
        Real.log_mul (by norm_num) hRpos.ne'
      rw [hlog5R]
      field_simp
      ring
    have hev : ∀ᶠ R : ℝ in Filter.atTop,
        ‖deriv (logDerivDiff E) s₀‖ ≤ 2 * (2 * (C * (5*R) * Real.log (5*R) + 2*K + 1)) / R^2 := by
      filter_upwards [Filter.eventually_ge_atTop (max 2 ‖s₀‖)] with R hR
      exact hcore s₀ R (le_trans (le_max_left _ _) hR) (le_trans (le_max_right _ _) hR)
    have := ge_of_tendsto hlim hev
    have hn := norm_nonneg (deriv (logDerivDiff E) s₀)
    have : ‖deriv (logDerivDiff E) s₀‖ = 0 := le_antisymm this hn
    exact norm_eq_zero.mp this
  -- constancy
  refine ⟨(logDerivDiff E) 0, fun s => ?_⟩
  have hfd : ∀ x : ℂ, fderiv ℂ (logDerivDiff E) x = 0 := by
    intro x
    have h0 : HasDerivAt (logDerivDiff E) 0 x := by
      have := (hHd x).hasDerivAt
      rwa [hderiv0 x] at this
    have := h0.hasFDerivAt.fderiv
    simpa using this
  exact is_const_of_fderiv_eq_zero hHd hfd s 0

/-- **S4 given the growth estimate (d3)** — the full composition: the growth bound
on the Hadamard quotient forces constancy of the extension, and constancy hands
the factorization through the assembly. S4's socket IS this hypothesis. -/
lemma xi_eq_exp_mul_xiProduct_of_quotient_growth
    (hgrowth : ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, 2 ≤ ‖s‖ →
      ‖(xiQuotient E) s‖ ≤ Real.exp (C * ‖s‖ * Real.log ‖s‖)) :
    ∃ A B : ℂ, ∀ s : ℂ, E.F s = Complex.exp (A + B * s) * (xiProduct E) s :=
  xi_eq_exp_mul_xiProduct_of_const ((logDerivDiff_const_of_growth (E := E)) hgrowth)

/-- Elementary: `e^{−2x} ≤ 1 − x` on `[0, ½]` — from `(1−x)(1+2x) = 1+x−2x² ≥ 1`. -/
lemma exp_neg_two_mul_le_one_sub {x : ℝ} (h0 : 0 ≤ x) (h2 : x ≤ 1/2) :
    Real.exp (-(2*x)) ≤ 1 - x := by
  have he : 1 + 2*x ≤ Real.exp (2*x) := by
    have := Real.add_one_le_exp (2*x)
    linarith
  have h1 : 1 ≤ (1 - x) * Real.exp (2*x) := by
    calc (1:ℝ) ≤ (1 - x) * (1 + 2*x) := by nlinarith
      _ ≤ (1 - x) * Real.exp (2*x) := by
          apply mul_le_mul_of_nonneg_left he (by linarith)
  have hepos : (0:ℝ) < Real.exp (2*x) := Real.exp_pos _
  rw [Real.exp_neg]
  rw [inv_le_iff_one_le_mul₀ hepos]
  linarith [h1]

/-- Far-factor root bound: for `‖z‖ ≤ 1/3`, `‖(1−z)e^z‖ ≥ e^{−6‖z‖²}`. -/
lemma norm_E1_ge {z : ℂ} (hz : ‖z‖ ≤ 1/3) :
    Real.exp (-(6 * ‖z‖^2)) ≤ ‖(1 - z) * Complex.exp z‖ := by
  have h1 : ‖(1 - z) * Complex.exp z - 1‖ ≤ 3 * ‖z‖^2 :=
    norm_E1_sub_one_le (by linarith)
  have h2 : 1 - 3*‖z‖^2 ≤ ‖(1 - z) * Complex.exp z‖ := by
    have h3 : ‖(1:ℂ)‖ - ‖(1 - z) * Complex.exp z‖ ≤ ‖(1:ℂ) - (1 - z) * Complex.exp z‖ :=
      norm_sub_norm_le _ _
    rw [norm_one] at h3
    have h4 : ‖(1:ℂ) - (1 - z) * Complex.exp z‖ = ‖(1 - z) * Complex.exp z - 1‖ :=
      norm_sub_rev _ _
    linarith [h4 ▸ h3]
  have h5 : Real.exp (-(2 * (3*‖z‖^2))) ≤ 1 - 3*‖z‖^2 := by
    apply exp_neg_two_mul_le_one_sub (by positivity)
    nlinarith [norm_nonneg z]
  calc Real.exp (-(6*‖z‖^2)) = Real.exp (-(2*(3*‖z‖^2))) := by ring_nf
    _ ≤ 1 - 3*‖z‖^2 := h5
    _ ≤ ‖(1 - z) * Complex.exp z‖ := h2

/-- **The far-factor lower bound**: `‖(xiFactor E) v s‖ ≥ e^{−6m‖s/v‖²}` when
`‖s/v‖ ≤ 1/3`. -/
lemma norm_xiFactor_ge (v : (XiZeros E)) (s : ℂ) (h : ‖s / (v.val : ℂ)‖ ≤ 1/3) :
    Real.exp (-(6 * (((xiDivisor E) v.val).toNat : ℝ) * ‖s / (v.val : ℂ)‖^2))
      ≤ ‖(xiFactor E) v s‖ := by
  rw [xiFactor, norm_pow]
  have h1 := norm_E1_ge h
  calc Real.exp (-(6 * (((xiDivisor E) v.val).toNat : ℝ) * ‖s / (v.val : ℂ)‖^2))
      = (Real.exp (-(6 * ‖s / (v.val : ℂ)‖^2))) ^ ((xiDivisor E) v.val).toNat := by
        rw [← Real.exp_nat_mul]
        ring_nf
    _ ≤ ‖(1 - s / (v.val : ℂ)) * Complex.exp (s / (v.val : ℂ))‖
          ^ ((xiDivisor E) v.val).toNat := by
        apply pow_le_pow_left₀ (Real.exp_pos _).le h1

/-- The exact telescope: `a(n) = (2n+4)·2⁻ⁿ` has `a(n) − a(n+1) = (n+1)·2⁻ⁿ`. -/
lemma tail_geom_sum_eq (n₀ : ℕ) : ∀ N : ℕ, n₀ ≤ N →
    ∑ n ∈ Finset.Icc n₀ N, ((n : ℝ) + 1) * (1/2)^n
      = (2*(n₀:ℝ) + 4) * (1/2)^n₀ - (2*(N:ℝ) + 6) * (1/2)^(N+1) := by
  refine Nat.le_induction ?_ ?_
  · rw [Finset.Icc_self, Finset.sum_singleton, pow_succ]
    ring
  · intro N hN ih
    rw [Finset.sum_Icc_succ_top (by omega), ih]
    push_cast
    rw [pow_succ, pow_succ]
    ring

/-- The tail of the bucket series is controlled by its first term's budget. -/
lemma tail_geom_sum_le (n₀ N : ℕ) :
    ∑ n ∈ Finset.Icc n₀ N, ((n : ℝ) + 1) * (1/2)^n
      ≤ (2*(n₀:ℝ) + 4) * (1/2)^n₀ := by
  by_cases h : n₀ ≤ N
  · rw [tail_geom_sum_eq n₀ N h]
    have hpos : (0:ℝ) ≤ (2*(N:ℝ) + 6) * (1/2)^(N+1) := by positivity
    linarith
  · push_neg at h
    rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]
    positivity

/-- **The far-tail sum bound (Stage A2)**: the divisor-weighted inverse-square sum
over zeros beyond radius `3r` decays like `log r / r` — the dyadic-shell bucket
comparison with the telescoped tail. -/
lemma xiZeros_tail_sum_le :
    ∃ C₃ : ℝ, 0 < C₃ ∧ ∀ r : ℝ, 2 ≤ r → ∀ F : Finset (XiZeros E),
      (∀ v ∈ F, 3*r < ‖v.val‖) →
      ∑ v ∈ F, ((xiDivisor E) v.val : ℝ) / ‖v.val‖ ^ 2 ≤ C₃ * Real.log r / r := by
  classical
  obtain ⟨C, hCpos, hCount⟩ := (zeroCount E)
  obtain ⟨r₀, hr₀pos, hr₀⟩ := (exists_xi_zeroFree_ball (E := E))
  have hnorm_ge : ∀ u : (XiZeros E), r₀ ≤ ‖u.val‖ := by
    intro u
    by_contra h
    push_neg at h
    exact hr₀ u.val h u.property
  set B : ℝ := 1 + 1 / r₀ ^ 2 with hBdef
  have hB1 : (1 : ℝ) ≤ B := by
    have : (0 : ℝ) ≤ 1 / r₀ ^ 2 := by positivity
    rw [hBdef]; linarith
  have hBpos : (0 : ℝ) < B := lt_of_lt_of_le one_pos hB1
  have hlog2pos : (0:ℝ) < Real.log 2 := Real.log_pos one_lt_two
  set σf : (XiZeros E) → ℕ := fun u => Nat.log 2 ⌊‖u.val‖⌋₊ with hσdef
  have hpoint : ∀ u : (XiZeros E), 1 / ‖u.val‖ ^ 2 ≤ B * (1/4 : ℝ) ^ σf u := by
    intro u
    rcases Nat.eq_zero_or_pos (σf u) with h0 | h1
    · rw [h0, pow_zero, mul_one]
      calc 1 / ‖u.val‖ ^ 2 ≤ 1 / r₀ ^ 2 := by
            apply one_div_le_one_div_of_le (by positivity)
            exact pow_le_pow_left₀ hr₀pos.le (hnorm_ge u) 2
        _ ≤ B := by rw [hBdef]; linarith
    · have h1' : 0 < Nat.log 2 ⌊‖u.val‖⌋₊ := h1
      have hfl_ne : ⌊‖u.val‖⌋₊ ≠ 0 := by
        intro hfl
        rw [hfl, Nat.log_zero_right] at h1'
        exact absurd h1' (lt_irrefl 0)
      have h2σ : (2 : ℝ) ^ σf u ≤ ‖u.val‖ := by
        have hnat : (2 : ℕ) ^ Nat.log 2 ⌊‖u.val‖⌋₊ ≤ ⌊‖u.val‖⌋₊ :=
          Nat.pow_log_le_self 2 hfl_ne
        calc (2 : ℝ) ^ σf u = ((2 ^ Nat.log 2 ⌊‖u.val‖⌋₊ : ℕ) : ℝ) := by push_cast; rfl
          _ ≤ (⌊‖u.val‖⌋₊ : ℝ) := by exact_mod_cast hnat
          _ ≤ ‖u.val‖ := Nat.floor_le (norm_nonneg _)
      have h4σ : (4 : ℝ) ^ σf u ≤ ‖u.val‖ ^ 2 := by
        calc (4 : ℝ) ^ σf u = ((2 : ℝ) ^ σf u) ^ 2 := by
              rw [← pow_mul, mul_comm (σf u) 2, pow_mul]; norm_num
          _ ≤ ‖u.val‖ ^ 2 := pow_le_pow_left₀ (by positivity) h2σ 2
      calc 1 / ‖u.val‖ ^ 2 ≤ 1 / (4 : ℝ) ^ σf u :=
            one_div_le_one_div_of_le (by positivity) h4σ
        _ = (1/4 : ℝ) ^ σf u := by rw [one_div_pow]
        _ ≤ B * (1/4 : ℝ) ^ σf u := le_mul_of_one_le_left (by positivity) hB1
  have hbucket : ∀ u : (XiZeros E), ‖u.val‖ ≤ (2 : ℝ) ^ (σf u + 1) := by
    intro u
    have h1 : ‖u.val‖ < ⌊‖u.val‖⌋₊ + 1 := Nat.lt_floor_add_one _
    have h2 : ⌊‖u.val‖⌋₊ + 1 ≤ 2 ^ (Nat.log 2 ⌊‖u.val‖⌋₊ + 1) := by
      have := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) ⌊‖u.val‖⌋₊
      omega
    calc ‖u.val‖ ≤ ((⌊‖u.val‖⌋₊ + 1 : ℕ) : ℝ) := by push_cast; linarith
      _ ≤ ((2 ^ (Nat.log 2 ⌊‖u.val‖⌋₊ + 1) : ℕ) : ℝ) := by exact_mod_cast h2
      _ = (2 : ℝ) ^ (σf u + 1) := by push_cast; rfl
  refine ⟨40 * B * C * Real.log 2, by positivity, ?_⟩
  intro r hr F hF
  have hrpos : (0:ℝ) < r := by linarith
  have hlogr : (0:ℝ) < Real.log r := Real.log_pos (by linarith)
  rcases F.eq_empty_or_nonempty with rfl | hFne
  · rw [Finset.sum_empty]
    positivity
  set n₀ : ℕ := Nat.log 2 ⌊3*r⌋₊ with hn₀def
  -- every far zero lands in a bucket ≥ n₀
  have hfar_bucket : ∀ u ∈ F, n₀ ≤ σf u := by
    intro u hu
    apply Nat.log_mono_right
    apply Nat.floor_mono
    linarith [hF u hu]
  -- 2^n₀ > r  (so (1/2)^n₀ ≤ 1/r)
  have hfl3r : (6:ℕ) ≤ ⌊3*r⌋₊ := by
    apply Nat.le_floor
    push_cast
    linarith
  have h2n₀_gt : r < (2:ℝ) ^ n₀ := by
    have h1 : (⌊3*r⌋₊ : ℝ) < 2 ^ (n₀ + 1) := by
      have := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) ⌊3*r⌋₊
      exact_mod_cast this
    have h2 : 3*r - 1 < (⌊3*r⌋₊ : ℝ) := by
      have := Nat.lt_floor_add_one (3*r)
      have hfl := Nat.floor_le (by positivity : (0:ℝ) ≤ 3*r)
      linarith [Nat.lt_floor_add_one (3*r)]
    rw [pow_succ] at h1
    nlinarith
  have hhalf : ((1:ℝ)/2) ^ n₀ ≤ 1 / r := by
    rw [one_div_pow]
    apply one_div_le_one_div_of_le hrpos h2n₀_gt.le
  -- n₀ ≤ 6 log r
  have hn₀_le : (n₀ : ℝ) ≤ 6 * Real.log r := by
    have h2n₀ : (2:ℝ) ^ n₀ ≤ 3 * r := by
      have h1 : (2:ℕ) ^ n₀ ≤ ⌊3*r⌋₊ := Nat.pow_log_le_self 2 (by omega)
      calc (2:ℝ) ^ n₀ = ((2^n₀ : ℕ) : ℝ) := by push_cast; rfl
        _ ≤ (⌊3*r⌋₊ : ℝ) := by exact_mod_cast h1
        _ ≤ 3*r := Nat.floor_le (by positivity)
    have hlog : (n₀:ℝ) * Real.log 2 ≤ Real.log (3*r) := by
      calc (n₀:ℝ) * Real.log 2 = Real.log ((2:ℝ)^n₀) := (Real.log_pow 2 n₀).symm
        _ ≤ Real.log (3*r) := Real.log_le_log (by positivity) h2n₀
    have hlog3r : Real.log (3*r) = Real.log 3 + Real.log r :=
      Real.log_mul (by norm_num) hrpos.ne'
    have hlog3 : Real.log 3 ≤ 2 * Real.log 2 := by
      calc Real.log 3 ≤ Real.log 4 := Real.log_le_log (by norm_num) (by norm_num)
        _ = 2 * Real.log 2 := by
            rw [show (4:ℝ) = 2^2 by norm_num, Real.log_pow]
            push_cast; ring
    have hlog2r : Real.log 2 ≤ Real.log r := Real.log_le_log (by norm_num) hr
    have hlog2half : (1:ℝ)/2 < Real.log 2 := by
      have := Real.log_two_gt_d9
      linarith
    nlinarith [hlog, hlog3r, hlog3, hlog2r, hlog2half, hlogr]
  -- the mass bound per bucket (mirror of the summability proof)
  have hmass : ∀ n : ℕ,
      (∑ u ∈ F.filter (fun u => σf u = n), ((xiDivisor E) u.val : ℝ))
        ≤ C * (2 : ℝ) ^ (n + 1) * ((n : ℝ) + 1) * Real.log 2 := by
    intro n
    have hR2 : (2 : ℝ) ≤ (2 : ℝ) ^ (n + 1) := by
      calc (2 : ℝ) = 2 ^ 1 := (pow_one 2).symm
        _ ≤ 2 ^ (n + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    have hnorm_mem : ∀ u ∈ F.filter (fun u => σf u = n), ‖u.val‖ ≤ (2 : ℝ) ^ (n + 1) := by
      intro u hu
      have hb := hbucket u
      rw [(Finset.mem_filter.mp hu).2] at hb
      exact hb
    have himg : (∑ u ∈ F.filter (fun u => σf u = n), ((xiDivisor E) u.val : ℝ))
        = ∑ z ∈ (F.filter (fun u => σf u = n)).image Subtype.val,
            ((MeromorphicOn.divisor E.F (Metric.closedBall 0 ((2 : ℝ) ^ (n + 1)))) z : ℝ) := by
      rw [Finset.sum_image (fun a _ b _ h => Subtype.val_injective h)]
      refine Finset.sum_congr rfl fun u hu => ?_
      rw [(xiDivisor_eq_ball_divisor (E := E)) (hnorm_mem u hu)]
    rw [himg]
    calc (∑ z ∈ (F.filter (fun u => σf u = n)).image Subtype.val,
            ((MeromorphicOn.divisor E.F (Metric.closedBall 0 ((2 : ℝ) ^ (n + 1)))) z : ℝ))
        ≤ C * (2 : ℝ) ^ (n + 1) * Real.log ((2 : ℝ) ^ (n + 1)) := by
          apply (divisorSum_le_of_zeros_in_ball (E := E)) hCount hR2
          · intro z hz
            obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hz
            exact u.property
          · intro z hz
            obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hz
            exact hnorm_mem u hu
      _ = C * (2 : ℝ) ^ (n + 1) * ((n : ℝ) + 1) * Real.log 2 := by
          rw [Real.log_pow]; push_cast; ring
  -- N: the top occupied bucket
  set N : ℕ := (F.image σf).max' (hFne.image σf) with hNdef
  have himg_sub : F.image σf ⊆ Finset.Icc n₀ N := by
    intro n hn
    rw [Finset.mem_Icc]
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hn
    exact ⟨hfar_bucket u hu, Finset.le_max' _ _ hn⟩
  -- assemble
  calc ∑ u ∈ F, ((xiDivisor E) u.val : ℝ) / ‖u.val‖ ^ 2
      ≤ ∑ u ∈ F, ((xiDivisor E) u.val : ℝ) * (B * (1/4 : ℝ) ^ σf u) := by
        refine Finset.sum_le_sum fun u _ => ?_
        rw [div_eq_mul_one_div]
        exact mul_le_mul_of_nonneg_left (hpoint u) ((xiDivisor_nonneg (E := E)) u.val)
    _ = ∑ n ∈ F.image σf, ∑ u ∈ F.filter (fun u => σf u = n),
          ((xiDivisor E) u.val : ℝ) * (B * (1/4 : ℝ) ^ σf u) :=
        (Finset.sum_fiberwise_of_maps_to (fun u hu => Finset.mem_image_of_mem σf hu) _).symm
    _ = ∑ n ∈ F.image σf, (B * (1/4 : ℝ) ^ n) *
          ∑ u ∈ F.filter (fun u => σf u = n), ((xiDivisor E) u.val : ℝ) := by
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun u hu => ?_
        rw [(Finset.mem_filter.mp hu).2]
        ring
    _ ≤ ∑ n ∈ F.image σf, (B * (1/4 : ℝ) ^ n) *
          (C * (2 : ℝ) ^ (n + 1) * ((n : ℝ) + 1) * Real.log 2) := by
        refine Finset.sum_le_sum fun n _ => ?_
        exact mul_le_mul_of_nonneg_left (hmass n) (by positivity)
    _ = ∑ n ∈ F.image σf, (2 * B * C * Real.log 2) * (((n:ℝ) + 1) * (1/2)^n) := by
        refine Finset.sum_congr rfl fun n _ => ?_
        have hpow : ((1:ℝ)/4)^n * 2^(n+1) = 2 * (1/2)^n := by
          rw [pow_succ, show ((1:ℝ)/4) = (1/2)*(1/2) by norm_num, mul_pow]
          have hone : ((1:ℝ)/2)^n * 2^n = 1 := by
            rw [← mul_pow]; norm_num
          calc ((1:ℝ)/2)^n * (1/2)^n * (2^n * 2)
              = ((1/2:ℝ)^n * 2^n) * ((1/2)^n * 2) := by ring
            _ = 2 * (1/2)^n := by rw [hone]; ring
        linear_combination (B * C * ((n:ℝ)+1) * Real.log 2) * hpow
    _ = (2 * B * C * Real.log 2) * ∑ n ∈ F.image σf, (((n:ℝ) + 1) * (1/2)^n) := by
        rw [Finset.mul_sum]
    _ ≤ (2 * B * C * Real.log 2) * ∑ n ∈ Finset.Icc n₀ N, (((n:ℝ) + 1) * (1/2)^n) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply Finset.sum_le_sum_of_subset_of_nonneg himg_sub
        intro n _ _
        positivity
    _ ≤ (2 * B * C * Real.log 2) * ((2*(n₀:ℝ) + 4) * (1/2)^n₀) := by
        apply mul_le_mul_of_nonneg_left (tail_geom_sum_le n₀ N) (by positivity)
    _ ≤ (2 * B * C * Real.log 2) * ((20 * Real.log r) * (1/r)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have h1 : (2*(n₀:ℝ) + 4) ≤ 20 * Real.log r := by
          have h4 : (4:ℝ) ≤ 8 * Real.log r := by
            have := Real.log_two_gt_d9
            have hlog2r : Real.log 2 ≤ Real.log r := Real.log_le_log (by norm_num) hr
            nlinarith
          linarith [hn₀_le]
        have hhalfpos : (0:ℝ) ≤ ((1:ℝ)/2)^n₀ := by positivity
        calc (2*(n₀:ℝ) + 4) * (1/2)^n₀ ≤ (20 * Real.log r) * (1/2)^n₀ := by
              apply mul_le_mul_of_nonneg_right h1 hhalfpos
          _ ≤ (20 * Real.log r) * (1/r) := by
              apply mul_le_mul_of_nonneg_left hhalf (by positivity)
    _ = 40 * B * C * Real.log 2 * Real.log r / r := by
        field_simp
        ring

/-- The general finite split: `P(s) = (∏ over F) · (∏' over Fᶜ)`. -/
lemma xiProduct_split_finset (F : Finset (XiZeros E)) (s : ℂ) :
    (xiProduct E) s = (∏ v ∈ F, (xiFactor E) v s)
      * ∏' v : ((↑F : Set (XiZeros E))ᶜ : Set (XiZeros E)), (xiFactor E) v.val s := by
  have hms : Multipliable ((fun u : (XiZeros E) => (xiFactor E) u s) ∘ (↑) :
      (↑F : Set (XiZeros E)) → ℂ) := by
    haveI : Finite (↑F : Set (XiZeros E)) := F.finite_toSet.to_subtype
    exact Multipliable.of_finite
  have hmc : Multipliable ((fun u : (XiZeros E) => (xiFactor E) u s) ∘ (↑) :
      ((↑F : Set (XiZeros E))ᶜ : Set (XiZeros E)) → ℂ) := by
    have hnorm := ((xiFactor_sub_one_summable (E := E)) s).subtype ((↑F : Set (XiZeros E))ᶜ)
    have h2 : Summable (fun v : ((↑F : Set (XiZeros E))ᶜ : Set (XiZeros E)) =>
        (xiFactor E) v.val s - 1) := hnorm.of_norm
    have h := Complex.multipliable_one_add_of_summable h2
    exact h.congr fun v => by simp only [Function.comp_apply]; ring
  have h := Multipliable.tprod_mul_tprod_compl
    (f := fun u : (XiZeros E) => (xiFactor E) u s) hms hmc
  calc (xiProduct E) s = ∏' u : (XiZeros E), (xiFactor E) u s := rfl
    _ = (∏' u : (↑F : Set (XiZeros E)), (xiFactor E) u.val s)
        * ∏' u : ((↑F : Set (XiZeros E))ᶜ : Set (XiZeros E)), (xiFactor E) u.val s := h.symm
    _ = (∏ v ∈ F, (xiFactor E) v s)
        * ∏' u : ((↑F : Set (XiZeros E))ᶜ : Set (XiZeros E)), (xiFactor E) u.val s := by
        congr 1
        exact Finset.tprod_subtype F (fun u : (XiZeros E) => (xiFactor E) u s)

/-- **(d3) Stage A3 — the far-product lower bound**: for `‖s‖ ≤ r`, the product over
the zeros beyond `3r` is at least `exp(−C₄·r·log r)`. Every finite partial product
carries the uniform bound (the per-factor bound + the tail sum), and the `HasProd`
limit inherits it. -/
lemma norm_tprod_far_ge :
    ∃ C₄ : ℝ, 0 < C₄ ∧ ∀ r : ℝ, 2 ≤ r → ∀ s : ℂ, ‖s‖ ≤ r →
      ∀ F : Finset (XiZeros E), (∀ v : (XiZeros E), v ∉ F → 3*r < ‖v.val‖) →
      Real.exp (-(C₄ * r * Real.log r))
        ≤ ‖∏' v : ((↑F : Set (XiZeros E))ᶜ : Set (XiZeros E)), (xiFactor E) v.val s‖ := by
  classical
  obtain ⟨C₃, hC₃pos, hC₃⟩ := (xiZeros_tail_sum_le (E := E))
  refine ⟨6 * C₃, by positivity, ?_⟩
  intro r hr s hs F hF
  have hrpos : (0:ℝ) < r := by linarith
  have hmc : Multipliable (fun v : ((↑F : Set (XiZeros E))ᶜ : Set (XiZeros E)) =>
      (xiFactor E) v.val s) := by
    have hnorm := ((xiFactor_sub_one_summable (E := E)) s).subtype ((↑F : Set (XiZeros E))ᶜ)
    have h2 : Summable (fun v : ((↑F : Set (XiZeros E))ᶜ : Set (XiZeros E)) =>
        (xiFactor E) v.val s - 1) := hnorm.of_norm
    have h := Complex.multipliable_one_add_of_summable h2
    exact h.congr fun v => by ring
  obtain ⟨L, hL⟩ := hmc
  rw [hL.tprod_eq]
  have hT : Filter.Tendsto
      (fun G : Finset ((↑F : Set (XiZeros E))ᶜ : Set (XiZeros E)) =>
        ∏ v ∈ G, (xiFactor E) v.val s) Filter.atTop (nhds L) := hL
  apply ge_of_tendsto hT.norm
  filter_upwards with G
  -- the far property for members of G
  have hGfar : ∀ v : ((↑F : Set (XiZeros E))ᶜ : Set (XiZeros E)), 3*r < ‖(v.val.val : ℂ)‖ := by
    intro v
    exact hF v.val v.property
  -- the tail-sum bound over G's image
  have himgfar : ∀ w ∈ G.image Subtype.val, 3*r < ‖(w : (XiZeros E)).val‖ := by
    intro w hw
    obtain ⟨g, _, rfl⟩ := Finset.mem_image.mp hw
    exact hGfar g
  have htail := hC₃ r hr (G.image Subtype.val) himgfar
  have hnatcast : ∀ w : (XiZeros E), (((xiDivisor E) w.val).toNat : ℝ) = ((xiDivisor E) w.val : ℝ) := by
    intro w
    exact_mod_cast Int.toNat_of_nonneg
      (by exact_mod_cast (xiDivisor_nonneg (E := E)) w.val : (0:ℤ) ≤ (xiDivisor E) w.val)
  have htail' : ∑ w ∈ G.image Subtype.val, (((xiDivisor E) w.val).toNat : ℝ) / ‖w.val‖^2
      ≤ C₃ * Real.log r / r := by
    have heq : (∑ w ∈ G.image Subtype.val, (((xiDivisor E) w.val).toNat : ℝ) / ‖w.val‖^2)
        = ∑ w ∈ G.image Subtype.val, ((xiDivisor E) w.val : ℝ) / ‖w.val‖^2 :=
      Finset.sum_congr rfl fun w _ => by rw [hnatcast w]
    rw [heq]; exact htail
  -- Σ over G of the weighted squares ≤ 6C₃·r·log r
  have hsum : ∑ v ∈ G, 6 * (((xiDivisor E) v.val.val).toNat : ℝ) * ‖s / (v.val.val : ℂ)‖^2
      ≤ 6 * C₃ * r * Real.log r := by
    have hstep : ∀ v ∈ G, 6 * (((xiDivisor E) v.val.val).toNat : ℝ) * ‖s / (v.val.val : ℂ)‖^2
        ≤ 6 * r^2 * ((((xiDivisor E) v.val.val).toNat : ℝ) / ‖(v.val.val : ℂ)‖^2) := by
      intro v _
      have hvpos : (0:ℝ) < ‖(v.val.val : ℂ)‖ := by linarith [hGfar v]
      have hs2 : ‖s‖^2 ≤ r^2 := pow_le_pow_left₀ (norm_nonneg _) hs 2
      rw [norm_div, div_pow]
      rw [show 6 * (((xiDivisor E) v.val.val).toNat : ℝ) * (‖s‖^2 / ‖(v.val.val : ℂ)‖^2)
            = 6 * ((((xiDivisor E) v.val.val).toNat : ℝ) / ‖(v.val.val : ℂ)‖^2) * ‖s‖^2 by ring,
          show 6 * r^2 * ((((xiDivisor E) v.val.val).toNat : ℝ) / ‖(v.val.val : ℂ)‖^2)
            = 6 * ((((xiDivisor E) v.val.val).toNat : ℝ) / ‖(v.val.val : ℂ)‖^2) * r^2 by ring]
      apply mul_le_mul_of_nonneg_left hs2 (by positivity)
    have himg : ∑ w ∈ G.image Subtype.val, (((xiDivisor E) w.val).toNat : ℝ) / ‖w.val‖^2
        = ∑ v ∈ G, (((xiDivisor E) v.val.val).toNat : ℝ) / ‖(v.val.val : ℂ)‖^2 :=
      Finset.sum_image (fun a _ b _ h => Subtype.val_injective h)
    calc ∑ v ∈ G, 6 * (((xiDivisor E) v.val.val).toNat : ℝ) * ‖s / (v.val.val : ℂ)‖^2
        ≤ ∑ v ∈ G, 6 * r^2 * ((((xiDivisor E) v.val.val).toNat : ℝ) / ‖(v.val.val : ℂ)‖^2) :=
          Finset.sum_le_sum hstep
      _ = 6 * r^2 * ∑ v ∈ G, ((((xiDivisor E) v.val.val).toNat : ℝ) / ‖(v.val.val : ℂ)‖^2) := by
          rw [Finset.mul_sum]
      _ = 6 * r^2 * ∑ w ∈ G.image Subtype.val,
            (((xiDivisor E) w.val).toNat : ℝ) / ‖w.val‖^2 := by rw [himg]
      _ ≤ 6 * r^2 * (C₃ * Real.log r / r) := by
          apply mul_le_mul_of_nonneg_left htail' (by positivity)
      _ = 6 * C₃ * r * Real.log r := by field_simp
  -- the per-factor bound applies (‖s/v‖ ≤ 1/3)
  have hfactor : ∀ v ∈ G,
      Real.exp (-(6 * (((xiDivisor E) v.val.val).toNat : ℝ) * ‖s / (v.val.val : ℂ)‖^2))
        ≤ ‖(xiFactor E) v.val s‖ := by
    intro v _
    apply (norm_xiFactor_ge (E := E))
    rw [norm_div, div_le_iff₀ (by linarith [hGfar v] : (0:ℝ) < ‖(v.val.val : ℂ)‖)]
    calc ‖s‖ ≤ r := hs
      _ = (1/3) * (3*r) := by ring
      _ ≤ (1/3) * ‖(v.val.val : ℂ)‖ := by
          apply mul_le_mul_of_nonneg_left (hGfar v).le (by norm_num)
  -- assemble: uniform bound on every partial product
  calc Real.exp (-(6 * C₃ * r * Real.log r))
      ≤ Real.exp (-(∑ v ∈ G, 6 * (((xiDivisor E) v.val.val).toNat : ℝ)
          * ‖s / (v.val.val : ℂ)‖^2)) := by
        apply Real.exp_le_exp.mpr
        exact neg_le_neg hsum
    _ = ∏ v ∈ G, Real.exp (-(6 * (((xiDivisor E) v.val.val).toNat : ℝ)
          * ‖s / (v.val.val : ℂ)‖^2)) := by
        rw [← Real.exp_sum, Finset.sum_neg_distrib]
    _ ≤ ∏ v ∈ G, ‖(xiFactor E) v.val s‖ := by
        apply Finset.prod_le_prod
        · intro v _; positivity
        · exact hfactor
    _ = ‖∏ v ∈ G, (xiFactor E) v.val s‖ := (norm_prod _ _).symm

/-- **(d3) Stage C prerequisite — the near-sum bound**: the divisor-weighted
inverse-first-power sum over zeros within `6r` grows like `log² r` — the bucket
comparison where the geometric factors cancel per shell. -/
lemma xiZeros_near_sum_le :
    ∃ C₆ : ℝ, 0 < C₆ ∧ ∀ r : ℝ, 2 ≤ r → ∀ F : Finset (XiZeros E),
      (∀ v ∈ F, ‖v.val‖ ≤ 6*r) →
      ∑ v ∈ F, ((xiDivisor E) v.val : ℝ) / ‖v.val‖ ≤ C₆ * (Real.log r)^2 := by
  classical
  obtain ⟨C, hCpos, hCount⟩ := (zeroCount E)
  obtain ⟨r₀, hr₀pos, hr₀⟩ := (exists_xi_zeroFree_ball (E := E))
  have hnorm_ge : ∀ u : (XiZeros E), r₀ ≤ ‖u.val‖ := by
    intro u
    by_contra h
    push_neg at h
    exact hr₀ u.val h u.property
  set B : ℝ := 1 + 1 / r₀ with hBdef
  have hB1 : (1 : ℝ) ≤ B := by
    have : (0 : ℝ) ≤ 1 / r₀ := by positivity
    rw [hBdef]; linarith
  have hBpos : (0 : ℝ) < B := lt_of_lt_of_le one_pos hB1
  have hlog2pos : (0 : ℝ) < Real.log 2 := Real.log_pos one_lt_two
  set σf : (XiZeros E) → ℕ := fun u => Nat.log 2 ⌊‖u.val‖⌋₊ with hσdef
  -- 2^σf ≤ ‖u‖ for occupied buckets (σf ≥ 1); shared by hpoint and himg_sub
  have h2sig : ∀ u : (XiZeros E), 0 < σf u → (2 : ℝ) ^ σf u ≤ ‖u.val‖ := by
    intro u h1
    have h1' : 0 < Nat.log 2 ⌊‖u.val‖⌋₊ := h1
    have hfl_ne : ⌊‖u.val‖⌋₊ ≠ 0 := by
      intro hfl
      rw [hfl, Nat.log_zero_right] at h1'
      exact absurd h1' (lt_irrefl 0)
    have hnat : (2 : ℕ) ^ Nat.log 2 ⌊‖u.val‖⌋₊ ≤ ⌊‖u.val‖⌋₊ := Nat.pow_log_le_self 2 hfl_ne
    calc (2 : ℝ) ^ σf u = ((2 ^ Nat.log 2 ⌊‖u.val‖⌋₊ : ℕ) : ℝ) := by push_cast; rfl
      _ ≤ (⌊‖u.val‖⌋₊ : ℝ) := by exact_mod_cast hnat
      _ ≤ ‖u.val‖ := Nat.floor_le (norm_nonneg _)
  -- pointwise domination at FIRST power: 1/‖u‖ ≤ B·(1/2)^σf
  have hpoint : ∀ u : (XiZeros E), 1 / ‖u.val‖ ≤ B * (1/2 : ℝ) ^ σf u := by
    intro u
    rcases Nat.eq_zero_or_pos (σf u) with h0 | h1
    · rw [h0, pow_zero, mul_one]
      calc 1 / ‖u.val‖ ≤ 1 / r₀ := one_div_le_one_div_of_le hr₀pos (hnorm_ge u)
        _ ≤ B := by rw [hBdef]; linarith
    · calc 1 / ‖u.val‖ ≤ 1 / (2 : ℝ) ^ σf u :=
            one_div_le_one_div_of_le (by positivity) (h2sig u h1)
        _ = (1/2 : ℝ) ^ σf u := by rw [one_div_pow]
        _ ≤ B * (1/2 : ℝ) ^ σf u := le_mul_of_one_le_left (by positivity) hB1
  have hbucket : ∀ u : (XiZeros E), ‖u.val‖ ≤ (2 : ℝ) ^ (σf u + 1) := by
    intro u
    have h1 : ‖u.val‖ < ⌊‖u.val‖⌋₊ + 1 := Nat.lt_floor_add_one _
    have h2 : ⌊‖u.val‖⌋₊ + 1 ≤ 2 ^ (Nat.log 2 ⌊‖u.val‖⌋₊ + 1) := by
      have := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) ⌊‖u.val‖⌋₊
      omega
    calc ‖u.val‖ ≤ ((⌊‖u.val‖⌋₊ + 1 : ℕ) : ℝ) := by push_cast; linarith
      _ ≤ ((2 ^ (Nat.log 2 ⌊‖u.val‖⌋₊ + 1) : ℕ) : ℝ) := by exact_mod_cast h2
      _ = (2 : ℝ) ^ (σf u + 1) := by push_cast; rfl
  refine ⟨288 * B * C * Real.log 2, by positivity, ?_⟩
  intro r hr F hF
  have hrpos : (0 : ℝ) < r := by linarith
  have hlogr : (0 : ℝ) < Real.log r := Real.log_pos (by linarith)
  set M : ℕ := ⌊8 * Real.log r⌋₊ with hMdef
  have hM_le : (M : ℝ) ≤ 8 * Real.log r := by
    rw [hMdef]; exact Nat.floor_le (by positivity)
  have hM1_le : (M : ℝ) + 1 ≤ 12 * Real.log r := by
    have hlog2r : Real.log 2 ≤ Real.log r := Real.log_le_log (by norm_num) hr
    linarith [hM_le, hlog2r, Real.log_two_gt_d9]
  -- the mass bound per bucket (verbatim from the summability proof, weight-independent)
  have hmass : ∀ n : ℕ,
      (∑ u ∈ F.filter (fun u => σf u = n), ((xiDivisor E) u.val : ℝ))
        ≤ C * (2 : ℝ) ^ (n + 1) * ((n : ℝ) + 1) * Real.log 2 := by
    intro n
    have hR2 : (2 : ℝ) ≤ (2 : ℝ) ^ (n + 1) := by
      calc (2 : ℝ) = 2 ^ 1 := (pow_one 2).symm
        _ ≤ 2 ^ (n + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    have hnorm_mem : ∀ u ∈ F.filter (fun u => σf u = n), ‖u.val‖ ≤ (2 : ℝ) ^ (n + 1) := by
      intro u hu
      have hb := hbucket u
      rw [(Finset.mem_filter.mp hu).2] at hb
      exact hb
    have himg : (∑ u ∈ F.filter (fun u => σf u = n), ((xiDivisor E) u.val : ℝ))
        = ∑ z ∈ (F.filter (fun u => σf u = n)).image Subtype.val,
            ((MeromorphicOn.divisor E.F (Metric.closedBall 0 ((2 : ℝ) ^ (n + 1)))) z : ℝ) := by
      rw [Finset.sum_image (fun a _ b _ h => Subtype.val_injective h)]
      refine Finset.sum_congr rfl fun u hu => ?_
      rw [(xiDivisor_eq_ball_divisor (E := E)) (hnorm_mem u hu)]
    rw [himg]
    calc (∑ z ∈ (F.filter (fun u => σf u = n)).image Subtype.val,
            ((MeromorphicOn.divisor E.F (Metric.closedBall 0 ((2 : ℝ) ^ (n + 1)))) z : ℝ))
        ≤ C * (2 : ℝ) ^ (n + 1) * Real.log ((2 : ℝ) ^ (n + 1)) := by
          apply (divisorSum_le_of_zeros_in_ball (E := E)) hCount hR2
          · intro z hz
            obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hz
            exact u.property
          · intro z hz
            obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hz
            exact hnorm_mem u hu
      _ = C * (2 : ℝ) ^ (n + 1) * ((n : ℝ) + 1) * Real.log 2 := by
          rw [Real.log_pow]; push_cast; ring
  -- occupied buckets sit in range (M+1) with M = ⌊8 log r⌋₊
  have himg_sub : F.image σf ⊆ Finset.range (M + 1) := by
    intro n hn
    rw [Finset.mem_range]
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hn
    suffices h : σf u ≤ M by omega
    rw [hMdef]
    apply Nat.le_floor
    rcases Nat.eq_zero_or_pos (σf u) with h0 | h1
    · rw [h0, Nat.cast_zero]; positivity
    · have h6r : ‖u.val‖ ≤ 6 * r := hF u hu
      have hlog : (σf u : ℝ) * Real.log 2 ≤ Real.log (6 * r) := by
        calc (σf u : ℝ) * Real.log 2 = Real.log ((2 : ℝ) ^ (σf u)) :=
              (Real.log_pow 2 (σf u)).symm
          _ ≤ Real.log (6 * r) := Real.log_le_log (by positivity) (le_trans (h2sig u h1) h6r)
      have hlog6r : Real.log (6 * r) = Real.log 6 + Real.log r :=
        Real.log_mul (by norm_num) hrpos.ne'
      have hlog6 : Real.log 6 ≤ 3 * Real.log r := by
        have hlog2r : Real.log 2 ≤ Real.log r := Real.log_le_log (by norm_num) hr
        have h68 : Real.log 6 ≤ Real.log 8 := Real.log_le_log (by norm_num) (by norm_num)
        have h8 : Real.log 8 = 3 * Real.log 2 := by
          rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; push_cast; ring
        linarith
      have hσnn : (0 : ℝ) ≤ (σf u : ℝ) := Nat.cast_nonneg _
      have hlog2half : (1 : ℝ) / 2 < Real.log 2 := by
        have := Real.log_two_gt_d9
        linarith
      have hkey : (σf u : ℝ) * Real.log 2 ≤ 4 * Real.log r := by
        rw [hlog6r] at hlog
        linarith [hlog, hlog6]
      nlinarith [hkey, hlog2half, hσnn]
  -- the linear-in-n bucket series over range (M+1) is ≤ 144 (log r)²
  have hsum_le : ∑ n ∈ Finset.range (M + 1), ((n : ℝ) + 1) ≤ 144 * (Real.log r) ^ 2 := by
    calc ∑ n ∈ Finset.range (M + 1), ((n : ℝ) + 1)
        ≤ ∑ n ∈ Finset.range (M + 1), ((M : ℝ) + 1) := by
          apply Finset.sum_le_sum
          intro n hn
          rw [Finset.mem_range] at hn
          have hnM : (n : ℝ) ≤ (M : ℝ) := by
            have : n ≤ M := by omega
            exact_mod_cast this
          linarith
      _ = ((M : ℝ) + 1) * ((M : ℝ) + 1) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
      _ ≤ (12 * Real.log r) * (12 * Real.log r) :=
          mul_le_mul hM1_le hM1_le (by positivity) (by positivity)
      _ = 144 * (Real.log r) ^ 2 := by ring
  -- assemble: bucket comparison, geometric factors cancel per shell
  calc ∑ u ∈ F, ((xiDivisor E) u.val : ℝ) / ‖u.val‖
      ≤ ∑ u ∈ F, ((xiDivisor E) u.val : ℝ) * (B * (1/2 : ℝ) ^ σf u) := by
        refine Finset.sum_le_sum fun u _ => ?_
        rw [div_eq_mul_one_div]
        exact mul_le_mul_of_nonneg_left (hpoint u) ((xiDivisor_nonneg (E := E)) u.val)
    _ = ∑ n ∈ F.image σf, ∑ u ∈ F.filter (fun u => σf u = n),
          ((xiDivisor E) u.val : ℝ) * (B * (1/2 : ℝ) ^ σf u) :=
        (Finset.sum_fiberwise_of_maps_to (fun u hu => Finset.mem_image_of_mem σf hu) _).symm
    _ = ∑ n ∈ F.image σf, (B * (1/2 : ℝ) ^ n) *
          ∑ u ∈ F.filter (fun u => σf u = n), ((xiDivisor E) u.val : ℝ) := by
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun u hu => ?_
        rw [(Finset.mem_filter.mp hu).2]
        ring
    _ ≤ ∑ n ∈ F.image σf, (B * (1/2 : ℝ) ^ n) *
          (C * (2 : ℝ) ^ (n + 1) * ((n : ℝ) + 1) * Real.log 2) := by
        refine Finset.sum_le_sum fun n _ => ?_
        exact mul_le_mul_of_nonneg_left (hmass n) (by positivity)
    _ = ∑ n ∈ F.image σf, (2 * B * C * Real.log 2) * ((n : ℝ) + 1) := by
        refine Finset.sum_congr rfl fun n _ => ?_
        have hpow : ((1 : ℝ) / 2) ^ n * 2 ^ (n + 1) = 2 := by
          rw [pow_succ]
          have hone : ((1 : ℝ) / 2) ^ n * 2 ^ n = 1 := by
            rw [← mul_pow]; norm_num
          calc ((1 : ℝ) / 2) ^ n * (2 ^ n * 2) = (((1 : ℝ) / 2) ^ n * 2 ^ n) * 2 := by ring
            _ = 2 := by rw [hone]; ring
        linear_combination (B * C * ((n : ℝ) + 1) * Real.log 2) * hpow
    _ ≤ ∑ n ∈ Finset.range (M + 1), (2 * B * C * Real.log 2) * ((n : ℝ) + 1) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg himg_sub
        intro n _ _
        positivity
    _ = (2 * B * C * Real.log 2) * ∑ n ∈ Finset.range (M + 1), ((n : ℝ) + 1) := by
        rw [Finset.mul_sum]
    _ ≤ (2 * B * C * Real.log 2) * (144 * (Real.log r) ^ 2) :=
        mul_le_mul_of_nonneg_left hsum_le (by positivity)
    _ = 288 * B * C * Real.log 2 * (Real.log r) ^ 2 := by ring

/-- The count of ξ-zeros collected in a finite set of modulus `≤ R` (with `R ≥ 2`)
is at most `C·R·log R`: the count bridge `(card_le_of_zeros_in_ball (E := E))`, transported
along the injection `Subtype.val : (XiZeros E) → ℂ`. -/
lemma card_xiZeros_le {C : ℝ}
    (hCount : ∀ R : ℝ, 2 ≤ R →
      (∑ᶠ u, ((MeromorphicOn.divisor E.F (Metric.closedBall 0 R)) u : ℝ))
        ≤ C * R * Real.log R)
    {R : ℝ} (hR : 2 ≤ R) (Z : Finset (XiZeros E))
    (hZ : ∀ v ∈ Z, ‖v.val‖ ≤ R) :
    (Z.card : ℝ) ≤ C * R * Real.log R := by
  classical
  have hGz : ∀ z ∈ Z.image Subtype.val, E.F z = 0 := by
    intro z hz
    rw [Finset.mem_image] at hz
    obtain ⟨v, _, rfl⟩ := hz
    exact v.property
  have hGR : ∀ z ∈ Z.image Subtype.val, ‖z‖ ≤ R := by
    intro z hz
    rw [Finset.mem_image] at hz
    obtain ⟨v, hv, rfl⟩ := hz
    exact hZ v hv
  have hG := (card_le_of_zeros_in_ball (E := E)) hCount hR (Z.image Subtype.val) hGz hGR
  rwa [Finset.card_image_of_injective _ Subtype.val_injective] at hG

/-- **(d3) Stage B — the good radius**: every dyadic window `[r, 2r]` contains a
radius `R` whose distance to EVERY zero's modulus is at least `c₅/log r` — the
pigeonhole on the zero count. -/
lemma exists_good_radius :
    ∃ c₅ : ℝ, 0 < c₅ ∧ ∀ r : ℝ, 2 ≤ r →
      ∃ R : ℝ, r ≤ R ∧ R ≤ 2*r ∧
        ∀ v : (XiZeros E), c₅ / Real.log r ≤ |‖v.val‖ - R| := by
  classical
  obtain ⟨C, hCpos, hCount⟩ := (zeroCount E)
  set c5 : ℝ := 1 / (2 * (4 * C + 1)) with hc5def
  have h4C1 : (0:ℝ) < 2 * (4 * C + 1) := by nlinarith [hCpos]
  have hc5pos : 0 < c5 := by rw [hc5def]; exact div_pos one_pos h4C1
  refine ⟨c5, hc5pos, ?_⟩
  intro r hr
  have hrpos : (0:ℝ) < r := by linarith
  have hr1 : (1:ℝ) < r := by linarith
  have hlogr : 0 < Real.log r := Real.log_pos hr1
  -- `1 ≤ r · log r` (since `r ≥ 2` and `log 2 > 0.69`)
  have hrlogr : (1:ℝ) ≤ r * Real.log r := by
    have hl2 : Real.log 2 ≤ Real.log r := Real.log_le_log (by norm_num) hr
    have hgt : (0.6931471803:ℝ) < Real.log 2 := Real.log_two_gt_d9
    nlinarith [hlogr, hr, hl2, hgt]
  -- finite zero set of modulus `≤ 2r`, its cardinality `N`
  have hZfin := (xiZeros_finite_norm_le (E := E)) (2*r)
  set Z : Finset (XiZeros E) := hZfin.toFinset with hZset
  have hZmem : ∀ v : (XiZeros E), v ∈ Z ↔ ‖v.val‖ ≤ 2*r := by
    intro v
    rw [hZset]
    simp only [Set.Finite.mem_toFinset, Set.mem_setOf_eq]
  set N : ℕ := Z.card with hNdef
  -- count bound `N ≤ 4 C r log r`
  have hNbound : (N:ℝ) ≤ 4 * C * r * Real.log r := by
    have h1 : (N:ℝ) ≤ C * (2*r) * Real.log (2*r) := by
      rw [hNdef]
      exact (card_xiZeros_le (E := E)) hCount (by linarith) Z (fun v hv => (hZmem v).mp hv)
    have h2r : Real.log (2*r) ≤ 2 * Real.log r := by
      rw [Real.log_mul (by norm_num) hrpos.ne']
      have := Real.log_le_log (by norm_num : (0:ℝ) < 2) hr
      linarith
    have hCr : 0 ≤ C * (2*r) := by positivity
    calc (N:ℝ) ≤ C * (2*r) * Real.log (2*r) := h1
      _ ≤ C * (2*r) * (2 * Real.log r) := mul_le_mul_of_nonneg_left h2r hCr
      _ = 4 * C * r * Real.log r := by ring
  have hNp1 : (N:ℝ) + 1 ≤ (4*C+1) * r * Real.log r := by
    have hexp : (4*C+1)*r*Real.log r = 4*C*r*Real.log r + r*Real.log r := by ring
    rw [hexp]; linarith [hNbound, hrlogr]
  -- `K` buckets of width `w` over `[r, 2r]`
  set K : ℕ := N + 1 with hKdef
  have hKpos : 0 < K := Nat.succ_pos N
  have hKRpos : (0:ℝ) < (K:ℝ) := by exact_mod_cast hKpos
  have hKcast : (K:ℝ) = (N:ℝ) + 1 := by rw [hKdef]; push_cast; ring
  set w : ℝ := r / (K:ℝ) with hwdef
  have hwpos : 0 < w := by rw [hwdef]; exact div_pos hrpos hKRpos
  have hKw : (K:ℝ) * w = r := by
    rw [hwdef, mul_comm, div_mul_cancel₀ r hKRpos.ne']
  have hw2 : w / 2 = r / (2 * (K:ℝ)) := by rw [hwdef]; ring
  have h2K : (0:ℝ) < 2 * (K:ℝ) := mul_pos (by norm_num) hKRpos
  -- `c₅ / log r ≤ w/2`
  have hc5w : c5 / Real.log r ≤ w / 2 := by
    rw [hw2, hc5def, div_le_div_iff₀ hlogr h2K]
    rw [hKcast, div_mul_eq_mul_div, one_mul, div_le_iff₀ h4C1]
    nlinarith [hNp1]
  -- pigeonhole: an unhit bucket `js`
  have hlt : (Z.image (fun v => ⌊(‖v.val‖ - r) / w⌋₊)).card
      < (Finset.range K).card := by
    rw [Finset.card_range]
    have h1 : (Z.image (fun v => ⌊(‖v.val‖ - r) / w⌋₊)).card ≤ N := by
      rw [hNdef]; exact Finset.card_image_le
    omega
  obtain ⟨js, hjsrange, hjsnot⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  rw [Finset.mem_range] at hjsrange
  have hjsN : (js:ℝ) ≤ (N:ℝ) := by
    have : js ≤ N := by omega
    exact_mod_cast this
  have hnothit : ∀ v : (XiZeros E), v ∈ Z → ⌊(‖v.val‖ - r) / w⌋₊ ≠ js := by
    intro v hv heq
    exact hjsnot (Finset.mem_image.mpr ⟨v, hv, heq⟩)
  -- the good radius `R` = center of bucket `js`
  set R : ℝ := r + (js:ℝ) * w + w / 2 with hRdef
  have hjw_nonneg : 0 ≤ (js:ℝ) * w := mul_nonneg (Nat.cast_nonneg js) hwpos.le
  have hj1K : (js:ℝ) + 1 ≤ (K:ℝ) := by rw [hKcast]; linarith [hjsN]
  have hjw_ub : (js:ℝ)*w + w ≤ r := by
    have h := mul_le_mul_of_nonneg_right hj1K hwpos.le
    rw [hKw] at h
    calc (js:ℝ)*w + w = ((js:ℝ)+1)*w := by ring
      _ ≤ r := h
  have hRub2 : R ≤ 2*r - w/2 := by rw [hRdef]; linarith [hjw_ub]
  have hRub : R ≤ 2*r := by linarith [hRub2, hwpos]
  have hRlb2 : r + w/2 ≤ R := by rw [hRdef]; linarith [hjw_nonneg]
  have hRlb : r ≤ R := by linarith [hRlb2, hwpos]
  refine ⟨R, hRlb, hRub, ?_⟩
  intro v
  refine le_trans hc5w ?_
  by_cases hlo_r : ‖v.val‖ < r
  · -- Case B: modulus below the window
    rw [abs_of_nonpos (by linarith [hRlb] : ‖v.val‖ - R ≤ 0)]
    linarith [hRlb2]
  · push_neg at hlo_r
    by_cases hhi_r : ‖v.val‖ ≤ 2*r
    · -- Case C: modulus inside the window, lands in a bucket `≠ js`
      have hvZ : v ∈ Z := (hZmem v).mpr hhi_r
      set j : ℕ := ⌊(‖v.val‖ - r) / w⌋₊ with hjdef
      have hjne : j ≠ js := by rw [hjdef]; exact hnothit v hvZ
      have ht0 : 0 ≤ (‖v.val‖ - r) / w := div_nonneg (by linarith) hwpos.le
      have hlo : r + (j : ℝ) * w ≤ ‖v.val‖ := by
        have h2 : (j : ℝ) ≤ (‖v.val‖ - r)/w := by rw [hjdef]; exact Nat.floor_le ht0
        have h4 : (j : ℝ) * w ≤ ((‖v.val‖ - r)/w) * w :=
          mul_le_mul_of_nonneg_right h2 hwpos.le
        rw [div_mul_cancel₀ (‖v.val‖ - r) hwpos.ne'] at h4
        linarith [h4]
      have hhi : ‖v.val‖ ≤ r + ((j : ℝ) + 1) * w := by
        have h2 : (‖v.val‖ - r)/w < (j : ℝ) + 1 := by
          rw [hjdef]; exact Nat.lt_floor_add_one _
        have h4 : ((‖v.val‖ - r)/w) * w < ((j : ℝ)+1) * w :=
          mul_lt_mul_of_pos_right h2 hwpos
        rw [div_mul_cancel₀ (‖v.val‖ - r) hwpos.ne'] at h4
        linarith [h4]
      rcases lt_trichotomy j js with hlt' | heq' | hgt'
      · -- `j < js`: modulus sits to the left of the center
        have hc : (j : ℝ) + 1 ≤ (js : ℝ) := by
          have h : j + 1 ≤ js := hlt'
          exact_mod_cast h
        have hprod : ((j:ℝ)+1)*w ≤ (js:ℝ)*w :=
          mul_le_mul_of_nonneg_right hc hwpos.le
        rw [abs_of_nonpos (by linarith [hhi, hprod, hRdef, hwpos] : ‖v.val‖ - R ≤ 0)]
        linarith [hhi, hprod, hRdef, hwpos]
      · exact absurd heq' hjne
      · -- `j > js`: modulus sits to the right of the center
        have hc : (js : ℝ) + 1 ≤ (j : ℝ) := by
          have h : js + 1 ≤ j := hgt'
          exact_mod_cast h
        have hprod : ((js:ℝ)+1)*w ≤ (j:ℝ)*w :=
          mul_le_mul_of_nonneg_right hc hwpos.le
        have hEB : ((js:ℝ)+1)*w = (js:ℝ)*w + w := by ring
        rw [abs_of_nonneg (by linarith [hlo, hprod, hRdef, hwpos, hEB] : 0 ≤ ‖v.val‖ - R)]
        linarith [hlo, hprod, hRdef, hwpos, hEB]
    · push_neg at hhi_r
      -- Case A: modulus above the window
      rw [abs_of_nonneg (by linarith [hRub] : 0 ≤ ‖v.val‖ - R)]
      linarith [hRub2]

/-- **(d3) Stage D — the assembly**: on good balls the Hadamard quotient obeys
`exp(C₈·r·log²r)`. The sphere estimate splits P at the `6r` boundary (far: A3;
near: B's gap + C's sum + the S3a mass), divides ξ's growth by it, and the
maximum principle carries the sphere bound into the ball. -/
lemma xiQuotient_growth_on_good_balls :
    ∃ C₈ : ℝ, 0 < C₈ ∧ ∀ r : ℝ, 2 ≤ r → ∃ R : ℝ, r ≤ R ∧ R ≤ 2*r ∧
      ∀ z : ℂ, ‖z‖ ≤ R → ‖(xiQuotient E) z‖ ≤ Real.exp (C₈ * r * (Real.log r)^2) := by
  classical
  obtain ⟨Cξ, hCξpos, hCξ⟩ := E.growth
  obtain ⟨C₄, hC₄pos, hC₄⟩ := (norm_tprod_far_ge (E := E))
  obtain ⟨C₆, hC₆pos, hC₆⟩ := (xiZeros_near_sum_le (E := E))
  obtain ⟨c₅o, hc₅poso, hc₅o⟩ := (exists_good_radius (E := E))
  obtain ⟨CN, hCNpos, hCN⟩ := (zeroCount E)
  -- normalize the gap constant into (0, 1]
  set c₅ : ℝ := min c₅o 1 with hc₅def
  have hc₅pos : (0:ℝ) < c₅ := lt_min hc₅poso one_pos
  have hc₅le1 : c₅ ≤ 1 := min_le_right _ _
  set L : ℝ := Real.log (1 / c₅) with hLdef
  have hL0 : (0:ℝ) ≤ L := by
    rw [hLdef]
    apply Real.log_nonneg
    rw [le_div_iff₀ hc₅pos, one_mul]
    exact hc₅le1
  set C₈ : ℝ := 8*Cξ + 8*C₄ + 2*C₆ + 120*CN + 48*CN*L + 1 with hC₈def
  have hC₈pos : (0:ℝ) < C₈ := by rw [hC₈def]; positivity
  refine ⟨C₈, hC₈pos, ?_⟩
  intro r hr
  obtain ⟨R, hRr, hR2r, hgapo⟩ := hc₅o r hr
  have hrpos : (0:ℝ) < r := by linarith
  have hRpos : (0:ℝ) < R := by linarith
  have hlogr : (0:ℝ) < Real.log r := Real.log_pos (by linarith)
  have hlogr_half : (1:ℝ)/2 < Real.log r := by
    have h2 := Real.log_two_gt_d9
    have := Real.log_le_log (by norm_num : (0:ℝ) < 2) hr
    linarith
  have hgap : ∀ v : (XiZeros E), c₅ / Real.log r ≤ |‖v.val‖ - R| := by
    intro v
    refine le_trans ?_ (hgapo v)
    gcongr
    exact min_le_left _ _
  have hlog2r : Real.log (2*r) ≤ 2 * Real.log r := by
    rw [Real.log_mul (by norm_num) hrpos.ne']
    have := Real.log_le_log (by norm_num : (0:ℝ) < 2) hr
    linarith
  have hlog6r : Real.log (6*r) ≤ 4 * Real.log r := by
    rw [Real.log_mul (by norm_num) hrpos.ne']
    have h6 : Real.log 6 ≤ 3 * Real.log 2 := by
      calc Real.log 6 ≤ Real.log 8 := Real.log_le_log (by norm_num) (by norm_num)
        _ = 3 * Real.log 2 := by
            rw [show (8:ℝ) = 2^3 by norm_num, Real.log_pow]
            push_cast; ring
    have h2r : Real.log 2 ≤ Real.log r := Real.log_le_log (by norm_num) hr
    linarith
  refine ⟨R, hRr, hR2r, ?_⟩
  -- the near cutoff
  set Fn : Finset (XiZeros E) := ((xiZeros_finite_norm_le (E := E)) (6*r)).toFinset with hFndef
  have hFn_mem : ∀ v : (XiZeros E), v ∈ Fn ↔ ‖v.val‖ ≤ 6*r := by
    intro v
    rw [hFndef, Set.Finite.mem_toFinset]
    exact Iff.rfl
  -- the near-factor exponent
  set A : ℝ := Real.log (6 * r * Real.log r / c₅) with hAdef
  have h6rl_pos : (0:ℝ) < 6 * r * Real.log r / c₅ := by positivity
  have hA_le : A ≤ (5 + 2*L) * Real.log r := by
    rw [hAdef, div_eq_mul_inv, Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) hlogr.ne', ← one_div, ← hLdef]
    have hloglog : Real.log (Real.log r) ≤ Real.log r := by
      calc Real.log (Real.log r) ≤ Real.log r - 1 :=
            Real.log_le_sub_one_of_pos hlogr
        _ ≤ Real.log r := by linarith
    have hLbound : L ≤ 2*L * Real.log r := by
      calc L = L * 1 := (mul_one L).symm
        _ ≤ L * (2 * Real.log r) := by
            apply mul_le_mul_of_nonneg_left _ hL0
            linarith
        _ = 2*L * Real.log r := by ring
    linarith [hlog6r]
  -- the mass of the near set
  have hmass : (∑ v ∈ Fn, ((xiDivisor E) v.val : ℝ)) ≤ 24 * CN * r * Real.log r := by
    have h6r2 : (2:ℝ) ≤ 6*r := by linarith
    have himg : (∑ v ∈ Fn, ((xiDivisor E) v.val : ℝ))
        = ∑ z ∈ Fn.image Subtype.val,
            ((MeromorphicOn.divisor E.F (Metric.closedBall 0 (6*r))) z : ℝ) := by
      rw [Finset.sum_image (fun a _ b _ h => Subtype.val_injective h)]
      refine Finset.sum_congr rfl fun v hv => ?_
      rw [(xiDivisor_eq_ball_divisor (E := E)) ((hFn_mem v).mp hv)]
    rw [himg]
    calc (∑ z ∈ Fn.image Subtype.val,
            ((MeromorphicOn.divisor E.F (Metric.closedBall 0 (6*r))) z : ℝ))
        ≤ CN * (6*r) * Real.log (6*r) := by
          apply (divisorSum_le_of_zeros_in_ball (E := E)) hCN h6r2
          · intro z hz
            obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hz
            exact u.property
          · intro z hz
            obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hz
            exact (hFn_mem u).mp hu
      _ ≤ CN * (6*r) * (4 * Real.log r) := by
          apply mul_le_mul_of_nonneg_left hlog6r (by positivity)
      _ = 24 * CN * r * Real.log r := by ring
  -- the sphere bound
  have hsphere : ∀ s : ℂ, ‖s‖ = R →
      ‖(xiQuotient E) s‖ ≤ Real.exp (C₈ * r * (Real.log r)^2) := by
    intro s hsR
    have hxine : E.F s ≠ 0 := by
      intro h0
      have hg := hgap ⟨s, h0⟩
      simp only at hg
      rw [hsR, sub_self, abs_zero] at hg
      have : (0:ℝ) < c₅ / Real.log r := by positivity
      linarith
    have hPne : (xiProduct E) s ≠ 0 := (xiProduct_ne_zero (E := E)) hxine
    have hs2 : (2:ℝ) ≤ ‖s‖ := by rw [hsR]; linarith
    -- ξ up
    have hxi_up : ‖E.F s‖ ≤ Real.exp (4 * Cξ * r * Real.log r) := by
      calc ‖E.F s‖ ≤ Real.exp (Cξ * ‖s‖ * Real.log ‖s‖) := hCξ s hs2
        _ ≤ Real.exp (4 * Cξ * r * Real.log r) := by
            apply Real.exp_le_exp.mpr
            have h1 : ‖s‖ ≤ 2*r := by rw [hsR]; linarith
            have h2 : Real.log ‖s‖ ≤ 2 * Real.log r :=
              le_trans (Real.log_le_log (by linarith) h1) hlog2r
            have h3 : (0:ℝ) ≤ Real.log ‖s‖ := Real.log_nonneg (by linarith)
            calc Cξ * ‖s‖ * Real.log ‖s‖
                ≤ Cξ * (2*r) * Real.log ‖s‖ := by
                  apply mul_le_mul_of_nonneg_right _ h3
                  apply mul_le_mul_of_nonneg_left h1 hCξpos.le
              _ ≤ Cξ * (2*r) * (2 * Real.log r) := by
                  apply mul_le_mul_of_nonneg_left h2 (by positivity)
              _ = 4 * Cξ * r * Real.log r := by ring
    -- near down: per-factor exp(−m(A + 2r/‖v‖))
    have hfactor : ∀ v ∈ Fn,
        Real.exp (-((((xiDivisor E) v.val).toNat : ℝ) * (A + 2*r / ‖(v.val : ℂ)‖)))
          ≤ ‖(xiFactor E) v s‖ := by
      intro v hv
      have hvne : (v.val : ℂ) ≠ 0 := (xiZero_ne_zero (E := E)) v
      have hvpos : (0:ℝ) < ‖(v.val : ℂ)‖ := norm_pos_iff.mpr hvne
      have hv6r : ‖(v.val : ℂ)‖ ≤ 6*r := (hFn_mem v).mp hv
      -- base part 1: |1 − s/v| ≥ exp(−A)
      have hb1 : Real.exp (-A) ≤ ‖1 - s / (v.val : ℂ)‖ := by
        have h1 : (1:ℂ) - s / v.val = ((v.val : ℂ) - s) / v.val := by
          field_simp
        rw [h1, norm_div]
        have h2 : |‖(v.val : ℂ)‖ - ‖s‖| ≤ ‖(v.val : ℂ) - s‖ :=
          abs_norm_sub_norm_le _ _
        have h3 : c₅ / Real.log r ≤ ‖(v.val : ℂ) - s‖ := by
          have := hgap v
          rw [hsR] at h2
          linarith [this]
        have h4 : Real.exp (-A) = c₅ / (6 * r * Real.log r) := by
          rw [hAdef, Real.exp_neg, Real.exp_log h6rl_pos]
          field_simp
        rw [h4]
        rw [div_le_div_iff₀ (by positivity) hvpos]
        calc c₅ * ‖(v.val : ℂ)‖ ≤ c₅ * (6*r) := by
              apply mul_le_mul_of_nonneg_left hv6r hc₅pos.le
          _ = (c₅ / Real.log r) * (6 * r * Real.log r) := by
              field_simp
          _ ≤ ‖(v.val : ℂ) - s‖ * (6 * r * Real.log r) := by
              apply mul_le_mul_of_nonneg_right h3 (by positivity)
      -- base part 2: |exp(s/v)| ≥ exp(−2r/‖v‖)
      have hb2 : Real.exp (-(2*r / ‖(v.val : ℂ)‖)) ≤ ‖Complex.exp (s / v.val)‖ := by
        rw [Complex.norm_exp]
        apply Real.exp_le_exp.mpr
        have h1 : |(s / (v.val : ℂ)).re| ≤ ‖s / (v.val : ℂ)‖ := Complex.abs_re_le_norm _
        have h2 : ‖s / (v.val : ℂ)‖ = R / ‖(v.val : ℂ)‖ := by
          rw [norm_div, hsR]
        have h3 : R / ‖(v.val : ℂ)‖ ≤ 2*r / ‖(v.val : ℂ)‖ := by
          gcongr
        have h4 := neg_abs_le (s / (v.val : ℂ)).re
        linarith
      -- fold
      rw [xiFactor, norm_pow, norm_mul]
      have hbase : Real.exp (-(A + 2*r / ‖(v.val : ℂ)‖))
          ≤ ‖1 - s / (v.val : ℂ)‖ * ‖Complex.exp (s / v.val)‖ := by
        rw [show -(A + 2*r / ‖(v.val : ℂ)‖) = -A + -(2*r / ‖(v.val : ℂ)‖) by ring,
          Real.exp_add]
        apply mul_le_mul hb1 hb2 (Real.exp_pos _).le (norm_nonneg _)
      calc Real.exp (-((((xiDivisor E) v.val).toNat : ℝ) * (A + 2*r / ‖(v.val : ℂ)‖)))
          = Real.exp (-(A + 2*r / ‖(v.val : ℂ)‖)) ^ ((xiDivisor E) v.val).toNat := by
            rw [← Real.exp_nat_mul]
            congr 1
            ring
        _ ≤ (‖1 - s / (v.val : ℂ)‖ * ‖Complex.exp (s / v.val)‖)
              ^ ((xiDivisor E) v.val).toNat := by
            apply pow_le_pow_left₀ (Real.exp_pos _).le hbase
    -- the near product
    have hnear : Real.exp (-((120*CN + 48*CN*L) * r * (Real.log r)^2
          + 2*C₆ * r * (Real.log r)^2))
        ≤ ‖∏ v ∈ Fn, (xiFactor E) v s‖ := by
      have hnatcast : ∀ w : (XiZeros E), (((xiDivisor E) w.val).toNat : ℝ) = ((xiDivisor E) w.val : ℝ) := by
        intro w
        have hz : (0:ℤ) ≤ (xiDivisor E) w.val := by exact_mod_cast (xiDivisor_nonneg (E := E)) w.val
        exact_mod_cast Int.toNat_of_nonneg hz
      have hsum_bound : ∑ v ∈ Fn, (((xiDivisor E) v.val).toNat : ℝ) * (A + 2*r / ‖(v.val : ℂ)‖)
          ≤ (120*CN + 48*CN*L) * r * (Real.log r)^2 + 2*C₆ * r * (Real.log r)^2 := by
        have hsplit : ∑ v ∈ Fn, (((xiDivisor E) v.val).toNat : ℝ) * (A + 2*r / ‖(v.val : ℂ)‖)
            = A * (∑ v ∈ Fn, ((xiDivisor E) v.val : ℝ))
              + 2*r * (∑ v ∈ Fn, ((xiDivisor E) v.val : ℝ) / ‖(v.val : ℂ)‖) := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [hnatcast v]
          field_simp
        rw [hsplit]
        have hA0 : (0:ℝ) ≤ A := by
          rw [hAdef]
          apply Real.log_nonneg
          rw [le_div_iff₀ hc₅pos, one_mul]
          calc c₅ ≤ 1 := hc₅le1
            _ ≤ 6 * r * Real.log r := by nlinarith
        have h1 : A * (∑ v ∈ Fn, ((xiDivisor E) v.val : ℝ))
            ≤ ((5 + 2*L) * Real.log r) * (24 * CN * r * Real.log r) := by
          apply mul_le_mul hA_le hmass
          · apply Finset.sum_nonneg
            intro v _
            exact (xiDivisor_nonneg (E := E)) v.val
          · positivity
        have h2 : 2*r * (∑ v ∈ Fn, ((xiDivisor E) v.val : ℝ) / ‖(v.val : ℂ)‖)
            ≤ 2*r * (C₆ * (Real.log r)^2) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact hC₆ r hr Fn (fun v hv => (hFn_mem v).mp hv)
        calc A * (∑ v ∈ Fn, ((xiDivisor E) v.val : ℝ))
              + 2*r * (∑ v ∈ Fn, ((xiDivisor E) v.val : ℝ) / ‖(v.val : ℂ)‖)
            ≤ ((5 + 2*L) * Real.log r) * (24 * CN * r * Real.log r)
              + 2*r * (C₆ * (Real.log r)^2) := add_le_add h1 h2
          _ = (120*CN + 48*CN*L) * r * (Real.log r)^2
              + 2*C₆ * r * (Real.log r)^2 := by ring
      calc Real.exp (-((120*CN + 48*CN*L) * r * (Real.log r)^2
              + 2*C₆ * r * (Real.log r)^2))
          ≤ Real.exp (-(∑ v ∈ Fn, (((xiDivisor E) v.val).toNat : ℝ)
              * (A + 2*r / ‖(v.val : ℂ)‖))) := by
            apply Real.exp_le_exp.mpr
            exact neg_le_neg hsum_bound
        _ = ∏ v ∈ Fn, Real.exp (-((((xiDivisor E) v.val).toNat : ℝ)
              * (A + 2*r / ‖(v.val : ℂ)‖))) := by
            rw [← Real.exp_sum, Finset.sum_neg_distrib]
        _ ≤ ∏ v ∈ Fn, ‖(xiFactor E) v s‖ := by
            apply Finset.prod_le_prod
            · intro v _; positivity
            · exact hfactor
        _ = ‖∏ v ∈ Fn, (xiFactor E) v s‖ := (norm_prod _ _).symm
    -- the far product
    have hfar : Real.exp (-(8*C₄ * r * (Real.log r)^2))
        ≤ ‖∏' v : ((↑Fn : Set (XiZeros E))ᶜ : Set (XiZeros E)), (xiFactor E) v.val s‖ := by
      have h2r2 : (2:ℝ) ≤ 2*r := by linarith
      have hs2r : ‖s‖ ≤ 2*r := by rw [hsR]; linarith
      have hFnfar : ∀ v : (XiZeros E), v ∉ Fn → 3*(2*r) < ‖v.val‖ := by
        intro v hv
        have := (hFn_mem v).not.mp hv
        push_neg at this
        linarith
      calc Real.exp (-(8*C₄ * r * (Real.log r)^2))
          ≤ Real.exp (-(C₄ * (2*r) * Real.log (2*r))) := by
            apply Real.exp_le_exp.mpr
            apply neg_le_neg
            have hlog2r0 : (0:ℝ) ≤ Real.log (2*r) := Real.log_nonneg (by linarith)
            calc C₄ * (2*r) * Real.log (2*r)
                ≤ C₄ * (2*r) * (2 * Real.log r) := by
                  apply mul_le_mul_of_nonneg_left hlog2r (by positivity)
              _ = 4*C₄ * r * Real.log r := by ring
              _ ≤ 8*C₄ * r * (Real.log r)^2 := by
                  have hkey : (0:ℝ) < (C₄ * r * Real.log r) * (2 * Real.log r - 1) :=
                    mul_pos (mul_pos (mul_pos hC₄pos hrpos) hlogr) (by linarith)
                  nlinarith [hkey]
        _ ≤ ‖∏' v : ((↑Fn : Set (XiZeros E))ᶜ : Set (XiZeros E)), (xiFactor E) v.val s‖ :=
            hC₄ (2*r) h2r2 s hs2r Fn hFnfar
    -- assemble on the sphere
    have hP_lower : Real.exp (-((120*CN + 48*CN*L) * r * (Real.log r)^2
          + 2*C₆ * r * (Real.log r)^2 + 8*C₄ * r * (Real.log r)^2))
        ≤ ‖(xiProduct E) s‖ := by
      rw [(xiProduct_split_finset (E := E)) Fn s, norm_mul]
      calc Real.exp (-((120*CN + 48*CN*L) * r * (Real.log r)^2
              + 2*C₆ * r * (Real.log r)^2 + 8*C₄ * r * (Real.log r)^2))
          = Real.exp (-((120*CN + 48*CN*L) * r * (Real.log r)^2
              + 2*C₆ * r * (Real.log r)^2))
            * Real.exp (-(8*C₄ * r * (Real.log r)^2)) := by
            rw [← Real.exp_add]
            congr 1
            ring
        _ ≤ ‖∏ v ∈ Fn, (xiFactor E) v s‖
            * ‖∏' v : ((↑Fn : Set (XiZeros E))ᶜ : Set (XiZeros E)), (xiFactor E) v.val s‖ :=
            mul_le_mul hnear hfar (Real.exp_pos _).le (norm_nonneg _)
    -- Q on the sphere
    rw [(xiQuotient_eq_off_zeros (E := E)) hxine, norm_div]
    have hPpos : (0:ℝ) < ‖(xiProduct E) s‖ := norm_pos_iff.mpr hPne
    calc ‖E.F s‖ / ‖(xiProduct E) s‖
        ≤ Real.exp (4 * Cξ * r * Real.log r)
          / Real.exp (-((120*CN + 48*CN*L) * r * (Real.log r)^2
              + 2*C₆ * r * (Real.log r)^2 + 8*C₄ * r * (Real.log r)^2)) := by
          apply div_le_div₀ (Real.exp_pos _).le hxi_up (Real.exp_pos _) hP_lower
      _ = Real.exp (4 * Cξ * r * Real.log r
            + ((120*CN + 48*CN*L) * r * (Real.log r)^2
              + 2*C₆ * r * (Real.log r)^2 + 8*C₄ * r * (Real.log r)^2)) := by
          rw [Real.exp_neg, div_inv_eq_mul, ← Real.exp_add]
      _ ≤ Real.exp (C₈ * r * (Real.log r)^2) := by
          apply Real.exp_le_exp.mpr
          have h1 : 4 * Cξ * r * Real.log r ≤ 8 * Cξ * r * (Real.log r)^2 := by
            have hkey : (0:ℝ) < (Cξ * r * Real.log r) * (2 * Real.log r - 1) :=
              mul_pos (mul_pos (mul_pos hCξpos hrpos) hlogr) (by linarith)
            nlinarith [hkey]
          rw [hC₈def]
          nlinarith
  -- max modulus into the ball
  intro z hz
  have hQd : Differentiable ℂ (xiQuotient E) := fun w => ((xiQuotient_analyticAt (E := E)) w).differentiableAt
  have hfr : frontier (Metric.ball (0:ℂ) R) = Metric.sphere 0 R :=
    frontier_ball 0 hRpos.ne'
  have hcl : closure (Metric.ball (0:ℂ) R) = Metric.closedBall 0 R :=
    closure_ball 0 hRpos.ne'
  apply Complex.norm_le_of_forall_mem_frontier_norm_le
    Metric.isBounded_ball (hQd.diffContOnCl)
  · intro w hw
    rw [hfr] at hw
    apply hsphere
    simpa [Metric.mem_sphere, dist_zero_right] using hw
  · rw [hcl]
    simpa [Metric.mem_closedBall, dist_zero_right] using hz

/-- **(d3) Stage E — the constancy machine at log²**: the good-ball growth bound
forces the entire extension to be constant. Mirror of the proved machine, radii
recomposed: primitive on `ball(0,R)`, Borel–Carathéodory to `R/2`, Cauchy at
radius `r/4` around points with `‖s₀‖ ≤ r/4`, and the limit along `r → ∞` via
`log²r/r → 0`. -/
lemma logDerivDiff_const_of_good_growth
    (hgrowth : ∃ C₈ : ℝ, 0 < C₈ ∧ ∀ r : ℝ, 2 ≤ r → ∃ R : ℝ, r ≤ R ∧ R ≤ 2*r ∧
      ∀ z : ℂ, ‖z‖ ≤ R → ‖(xiQuotient E) z‖ ≤ Real.exp (C₈ * r * (Real.log r)^2)) :
    ∃ B : ℂ, ∀ s : ℂ, (logDerivDiff E) s = B := by
  classical
  obtain ⟨C₈, hC₈pos, hC₈⟩ := hgrowth
  have hHan : ∀ z : ℂ, AnalyticAt ℂ (logDerivDiff E) z :=
    fun z => (logDerivDiff_analyticOnNhd (E := E)) z (Set.mem_univ z)
  have hHd : Differentiable ℂ (logDerivDiff E) := fun z => (hHan z).differentiableAt
  have hQd : Differentiable ℂ (xiQuotient E) := fun z => ((xiQuotient_analyticAt (E := E)) z).differentiableAt
  set K : ℝ := |Real.log ‖(xiQuotient E) 0‖| + 1 with hKdef
  have hK1 : (1:ℝ) ≤ K := by
    rw [hKdef]
    have : (0:ℝ) ≤ |Real.log ‖(xiQuotient E) 0‖| := abs_nonneg _
    linarith
  -- the per-radius derivative bound
  have hcore : ∀ s₀ : ℂ, ∀ r : ℝ, 2 ≤ r → ‖s₀‖ ≤ r/4 →
      ‖deriv (logDerivDiff E) s₀‖ ≤ 64 * (C₈ * r * (Real.log r)^2 + K) / r^2 := by
    intro s₀ r hr2 hs₀r
    obtain ⟨R, hRr, hR2r, hRQ⟩ := hC₈ r hr2
    have hrpos : (0:ℝ) < r := by linarith
    have hRpos : (0:ℝ) < R := by linarith
    have hlogr : (0:ℝ) < Real.log r := Real.log_pos (by linarith)
    set M : ℝ := C₈ * r * (Real.log r)^2 + K with hMdef
    have hMpos : (0:ℝ) < M := by
      rw [hMdef]
      have h1 : (0:ℝ) ≤ C₈ * r * (Real.log r)^2 := by positivity
      linarith
    -- Morera's primitive, normalized at 0
    obtain ⟨g₀, hg₀⟩ := (hHd.differentiableOn :
      DifferentiableOn ℂ (logDerivDiff E) (ball (0:ℂ) R)).isExactOn_ball
    set g : ℂ → ℂ := fun z => g₀ z - g₀ 0 with hgdef
    have hg : ∀ z ∈ ball (0:ℂ) R, HasDerivAt g ((logDerivDiff E) z) z := by
      intro z hz
      simpa [hgdef] using (hg₀ z hz).sub_const (g₀ 0)
    have hg0 : g 0 = 0 := by simp [hgdef]
    have h0mem : (0:ℂ) ∈ ball (0:ℂ) R := by
      simp only [Metric.mem_ball, dist_zero_right, norm_zero]
      linarith
    have hgd : DifferentiableOn ℂ g (ball (0:ℂ) R) :=
      fun z hz => ((hg z hz).differentiableAt).differentiableWithinAt
    have hexpgd : DifferentiableOn ℂ (fun z => Complex.exp (g z)) (ball (0:ℂ) R) :=
      fun z hz => (((hg z hz).cexp).differentiableAt).differentiableWithinAt
    have hEqLog : Set.EqOn (logDeriv fun z => Complex.exp (g z)) (logDeriv (xiQuotient E))
        (ball (0:ℂ) R) := by
      intro z hz
      have hd := (hg z hz).cexp
      have h1 : logDeriv (fun w => Complex.exp (g w)) z = (logDerivDiff E) z := by
        rw [logDeriv_apply, hd.deriv]
        field_simp
      have h2 : logDeriv (xiQuotient E) z = (logDerivDiff E) z := congrFun (logDeriv_xiQuotient_eq (E := E)) z
      rw [h1, h2]
    obtain ⟨c, hc0, hceq⟩ := (logDeriv_eqOn_iff hexpgd hQd.differentiableOn
      isOpen_ball (convex_ball (0:ℂ) R).isPreconnected
      (fun z _ => (xiQuotient_ne_zero (E := E)) z)
      (fun z _ => Complex.exp_ne_zero _)).mp hEqLog
    -- Re g < M on the ball
    have hReg : Set.MapsTo g (ball (0:ℂ) R) {z : ℂ | z.re < M} := by
      intro z hz
      simp only [Set.mem_setOf_eq]
      have hzeq := hceq hz
      have h0eq := hceq h0mem
      simp only [Pi.smul_apply, smul_eq_mul] at hzeq h0eq
      rw [hg0, Complex.exp_zero] at h0eq
      have hnc : ‖c‖ = ‖(xiQuotient E) 0‖⁻¹ := by
        have hQ0 : ‖(xiQuotient E) 0‖ ≠ 0 := norm_ne_zero_iff.mpr ((xiQuotient_ne_zero (E := E)) 0)
        have h1 : ‖c‖ * ‖(xiQuotient E) 0‖ = 1 := by
          rw [← norm_mul, ← h0eq, norm_one]
        field_simp
        linear_combination h1
      have hexpre : Real.exp ((g z).re) = ‖c‖ * ‖(xiQuotient E) z‖ := by
        rw [← Complex.norm_exp, hzeq, norm_mul]
      have hlog : (g z).re = Real.log ‖c‖ + Real.log ‖(xiQuotient E) z‖ := by
        have hcpos : (0:ℝ) < ‖c‖ := norm_pos_iff.mpr hc0
        have hQpos : (0:ℝ) < ‖(xiQuotient E) z‖ := norm_pos_iff.mpr ((xiQuotient_ne_zero (E := E)) z)
        have := congrArg Real.log hexpre
        rwa [Real.log_exp, Real.log_mul hcpos.ne' hQpos.ne'] at this
      have hlogc : Real.log ‖c‖ = - Real.log ‖(xiQuotient E) 0‖ := by
        rw [hnc, Real.log_inv]
      have hzR : ‖z‖ ≤ R := by
        have := mem_ball.mp hz
        rw [dist_zero_right] at this
        linarith
      have hQb : Real.log ‖(xiQuotient E) z‖ ≤ C₈ * r * (Real.log r)^2 := by
        have hQpos : (0:ℝ) < ‖(xiQuotient E) z‖ := norm_pos_iff.mpr ((xiQuotient_ne_zero (E := E)) z)
        calc Real.log ‖(xiQuotient E) z‖
            ≤ Real.log (Real.exp (C₈ * r * (Real.log r)^2)) :=
              Real.log_le_log hQpos (hRQ z hzR)
          _ = C₈ * r * (Real.log r)^2 := Real.log_exp _
      rw [hlog, hlogc, hMdef, hKdef]
      have habs : - Real.log ‖(xiQuotient E) 0‖ ≤ |Real.log ‖(xiQuotient E) 0‖| := neg_le_abs _
      linarith
    -- BC then the sphere bound around s₀
    have hgball : ∀ z ∈ sphere s₀ (r/4), ‖g z‖ ≤ 2 * M := by
      intro z hz
      have hzn : ‖z‖ ≤ r/2 := by
        have h1 : dist z s₀ = r/4 := mem_sphere.mp hz
        calc ‖z‖ = ‖(z - s₀) + s₀‖ := by ring_nf
          _ ≤ ‖z - s₀‖ + ‖s₀‖ := norm_add_le _ _
          _ = dist z s₀ + ‖s₀‖ := by rw [dist_eq_norm]
          _ ≤ r/4 + r/4 := by rw [h1]; linarith
          _ = r/2 := by ring
      have hzmem : z ∈ ball (0:ℂ) R := by
        simp only [Metric.mem_ball, dist_zero_right]
        linarith
      have hBC := borelCaratheodory hMpos hgd hReg hRpos hzmem
      rw [hg0] at hBC
      simp only [norm_zero, zero_mul, zero_div, add_zero] at hBC
      calc ‖g z‖ ≤ 2 * M * ‖z‖ / (R - ‖z‖) := hBC
        _ ≤ 2 * M := by
            rw [div_le_iff₀ (by linarith : (0:ℝ) < R - ‖z‖)]
            nlinarith [hMpos.le, norm_nonneg z]
    -- Cauchy at s₀
    have hρpos : (0:ℝ) < r/4 := by linarith
    have hdcc : DiffContOnCl ℂ g (ball s₀ (r/4)) := by
      have hsub : closedBall s₀ (r/4) ⊆ ball (0:ℂ) R := by
        intro z hz
        have h1 : dist z s₀ ≤ r/4 := mem_closedBall.mp hz
        have h3 : ‖z - s₀‖ ≤ r/4 := by rw [← dist_eq_norm]; exact h1
        have h4 : ‖z‖ ≤ r/2 := by
          calc ‖z‖ = ‖(z - s₀) + s₀‖ := by ring_nf
            _ ≤ ‖z - s₀‖ + ‖s₀‖ := norm_add_le _ _
            _ ≤ r/4 + r/4 := add_le_add h3 hs₀r
            _ = r/2 := by ring
        simp only [Metric.mem_ball, dist_zero_right]
        linarith
      constructor
      · intro z hz
        exact ((hg z (hsub (ball_subset_closedBall hz))).differentiableAt).differentiableWithinAt
      · apply ContinuousOn.mono (s := closedBall s₀ (r/4)) _ closure_ball_subset_closedBall
        intro z hz
        exact ((hg z (hsub hz)).differentiableAt).continuousAt.continuousWithinAt
    have hCauchy := norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le 2 hρpos hdcc hgball
    have hs₀mem : s₀ ∈ ball (0:ℂ) R := by
      simp only [Metric.mem_ball, dist_zero_right]
      have : ‖s₀‖ ≤ r/4 := hs₀r
      linarith
    have hIter : iteratedDeriv 2 g s₀ = deriv (logDerivDiff E) s₀ := by
      rw [show (2:ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
      apply Filter.EventuallyEq.deriv_eq
      filter_upwards [isOpen_ball.mem_nhds hs₀mem] with z hz
      exact (hg z hz).deriv
    rw [← hIter]
    calc ‖iteratedDeriv 2 g s₀‖ ≤ (2:ℕ).factorial * (2*M) / (r/4)^2 := hCauchy
      _ = 64 * M / r^2 := by
          have h2fac : (((2:ℕ).factorial : ℕ) : ℝ) = 2 := by norm_num [Nat.factorial]
          rw [h2fac]
          field_simp
          ring
      _ = 64 * (C₈ * r * (Real.log r)^2 + K) / r^2 := by rw [hMdef]
  -- the limit
  have hderiv0 : ∀ s₀ : ℂ, deriv (logDerivDiff E) s₀ = 0 := by
    intro s₀
    have hlim : Filter.Tendsto
        (fun r : ℝ => 64 * (C₈ * r * (Real.log r)^2 + K) / r^2)
        Filter.atTop (nhds 0) := by
      have hlog2 : Filter.Tendsto (fun r : ℝ => (Real.log r)^2 / r) Filter.atTop (nhds 0) := by
        simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero
      have hinv : Filter.Tendsto (fun r : ℝ => 1 / r) Filter.atTop (nhds 0) := by
        simpa [one_div] using tendsto_inv_atTop_zero
      have hinv2 : Filter.Tendsto (fun r : ℝ => 1 / r^2) Filter.atTop (nhds 0) := by
        have h2 := hinv.mul hinv
        rw [mul_zero] at h2
        apply h2.congr
        intro R
        ring
      have hsum : Filter.Tendsto
          (fun r : ℝ => (64*C₈) * ((Real.log r)^2 / r) + (64*K) * (1/r^2))
          Filter.atTop (nhds 0) := by
        have h1 := hlog2.const_mul (64*C₈)
        have h2 := hinv2.const_mul (64*K)
        have := h1.add h2
        simpa using this
      apply hsum.congr'
      filter_upwards [Filter.eventually_ge_atTop (1:ℝ)] with r hr
      have hrpos : (0:ℝ) < r := by linarith
      field_simp
    have hev : ∀ᶠ r : ℝ in Filter.atTop,
        ‖deriv (logDerivDiff E) s₀‖ ≤ 64 * (C₈ * r * (Real.log r)^2 + K) / r^2 := by
      filter_upwards [Filter.eventually_ge_atTop (max 2 (4*‖s₀‖))] with r hr
      have h1 : (2:ℝ) ≤ r := le_trans (le_max_left _ _) hr
      have h2 : ‖s₀‖ ≤ r/4 := by
        have := le_trans (le_max_right _ _) hr
        linarith
      exact hcore s₀ r h1 h2
    have hge := ge_of_tendsto hlim hev
    have hn := norm_nonneg (deriv (logDerivDiff E) s₀)
    have : ‖deriv (logDerivDiff E) s₀‖ = 0 := le_antisymm hge hn
    exact norm_eq_zero.mp this
  -- constancy
  refine ⟨(logDerivDiff E) 0, fun s => ?_⟩
  have hfd : ∀ x : ℂ, fderiv ℂ (logDerivDiff E) x = 0 := by
    intro x
    have h0 : HasDerivAt (logDerivDiff E) 0 x := by
      have := (hHd x).hasDerivAt
      rwa [hderiv0 x] at this
    have := h0.hasFDerivAt.fderiv
    simpa using this
  exact is_const_of_fderiv_eq_zero hHd hfd s 0

/-- **Step 4 — the Hadamard factorization of ξ.** Fill route: ξ/(xiProduct E)
is entire and zero-free (the orders cancel by construction), so it has a
global logarithm (ℂ is simply connected); Borel–Carathéodory (imported
with `Xi.lean`) + `E.growth` bound the log by `O(‖s‖ log ‖s‖)`, and
Liouville forces it to be a polynomial of degree ≤ 1. -/
theorem xi_eq_exp_mul_xiProduct :
    ∃ A B : ℂ, ∀ s : ℂ, E.F s = cexp (A + B * s) * (xiProduct E) s :=
  xi_eq_exp_mul_xiProduct_of_const
    ((logDerivDiff_const_of_good_growth (E := E)) (xiQuotient_growth_on_good_balls (E := E)))

/-- **S4′ given S4**: the factorization hands the log-derivative form through the
proved engine lemma. -/
lemma logDeriv_xi_eq_add_tsum_of_factorization
    (hS4 : ∃ A B : ℂ, ∀ s : ℂ, E.F s = Complex.exp (A + B * s) * (xiProduct E) s) :
    ∃ B : ℂ, ∀ s : ℂ, E.F s ≠ 0 →
      logDeriv E.F s
        = B + ∑' u : (XiZeros E),
            (((xiDivisor E) u.val : ℂ) * (1 / (s - u.val) + 1 / u.val)) := by
  obtain ⟨A, B, hAB⟩ := hS4
  refine ⟨B, fun s hs => ?_⟩
  have hPne : (xiProduct E) s ≠ 0 := (xiProduct_ne_zero (E := E)) hs
  have hfun : E.F = fun z => Complex.exp (A + B * z) * (xiProduct E) z := funext hAB
  have h1 : logDeriv E.F s = B + logDeriv (xiProduct E) s := by
    conv_lhs => rw [hfun]
    rw [logDeriv_mul (f := fun z => Complex.exp (A + B * z)) (g := (xiProduct E)) s
      (Complex.exp_ne_zero _) hPne (by fun_prop) ((xiProduct_differentiable (E := E)) s)]
    congr 1
    have hcomp : (fun z : ℂ => Complex.exp (A + B * z))
        = fun z => Complex.exp A * Complex.exp (B * z) := by
      funext z
      rw [← Complex.exp_add]
    rw [hcomp, logDeriv_const_mul s (Complex.exp A) (Complex.exp_ne_zero A),
      logDeriv_exp_mul]
  rw [h1, (logDeriv_xiProduct (E := E)) hs]

/-- **Step 4′ — the log-derivative form** (what the explicit formula on
windows consumes): away from the zeros,
`ξ′/ξ(s) = B + Σ_ρ m_ρ·(1/(s−ρ) + 1/ρ)`. Fill route: Mathlib's
`logDeriv_tprod_eq_tsum` at S3b, plus the per-factor computation
`logDeriv (E₁(·/ρ)^m) s = m·(1/(s−ρ) + 1/ρ)`. -/
theorem logDeriv_xi_eq_add_tsum :
    ∃ B : ℂ, ∀ s : ℂ, E.F s ≠ 0 →
      logDeriv E.F s
        = B + ∑' u : (XiZeros E),
            (((xiDivisor E) u.val : ℂ) * (1 / (s - u.val) + 1 / u.val)) :=
  (logDeriv_xi_eq_add_tsum_of_factorization (E := E)) (xi_eq_exp_mul_xiProduct (E := E))

/-- **Hadamard factorization** for an entire function of order-one growth with `F 0 ≠ 0`. -/
theorem hadamard_factorization (E : GrowthEntire) :
    ∃ A B : ℂ, ∀ s : ℂ, E.F s = cexp (A + B * s) * (xiProduct E) s :=
  xi_eq_exp_mul_xiProduct (E := E)

/-- **The log-derivative form** of the factorization. -/
theorem hadamard_logDeriv (E : GrowthEntire) :
    ∃ B : ℂ, ∀ s : ℂ, E.F s ≠ 0 →
      logDeriv E.F s = B + ∑' u : (XiZeros E), (((xiDivisor E) u.val : ℂ) * (1 / (s - u.val) + 1 / u.val)) :=
  logDeriv_xi_eq_add_tsum (E := E)

end RHClose.HadamardGeneral

#print axioms RHClose.HadamardGeneral.zeroCount
#print axioms RHClose.HadamardGeneral.hadamard_factorization
#print axioms RHClose.HadamardGeneral.hadamard_logDeriv
