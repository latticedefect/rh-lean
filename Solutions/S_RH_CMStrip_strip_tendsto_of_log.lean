-- GENERATED from new-physics/brandt_bridge/BrandtBridge/StripTendsto.lean @ 677706748 :: BrandtBridge.Bridge.CMStrip.strip_tendsto_of_log
-- by skeleton subtraction (Stage 1/2 spans): the node's declaration verbatim with its proof, renamed `solution`, plus its
-- inline helpers ['eventually_N_gt', 'lattice_theta_small', 'normFiber_bound', 'norm_coeff_le', 'norm_coeff_le_deligne', 'rpow_three_halves_le_sq', 'scale_pos', 'tail_term_le'] (each module's skeleton kept: namespaces, variables, opens),
-- declared `private` in their real namespaces (so dot notation finds them and files cannot clash); the node is `_root_.P2MW.S_RH_CMStrip_strip_tendsto_of_log.solution`;
-- node dependencies imported as their Theorems/ stubs: ['RH_CMStrip_norm_F_sub_L_le'].
-- `import Mathlib` -> the Mathlib modules of the kept constants (translated to 0df444a) + tactic front doors. Do not edit; regenerate.
import Definitions.Def_RH_Target
import Definitions.Def_RH_Theta
import Definitions.Def_RH_CMWindow_Level
import Definitions.Def_RH_CMStrip_StripTarget
import Definitions.Def_RH_CMStrip_StripLevel
import Definitions.Def_RH_CMStrip_StripTendsto
import Theorems.Thm_RH_CMStrip_norm_F_sub_L_le
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.CharP.Defs
import Mathlib.Algebra.CharZero.Defs
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.GroupWithZero.Basic
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Algebra.Order.Group.Defs
import Mathlib.Algebra.Order.Group.Unbundled.Abs
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Algebra.Order.GroupWithZero.Defs
import Mathlib.Algebra.Order.Monoid.Defs
import Mathlib.Algebra.Order.Monoid.Unbundled.Basic
import Mathlib.Algebra.Order.Monoid.Unbundled.Defs
import Mathlib.Algebra.Order.Ring.Defs
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Ring.Unbundled.Basic
import Mathlib.Algebra.Order.Star.Basic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.Star.Basic
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Field.Lemmas
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.Normed.Order.Lattice
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Real.Basic
import Mathlib.Data.Real.Star
import Mathlib.Data.Set.Defs
import Mathlib.Data.SetLike.Basic
import Mathlib.Logic.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.NumberTheory.Divisors
import Mathlib.NumberTheory.LSeries.AbstractFuncEq
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Filter.AtTopBot.Defs
import Mathlib.Order.Filter.AtTopBot.Tendsto
import Mathlib.Order.Filter.Basic
import Mathlib.Order.Filter.Defs
import Mathlib.Order.Filter.Tendsto
import Mathlib.Order.Interval.Set.Defs
import Mathlib.Order.Lattice
import Mathlib.Order.Max
import Mathlib.Order.RelClasses
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Field
import Mathlib.Topology.Algebra.GroupWithZero
import Mathlib.Topology.Algebra.Monoid.Defs
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Algebra.Ring.Basic
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Continuous
import Mathlib.Topology.ContinuousOn
import Mathlib.Topology.Defs.Basic
import Mathlib.Topology.Defs.Filter
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.Neighborhoods
import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Topology.UniformSpace.Defs
import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
import Mathlib.Topology.UniformSpace.UniformConvergence

-- ---- from StripLevel.lean
namespace RH

noncomputable section
open scoped Classical BigOperators
open Complex Real

namespace CMWindow

namespace Level

variable (L : Level)

/-- **Positivity + Deligne:** `|S(n)| ≤ 6·d(n)√n`. -/
private theorem norm_coeff_le_deligne (n : ℕ) :
    ‖L.coeff n‖ ≤ 6 * ((n.divisors.card : ℝ) * Real.sqrt n) := by
  unfold coeff
  calc ‖∑ f, ((L.w f : ℝ) : ℂ) * ((L.lam f n : ℝ) : ℂ)‖
      ≤ ∑ f, ‖((L.w f : ℝ) : ℂ) * ((L.lam f n : ℝ) : ℂ)‖ := norm_sum_le _ _
    _ = ∑ f, L.w f * |L.lam f n| := by
        refine Finset.sum_congr rfl (fun f _ => ?_)
        rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_nonneg (L.w_nonneg f)]
    _ ≤ ∑ f, L.w f * ((n.divisors.card : ℝ) * Real.sqrt n) :=
        Finset.sum_le_sum (fun f _ => mul_le_mul_of_nonneg_left (L.deligne f n) (L.w_nonneg f))
    _ = 6 * ((n.divisors.card : ℝ) * Real.sqrt n) := by rw [← Finset.sum_mul, L.mass]

/-- `|S(n)| ≤ 6·n^{3/2}`. -/
private theorem norm_coeff_le (n : ℕ) : ‖L.coeff n‖ ≤ 6 * (n : ℝ) ^ ((3 : ℝ) / 2) := by
  refine (L.norm_coeff_le_deligne n).trans ?_
  have hd : (n.divisors.card : ℝ) ≤ n := by exact_mod_cast Nat.card_divisors_le_self n
  have hpow : (n : ℝ) ^ ((3 : ℝ) / 2) = n * Real.sqrt n := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' (Nat.cast_nonneg n) (by norm_num)]
    norm_num
  rw [hpow]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hd (Real.sqrt_nonneg _)) (by norm_num)

end Level

end CMWindow

end

end RH


-- ---- from StripTendsto.lean
namespace RH

noncomputable section
open Filter Topology MeasureTheory Complex
open scoped Real

namespace CMStrip
open CMWindow Theta

variable {T : StripTarget}

/-! ### Helpers: the scale `X = √q/2π`, and the tail of a theta function

For `t ≥ 1`, a theta function `θ_b` whose coefficients vanish below `N` and grow at most like `n²`
is at most `160·B·X³·e^{−Nt/(2X)}`. -/

private lemma scale_pos {q : ℝ} (hq : 0 < q) : 0 < scale q := by
  unfold scale; positivity

/-! ### The target's theta function: Mellin transform, small-`t` behaviour -/

/-- Small-`x` bound for the lattice theta function of a strong pair: `f(x) = O(x)` as `x → 0⁺`. -/
private lemma lattice_theta_small (T : StripTarget) :
    ∃ C τ₀ : ℝ, 0 < τ₀ ∧ 0 ≤ C ∧ ∀ x : ℝ, 0 < x → x ≤ τ₀ →
      ‖(T.pair).f x‖ ≤ C * x := by
  have h := (T.strong).hf_zero 1
  rw [Asymptotics.isBigO_iff] at h
  obtain ⟨C, hC⟩ := h
  rw [Filter.Eventually, mem_nhdsGT_iff_exists_Ioc_subset] at hC
  obtain ⟨τ₀, hτ₀, hsub⟩ := hC
  refine ⟨max C 0, τ₀, hτ₀, le_max_right _ _, fun x hx hxτ => ?_⟩
  have hmem := hsub ⟨hx, hxτ⟩
  simp only [Set.mem_ofPred_eq, Real.rpow_one, Real.norm_eq_abs, abs_of_pos hx] at hmem
  exact hmem.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hx.le)

private lemma rpow_three_halves_le_sq (n : ℕ) : (n : ℝ) ^ ((3 : ℝ) / 2) ≤ (n : ℝ) ^ 2 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    calc (n : ℝ) ^ ((3 : ℝ) / 2) ≤ (n : ℝ) ^ ((2 : ℕ) : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le h1 (by norm_num)
      _ = (n : ℝ) ^ 2 := by rw [Real.rpow_natCast]

/-! ### The sequence of levels -/

private lemma eventually_N_gt (levels : ℕ → StripLevel T)
    (hq : Tendsto (fun k => (levels k).q) atTop atTop)
    (hN : Tendsto (fun k => ((levels k).N : ℝ) / Real.sqrt (levels k).q) atTop atTop) (n : ℕ) :
    ∀ᶠ k in atTop, n < (levels k).N := by
  have h1 := hN.eventually_ge_atTop 1
  have h2 := (Real.tendsto_sqrt_atTop.comp hq).eventually_ge_atTop ((n : ℝ) + 1)
  filter_upwards [h1, h2] with k hk1 hk2
  have hsq : 0 < Real.sqrt (levels k).q := by
    have : (0 : ℝ) < n + 1 := by positivity
    exact lt_of_lt_of_le this hk2
  have h3 : Real.sqrt (levels k).q ≤ ((levels k).N : ℝ) := by rwa [one_le_div hsq] at hk1
  have h4 : (n : ℝ) < ((levels k).N : ℝ) := by
    have : Real.sqrt (levels k).q ≥ (n : ℝ) + 1 := hk2
    linarith
  exact_mod_cast h4

/-- The coefficients `T.a` grow at most like `n²`. (Along a sequence of levels with
`N → ∞`, `a(n) = S(n)/6` for `n < N`, and `|S(n)| ≤ 6 n^{3/2}`.) -/
private lemma normFiber_bound (levels : ℕ → StripLevel T) (hc : ∀ k, (levels k).c = 6)
    (hq : Tendsto (fun k => (levels k).q) atTop atTop)
    (hN : Tendsto (fun k => ((levels k).N : ℝ) / Real.sqrt (levels k).q) atTop atTop) (n : ℕ) :
    ‖T.a n‖ ≤ 1 * (n : ℝ) ^ 2 := by
  obtain ⟨k, hk⟩ := (eventually_N_gt levels hq hN n).exists
  have hcm := (levels k).cm_window n hk
  rw [hc k] at hcm
  have h := (levels k).norm_coeff_le n
  rw [hcm, norm_mul] at h
  have h6 : ‖(6 : ℂ)‖ = 6 := by simp
  rw [h6] at h
  have h7 : ‖T.a n‖ ≤ (n : ℝ) ^ ((3 : ℝ) / 2) := by
    linarith
  linarith [rpow_three_halves_le_sq n]

private lemma tail_term_le {q N : ℝ} (hq : 1 ≤ q) (hN : 0 ≤ N) :
    scale q ^ 3 * Real.exp (-(N / (4 * scale q))) ≤ q ^ 2 * Real.exp (-(N / Real.sqrt q)) := by
  have hq0 : 0 < q := by linarith
  have hs1 : 1 ≤ Real.sqrt q := by rw [Real.one_le_sqrt]; exact hq
  have hsq : Real.sqrt q * Real.sqrt q = q := Real.mul_self_sqrt hq0.le
  have hX0 := scale_pos hq0
  have hXle : scale q ≤ Real.sqrt q := by
    unfold scale
    rw [div_le_iff₀ (by positivity)]
    nlinarith [Real.pi_gt_three]
  have h1 : scale q ^ 3 ≤ q ^ 2 := by
    have hc : Real.sqrt q ^ 3 = Real.sqrt q * q := by
      calc Real.sqrt q ^ 3 = Real.sqrt q * (Real.sqrt q * Real.sqrt q) := by ring
        _ = Real.sqrt q * q := by rw [hsq]
    calc scale q ^ 3 ≤ Real.sqrt q ^ 3 := by gcongr
      _ = Real.sqrt q * q := hc
      _ ≤ q * q := by
          apply mul_le_mul_of_nonneg_right _ hq0.le
          nlinarith
      _ = q ^ 2 := by ring
  have h2 : Real.exp (-(N / (4 * scale q))) ≤ Real.exp (-(N / Real.sqrt q)) := by
    apply Real.exp_le_exp.2
    have h4 : 4 * scale q ≤ Real.sqrt q := by
      unfold scale
      rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
      nlinarith [Real.pi_gt_three, Real.sqrt_nonneg q]
    have := div_le_div_of_nonneg_left hN (by positivity) h4
    linarith
  exact mul_le_mul h1 h2 (Real.exp_pos _).le (by positivity)

/-- **The strip connection, with a logarithmic window.** The levels' continued evolutions converge to
`T.L` locally uniformly on `Re s > ½` (in fact the proof works on all of `Re s > 0`), provided the
windows outgrow `√q` by a logarithm (`LogWindow`: `q^m e^{−N/√q} → 0` for all `m`, e.g.
`N/(√q log q) → ∞`; for the CM levels `N/√q ≈ √p/|D|`, which is polynomial in `q`).

Proof: `F − L = −R + (M_b − M_D)/6` over `X^s Γ(s)` (`F_sub_L_eq`), where `R` is the small-`t` part of
the lattice Mellin integral, `O(1/√q)` since the target's theta function is `O(x)`
as `x → 0`; `M_b` is the main sum past the window and `M_D` the dual sum, both bounded by
`X³ e^{−N/4X}` times a constant (`norm_integral_theta_le`). -/
theorem _root_.P2MW.S_RH_CMStrip_strip_tendsto_of_log.solution (levels : ℕ → StripLevel T)
    (hc : ∀ k, (levels k).c = 6)
    (hq : Tendsto (fun k => (levels k).q) atTop atTop)
    (hN : Tendsto (fun k => ((levels k).N : ℝ) / Real.sqrt (levels k).q) atTop atTop)
    (hlog : LogWindow levels) :
    TendstoLocallyUniformlyOn (fun k => (levels k).F) (T.L) atTop {s : ℂ | 1 / 2 < s.re} := by
  obtain ⟨C, τ₀, hτ₀, hC, hf⟩ := lattice_theta_small T
  have ha := normFiber_bound levels hc hq hN
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact
    (isOpen_lt continuous_const Complex.continuous_re)]
  intro K hKU hKc
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨R₀, hR₀⟩ := hKc.isBounded.exists_norm_le
  set R : ℝ := max R₀ 1 with hRdef
  have hR1 : 1 ≤ R := le_max_right _ _
  have hGcont : Continuous (fun s : ℂ => (Complex.Gamma s)⁻¹) := by
    have := Complex.differentiable_one_div_Gamma.continuous
    simpa only [one_div] using this
  obtain ⟨G, hG⟩ := hKc.exists_bound_of_continuousOn hGcont.continuousOn
  set J : ℝ := tailConst R with hJ
  -- the error bound tends to zero
  have h1 : Tendsto (fun k => 2 / Real.sqrt (levels k).q) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp hq)
  have h2 : Tendsto (fun k => scale (levels k).q ^ 3 *
      Real.exp (-(((levels k).N : ℝ) / (4 * scale (levels k).q)))) atTop (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ (hlog 2)
    · exact Filter.Eventually.of_forall (fun k => by
        have := scale_pos (levels k).q_pos
        positivity)
    · filter_upwards [hq.eventually_ge_atTop 1] with k hk
      exact tail_term_le hk (Nat.cast_nonneg _)
  have hlim : Tendsto (fun k => G * (C * (2 / Real.sqrt (levels k).q) / 6 +
      480 * (scale (levels k).q ^ 3 *
        Real.exp (-(((levels k).N : ℝ) / (4 * scale (levels k).q))) * J))) atTop (𝓝 0) := by
    have := (((h1.const_mul C).div_const 6).add ((h2.mul_const J).const_mul 480)).const_mul G
    simpa using this
  have hev1 := hlim.eventually_lt_const hε
  have hev2 : ∀ᶠ k in atTop, 1 ≤ scale (levels k).q := by
    filter_upwards [hq.eventually_ge_atTop ((2 * π) ^ 2)] with k hk
    have hq0 : 0 < (levels k).q := lt_of_lt_of_le (by positivity) hk
    unfold scale
    rw [le_div_iff₀ (by positivity), one_mul]
    exact Real.le_sqrt_of_sq_le hk
  have hev3 : ∀ᶠ k in atTop, scale (levels k).q ≤ ((levels k).N : ℝ) := by
    filter_upwards [hN.eventually_ge_atTop 1, hq.eventually_gt_atTop 0] with k hk hq0
    have hsq : 0 < Real.sqrt (levels k).q := Real.sqrt_pos.2 hq0
    have h3 : Real.sqrt (levels k).q ≤ ((levels k).N : ℝ) := by rwa [one_le_div hsq] at hk
    have h4 : scale (levels k).q ≤ Real.sqrt (levels k).q := by
      unfold scale
      rw [div_le_iff₀ (by positivity)]
      nlinarith [Real.pi_gt_three, Real.sqrt_nonneg (levels k).q]
    linarith
  have hev4 : ∀ᶠ k in atTop, 2 / Real.sqrt (levels k).q ≤ τ₀ :=
    (h1.eventually_lt_const hτ₀).mono (fun k hk => hk.le)
  filter_upwards [hev1, hev2, hev3, hev4] with k hk1 hk2 hk3 hk4
  intro s hs
  have hsre : 0 < s.re := by
    have := hKU hs
    simp only [Set.mem_ofPred_eq] at this
    linarith
  have hsR : s.re ≤ R + 1 := by
    have h1 : s.re ≤ ‖s‖ := Complex.re_le_norm s
    have h2 : ‖s‖ ≤ R₀ := hR₀ s hs
    have h3 : R₀ ≤ R := le_max_left _ _
    linarith
  rw [dist_comm, dist_eq_norm]
  exact lt_of_le_of_lt (norm_F_sub_L_le (levels k) (hc k) hk2 hk3 ha hC hf hk4 hsre hR1 hsR
    (hG s hs)) hk1

end CMStrip

end

end RH
