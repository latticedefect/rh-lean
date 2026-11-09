-- VENDORED from intake/raw/plans_2026-11-08/level_three/band_port/RiemannHypothesis/ArchKernel.lean@6bca1bb1 (whole file; commit 6bca1bb1, the thesis band reduction (sliced port), module ArchKernel): the module laid out at Gate A as Plans.Nov08.Lvl3ArchKernel, minus the
-- declarations frozen in [], namespaces {} applied, node theorems renamed `_vendored`.
-- Generator: scripts/pipeline/vendor.py unit50. Do not edit; regenerate.
import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Calculus.LogDerivUniformlyOn
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.Normed.Module.MultipliableUniformlyOn
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Topology.Order.IntermediateValue
import Vendor.Nov08.Lvl3WeilForm

-- PORT (2026-11-08): the declarations of RiemannHypothesis.ArchKernel that the band theorems use (closure/band_closure.txt),
-- sliced from intake/raw/thesis_rh/lean_rh_final/RiemannHypothesis/ArchKernel.lean by band_port/slice.py.
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace RiemannHypothesis.ArchKernel
open Complex
/-- **Termwise differentiation of the digamma tail series.** The convergent
series `Σ_{n≥0} (1/(n+1) − 1/(w+n))` (the `−γ`-shifted digamma series) has
derivative the trigamma series `Σ_{n≥0} (w+n)⁻²` at any `z` with `Re z > 0`.
Proved by the Weierstrass `M`-test route (`hasSum_deriv_of_summable_norm`,
`differentiableOn_tsum_of_summable_norm` from Mathlib's
`Complex.LocallyUniformLimit`): on a small ball `‖·−z‖ < Re z/2` the terms
`(n+1)⁻¹ − (w+n)⁻¹ = (w−1)/((n+1)(w+n))` are dominated by the summable
`(Re z/2 + ‖z−1‖)/((n+1)(Re z/2 + n)) = O(n⁻²)`, so the sum is holomorphic and
differentiates term by term to `Σ (z+n)⁻²`. -/
theorem hasDerivAt_digamma_tail_series {z : ℂ} (hz : 0 < z.re) :
    HasDerivAt (fun w : ℂ => ∑' n : ℕ, (((n : ℂ) + 1)⁻¹ - (w + n)⁻¹))
      (∑' n : ℕ, ((z + (n : ℂ)) ^ 2)⁻¹) z := by
  set r : ℝ := z.re / 2 with hr
  set U : Set ℂ := Metric.ball z r with hU
  have hUopen : IsOpen U := Metric.isOpen_ball
  have hzU : z ∈ U := Metric.mem_ball_self (by positivity)
  set F : ℕ → ℂ → ℂ := fun n w => ((n : ℂ) + 1)⁻¹ - (w + n)⁻¹ with hF
  set u : ℕ → ℝ := fun n => (r + ‖z - 1‖) / ((n + 1) * (r + n)) with hu
  have hsum : Summable u := by
    have hC : (0 : ℝ) ≤ r + ‖z - 1‖ := by positivity
    have hbase : Summable (fun n : ℕ => ((r + ‖z - 1‖) / min 1 r) * (1 / ((n : ℝ) + 1) ^ 2)) := by
      apply Summable.mul_left
      have h : Summable (fun n : ℕ => 1 / (n : ℝ) ^ 2) :=
        (Real.summable_one_div_nat_pow (p := 2)).mpr (by norm_num)
      have h2 := (summable_nat_add_iff 1).mpr h
      push_cast at h2; exact h2
    refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) hbase
    have hkey : min 1 r * ((n : ℝ) + 1) ≤ r + n := by
      rcases le_total 1 r with h | h
      · rw [min_eq_left h]; nlinarith [Nat.cast_nonneg (α := ℝ) n]
      · rw [min_eq_right h]; nlinarith [Nat.cast_nonneg (α := ℝ) n]
    have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hAB : min 1 r * ((n : ℝ) + 1) ^ 2 ≤ (↑n + 1) * (r + ↑n) := by nlinarith [hkey, hn1]
    calc (r + ‖z - 1‖) / ((↑n + 1) * (r + ↑n))
        ≤ (r + ‖z - 1‖) / (min 1 r * ((n : ℝ) + 1) ^ 2) :=
          div_le_div_of_nonneg_left hC (by positivity) hAB
      _ = (r + ‖z - 1‖) / min 1 r * (1 / ((n : ℝ) + 1) ^ 2) := by rw [mul_one_div, div_div]
  have hbound : ∀ (i : ℕ) (w : ℂ), w ∈ U → ‖F i w‖ ≤ u i := by
    intro i w hw
    rw [hU, Metric.mem_ball, Complex.dist_eq] at hw
    have hwre : r < w.re := by
      have h1 : z.re - w.re ≤ ‖z - w‖ := by
        have := Complex.re_le_norm (z - w); simpa [Complex.sub_re] using this
      rw [← norm_neg, neg_sub] at h1; rw [hr]; linarith
    have hwi_ne : w + (i : ℂ) ≠ 0 := by
      intro h
      have hh : (w + (i : ℂ)).re = 0 := by rw [h]; simp
      simp only [Complex.add_re, Complex.natCast_re] at hh
      have : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg i
      have : (0 : ℝ) < r := by positivity
      linarith
    have hi1_ne : ((i : ℂ) + 1) ≠ 0 := by
      intro h
      have hh : ((i : ℂ) + 1).re = 0 := by rw [h]; simp
      simp only [Complex.add_re, Complex.natCast_re, Complex.one_re] at hh
      have : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg i; linarith
    have hid : F i w = (w - 1) / (((i : ℂ) + 1) * (w + i)) := by rw [hF]; field_simp; ring
    rw [hid, norm_div, norm_mul]
    have hnum : ‖w - 1‖ ≤ r + ‖z - 1‖ := by
      calc ‖w - 1‖ = ‖(w - z) + (z - 1)‖ := by ring_nf
        _ ≤ ‖w - z‖ + ‖z - 1‖ := norm_add_le _ _
        _ ≤ r + ‖z - 1‖ := by linarith
    have hden1 : ‖((i : ℂ) + 1)‖ = (i : ℝ) + 1 := by
      rw [show ((i : ℂ) + 1) = ((((i : ℝ) + 1 : ℝ)) : ℂ) by push_cast; ring, Complex.norm_real,
        Real.norm_of_nonneg (by positivity)]
    have hden2 : r + (i : ℝ) ≤ ‖w + (i : ℂ)‖ := by
      have := Complex.re_le_norm (w + (i : ℂ))
      simp only [Complex.add_re, Complex.natCast_re] at this; linarith
    rw [hden1, hu]; dsimp only; gcongr
  have hdiff : ∀ i : ℕ, DifferentiableOn ℂ (F i) U := by
    intro i
    apply DifferentiableOn.sub (differentiableOn_const _)
    apply DifferentiableOn.inv
    · exact (differentiableOn_id.add (differentiableOn_const _))
    · intro w hw
      rw [hU, Metric.mem_ball, Complex.dist_eq] at hw
      have hwre : r < w.re := by
        have h1 : z.re - w.re ≤ ‖z - w‖ := by
          have := Complex.re_le_norm (z - w); simpa [Complex.sub_re] using this
        rw [← norm_neg, neg_sub] at h1; rw [hr]; linarith
      intro h
      have hh : (w + (i : ℂ)).re = 0 := by rw [h]; simp
      simp only [Complex.add_re, Complex.natCast_re] at hh
      have h0 : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg i
      have : (0 : ℝ) < r := by positivity
      linarith
  have hterm : ∀ i : ℕ, deriv (F i) z = ((z + (i : ℂ)) ^ 2)⁻¹ := by
    intro i
    have hzi_ne : z + (i : ℂ) ≠ 0 := by
      intro h
      have hh : (z + (i : ℂ)).re = 0 := by rw [h]; simp
      simp only [Complex.add_re, Complex.natCast_re] at hh
      have : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg i; linarith
    have hlin : HasDerivAt (fun w : ℂ => w + (i : ℂ)) 1 z := (hasDerivAt_id z).add_const (i : ℂ)
    have h1 : HasDerivAt (fun w : ℂ => (w + (i : ℂ))⁻¹) (-1 / (z + i) ^ 2) z := hlin.inv hzi_ne
    have h2 := (hasDerivAt_const z (((i : ℂ) + 1)⁻¹)).sub h1
    have h3 : HasDerivAt (F i) (((z + (i : ℂ)) ^ 2)⁻¹) z := by
      rw [hF]; exact h2.congr_deriv (by ring)  -- PORT: `convert … using 1` leaves instance goals at the pin
    exact h3.deriv
  have hHasSum := hasSum_deriv_of_summable_norm hsum hdiff hUopen hbound hzU
  simp only [hterm] at hHasSum
  have hDiffSum : DifferentiableOn ℂ (fun w => ∑' n : ℕ, F n w) U :=
    differentiableOn_tsum_of_summable_norm hsum hdiff hUopen hbound
  have hDiffAt : DifferentiableAt ℂ (fun w => ∑' n : ℕ, F n w) z :=
    hDiffSum.differentiableAt (hUopen.mem_nhds hzU)
  have hderiv_eq : deriv (fun w => ∑' n : ℕ, F n w) z = ∑' n : ℕ, ((z + (n : ℂ)) ^ 2)⁻¹ :=
    hHasSum.tsum_eq.symm
  have hfin := hDiffAt.hasDerivAt
  rw [hderiv_eq] at hfin
  exact hfin
/-- Step 1: the Weierstrass factor at the archimedean place —
`(1 + w/(n+1))·e^{−w/(n+1)}`, the `n`-th local factor of `1/Γ`. -/
noncomputable def weierstrassFactor (n : ℕ) (w : ℂ) : ℂ :=
  (1 + w / ((n : ℂ) + 1)) * Complex.exp (-w / ((n : ℂ) + 1))
/-- Step 2: pointwise multipliability of the factors. -/
lemma multipliable_weierstrassFactor (w : ℂ) :
    Multipliable fun n : ℕ => weierstrassFactor n w := by
  have hsum : Summable (fun n : ℕ => weierstrassFactor n w - 1) := by
    -- eventually ‖w/(n+1)‖ ≤ 1; compare with 3‖w‖²/(n+1)² there
    have hbase : Summable (fun n : ℕ => 3 * ‖w‖ ^ 2 * (1 / ((n : ℝ) + 1) ^ 2)) := by
      apply Summable.mul_left
      have h : Summable (fun n : ℕ => 1 / (n : ℝ) ^ 2) :=
        (Real.summable_one_div_nat_pow (p := 2)).mpr (by norm_num)
      have h2 := (summable_nat_add_iff 1).mpr h
      push_cast at h2; exact h2
    refine hbase.of_norm_bounded_eventually ?_
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [Filter.eventually_ge_atTop ⌈‖w‖⌉₊] with n hn
    have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hwn : ‖w‖ ≤ (n : ℝ) + 1 := by
      calc ‖w‖ ≤ (⌈‖w‖⌉₊ : ℝ) := Nat.le_ceil _
        _ ≤ (n : ℝ) := by exact_mod_cast hn
        _ ≤ (n : ℝ) + 1 := by linarith
    set u : ℂ := w / ((n : ℂ) + 1) with hu
    have hnc : ((n : ℂ) + 1) = (((n : ℝ) + 1 : ℝ) : ℂ) := by push_cast; ring
    have hnu : ‖u‖ = ‖w‖ / ((n : ℝ) + 1) := by
      rw [hu, hnc, norm_div, Complex.norm_real, Real.norm_of_nonneg hn1.le]
    have hu1 : ‖u‖ ≤ 1 := by
      rw [hnu, div_le_one hn1]; exact hwn
    have hfac : weierstrassFactor n w - 1
        = (Complex.exp (-u) - 1 - (-u)) + u * (Complex.exp (-u) - 1) := by
      rw [weierstrassFactor, hu]; ring
    have h1 : ‖Complex.exp (-u) - 1 - (-u)‖ ≤ ‖(-u)‖ ^ 2 :=
      Complex.norm_exp_sub_one_sub_id_le (by simpa using hu1)
    have h2 : ‖Complex.exp (-u) - 1‖ ≤ 2 * ‖(-u)‖ :=
      Complex.norm_exp_sub_one_le (by simpa using hu1)
    have hb : ‖weierstrassFactor n w - 1‖ ≤ 3 * ‖u‖ ^ 2 := by
      rw [hfac]
      calc ‖(Complex.exp (-u) - 1 - (-u)) + u * (Complex.exp (-u) - 1)‖
          ≤ ‖Complex.exp (-u) - 1 - (-u)‖ + ‖u‖ * ‖Complex.exp (-u) - 1‖ := by
            rw [← norm_mul]; exact norm_add_le _ _
        _ ≤ ‖u‖ ^ 2 + ‖u‖ * (2 * ‖u‖) := by
            gcongr
            · simpa using h1
            · simpa using h2
        _ = 3 * ‖u‖ ^ 2 := by ring
    calc ‖weierstrassFactor n w - 1‖ ≤ 3 * ‖u‖ ^ 2 := hb
      _ = 3 * (‖w‖ / ((n : ℝ) + 1)) ^ 2 := by rw [hnu]
      _ = 3 * ‖w‖ ^ 2 * (1 / ((n : ℝ) + 1) ^ 2) := by field_simp
  have := Complex.multipliable_one_add_of_summable hsum
  refine this.congr fun n => by ring
/-- Step 3: the finite identity — `1/GammaSeq` IS the partial product
(`1/GammaSeq_n = w·e^{w(H_n − log n)}·∏_{k<n} factor_k`). -/
lemma one_div_GammaSeq_eq (w : ℂ) (n : ℕ) (hn : 0 < n) :
    (Complex.GammaSeq w n)⁻¹ =
      w * Complex.exp (w * (((harmonic n : ℝ) : ℂ) - (Real.log n : ℂ))) *
        ∏ k ∈ Finset.range n, weierstrassFactor k w := by
  have hn0 : ((n : ℂ)) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hkne : ∀ k : ℕ, ((k : ℂ) + 1) ≠ 0 := by
    intro k h
    have h0 := congrArg Complex.re h
    simp only [Complex.add_re, Complex.natCast_re, Complex.one_re,
      Complex.zero_re] at h0
    have : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    linarith
  have hF : ((n.factorial : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  set P : ℂ := ∏ k ∈ Finset.range n, (1 + w / ((k : ℂ) + 1)) with hP
  set Hc : ℂ := ((harmonic n : ℝ) : ℂ) with hHc
  set Lc : ℂ := ((Real.log n : ℝ) : ℂ) with hLc
  -- the harmonic number as the finite sum of inverses, over ℂ
  have hharmgen : ∀ m : ℕ, ((harmonic m : ℝ) : ℂ)
      = ∑ k ∈ Finset.range m, ((k : ℂ) + 1)⁻¹ := by
    intro m
    induction m with
    | zero => simp [harmonic]
    | succ m ih =>
        rw [harmonic_succ, Finset.sum_range_succ, ← ih]
        push_cast
        ring
  have hharm : Hc = ∑ k ∈ Finset.range n, ((k : ℂ) + 1)⁻¹ := by
    rw [hHc]
    exact hharmgen n
  -- the factor product splits as P · exp(−w·H_n)
  have hsplit : ∏ k ∈ Finset.range n, weierstrassFactor k w
      = P * Complex.exp (-(w * Hc)) := by
    have hterm : ∀ k : ℕ, weierstrassFactor k w
        = (1 + w / ((k : ℂ) + 1)) * Complex.exp (-(w * ((k : ℂ) + 1)⁻¹)) := by
      intro k
      rw [weierstrassFactor]
      congr 2
      rw [div_eq_mul_inv]
      ring
    rw [Finset.prod_congr rfl fun k _ => hterm k, Finset.prod_mul_distrib,
      ← Complex.exp_sum, hP]
    congr 1
    congr 1
    rw [hharm, Finset.mul_sum, Finset.sum_neg_distrib]
  -- peel j = 0 from the GammaSeq denominator
  have hpeel : ∏ j ∈ Finset.range (n + 1), (w + (j : ℂ))
      = (∏ k ∈ Finset.range n, (w + ((k : ℂ) + 1))) * w := by
    rw [Finset.prod_range_succ']
    congr 1
    · refine Finset.prod_congr rfl fun k _ => ?_
      push_cast
      ring
    · simp
  -- the factorial as the product of (k+1)
  have hfact : ((n.factorial : ℕ) : ℂ) = ∏ k ∈ Finset.range n, ((k : ℂ) + 1) := by
    rw [← Finset.prod_range_add_one_eq_factorial]
    push_cast
    rfl
  -- regroup: ∏(w + (k+1)) = P · n!
  have hfacprod : ∏ k ∈ Finset.range n, (w + ((k : ℂ) + 1))
      = P * ((n.factorial : ℕ) : ℂ) := by
    rw [hP, hfact, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k _ => ?_
    field_simp
    ring
  -- the power as an exponential
  have hcpow : (n : ℂ) ^ w = Complex.exp (Lc * w) := by
    rw [Complex.cpow_def_of_ne_zero hn0]
    congr 1
    rw [hLc, Complex.ofReal_log (by positivity : (0 : ℝ) ≤ (n : ℝ))]
    norm_num
  -- assemble
  rw [Complex.GammaSeq, inv_div, hsplit, hpeel, hfacprod, hcpow]
  have hexp : Complex.exp (w * (Hc - Lc)) * Complex.exp (-(w * Hc))
      = Complex.exp (-(Lc * w)) := by
    rw [← Complex.exp_add]
    congr 1
    ring
  rw [show w * Complex.exp (w * (Hc - Lc)) * (P * Complex.exp (-(w * Hc)))
      = w * P * (Complex.exp (w * (Hc - Lc)) * Complex.exp (-(w * Hc))) from by ring,
    hexp, Complex.exp_neg]
  field_simp [Complex.exp_ne_zero]
/-- Step 4: the Weierstrass product for `1/Γ`, POINTWISE on the right
half-plane — limits of step 3 (`GammaSeq_tendsto_Gamma` ×
`tendsto_harmonic_sub_log` × step 2). No uniformity needed. -/
lemma one_div_Gamma_eq_weierstrass {w : ℂ} (hw : 0 < w.re) :
    (Complex.Gamma w)⁻¹ =
      w * Complex.exp (w * (Real.eulerMascheroniConstant : ℂ)) *
        ∏' n : ℕ, weierstrassFactor n w := by
  have hΓne : Complex.Gamma w ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hw
  have h1 : Filter.Tendsto (fun n : ℕ => (Complex.GammaSeq w n)⁻¹)
      Filter.atTop (nhds (Complex.Gamma w)⁻¹) :=
    (Complex.GammaSeq_tendsto_Gamma w).inv₀ hΓne
  have hexp : Filter.Tendsto
      (fun n : ℕ =>
        Complex.exp (w * (((harmonic n : ℝ) : ℂ) - (Real.log n : ℂ))))
      Filter.atTop
      (nhds (Complex.exp (w * (Real.eulerMascheroniConstant : ℂ)))) := by
    have hreal : Filter.Tendsto (fun n : ℕ => (harmonic n : ℝ) - Real.log n)
        Filter.atTop (nhds Real.eulerMascheroniConstant) :=
      Real.tendsto_harmonic_sub_log
    have hcast : Filter.Tendsto
        (fun n : ℕ => (((harmonic n : ℝ) - Real.log n : ℝ) : ℂ))
        Filter.atTop (nhds ((Real.eulerMascheroniConstant : ℝ) : ℂ)) :=
      (Complex.continuous_ofReal.tendsto _).comp hreal
    have hmul : Filter.Tendsto
        (fun n : ℕ => w * (((harmonic n : ℝ) - Real.log n : ℝ) : ℂ))
        Filter.atTop (nhds (w * (Real.eulerMascheroniConstant : ℂ))) :=
      tendsto_const_nhds.mul hcast
    have hcomp := (Complex.continuous_exp.tendsto _).comp hmul
    refine hcomp.congr fun n => ?_
    push_cast
    rfl
  have hprod : Filter.Tendsto
      (fun n : ℕ => ∏ k ∈ Finset.range n, weierstrassFactor k w)
      Filter.atTop (nhds (∏' k : ℕ, weierstrassFactor k w)) :=
    (multipliable_weierstrassFactor w).hasProd.tendsto_prod_nat
  have h2 : Filter.Tendsto
      (fun n : ℕ =>
        w * Complex.exp (w * (((harmonic n : ℝ) : ℂ) - (Real.log n : ℂ)))
          * ∏ k ∈ Finset.range n, weierstrassFactor k w)
      Filter.atTop
      (nhds (w * Complex.exp (w * (Real.eulerMascheroniConstant : ℂ))
        * ∏' k : ℕ, weierstrassFactor k w)) :=
    (tendsto_const_nhds.mul hexp).mul hprod
  have hEE : (fun n : ℕ => (Complex.GammaSeq w n)⁻¹)
      =ᶠ[Filter.atTop]
      (fun n : ℕ =>
        w * Complex.exp (w * (((harmonic n : ℝ) : ℂ) - (Real.log n : ℂ)))
          * ∏ k ∈ Finset.range n, weierstrassFactor k w) := by
    filter_upwards [Filter.eventually_gt_atTop 0] with n hn
    exact one_div_GammaSeq_eq w n hn
  exact tendsto_nhds_unique (h1.congr' hEE) h2
/-- Step 5: locally-uniform multipliability on a ball around any point of
the half-plane (bounded set ⟹ one summable envelope; the eventual `3‖u‖²`
bound; the `eta_logDeriv` pattern via Mathlib's `nat_one_add` M-test).
The engine (step 7) fires at `w` with `s := ball w (w.re/2)`. -/
lemma multipliableLocallyUniformlyOn_weierstrass {w : ℂ} (hw : 0 < w.re) :
    MultipliableLocallyUniformlyOn (fun n z => weierstrassFactor n z)
      (Metric.ball w (w.re / 2)) := by
  set R : ℝ := ‖w‖ + w.re / 2 with hR
  refine MultipliableLocallyUniformlyOn_congr
    (f := fun n (z : ℂ) => 1 + (weierstrassFactor n z - 1))
    (fun n z _ => by ring) ?_
  have hu : Summable (fun n : ℕ => 3 * R ^ 2 * (1 / ((n : ℝ) + 1) ^ 2)) := by
    apply Summable.mul_left
    have h : Summable (fun n : ℕ => 1 / (n : ℝ) ^ 2) :=
      (Real.summable_one_div_nat_pow (p := 2)).mpr (by norm_num)
    have h2 := (summable_nat_add_iff 1).mpr h
    push_cast at h2; exact h2
  refine hu.multipliableLocallyUniformlyOn_nat_one_add Metric.isOpen_ball ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop ⌈R⌉₊] with n hn z hz
    have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hzR : ‖z‖ ≤ R := by
      have h1 : ‖z‖ ≤ ‖z - w‖ + ‖w‖ := by
        simpa using norm_add_le (z - w) w
      have h2 : ‖z - w‖ < w.re / 2 := by
        rw [← dist_eq_norm]; exact Metric.mem_ball.mp hz
      rw [hR]; linarith
    have hwn : ‖z‖ ≤ (n : ℝ) + 1 := by
      calc ‖z‖ ≤ R := hzR
        _ ≤ (⌈R⌉₊ : ℝ) := Nat.le_ceil _
        _ ≤ (n : ℝ) := by exact_mod_cast hn
        _ ≤ (n : ℝ) + 1 := by linarith
    set u : ℂ := z / ((n : ℂ) + 1) with hu
    have hnc : ((n : ℂ) + 1) = (((n : ℝ) + 1 : ℝ) : ℂ) := by push_cast; ring
    have hnu : ‖u‖ = ‖z‖ / ((n : ℝ) + 1) := by
      rw [hu, hnc, norm_div, Complex.norm_real, Real.norm_of_nonneg hn1.le]
    have hu1 : ‖u‖ ≤ 1 := by
      rw [hnu, div_le_one hn1]; exact hwn
    have hfac : weierstrassFactor n z - 1
        = (Complex.exp (-u) - 1 - (-u)) + u * (Complex.exp (-u) - 1) := by
      rw [weierstrassFactor, hu]; ring
    have h1 : ‖Complex.exp (-u) - 1 - (-u)‖ ≤ ‖(-u)‖ ^ 2 :=
      Complex.norm_exp_sub_one_sub_id_le (by simpa using hu1)
    have h2 : ‖Complex.exp (-u) - 1‖ ≤ 2 * ‖(-u)‖ :=
      Complex.norm_exp_sub_one_le (by simpa using hu1)
    have hb : ‖weierstrassFactor n z - 1‖ ≤ 3 * ‖u‖ ^ 2 := by
      rw [hfac]
      calc ‖(Complex.exp (-u) - 1 - (-u)) + u * (Complex.exp (-u) - 1)‖
          ≤ ‖Complex.exp (-u) - 1 - (-u)‖ + ‖u‖ * ‖Complex.exp (-u) - 1‖ := by
            rw [← norm_mul]; exact norm_add_le _ _
        _ ≤ ‖u‖ ^ 2 + ‖u‖ * (2 * ‖u‖) := by
            gcongr
            · simpa using h1
            · simpa using h2
        _ = 3 * ‖u‖ ^ 2 := by ring
    have hRnn : (0 : ℝ) ≤ R := by rw [hR]; positivity
    calc ‖weierstrassFactor n z - 1‖ ≤ 3 * ‖u‖ ^ 2 := hb
      _ = 3 * (‖z‖ / ((n : ℝ) + 1)) ^ 2 := by rw [hnu]
      _ ≤ 3 * (R / ((n : ℝ) + 1)) ^ 2 := by gcongr
      _ = 3 * R ^ 2 * (1 / ((n : ℝ) + 1) ^ 2) := by field_simp
  · intro n
    unfold weierstrassFactor
    fun_prop
/-- Step 6: the factor's log-derivative — `1/(w+n+1) − 1/(n+1)`. -/
lemma logDeriv_weierstrassFactor (n : ℕ) {w : ℂ} (hw : 0 < w.re) :
    logDeriv (weierstrassFactor n) w
      = (w + ((n : ℂ) + 1))⁻¹ - ((n : ℂ) + 1)⁻¹ := by
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hnc : ((n : ℂ) + 1) = (((n : ℝ) + 1 : ℝ) : ℂ) := by push_cast; ring
  have hnne : ((n : ℂ) + 1) ≠ 0 := by
    rw [hnc]
    exact_mod_cast ne_of_gt hn1
  have h1ne : (1 + w / ((n : ℂ) + 1)) ≠ 0 := by
    intro h
    have h0 := congrArg Complex.re h
    rw [hnc] at h0
    simp only [Complex.add_re, Complex.one_re, Complex.div_ofReal_re,
      Complex.zero_re] at h0
    have hpos : 0 < w.re / ((n : ℝ) + 1) := by positivity
    linarith
  have hwne : w + ((n : ℂ) + 1) ≠ 0 := by
    intro h
    have h0 := congrArg Complex.re h
    simp only [Complex.add_re, Complex.natCast_re, Complex.one_re,
      Complex.zero_re] at h0
    have hnn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    linarith
  have hsplit : weierstrassFactor n =
      fun z : ℂ => (1 + z / ((n : ℂ) + 1)) * Complex.exp (-z / ((n : ℂ) + 1)) := rfl
  have hmul := logDeriv_mul (f := fun z : ℂ => 1 + z / ((n : ℂ) + 1))
      (g := fun z : ℂ => Complex.exp (-z / ((n : ℂ) + 1))) w h1ne
      (Complex.exp_ne_zero _) (by fun_prop) (by fun_prop)
  have hlog1 : logDeriv (fun z : ℂ => 1 + z / ((n : ℂ) + 1)) w
      = (w + ((n : ℂ) + 1))⁻¹ := by
    have hd : HasDerivAt (fun z : ℂ => 1 + z / ((n : ℂ) + 1)) (((n : ℂ) + 1)⁻¹) w := by
      simpa [one_div] using (((hasDerivAt_id w).div_const ((n : ℂ) + 1)).const_add 1)
    rw [logDeriv_apply, hd.deriv]
    field_simp
    rw [add_comm ((n : ℂ) + 1) w, div_self hwne]
  have hlog2 : logDeriv (fun z : ℂ => Complex.exp (-z / ((n : ℂ) + 1))) w
      = -((n : ℂ) + 1)⁻¹ := by
    have hlin : HasDerivAt (fun z : ℂ => -z / ((n : ℂ) + 1)) (-((n : ℂ) + 1)⁻¹) w := by
      exact ((hasDerivAt_neg w).div_const ((n : ℂ) + 1)).congr_deriv (by rw [neg_div, one_div])  -- PORT
    have hd := hlin.cexp
    rw [logDeriv_apply, hd.deriv, mul_comm, mul_div_assoc,
      div_self (Complex.exp_ne_zero _), mul_one]
  rw [hsplit, hmul, hlog1, hlog2]
  ring
/-- Step 6b: summability of the factor log-derivatives. -/
lemma summable_logDeriv_weierstrassFactor {w : ℂ} (hw : 0 < w.re) :
    Summable fun n : ℕ => logDeriv (weierstrassFactor n) w := by
  have hcongr : ∀ n : ℕ, logDeriv (weierstrassFactor n) w
      = (w + ((n : ℂ) + 1))⁻¹ - ((n : ℂ) + 1)⁻¹ :=
    fun n => logDeriv_weierstrassFactor n hw
  rw [summable_congr hcongr]
  apply Summable.of_norm
  have hbase : Summable (fun n : ℕ => ‖w‖ * (1 / ((n : ℝ) + 1) ^ 2)) := by
    apply Summable.mul_left
    have h : Summable (fun n : ℕ => 1 / (n : ℝ) ^ 2) :=
      (Real.summable_one_div_nat_pow (p := 2)).mpr (by norm_num)
    have h2 := (summable_nat_add_iff 1).mpr h
    push_cast at h2; exact h2
  refine Summable.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => ?_) hbase
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hnc : ((n : ℂ) + 1) = (((n : ℝ) + 1 : ℝ) : ℂ) := by push_cast; ring
  have hnne : ((n : ℂ) + 1) ≠ 0 := by rw [hnc]; exact_mod_cast ne_of_gt hn1
  have hwne : w + ((n : ℂ) + 1) ≠ 0 := by
    intro h
    have h0 := congrArg Complex.re h
    simp only [Complex.add_re, Complex.natCast_re, Complex.one_re, Complex.zero_re] at h0
    have hnn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    linarith
  have hid : (w + ((n : ℂ) + 1))⁻¹ - ((n : ℂ) + 1)⁻¹
      = -w / ((w + ((n : ℂ) + 1)) * ((n : ℂ) + 1)) := by
    field_simp
    ring
  rw [hid, norm_div, norm_neg, norm_mul]
  have hden1 : ((n : ℝ) + 1) ≤ ‖w + ((n : ℂ) + 1)‖ := by
    have h := Complex.re_le_norm (w + ((n : ℂ) + 1))
    simp only [Complex.add_re, Complex.natCast_re, Complex.one_re] at h
    linarith
  have hden2 : ‖((n : ℂ) + 1)‖ = (n : ℝ) + 1 := by
    rw [hnc, Complex.norm_real, Real.norm_of_nonneg hn1.le]
  calc ‖w‖ / (‖w + ((n : ℂ) + 1)‖ * ‖((n : ℂ) + 1)‖)
      ≤ ‖w‖ / (((n : ℝ) + 1) * ((n : ℝ) + 1)) := by
        apply div_le_div_of_nonneg_left (norm_nonneg w) (by positivity)
        rw [hden2]
        exact mul_le_mul_of_nonneg_right hden1 hn1.le
    _ = ‖w‖ * (1 / ((n : ℝ) + 1) ^ 2) := by field_simp
/-- Step 7: the partial-fraction identity in product-indexed form —
the engine (`logDeriv_tprod_eq_tsum`) fired on steps 4–6b through
`Γ·(w·e^{γw}·P) = 1`. -/
lemma digamma_eq_neg_gamma_sub_inv_add_tsum {w : ℂ} (hw : 0 < w.re) :
    Complex.digamma w = -(Real.eulerMascheroniConstant : ℂ) - w⁻¹
      + ∑' n : ℕ, (((n : ℂ) + 1)⁻¹ - (w + ((n : ℂ) + 1))⁻¹) := by
  classical
  set γc : ℂ := (Real.eulerMascheroniConstant : ℂ) with hγc
  set s : Set ℂ := Metric.ball w (w.re / 2) with hs_def
  have hs : IsOpen s := Metric.isOpen_ball
  have hws : w ∈ s := Metric.mem_ball_self (by positivity)
  have hzre : ∀ z ∈ s, 0 < z.re := by
    intro z hz
    have hd : ‖z - w‖ < w.re / 2 := by
      rw [← dist_eq_norm]; exact Metric.mem_ball.mp hz
    have habs : |z.re - w.re| ≤ ‖z - w‖ := by
      have := Complex.abs_re_le_norm (z - w)
      simpa [Complex.sub_re] using this
    have h2 := abs_lt.mp (lt_of_le_of_lt habs hd)
    linarith [h2.1]
  have hw0 : w ≠ 0 := by
    intro h; rw [h] at hw; simp at hw
  set P : ℂ → ℂ := fun z => ∏' n : ℕ, weierstrassFactor n z with hPdef
  have hΓne : ∀ z ∈ s, Complex.Gamma z ≠ 0 := fun z hz =>
    Complex.Gamma_ne_zero_of_re_pos (hzre z hz)
  have hfne : ∀ (n : ℕ) (z : ℂ), 0 < z.re → weierstrassFactor n z ≠ 0 := by
    intro n z hz
    rw [weierstrassFactor]
    refine mul_ne_zero ?_ (Complex.exp_ne_zero _)
    intro h
    have h0 := congrArg Complex.re h
    have hnc : ((n : ℂ) + 1) = (((n : ℝ) + 1 : ℝ) : ℂ) := by push_cast; ring
    rw [hnc] at h0
    simp only [Complex.add_re, Complex.one_re, Complex.div_ofReal_re,
      Complex.zero_re] at h0
    have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have : 0 < z.re / ((n : ℝ) + 1) := by positivity
    linarith
  have hPval : ∀ z ∈ s, (Complex.Gamma z)⁻¹ = z * Complex.exp (z * γc) * P z :=
    fun z hz => one_div_Gamma_eq_weierstrass (hzre z hz)
  have hPw : P w ≠ 0 := by
    intro h0
    have hv := hPval w hws
    rw [h0, mul_zero] at hv
    exact (inv_ne_zero (Complex.Gamma_ne_zero_of_re_pos hw)) hv
  -- THE ENGINE (the eta_logDeriv assembly, transposed)
  have HG := logDeriv_tprod_eq_tsum (s := s) hs hws
    (f := fun n z => weierstrassFactor n z)
    (fun n => hfne n w hw)
    (fun n => by unfold weierstrassFactor; fun_prop)
    (summable_logDeriv_weierstrassFactor hw)
    (multipliableLocallyUniformlyOn_weierstrass hw)
    hPw
  -- P is differentiable at w (locally uniform limit of finite products)
  have hPdiff : DifferentiableAt ℂ P w := by
    have htend :=
      (multipliableLocallyUniformlyOn_weierstrass hw).hasProdLocallyUniformlyOn
    have htlu := hasProdLocallyUniformlyOn_iff_tendstoLocallyUniformlyOn.mp htend
    have hdiff : DifferentiableOn ℂ P s := by
      refine htlu.differentiableOn ?_ hs
      refine Filter.Eventually.of_forall fun b => ?_
      have hfn : (fun x : ℂ => ∏ i ∈ b, weierstrassFactor i x)
          = ∏ i ∈ b, (fun z : ℂ => weierstrassFactor i z) := by
        funext z
        simp [Finset.prod_apply]
      rw [hfn]
      refine DifferentiableOn.finset_prod fun i _ => ?_
      unfold weierstrassFactor
      fun_prop
    exact (hdiff w hws).differentiableAt (hs.mem_nhds hws)
  -- the eventual identity Γ·(z·e^{γz}·P) = 1 near w
  have hone : (fun z => Complex.Gamma z * (z * Complex.exp (z * γc) * P z))
      =ᶠ[nhds w] (fun _ => (1 : ℂ)) := by
    filter_upwards [hs.mem_nhds hws] with z hz
    rw [← hPval z hz, mul_inv_cancel₀ (hΓne z hz)]
  have hlogone : logDeriv
      (fun z => Complex.Gamma z * (z * Complex.exp (z * γc) * P z)) w = 0 := by
    rw [logDeriv_apply, hone.deriv_eq, hone.eq_of_nhds]
    simp
  -- split by logDeriv_mul
  have hΓdiff : DifferentiableAt ℂ Complex.Gamma w := by
    refine Complex.differentiableAt_Gamma w fun m => ?_
    intro h
    rw [h] at hw
    simp only [Complex.neg_re, Complex.natCast_re] at hw
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have hF1ne : w * Complex.exp (w * γc) ≠ 0 :=
    mul_ne_zero hw0 (Complex.exp_ne_zero _)
  have hF1diff : DifferentiableAt ℂ (fun z : ℂ => z * Complex.exp (z * γc)) w := by
    fun_prop
  have hsplit1 := logDeriv_mul (f := Complex.Gamma)
    (g := fun z => z * Complex.exp (z * γc) * P z) w
    (Complex.Gamma_ne_zero_of_re_pos hw) (mul_ne_zero hF1ne hPw)
    hΓdiff (hF1diff.mul hPdiff)
  have hsplit2 := logDeriv_mul (f := fun z : ℂ => z * Complex.exp (z * γc))
    (g := P) w hF1ne hPw hF1diff hPdiff
  have hsplit3 := logDeriv_mul (f := fun z : ℂ => z)
    (g := fun z : ℂ => Complex.exp (z * γc)) w hw0 (Complex.exp_ne_zero _)
    differentiableAt_id (by fun_prop)
  have hlogexp : logDeriv (fun z : ℂ => Complex.exp (z * γc)) w = γc := by
    have hlin : HasDerivAt (fun z : ℂ => z * γc) γc w := by
      simpa using (hasDerivAt_id w).mul_const γc
    have hd := hlin.cexp
    rw [logDeriv_apply, hd.deriv, mul_comm, mul_div_assoc,
      div_self (Complex.exp_ne_zero _), mul_one]
  have htsum : ∑' n : ℕ, logDeriv (weierstrassFactor n) w
      = ∑' n : ℕ, ((w + ((n : ℂ) + 1))⁻¹ - ((n : ℂ) + 1)⁻¹) :=
    tsum_congr fun n => logDeriv_weierstrassFactor n hw
  -- assemble: ψ + (1/w + γ + Σ) = 0
  have h0 := hlogone
  rw [hsplit1, hsplit2, hsplit3, logDeriv_id'] at h0
  rw [hlogexp] at h0
  have hHG' : logDeriv P w
      = ∑' n : ℕ, ((w + ((n : ℂ) + 1))⁻¹ - ((n : ℂ) + 1)⁻¹) := by
    rw [hPdef]
    rw [show (fun z => ∏' n : ℕ, weierstrassFactor n z)
        = (∏' n : ℕ, weierstrassFactor n ·) from rfl]
    rw [HG]
    exact htsum
  rw [hHG'] at h0
  have hψ : logDeriv Complex.Gamma w = Complex.digamma w := by
    rw [Complex.digamma_def]
  rw [hψ] at h0
  have hflip : ∑' n : ℕ, (((n : ℂ) + 1)⁻¹ - (w + ((n : ℂ) + 1))⁻¹)
      = -∑' n : ℕ, ((w + ((n : ℂ) + 1))⁻¹ - ((n : ℂ) + 1)⁻¹) := by
    rw [← tsum_neg]
    exact tsum_congr fun n => by ring
  rw [hflip]
  have hone_div : (1 : ℂ) / w = w⁻¹ := one_div w
  linear_combination h0 - hone_div
/-- Step 8a: the telescoping constant for the reindex. -/
lemma tsum_telescope_inv :
    ∑' n : ℕ, (((n : ℂ) + 1)⁻¹ - ((n : ℂ) + 2)⁻¹) = 1 := by
  set f : ℕ → ℂ := fun k => ((k : ℂ) + 1)⁻¹ with hf
  have hstep : ∀ n : ℕ, ((n : ℂ) + 1)⁻¹ - ((n : ℂ) + 2)⁻¹ = f n - f (n + 1) := by
    intro n; rw [hf]; push_cast; ring_nf
  have hsum : Summable (fun n : ℕ => ((n : ℂ) + 1)⁻¹ - ((n : ℂ) + 2)⁻¹) := by
    apply Summable.of_norm
    have hbase : Summable (fun n : ℕ => 1 / ((n : ℝ) + 1) ^ 2) := by
      have h : Summable (fun n : ℕ => 1 / (n : ℝ) ^ 2) :=
        (Real.summable_one_div_nat_pow (p := 2)).mpr (by norm_num)
      have h2 := (summable_nat_add_iff 1).mpr h
      push_cast at h2; exact h2
    refine Summable.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => ?_) hbase
    have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hn2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have hcast : ((n : ℂ) + 1)⁻¹ - ((n : ℂ) + 2)⁻¹
        = ((((n : ℝ) + 1)⁻¹ - ((n : ℝ) + 2)⁻¹ : ℝ) : ℂ) := by
      push_cast
      ring
    have hne1 : ((n : ℝ) + 1) ≠ 0 := ne_of_gt hn1
    have hne2 : ((n : ℝ) + 2) ≠ 0 := ne_of_gt hn2
    have hreal : ((n : ℝ) + 1)⁻¹ - ((n : ℝ) + 2)⁻¹
        = (((n : ℝ) + 1) * ((n : ℝ) + 2))⁻¹ := by
      field_simp
      ring
    rw [hcast, Complex.norm_real, hreal,
      Real.norm_of_nonneg (by positivity)]
    rw [one_div, inv_le_inv₀ (by positivity) (by positivity)]
    nlinarith
  have htel : ∀ N : ℕ, ∑ k ∈ Finset.range N, (((k : ℂ) + 1)⁻¹ - ((k : ℂ) + 2)⁻¹)
      = 1 - ((N : ℂ) + 1)⁻¹ := by
    intro N
    have := Finset.sum_range_sub' f N
    rw [Finset.sum_congr rfl (fun k _ => hstep k), this, hf]
    simp
  have hlim : Filter.Tendsto
      (fun N : ℕ => ∑ k ∈ Finset.range N, (((k : ℂ) + 1)⁻¹ - ((k : ℂ) + 2)⁻¹))
      Filter.atTop (nhds 1) := by
    simp only [htel]
    have h0 : Filter.Tendsto (fun N : ℕ => ((N : ℂ) + 1)⁻¹) Filter.atTop (nhds 0) := by
      have hreal : Filter.Tendsto (fun N : ℕ => 1 / ((N : ℝ) + 1))
          Filter.atTop (nhds 0) := tendsto_one_div_add_atTop_nhds_zero_nat
      have hcast : Filter.Tendsto (fun N : ℕ => (((1 / ((N : ℝ) + 1) : ℝ)) : ℂ))
          Filter.atTop (nhds ((0 : ℝ) : ℂ)) :=
        (Complex.continuous_ofReal.tendsto _).comp hreal
      refine hcast.congr fun N => ?_
      push_cast
      rw [one_div]
    simpa using tendsto_const_nhds.sub h0
  exact tendsto_nhds_unique (hsum.hasSum.tendsto_sum_nat) hlim
/-- **Euler's series for the digamma function** (classical): for `Re w > 0`,
`ψ(w) = −γ + Σ_{n≥0} (1/(n+1) − 1/(w+n))`.

STATUS: proved (see below); the module's last gap (weierstrassFactor_sub_one_bound) closed 2026-07-05. It is a standard
classical identity, but its Lean derivation requires the *locally uniform*
Euler limit `GammaSeq → Γ` on `{Re > 0}` (to transfer `deriv` through the
limit and identify `logDeriv Γ = ψ` with `lim (log n − Σ_{k≤n} 1/(w+k))`).
Mathlib's snapshot has only the *pointwise* `Complex.GammaSeq_tendsto_Gamma`
(Analysis/SpecialFunctions/Gamma/Beta.lean); no locally-uniform upgrade,
uniform-in-parameter dominated convergence, or Vitali–Porter/Montel theorem
for holomorphic sequences is available upstream, and the vendored packing
corpus contains no `GammaSeq`/`digamma` content (raw grep, 2026-07-03).
Everything downstream of this identity — `hasDerivAt_digamma` and the arch
kernel's monotonicity/uniqueness — is proved outright; the entire open
mathematics of this module is concentrated in this single classical formula. -/
theorem digamma_eq_neg_gamma_add_tail_series {w : ℂ} (hw : 0 < w.re) :
    Complex.digamma w = (-(Real.eulerMascheroniConstant : ℂ))
      + ∑' n : ℕ, (((n : ℂ) + 1)⁻¹ - (w + n)⁻¹) := by
  have h7 := digamma_eq_neg_gamma_sub_inv_add_tsum hw
  -- summabilities: T1 (the socket-7 tail), the telescope, T2 (the shifted tail)
  have hT1 : Summable (fun n : ℕ => ((n : ℂ) + 1)⁻¹ - (w + ((n : ℂ) + 1))⁻¹) := by
    have hneg := (summable_logDeriv_weierstrassFactor hw).neg
    refine hneg.congr fun n => ?_
    rw [logDeriv_weierstrassFactor n hw]
    ring
  have htel : Summable (fun n : ℕ => ((n : ℂ) + 1)⁻¹ - ((n : ℂ) + 2)⁻¹) := by
    apply Summable.of_norm
    have hbase : Summable (fun n : ℕ => 1 / ((n : ℝ) + 1) ^ 2) := by
      have h : Summable (fun n : ℕ => 1 / (n : ℝ) ^ 2) :=
        (Real.summable_one_div_nat_pow (p := 2)).mpr (by norm_num)
      have h2 := (summable_nat_add_iff 1).mpr h
      push_cast at h2; exact h2
    refine Summable.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => ?_) hbase
    have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hn2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have hcast : ((n : ℂ) + 1)⁻¹ - ((n : ℂ) + 2)⁻¹
        = ((((n : ℝ) + 1)⁻¹ - ((n : ℝ) + 2)⁻¹ : ℝ) : ℂ) := by
      push_cast
      ring
    have hne1 : ((n : ℝ) + 1) ≠ 0 := ne_of_gt hn1
    have hne2 : ((n : ℝ) + 2) ≠ 0 := ne_of_gt hn2
    have hreal : ((n : ℝ) + 1)⁻¹ - ((n : ℝ) + 2)⁻¹
        = (((n : ℝ) + 1) * ((n : ℝ) + 2))⁻¹ := by
      field_simp
      ring
    rw [hcast, Complex.norm_real, hreal,
      Real.norm_of_nonneg (by positivity)]
    rw [one_div, inv_le_inv₀ (by positivity) (by positivity)]
    nlinarith
  have hT2 : Summable (fun n : ℕ => ((n : ℂ) + 2)⁻¹ - (w + ((n : ℂ) + 1))⁻¹) := by
    have hsub := hT1.sub htel
    refine hsub.congr fun n => ?_
    ring
  have hTarget : Summable (fun n : ℕ => ((n : ℂ) + 1)⁻¹ - (w + n)⁻¹) := by
    rw [← summable_nat_add_iff 1]
    refine hT2.congr fun n => ?_
    push_cast
    ring
  -- the target sum splits at n = 0 into (1 − w⁻¹) + T2
  have hsplit : ∑' n : ℕ, (((n : ℂ) + 1)⁻¹ - (w + n)⁻¹)
      = (1 - w⁻¹) + ∑' n : ℕ, (((n : ℂ) + 2)⁻¹ - (w + ((n : ℂ) + 1))⁻¹) := by
    rw [Summable.tsum_eq_zero_add hTarget]
    congr 1
    · norm_num
    · refine tsum_congr fun n => ?_
      push_cast
      ring
  -- T1 = telescope + T2 = 1 + T2
  have hcombine : (∑' n : ℕ, (((n : ℂ) + 1)⁻¹ - ((n : ℂ) + 2)⁻¹))
      + ∑' n : ℕ, (((n : ℂ) + 2)⁻¹ - (w + ((n : ℂ) + 1))⁻¹)
      = ∑' n : ℕ, (((n : ℂ) + 1)⁻¹ - (w + ((n : ℂ) + 1))⁻¹) := by
    rw [← Summable.tsum_add htel hT2]
    exact tsum_congr fun n => by ring
  have hT1split : ∑' n : ℕ, (((n : ℂ) + 1)⁻¹ - (w + ((n : ℂ) + 1))⁻¹)
      = 1 + ∑' n : ℕ, (((n : ℂ) + 2)⁻¹ - (w + ((n : ℂ) + 1))⁻¹) := by
    rw [← hcombine, tsum_telescope_inv]
  rw [h7, hT1split, hsplit]
  ring
/-- **The digamma derivative is the trigamma series** (campaign #64's named
lemma; absent from Mathlib by the max-depth sweep, 2026-07-03): for
`Re z > 0`, `ψ′(z) = Σ_{n≥0} (z+n)⁻²`. -/
theorem hasDerivAt_digamma {z : ℂ} (hz : 0 < z.re) :
    HasDerivAt Complex.digamma (∑' n : ℕ, ((z + (n : ℂ)) ^ 2)⁻¹) z := by
  have hconst := (hasDerivAt_digamma_tail_series hz).const_add (-(Real.eulerMascheroniConstant : ℂ))
  refine hconst.congr_of_eventuallyEq ?_
  have hopen : IsOpen {w : ℂ | 0 < w.re} := isOpen_lt continuous_const Complex.continuous_re
  filter_upwards [hopen.mem_nhds hz] with w hw
  exact digamma_eq_neg_gamma_add_tail_series hw
/-- Each trigamma term has strictly negative imaginary part at positive
height in the right half-plane: `Im (z+n)⁻² < 0` when `Re z > 0`,
`Im z > 0` (direct: `Im (z+n)² = 2·Re(z+n)·Im(z+n) > 0`, and inversion
flips the sign). -/
theorem im_inv_sq_neg {z : ℂ} (hre : 0 < z.re) (him : 0 < z.im) (n : ℕ) :
    (((z + (n : ℂ)) ^ 2)⁻¹).im < 0 := by
  rw [Complex.inv_im]
  apply div_neg_of_neg_of_pos
  · rw [pow_two, Complex.mul_im]
    have h1 : 0 < (z + (n : ℂ)).re := by simp; linarith
    have h2 : 0 < (z + (n : ℂ)).im := by simp [him]
    nlinarith
  · apply Complex.normSq_pos.mpr
    apply pow_ne_zero
    intro h
    have : (z + (n : ℂ)).re = 0 := by rw [h]; simp
    simp at this
    linarith
/-- The arch kernel is continuous (the line `Re z = ¼` avoids every pole
of `ψ`). -/
theorem archKernel_continuous : Continuous archKernel := by
  set U : Set ℂ := {z : ℂ | 0 < z.re} with hU
  have hUopen : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hGammaDiff : DifferentiableOn ℂ Gamma U := by
    intro z hz
    refine (Complex.differentiableAt_Gamma z ?_).differentiableWithinAt
    intro m h
    have heq : z.re = (-(m : ℂ)).re := by rw [h]
    simp only [Complex.neg_re, Complex.natCast_re] at heq
    have hz' : 0 < z.re := hz
    rw [heq] at hz'
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have hderivDiff : DifferentiableOn ℂ (deriv Gamma) U := hGammaDiff.deriv hUopen
  have hderivCont : ContinuousOn (deriv Gamma) U := hderivDiff.continuousOn
  have hGammaCont : ContinuousOn Gamma U := hGammaDiff.continuousOn
  have hGammaNe : ∀ z ∈ U, Gamma z ≠ 0 := fun z hz => Complex.Gamma_ne_zero_of_re_pos hz
  have hdigammaCont : ContinuousOn Complex.digamma U := by
    have hdd : Complex.digamma = deriv Gamma / Gamma := Complex.digamma_def
    rw [hdd]
    exact hderivCont.div hGammaCont hGammaNe
  have hline : Continuous (fun τ : ℝ => (1 / 4 + (τ : ℂ) / 2 * Complex.I)) := by fun_prop
  have hmem : ∀ τ : ℝ, (1 / 4 + (τ : ℂ) / 2 * Complex.I) ∈ U := by
    intro τ
    show 0 < (1 / 4 + (τ : ℂ) / 2 * Complex.I).re
    simp
  have hcomp : Continuous (fun τ : ℝ => Complex.digamma (1 / 4 + (τ : ℂ) / 2 * Complex.I)) :=
    hdigammaCont.comp_continuous hline hmem
  exact (Complex.continuous_re.comp hcomp).sub continuous_const
/-- **The arch kernel climbs**: `k` is strictly increasing on `[0, ∞)` —
`d/dτ Re ψ(¼ + iτ/2) = −(1/2)·Im ψ′(¼ + iτ/2) > 0` for `τ > 0`, by the
trigamma series' termwise negative imaginary part. -/
theorem archKernel_strictMonoOn : StrictMonoOn archKernel (Set.Ici 0) := by
  apply strictMonoOn_of_deriv_pos (convex_Ici 0) archKernel_continuous.continuousOn
  intro τ hτ
  rw [interior_Ici] at hτ
  have hτ0 : 0 < τ := hτ
  set z : ℂ := 1 / 4 + (τ : ℂ) / 2 * I with hz
  have hzre : (0 : ℝ) < z.re := by rw [hz]; simp
  have hzim : (0 : ℝ) < z.im := by rw [hz]; simp; positivity
  set S : ℂ := ∑' n : ℕ, ((z + (n : ℂ)) ^ 2)⁻¹ with hS
  -- `d/dτ Re ψ(¼ + iτ/2) = Re(ψ′(z)·i/2) = −(Im S)/2` by the chain rule.
  have hofReal : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 τ := Complex.ofRealCLM.hasDerivAt
  have hg : HasDerivAt (fun t : ℝ => 1 / 4 + (t : ℂ) / 2 * I) (I / 2) τ := by
    have := ((hofReal.div_const 2).mul_const I).const_add (1 / 4 : ℂ)
    exact this.congr_deriv (by ring)  -- PORT
  have hd : HasDerivAt Complex.digamma S z := hasDerivAt_digamma hzre
  have hcomp : HasDerivAt (fun t : ℝ => Complex.digamma (1 / 4 + (t : ℂ) / 2 * I)) ((I / 2) • S) τ :=
    hd.scomp τ hg
  have hre : HasDerivAt (fun t : ℝ => (Complex.digamma (1 / 4 + (t : ℂ) / 2 * I)).re)
      (Complex.reCLM ((I / 2) • S)) τ :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt τ hcomp
  have hk : HasDerivAt archKernel (-(S.im) / 2) τ := by
    have h := hre.sub_const (Real.log Real.pi)
    refine h.congr_deriv ?_  -- PORT
    rw [Complex.reCLM_apply, smul_eq_mul, show (I / 2 * S) = (S * I) / 2 by ring,
      Complex.div_ofNat_re, Complex.mul_I_re]
  rw [hk.deriv]
  -- The trigamma series is summable (`O(n⁻²)`) and every term has `Im < 0`, so `Im S < 0`.
  have hSsum : Summable (fun n : ℕ => ((z + (n : ℂ)) ^ 2)⁻¹) := by
    apply Summable.of_norm
    have hbase : Summable (fun n : ℕ => (16 : ℝ) / ((n : ℝ) + 1) ^ 2) := by
      have h : Summable (fun n : ℕ => 1 / (n : ℝ) ^ 2) :=
        (Real.summable_one_div_nat_pow (p := 2)).mpr (by norm_num)
      have h2 := (summable_nat_add_iff 1).mpr h
      push_cast at h2
      simpa [div_eq_mul_inv] using h2.mul_left (16 : ℝ)
    refine Summable.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => ?_) hbase
    have hznn : z.re + (n : ℝ) ≤ ‖z + (n : ℂ)‖ := by
      have := Complex.re_le_norm (z + (n : ℂ))
      simp only [Complex.add_re, Complex.natCast_re] at this; linarith
    have hzre4 : z.re = 1 / 4 := by rw [hz]; simp
    rw [hzre4] at hznn
    have h1 : ((n : ℝ) + 1) / 4 ≤ ‖z + (n : ℂ)‖ := by
      have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n; linarith
    have h2 : (((n : ℝ) + 1) / 4) ^ 2 ≤ ‖z + (n : ℂ)‖ ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
    rw [norm_inv, norm_pow]
    calc (‖z + (n : ℂ)‖ ^ 2)⁻¹ ≤ ((((n : ℝ) + 1) / 4) ^ 2)⁻¹ := inv_anti₀ (by positivity) h2
      _ = 16 / ((n : ℝ) + 1) ^ 2 := by rw [div_pow, inv_div]; norm_num
  have hSim : S.im < 0 := by
    rw [hS, Complex.im_tsum hSsum]
    have hneg : ∀ n : ℕ, (((z + (n : ℂ)) ^ 2)⁻¹).im < 0 := fun n => im_inv_sq_neg hzre hzim n
    have hsum_im : Summable (fun n : ℕ => (((z + (n : ℂ)) ^ 2)⁻¹).im) :=
      (Complex.hasSum_im hSsum.hasSum).summable
    have hpos : 0 < ∑' n : ℕ, (-(((z + (n : ℂ)) ^ 2)⁻¹).im) :=
      hsum_im.neg.tsum_pos (fun n => by linarith [hneg n]) 0 (by linarith [hneg 0])
    rw [tsum_neg] at hpos; linarith
  linarith
end RiemannHypothesis.ArchKernel
