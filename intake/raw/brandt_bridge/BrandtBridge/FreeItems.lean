import Mathlib
import BrandtBridge.DualConductor
import BrandtBridge.WeilParity

/-!
# Free items of the RH Bridge (2026-10-24)

Port of `openai-math/lean/OAI/Bridge/FreeItems.lean` to the Mathlib-only tree (2026-10-25).
OpenAI's `StripLevel η` is the clean `StripLevel T` (`T : StripTarget`).

1. `logDeriv_F_conductor`: the η level's evolution `F` has logarithmic derivative `−log((q/N₀)/4π²) − ψ(2−s) − ψ(s)
   − (log-derivative of the dual tail factor)`: the conductor term of the η level's own explicit formula.
2. (OpenAI's item 2, the `θ`-budget `TailTheta`, is not ported; see below.)
3. `archIntegrable_of_isTest`: the archimedean integrand of a test function is integrable.

**Ported with it, because OpenAI's proof of `archWeight_abs_le` reaches outside Mathlib:**
* `BrandtBridge.DigammaSeries.*`: the series `ψ(z) + γ = Σ (1/(m+1) − 1/(z+m))` on `Re z > 0`
  (`hasSum_digamma_of_re_pos`) and its helper lemmas, copied verbatim from
  `PrimeNumberTheoremAnd/Mathlib/Analysis/SpecialFunctions/Gamma/DigammaSeries.lean` (© 2026 Robby Sneiderman,
  Apache 2.0; a dependency of OpenAI's tree, not of Mathlib), only the part up to `hasSum_digamma_of_re_pos`.
* `BrandtBridge.Ostmann.{densityDigammaTerm, density_digamma_hasSum, density_digamma_tail_bound,
  sharp_digamma_strip}`: copied verbatim from `openai-math/lean/OAI/NumberTheory/Ostmann/ZeroDensity/
  {DigammaTailEstimate,SharpDigammaStrip}.lean` (OpenAI's import chain of those files runs through
  `LogarithmicGammaBound`/`CharacterGammaRealBound`, which the three lemmas do not use).

**Not ported (OpenAI-side):** `tailTheta_holds`, `tailTheta_of_firstTail`, `exists_sourceExclusions_tailTheta`
(item 2). They are statements about OpenAI's `EulerClauseTheta.TailTheta`, `FirstTail`, `SourceExclusions` and the
prime ideals of `ActualEisensteinCubic.O`, i.e. `OAI.NumberTheory.*` and `OAI.Bridge.EulerClauseTheta`, which have no
counterpart in the clean tree.
-/

/-! ## The digamma series on `Re z > 0` (verbatim from PrimeNumberTheoremAnd, Robby Sneiderman) -/

namespace BrandtBridge.DigammaSeries

open Filter Topology Finset Nat Complex


/-! ## Elementary helper lemmas -/

/-- The norm of `(n : ℂ) + 1` is `n + 1`. -/
lemma norm_natCast_add_one (n : ℕ) : ‖((n : ℂ) + 1)‖ = (n : ℝ) + 1 := by
  rw [show ((n : ℂ) + 1) = ((n + 1 : ℕ) : ℂ) by push_cast; ring, norm_natCast]
  push_cast
  ring

/-- The partial sums of the series `∑ 1 / (m + 1)` are the harmonic numbers. -/
lemma sum_inv_natCast_add_one (n : ℕ) :
    ∑ m ∈ Finset.range n, ((m : ℂ) + 1)⁻¹ = ((harmonic n : ℚ) : ℂ) := by
  rw [harmonic]
  push_cast
  rfl

/-- The partial sums of the series `∑ 1 / (m + 1)` are the harmonic numbers, real version. -/
lemma sum_inv_natCast_add_one_real (n : ℕ) :
    ∑ m ∈ Finset.range n, ((m : ℝ) + 1)⁻¹ = ((harmonic n : ℚ) : ℝ) := by
  rw [harmonic]
  push_cast
  rfl

/-- The summand of the digamma series, in closed form. -/
lemma inv_add_one_sub_inv_eq {z : ℂ} {m : ℕ} (hzm : z + m ≠ 0) :
    ((m : ℂ) + 1)⁻¹ - (z + m)⁻¹ = (z - 1) * (((m : ℂ) + 1) * (z + m))⁻¹ := by
  have hm : ((m : ℂ) + 1) ≠ 0 := Nat.cast_add_one_ne_zero m
  field_simp
  ring

/-- The Weierstrass bound for the digamma series summand on a bounded substrip of the
right half-plane. -/
lemma norm_inv_add_one_sub_inv_le {a R : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) {z : ℂ}
    (hza : a ≤ z.re) (hzR : ‖z‖ ≤ R) (m : ℕ) :
    ‖((m : ℂ) + 1)⁻¹ - (z + m)⁻¹‖ ≤ (R + 1) / (a * ((m : ℝ) + 1) ^ 2) := by
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hR0 : (0 : ℝ) ≤ R := le_trans (norm_nonneg z) hzR
  have hrepos : 0 < (z + m).re := by
    rw [add_re, natCast_re]
    linarith
  have hzm : z + m ≠ 0 := fun h => by simp [h] at hrepos
  have hnorm_zm : a * ((m : ℝ) + 1) ≤ ‖z + m‖ := by
    have h1 : (z + m).re ≤ ‖z + m‖ := re_le_norm _
    rw [add_re, natCast_re] at h1
    nlinarith
  have hz1 : ‖z - 1‖ ≤ R + 1 := le_trans (norm_sub_le z 1) (by rw [norm_one]; linarith)
  rw [inv_add_one_sub_inv_eq hzm, norm_mul, norm_inv, norm_mul, norm_natCast_add_one,
    ← div_eq_mul_inv]
  calc ‖z - 1‖ / (((m : ℝ) + 1) * ‖z + m‖)
      ≤ (R + 1) / (((m : ℝ) + 1) * (a * ((m : ℝ) + 1))) := by
        gcongr
    _ = (R + 1) / (a * ((m : ℝ) + 1) ^ 2) := by ring_nf

/-- The linear-decay bound for the digamma series summand on a right half-plane, used for
the head of the series in the growth estimate. -/
lemma norm_inv_add_one_sub_inv_le' {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) {z : ℂ}
    (hza : a ≤ z.re) (m : ℕ) :
    ‖((m : ℂ) + 1)⁻¹ - (z + m)⁻¹‖ ≤ 2 / (a * ((m : ℝ) + 1)) := by
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hnorm_zm : a * ((m : ℝ) + 1) ≤ ‖z + m‖ := by
    have h1 : (z + m).re ≤ ‖z + m‖ := re_le_norm _
    rw [add_re, natCast_re] at h1
    nlinarith
  have hinv : ((m : ℝ) + 1)⁻¹ ≤ (a * ((m : ℝ) + 1))⁻¹ := by
    rw [← one_div, ← one_div]
    exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
  have hinv2 : ‖z + m‖⁻¹ ≤ (a * ((m : ℝ) + 1))⁻¹ := by
    rw [← one_div, ← one_div]
    exact one_div_le_one_div_of_le (by positivity) hnorm_zm
  calc ‖((m : ℂ) + 1)⁻¹ - (z + m)⁻¹‖
      ≤ ‖((m : ℂ) + 1)⁻¹‖ + ‖(z + m)⁻¹‖ := norm_sub_le _ _
    _ = ((m : ℝ) + 1)⁻¹ + ‖z + m‖⁻¹ := by
        rw [norm_inv, norm_inv, norm_natCast_add_one]
    _ ≤ 2 / (a * ((m : ℝ) + 1)) := by
        rw [div_eq_mul_inv]
        linarith

/-- Summability of the comparison series `∑ 1 / (m + 1) ^ 2`. -/
lemma summable_one_div_natCast_add_one_sq :
    Summable (fun m : ℕ => 1 / ((m : ℝ) + 1) ^ 2) := by
  have h := Real.summable_one_div_nat_pow.mpr (one_lt_two : (1 : ℕ) < 2)
  exact ((summable_nat_add_iff 1).mpr h).congr fun n => by push_cast; ring

/-- A summable telescoping series whose terms tend to zero sums to its first term. -/
lemma hasSum_sub_succ_of_tendsto_zero {E : Type*} [AddCommGroup E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [T2Space E] {a : ℕ → E} (h0 : Tendsto a atTop (𝓝 0))
    (hs : Summable fun n => a n - a (n + 1)) :
    HasSum (fun n => a n - a (n + 1)) (a 0) := by
  have h1 : Tendsto (fun n => ∑ i ∈ Finset.range n, (a i - a (i + 1))) atTop (𝓝 (a 0)) := by
    have he : ∀ n, ∑ i ∈ Finset.range n, (a i - a (i + 1)) = a 0 - a n :=
      fun n => Finset.sum_range_sub' a n
    simp only [he]
    simpa using tendsto_const_nhds.sub h0
  have h2 := hs.hasSum
  rwa [tendsto_nhds_unique h2.tendsto_sum_nat h1] at h2

/-- The tail of the series `∑ 1 / (m + 1) ^ 2` past `N` is at most `1 / N`. -/
lemma tsum_one_div_natCast_add_add_one_sq_le {N : ℕ} (hN : 1 ≤ N) :
    ∑' i : ℕ, 1 / (((i + N : ℕ) : ℝ) + 1) ^ 2 ≤ (N : ℝ)⁻¹ := by
  have hNR : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hpos : ∀ i : ℕ, (0 : ℝ) < (i : ℝ) + N := fun i => by
    have : (0 : ℝ) ≤ i := Nat.cast_nonneg i
    linarith
  set u : ℕ → ℝ := fun i => ((i : ℝ) + N)⁻¹ with hu_def
  have h0 : Tendsto u atTop (𝓝 0) := by
    apply Filter.Tendsto.inv_tendsto_atTop
    exact tendsto_atTop_add_const_right atTop _ tendsto_natCast_atTop_atTop
  have hdiff : ∀ i : ℕ, u i - u (i + 1) = (((i : ℝ) + N) * ((i : ℝ) + 1 + N))⁻¹ := by
    intro i
    simp only [hu_def]
    have h1 : ((i : ℝ) + N) ≠ 0 := (hpos i).ne'
    have h2 : ((i : ℝ) + 1 + N) ≠ 0 := by
      have := hpos i
      intro h
      linarith
    push_cast
    rw [inv_sub_inv h1 h2]
    have e1 : (i : ℝ) + 1 + N - ((i : ℝ) + N) = 1 := by ring
    rw [e1, one_div]
  have hsumu : Summable (fun i : ℕ => u i - u (i + 1)) := by
    apply Summable.of_nonneg_of_le (f := fun i : ℕ => 1 / ((i : ℝ) + 1) ^ 2) ?_ ?_
      summable_one_div_natCast_add_one_sq
    · intro i
      rw [hdiff i]
      positivity
    · intro i
      rw [hdiff i, ← one_div]
      apply one_div_le_one_div_of_le (by positivity)
      have h3 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
      nlinarith
  have htel := hasSum_sub_succ_of_tendsto_zero h0 hsumu
  have hu0 : u 0 = (N : ℝ)⁻¹ := by
    simp only [hu_def]
    norm_num
  have hsumL : Summable (fun i : ℕ => 1 / (((i + N : ℕ) : ℝ) + 1) ^ 2) :=
    (summable_nat_add_iff N).mpr summable_one_div_natCast_add_one_sq
  have hcomp : ∀ i : ℕ, 1 / (((i + N : ℕ) : ℝ) + 1) ^ 2 ≤ u i - u (i + 1) := by
    intro i
    rw [hdiff i, ← one_div]
    have h3 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
    have h4 : (0 : ℝ) < ((i : ℝ) + N) * ((i : ℝ) + 1 + N) := by
      have := hpos i
      nlinarith
    push_cast
    apply one_div_le_one_div_of_le h4
    nlinarith
  calc ∑' i : ℕ, 1 / (((i + N : ℕ) : ℝ) + 1) ^ 2
      ≤ ∑' i : ℕ, (u i - u (i + 1)) := hsumL.tsum_le_tsum hcomp htel.summable
    _ = u 0 := htel.tsum_eq
    _ = (N : ℝ)⁻¹ := hu0

/-! ## The complex logarithmic Gamma sequence -/

/-- The sequence of approximations to a logarithm of `Gamma z`, the complex analogue of
`Real.BohrMollerup.logGammaSeq`. For `0 < z.re` it converges to a logarithm of `Gamma z`,
and its derivative sequence converges, uniformly on bounded substrips of the half-plane,
to `digamma z`. -/
noncomputable def logGammaSeq (z : ℂ) (n : ℕ) : ℂ :=
  z * (Real.log n : ℂ) + (Real.log (n !) : ℂ) - ∑ m ∈ Finset.range (n + 1), log (z + m)

/-- The increment of `logGammaSeq` in closed form. -/
lemma logGammaSeq_succ_sub {z : ℂ} (hz : 0 < z.re) (n : ℕ) :
    logGammaSeq z (n + 1) - logGammaSeq z n
      = z * ((Real.log ((n : ℝ) + 1) - Real.log n : ℝ) : ℂ) - log (1 + z / ((n : ℂ) + 1)) := by
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hnC : ((n : ℂ) + 1) ≠ 0 := Nat.cast_add_one_ne_zero n
  have hx : 1 + z / ((n : ℂ) + 1) ≠ 0 := by
    intro h
    have hzval : z = -((n : ℂ) + 1) := by
      field_simp at h
      linear_combination h
    rw [hzval] at hz
    simp only [neg_re, add_re, natCast_re, one_re] at hz
    have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    linarith
  have hfacC : (Real.log ((n + 1)!) : ℂ)
      = (Real.log ((n : ℝ) + 1) : ℂ) + (Real.log (n !) : ℂ) := by
    have hfac : Real.log (((n + 1)! : ℕ) : ℝ)
        = Real.log ((n : ℝ) + 1) + Real.log ((n ! : ℕ) : ℝ) := by
      rw [Nat.factorial_succ]
      push_cast
      rw [Real.log_mul (by positivity) (by exact_mod_cast n.factorial_ne_zero)]
    rw [← ofReal_add]
    exact_mod_cast congrArg (fun t : ℝ => (t : ℂ)) hfac
  have hlog : log (z + ((n + 1 : ℕ) : ℂ))
      = (Real.log ((n : ℝ) + 1) : ℂ) + log (1 + z / ((n : ℂ) + 1)) := by
    have hxx : ((((n : ℝ) + 1) : ℝ) : ℂ) * (1 + z / ((n : ℂ) + 1)) = z + ((n + 1 : ℕ) : ℂ) := by
      push_cast
      field_simp
      ring
    rw [← hxx, log_ofReal_mul hn1 hx]
  unfold logGammaSeq
  rw [Finset.sum_range_succ, hfacC, hlog]
  push_cast
  ring

/-- For `0 < z.re`, the sequence `logGammaSeq z` is Cauchy. -/
lemma cauchySeq_logGammaSeq {z : ℂ} (hz : 0 < z.re) : CauchySeq (logGammaSeq z) := by
  apply cauchySeq_of_summable_dist
  apply Summable.of_norm_bounded_eventually_nat
    (g := fun n => (2 * ‖z‖ + ‖z‖ ^ 2) * (1 / ((n : ℝ) + 1) ^ 2))
    (summable_one_div_natCast_add_one_sq.mul_left _)
  filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop ⌈2 * ‖z‖⌉₊] with n hn1 hn2
  have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  have hn2R : 2 * ‖z‖ ≤ (n : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast hn2)
  have hw : ‖z / ((n : ℂ) + 1)‖ = ‖z‖ / ((n : ℝ) + 1) := by
    rw [norm_div, norm_natCast_add_one]
  have hw2 : ‖z / ((n : ℂ) + 1)‖ ≤ 1 / 2 := by
    rw [hw, div_le_iff₀ (by positivity)]
    linarith
  simp only [Nat.succ_eq_add_one]
  rw [Real.norm_of_nonneg dist_nonneg, dist_eq_norm, ← norm_neg, neg_sub,
    logGammaSeq_succ_sub hz n]
  have key : z * ((Real.log ((n : ℝ) + 1) - Real.log n : ℝ) : ℂ) - log (1 + z / ((n : ℂ) + 1))
      = z * ((Real.log ((n : ℝ) + 1) - Real.log n - ((n : ℝ) + 1)⁻¹ : ℝ) : ℂ)
        + (z / ((n : ℂ) + 1) - log (1 + z / ((n : ℂ) + 1))) := by
    push_cast
    ring
  rw [key]
  have hn0 : (0 : ℝ) < n := by linarith
  have hlog_est : |Real.log ((n : ℝ) + 1) - Real.log n - ((n : ℝ) + 1)⁻¹|
      ≤ 2 * (1 / ((n : ℝ) + 1) ^ 2) := by
    have hdiv : Real.log ((n : ℝ) + 1) - Real.log n = Real.log (((n : ℝ) + 1) / n) :=
      (Real.log_div (by positivity) (by positivity)).symm
    have l1 : Real.log ((n : ℝ) + 1) - Real.log n ≤ 1 / n := by
      rw [hdiv]
      have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < ((n : ℝ) + 1) / n by positivity)
      have he : ((n : ℝ) + 1) / n - 1 = 1 / n := by
        field_simp
        ring
      linarith
    have l2 : ((n : ℝ) + 1)⁻¹ ≤ Real.log ((n : ℝ) + 1) - Real.log n := by
      have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (n : ℝ) / ((n : ℝ) + 1) by positivity)
      rw [Real.log_div hn0.ne' (by positivity)] at h
      have he : (n : ℝ) / ((n : ℝ) + 1) - 1 = -((n : ℝ) + 1)⁻¹ := by
        field_simp
        ring
      rw [he] at h
      linarith
    have hcomp : 1 / (n : ℝ) - ((n : ℝ) + 1)⁻¹ ≤ 2 * (1 / ((n : ℝ) + 1) ^ 2) := by
      have he : 1 / (n : ℝ) - ((n : ℝ) + 1)⁻¹ = 1 / ((n : ℝ) * ((n : ℝ) + 1)) := by
        field_simp
        ring
      rw [he, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    rw [abs_le]
    constructor
    · have : (0 : ℝ) ≤ 2 * (1 / ((n : ℝ) + 1) ^ 2) := by positivity
      linarith
    · linarith
  calc ‖z * ((Real.log ((n : ℝ) + 1) - Real.log n - ((n : ℝ) + 1)⁻¹ : ℝ) : ℂ)
        + (z / ((n : ℂ) + 1) - log (1 + z / ((n : ℂ) + 1)))‖
      ≤ ‖z * ((Real.log ((n : ℝ) + 1) - Real.log n - ((n : ℝ) + 1)⁻¹ : ℝ) : ℂ)‖
        + ‖z / ((n : ℂ) + 1) - log (1 + z / ((n : ℂ) + 1))‖ := norm_add_le _ _
    _ ≤ ‖z‖ * (2 * (1 / ((n : ℝ) + 1) ^ 2)) + ‖z‖ ^ 2 * (1 / ((n : ℝ) + 1) ^ 2) := by
        apply _root_.add_le_add
        · rw [norm_mul, norm_real, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left hlog_est (norm_nonneg z)
        · have hlt : ‖z / ((n : ℂ) + 1)‖ < 1 := lt_of_le_of_lt hw2 (by norm_num)
          have hb := norm_log_one_add_sub_self_le hlt
          rw [← norm_neg, neg_sub]
          calc ‖log (1 + z / ((n : ℂ) + 1)) - z / ((n : ℂ) + 1)‖
              ≤ ‖z / ((n : ℂ) + 1)‖ ^ 2 * (1 - ‖z / ((n : ℂ) + 1)‖)⁻¹ / 2 := hb
            _ ≤ ‖z / ((n : ℂ) + 1)‖ ^ 2 * 2 / 2 := by
                have h2 : (1 - ‖z / ((n : ℂ) + 1)‖)⁻¹ ≤ 2 := by
                  rw [← one_div]
                  have h3 := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1 / 2)
                    (by linarith : (1 : ℝ) / 2 ≤ 1 - ‖z / ((n : ℂ) + 1)‖)
                  simpa using h3
                gcongr
            _ = ‖z / ((n : ℂ) + 1)‖ ^ 2 := by ring
            _ = ‖z‖ ^ 2 * (1 / ((n : ℝ) + 1) ^ 2) := by
                rw [hw, div_pow]
                ring
    _ = (2 * ‖z‖ + ‖z‖ ^ 2) * (1 / ((n : ℝ) + 1) ^ 2) := by ring

/-- On the right half-plane, `exp (logGammaSeq z n) = GammaSeq z n` for `n ≠ 0`. -/
lemma exp_logGammaSeq {z : ℂ} (hz : 0 < z.re) {n : ℕ} (hn : n ≠ 0) :
    exp (logGammaSeq z n) = GammaSeq z n := by
  have hne : ∀ m : ℕ, z + (m : ℂ) ≠ 0 := by
    intro m h
    have hpos : 0 < (z + (m : ℂ)).re := by
      rw [add_re, natCast_re]
      have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      linarith
    simp [h] at hpos
  unfold logGammaSeq GammaSeq
  rw [exp_sub, exp_add, exp_sum]
  congr 1
  · congr 1
    · rw [natCast_log, cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr hn), mul_comm z (log (n : ℂ))]
    · rw [natCast_log, exp_log (by exact_mod_cast n.factorial_ne_zero)]
  · exact Finset.prod_congr rfl fun m _ => exp_log (hne m)

/-! ## The series on the right half-plane -/

/-- The digamma series on the right half-plane. -/
lemma hasSum_digamma_of_re_pos {z₀ : ℂ} (hz₀ : 0 < z₀.re) :
    HasSum (fun m : ℕ => ((m : ℂ) + 1)⁻¹ - (z₀ + m)⁻¹)
      (digamma z₀ + Real.eulerMascheroniConstant) := by
  set a : ℝ := min (z₀.re / 2) 1 with ha_def
  set R : ℝ := ‖z₀‖ + 1 with hR_def
  have ha : 0 < a := lt_min (by linarith) one_pos
  have ha1 : a ≤ 1 := min_le_right _ _
  set s : Set ℂ := {w : ℂ | a < w.re} ∩ {w : ℂ | ‖w‖ < R} with hs_def
  have hs_open : IsOpen s :=
    (isOpen_lt continuous_const continuous_re).inter (isOpen_lt continuous_norm continuous_const)
  have haz : a < z₀.re := by
    rw [ha_def]
    exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hz₀R : ‖z₀‖ < R := by rw [hR_def]; linarith
  have hz₀s : z₀ ∈ s := ⟨haz, hz₀R⟩
  have hmem : ∀ w ∈ s, a ≤ w.re ∧ ‖w‖ ≤ R := fun w hw => ⟨le_of_lt hw.1, le_of_lt hw.2⟩
  have hre_pos : ∀ w ∈ s, 0 < w.re := fun w hw => lt_trans ha hw.1
  -- the Weierstrass majorant
  have hu : Summable (fun m : ℕ => (R + 1) / (a * ((m : ℝ) + 1) ^ 2)) := by
    refine (summable_one_div_natCast_add_one_sq.mul_left ((R + 1) / a)).congr fun m => ?_
    rw [mul_one_div, div_div]
  -- uniform convergence of the partial sums of the packet series
  have hM : TendstoUniformlyOn
      (fun (N : ℕ) (w : ℂ) => ∑ m ∈ Finset.range N, (((m : ℂ) + 1)⁻¹ - (w + m)⁻¹))
      (fun (w : ℂ) => ∑' m : ℕ, (((m : ℂ) + 1)⁻¹ - (w + m)⁻¹)) atTop s :=
    tendstoUniformlyOn_tsum_nat hu fun m w hw =>
      norm_inv_add_one_sub_inv_le ha ha1 (hmem w hw).1 (hmem w hw).2 m
  have hM1 : TendstoUniformlyOn
      (fun (n : ℕ) (w : ℂ) => ∑ m ∈ Finset.range (n + 1), (((m : ℂ) + 1)⁻¹ - (w + m)⁻¹))
      (fun (w : ℂ) => ∑' m : ℕ, (((m : ℂ) + 1)⁻¹ - (w + m)⁻¹)) atTop s := by
    intro u hu'
    exact (tendsto_add_atTop_nat 1).eventually (hM u hu')
  -- the constant part tends to `-γ`
  have hcR : Tendsto (fun n : ℕ => Real.log n - (harmonic n : ℝ) - ((n : ℝ) + 1)⁻¹) atTop
      (𝓝 (-Real.eulerMascheroniConstant)) := by
    have h1 : Tendsto (fun n : ℕ => Real.log n - (harmonic n : ℝ)) atTop
        (𝓝 (-Real.eulerMascheroniConstant)) :=
      Real.tendsto_harmonic_sub_log.neg.congr fun n => by ring
    have h2 : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
      apply Filter.Tendsto.inv_tendsto_atTop
      exact tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
    simpa using h1.sub h2
  have hcC : Tendsto (fun n : ℕ => ((Real.log n - (harmonic n : ℝ) - ((n : ℝ) + 1)⁻¹ : ℝ) : ℂ))
      atTop (𝓝 (-(Real.eulerMascheroniConstant : ℂ))) := by
    have h := (continuous_ofReal.tendsto (-Real.eulerMascheroniConstant)).comp hcR
    have hval : ((-Real.eulerMascheroniConstant : ℝ) : ℂ) = -(Real.eulerMascheroniConstant : ℂ) := by
      push_cast
      ring
    rw [← hval]
    exact h
  have hcU := hcC.tendstoUniformlyOn_const s
  -- assemble: the derivative sequence converges uniformly on `s`
  have hF' : TendstoUniformlyOn
      (fun (n : ℕ) (w : ℂ) => (Real.log n : ℂ) - ∑ m ∈ Finset.range (n + 1), (w + m)⁻¹)
      (fun (w : ℂ) => -(Real.eulerMascheroniConstant : ℂ)
        + ∑' m : ℕ, (((m : ℂ) + 1)⁻¹ - (w + m)⁻¹)) atTop s := by
    have hadd := hcU.add hM1
    refine hadd.congr ?_
    filter_upwards with n
    intro w hw
    simp only [Pi.add_apply]
    rw [Finset.sum_sub_distrib, sum_inv_natCast_add_one (n + 1)]
    push_cast [harmonic_succ]
    ring
  -- the derivatives of `logGammaSeq`
  have hderiv : ∀ n : ℕ, ∀ x : ℂ, x ∈ s →
      HasDerivAt (fun w => logGammaSeq w n)
        ((Real.log n : ℂ) - ∑ m ∈ Finset.range (n + 1), (x + m)⁻¹) x := by
    intro n x hx
    have hre : 0 < x.re := hre_pos x hx
    have h1 : HasDerivAt (fun w : ℂ => w * (Real.log n : ℂ) + (Real.log (n !) : ℂ))
        ((Real.log n : ℂ)) x := (hasDerivAt_mul_const _).add_const _
    have h2 : HasDerivAt (fun w : ℂ => ∑ m ∈ Finset.range (n + 1), log (w + m))
        (∑ m ∈ Finset.range (n + 1), (x + m)⁻¹) x := by
      apply HasDerivAt.fun_sum
        (A := fun (m : ℕ) (w : ℂ) => log (w + m)) (A' := fun m : ℕ => (x + m)⁻¹)
      intro m _
      have hmem : x + (m : ℂ) ∈ slitPlane := by
        rw [mem_slitPlane_iff]
        left
        rw [add_re, natCast_re]
        have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
        linarith
      have hinner : HasDerivAt (fun w : ℂ => w + (m : ℂ)) 1 x := (hasDerivAt_id x).add_const _
      simpa using! (hasDerivAt_log hmem).comp x hinner
    simpa only [logGammaSeq] using! h1.sub h2
  -- pointwise convergence to the limit function
  have hptw : ∀ x : ℂ, x ∈ s →
      Tendsto (fun n => logGammaSeq x n) atTop (𝓝 (limUnder atTop (logGammaSeq x))) :=
    fun x hx => (cauchySeq_logGammaSeq (hre_pos x hx)).tendsto_limUnder
  -- differentiate the limit
  have hkey : HasDerivAt (fun w => limUnder atTop (logGammaSeq w))
      (-(Real.eulerMascheroniConstant : ℂ)
        + ∑' m : ℕ, (((m : ℂ) + 1)⁻¹ - (z₀ + m)⁻¹)) z₀ :=
    hasDerivAt_of_tendstoUniformlyOn hs_open hF'
      (Filter.Eventually.of_forall fun n x hx => hderiv n x hx) hptw hz₀s
  -- identify the exponential of the limit with `Gamma`
  have hEq : ∀ w ∈ s, exp (limUnder atTop (logGammaSeq w)) = Gamma w := by
    intro w hw
    have h2 := (continuous_exp.tendsto _).comp (hptw w hw)
    have h3 : Tendsto (fun n => GammaSeq w n) atTop
        (𝓝 (exp (limUnder atTop (logGammaSeq w)))) := by
      apply h2.congr'
      filter_upwards [eventually_ne_atTop 0] with n hn
      exact exp_logGammaSeq (hre_pos w hw) hn
    exact tendsto_nhds_unique h3 (GammaSeq_tendsto_Gamma w)
  have hGd : HasDerivAt Gamma (Gamma z₀ * (-(Real.eulerMascheroniConstant : ℂ)
      + ∑' m : ℕ, (((m : ℂ) + 1)⁻¹ - (z₀ + m)⁻¹))) z₀ := by
    have hexp := hkey.cexp
    rw [hEq z₀ hz₀s] at hexp
    exact hexp.congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (hs_open.mem_nhds hz₀s) fun w hw => (hEq w hw).symm)
  have hne : ∀ m : ℕ, z₀ ≠ -(m : ℂ) := by
    intro m h
    rw [h] at hz₀
    simp only [neg_re, natCast_re] at hz₀
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    linarith
  have hdig : digamma z₀ = -(Real.eulerMascheroniConstant : ℂ)
      + ∑' m : ℕ, (((m : ℂ) + 1)⁻¹ - (z₀ + m)⁻¹) := by
    rw [digamma_def, logDeriv_apply, hGd.deriv, mul_div_cancel_left₀ _ (Gamma_ne_zero hne)]
  have hsm : Summable (fun m : ℕ => ((m : ℂ) + 1)⁻¹ - (z₀ + m)⁻¹) :=
    Summable.of_norm_bounded hu fun m =>
      norm_inv_add_one_sub_inv_le ha ha1 haz.le hz₀R.le m
  have ht : ∑' m : ℕ, (((m : ℂ) + 1)⁻¹ - (z₀ + m)⁻¹)
      = digamma z₀ + Real.eulerMascheroniConstant := by
    rw [hdig]
    ring
  exact ht ▸ hsm.hasSum

end BrandtBridge.DigammaSeries

/-! ## The sharp digamma bound on the strip `1/8 ≤ Re z ≤ 3` (verbatim from OpenAI's `Ostmann.ZeroDensity`) -/

namespace BrandtBridge.Ostmann

open Complex BrandtBridge.DigammaSeries
open scoped BigOperators

noncomputable def densityDigammaTerm (z : ℂ) (n : ℕ) : ℂ :=
  ((n : ℂ) + 1)⁻¹ - (z + n)⁻¹

 theorem density_digamma_hasSum (z : ℂ) (hz : 0 < z.re) :
    HasSum (densityDigammaTerm z) (Complex.digamma z + Real.eulerMascheroniConstant) := by
  have h := DigammaSeries.hasSum_digamma_of_re_pos hz
  apply h.congr
  intro n
  simp only [densityDigammaTerm]

 theorem density_digamma_tail_bound (z : ℂ) (hz : 1 / 8 ≤ z.re) (N : ℕ) (hN : 1 ≤ N) :
    ‖∑' i : ℕ, densityDigammaTerm z (i + N)‖ ≤
      8 * (‖z‖ + 1) / N := by
  have hpos : 0 < z.re := by linarith
  have hsum := (density_digamma_hasSum z hpos).summable
  have hnorm := (summable_nat_add_iff N).mpr hsum.norm
  have hmajor := (summable_nat_add_iff N).mpr DigammaSeries.summable_one_div_natCast_add_one_sq
  have hp (i : ℕ) : ‖densityDigammaTerm z (i + N)‖ ≤
      8 * (‖z‖ + 1) * (1 / (((i + N : ℕ) : ℝ) + 1) ^ 2) := by
    have h := DigammaSeries.norm_inv_add_one_sub_inv_le (a := 1 / 8) (R := ‖z‖)
      (by norm_num) (by norm_num) hz le_rfl (i + N)
    change ‖densityDigammaTerm z (i + N)‖ ≤ _ at h
    convert h using 1
    field_simp
  calc
    _ ≤ ∑' i : ℕ, ‖densityDigammaTerm z (i + N)‖ := norm_tsum_le_tsum_norm hnorm
    _ ≤ ∑' i : ℕ, 8 * (‖z‖ + 1) * (1 / (((i + N : ℕ) : ℝ) + 1) ^ 2) :=
      hnorm.tsum_le_tsum hp (hmajor.mul_left _)
    _ = 8 * (‖z‖ + 1) * ∑' i : ℕ, 1 / (((i + N : ℕ) : ℝ) + 1) ^ 2 := tsum_mul_left
    _ ≤ 8 * (‖z‖ + 1) * (N : ℝ)⁻¹ :=
      mul_le_mul_of_nonneg_left (DigammaSeries.tsum_one_div_natCast_add_add_one_sq_le hN) (by positivity)
    _ = _ := by ring


 theorem sharp_digamma_strip (z : ℂ) (hz : 1 / 8 ≤ z.re) (hz3 : z.re ≤ 3) :
    ‖Complex.digamma z - (Real.log (|z.im| + 2) : ℂ)‖ ≤
      59 + |Real.eulerMascheroniConstant| := by
  let Y := |z.im|
  let N : ℕ := ⌈Y⌉₊ + 1
  let H : ℝ := harmonic N
  have hY : 0 ≤ Y := abs_nonneg _
  have hN : 1 ≤ N := by dsimp [N]; omega
  have hNR : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < N := by linarith
  have hNlo : Y + 1 ≤ (N : ℝ) := by
    have h := Nat.le_ceil Y
    dsimp [N]
    push_cast
    linarith
  have hNhi : (N : ℝ) ≤ Y + 2 := by
    have h := Nat.ceil_lt_add_one hY
    dsimp [N]
    push_cast
    linarith
  have hpos : 0 < z.re := by linarith
  have hnorm (m : ℕ) : (Y + 1) / 9 ≤ ‖z + m‖ := by
    have hr := Complex.re_le_norm (z + m)
    have hi := Complex.abs_im_le_norm (z + m)
    simp only [Complex.add_re, Complex.natCast_re, Complex.add_im, Complex.natCast_im, add_zero] at hr hi
    dsimp [Y]
    have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    linarith
  have hhead : ‖∑ m ∈ Finset.range N, (z + m)⁻¹‖ ≤ 18 := by
    have hp (m : ℕ) : ‖(z + m)⁻¹‖ ≤ 9 / (Y + 1) := by
      rw [norm_inv]
      have hh := one_div_le_one_div_of_le (by positivity : 0 < (Y + 1) / 9) (hnorm m)
      rw [← one_div (‖z + m‖)]
      simpa only [one_div_div] using hh
    apply (norm_sum_le _ _).trans
    have hs := Finset.sum_le_sum (s := Finset.range N) (fun m _ => hp m)
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hs
    apply hs.trans
    have hn : (N : ℝ) * 9 ≤ 18 * (Y + 1) := by nlinarith
    have hdiv := (div_le_iff₀ (by positivity : 0 < Y + 1)).mpr hn
    convert hdiv using 1
    ring
  have htail : ‖∑' i : ℕ, densityDigammaTerm z (i + N)‖ ≤ 40 := by
    apply (density_digamma_tail_bound z hz N hN).trans
    apply (div_le_iff₀ hNpos).mpr
    have hzn := Complex.norm_le_abs_re_add_abs_im z
    rw [abs_of_pos hpos] at hzn
    dsimp [Y] at hNlo hY ⊢
    nlinarith
  have hHlo : Real.log (Y + 2) ≤ H := by
    have h := log_add_one_le_harmonic N
    have hle : Real.log (Y + 2) ≤ Real.log (N + 1 : ℕ) := by
      apply Real.log_le_log (by positivity)
      push_cast
      linarith
    exact hle.trans h
  have hHhi : H ≤ 1 + Real.log (Y + 2) := by
    exact (harmonic_le_one_add_log N).trans
      (add_le_add_right (Real.log_le_log hNpos hNhi) 1)
  have hHnorm : ‖((H : ℂ) - (Real.log (Y + 2) : ℂ))‖ ≤ 1 := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by linarith)]
    linarith
  have hsum := density_digamma_hasSum z hpos
  have hsplit := hsum.summable.sum_add_tsum_nat_add N
  have hfirst : (∑ m ∈ Finset.range N, densityDigammaTerm z m) =
      (H : ℂ) - ∑ m ∈ Finset.range N, (z + m)⁻¹ := by
    simp only [densityDigammaTerm, Finset.sum_sub_distrib]
    rw [DigammaSeries.sum_inv_natCast_add_one]
    norm_cast
  rw [hfirst, hsum.tsum_eq] at hsplit
  have hid : Complex.digamma z - (Real.log (Y + 2) : ℂ) =
      (((H : ℂ) - (Real.log (Y + 2) : ℂ)) -
        ∑ m ∈ Finset.range N, (z + m)⁻¹) +
          (∑' i : ℕ, densityDigammaTerm z (i + N)) - (Real.eulerMascheroniConstant : ℂ) := by
    linear_combination -hsplit
  change ‖Complex.digamma z - (Real.log (Y + 2) : ℂ)‖ ≤ _
  rw [hid]
  calc
    _ ≤ (‖(H : ℂ) - (Real.log (Y + 2) : ℂ)‖ +
      ‖∑ m ∈ Finset.range N, (z + m)⁻¹‖) +
      ‖∑' i : ℕ, densityDigammaTerm z (i + N)‖ + ‖(Real.eulerMascheroniConstant : ℂ)‖ := by
      calc
        _ ≤ (‖((H : ℂ) - (Real.log (Y + 2) : ℂ)) -
            ∑ m ∈ Finset.range N, (z + m)⁻¹‖ +
            ‖∑' i : ℕ, densityDigammaTerm z (i + N)‖) +
            ‖(Real.eulerMascheroniConstant : ℂ)‖ :=
          (norm_sub_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
        _ ≤ _ := add_le_add_left (add_le_add_left (norm_sub_le _ _) _) _
    _ ≤ _ := by
      rw [Complex.norm_real, Real.norm_eq_abs]
      linarith


end BrandtBridge.Ostmann

namespace BrandtBridge

noncomputable section

namespace Bridge.FreeItems

/-! ## Item 1: the conductor term of the level's logarithmic derivative -/

section Conductor
open Filter Topology Complex
open scoped Real
open Bridge.CMStrip Bridge.CMWindow Theta

variable {T : StripTarget}

/-- **The conductor term of the η level's explicit formula.** On `Re s < −1/2`, with `N₀` the first nonzero dual
index (`q/N₀ ≈ |D|`), the logarithmic derivative of the level's evolution `F` is
`−log((q/N₀)/4π²) − ψ(2−s) − ψ(s) − (log-derivative of 1 + R(·))(2−s)`, `ψ = Γ'/Γ = logDeriv Γ`.
The hypothesis `hRd` (differentiability of the tail factor `1 + R` at `2−s`) holds for `Re s < −1/2` because
`R(w) = Σ_{n>N₀} (D n/D N₀)(n/N₀)^{−w}` is an absolutely convergent Dirichlet series for `Re w > 5/2`
(`summable_dual_LSeries`); it is stated here as a hypothesis rather than proved. -/
theorem logDeriv_F_conductor (L : StripLevel T) (N₀ : ℕ) (hN₀ : L.D N₀ ≠ 0)
    (hD : ∀ n < N₀, L.D n = 0) {s : ℂ} (hs : s.re < -1 / 2)
    (hΓ : Complex.Gamma s ≠ 0) (hΓ2 : Complex.Gamma (2 - s) ≠ 0)
    (hR : 1 + R L N₀ (2 - s) ≠ 0)
    (hRd : DifferentiableAt ℂ (fun w => 1 + R L N₀ w) (2 - s)) :
    logDeriv L.F s =
      -Complex.log (((L.q / N₀) / (4 * π ^ 2) : ℝ) : ℂ) - logDeriv Complex.Gamma (2 - s)
        - logDeriv Complex.Gamma s - logDeriv (fun w => 1 + R L N₀ w) (2 - s) := by
  have hN0 : N₀ ≠ 0 := fun h => hN₀ (h ▸ D_zero L)
  have hNr : (0 : ℝ) < N₀ := by exact_mod_cast Nat.pos_of_ne_zero hN0
  have hNc : (N₀ : ℂ) ≠ 0 := by exact_mod_cast hN0
  have hc := L.c_ne
  set a : ℝ := (L.q / N₀) / (4 * π ^ 2) with ha_def
  have ha : 0 < a := by
    have := L.q_pos
    positivity
  have hac : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  set K : ℂ := -(L.D N₀ / (L.c * N₀)) with hK_def
  have hK : K ≠ 0 := by
    rw [hK_def]
    exact neg_ne_zero.mpr (div_ne_zero hN₀ (mul_ne_zero hc hNc))
  -- gamma facts
  have hΓd : ∀ t : ℂ, Complex.Gamma t ≠ 0 → DifferentiableAt ℂ Complex.Gamma t := by
    intro t ht
    apply Complex.differentiableAt_Gamma
    intro m hm
    exact ht (hm ▸ Complex.Gamma_neg_nat_eq_zero m)
  have hΓs := hΓd s hΓ
  have hΓ2s := hΓd (2 - s) hΓ2
  -- local form
  have hev : L.F =ᶠ[𝓝 s] fun t => K * (((a : ℂ) ^ (1 - t) * Complex.Gamma (2 - t)) *
      (Complex.Gamma t)⁻¹ * (1 + R L N₀ (2 - t))) := by
    have hopen : {t : ℂ | t.re < -1 / 2} ∈ 𝓝 s :=
      (isOpen_lt Complex.continuous_re continuous_const).mem_nhds hs
    have hG : ∀ᶠ t in 𝓝 s, Complex.Gamma t ≠ 0 := hΓs.continuousAt.eventually_ne hΓ
    filter_upwards [hopen, hG] with t ht hGt
    rw [F_eq_conductor_form L N₀ hN₀ hD ht hGt]
    have hcast : (((L.q / N₀) / (4 * π ^ 2) : ℂ)) = (a : ℂ) := by
      rw [ha_def]; push_cast; rfl
    rw [hcast, hK_def]
    ring
  rw [(logDeriv_congr_nhds hev).eq_of_nhds, logDeriv_const_mul s K hK]
  -- the four factors
  have h2s : DifferentiableAt ℂ (fun t : ℂ => 2 - t) s := by fun_prop
  have hdA : HasDerivAt (fun t : ℂ => (a : ℂ) ^ (1 - t)) ((a : ℂ) ^ (1 - s) * Complex.log a * (-1)) s := by
    have h1 : HasDerivAt (fun t : ℂ => 1 - t) (-1) s := by simpa using (hasDerivAt_id s).const_sub 1
    exact h1.const_cpow (Or.inl hac)
  have hA0 : (a : ℂ) ^ (1 - s) ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff, not_and_or]; exact Or.inl hac
  have hlA : logDeriv (fun t : ℂ => (a : ℂ) ^ (1 - t)) s = -Complex.log a := by
    rw [logDeriv_apply, hdA.deriv]
    field_simp
  have hdB : DifferentiableAt ℂ (fun t : ℂ => Complex.Gamma (2 - t)) s :=
    DifferentiableAt.comp s (g := Complex.Gamma) hΓ2s h2s
  have hlB : logDeriv (fun t : ℂ => Complex.Gamma (2 - t)) s = -logDeriv Complex.Gamma (2 - s) := by
    rw [logDeriv_fun_comp hΓ2s h2s]
    have : deriv (fun t : ℂ => 2 - t) s = -1 := by simp
    rw [this]; ring
  have hlC : logDeriv (fun t : ℂ => (Complex.Gamma t)⁻¹) s = -logDeriv Complex.Gamma s := by
    rw [logDeriv_apply, logDeriv_apply, (hΓs.hasDerivAt.fun_inv hΓ).deriv]
    field_simp
  have hdC : DifferentiableAt ℂ (fun t : ℂ => (Complex.Gamma t)⁻¹) s := hΓs.inv hΓ
  have hdD : DifferentiableAt ℂ (fun t : ℂ => 1 + R L N₀ (2 - t)) s :=
    DifferentiableAt.comp s (g := fun w => 1 + R L N₀ w) hRd h2s
  have hlD : logDeriv (fun t : ℂ => 1 + R L N₀ (2 - t)) s =
      -logDeriv (fun w => 1 + R L N₀ w) (2 - s) := by
    rw [logDeriv_fun_comp (f := fun w => 1 + R L N₀ w) hRd h2s]
    have : deriv (fun t : ℂ => 2 - t) s = -1 := by simp
    rw [this]; ring
  have hdA' : DifferentiableAt ℂ (fun t : ℂ => (a : ℂ) ^ (1 - t)) s := hdA.differentiableAt
  have hAB : logDeriv (fun t : ℂ => (a : ℂ) ^ (1 - t) * Complex.Gamma (2 - t)) s =
      -Complex.log a - logDeriv Complex.Gamma (2 - s) := by
    rw [logDeriv_fun_mul s hA0 hΓ2 hdA' hdB, hlA, hlB]; ring
  have hABC : logDeriv (fun t : ℂ => ((a : ℂ) ^ (1 - t) * Complex.Gamma (2 - t)) *
      (Complex.Gamma t)⁻¹) s =
      -Complex.log a - logDeriv Complex.Gamma (2 - s) - logDeriv Complex.Gamma s := by
    rw [logDeriv_fun_mul (f := fun t : ℂ => (a : ℂ) ^ (1 - t) * Complex.Gamma (2 - t))
      (g := fun t : ℂ => (Complex.Gamma t)⁻¹) s (mul_ne_zero hA0 hΓ2) (inv_ne_zero hΓ)
      (hdA'.mul hdB) hdC, hAB, hlC]; ring
  rw [logDeriv_fun_mul (f := fun t : ℂ => (a : ℂ) ^ (1 - t) * Complex.Gamma (2 - t) * (Complex.Gamma t)⁻¹)
    (g := fun t : ℂ => 1 + R L N₀ (2 - t)) s (mul_ne_zero (mul_ne_zero hA0 hΓ2) (inv_ne_zero hΓ)) hR
    ((hdA'.mul hdB).mul hdC) hdD, hABC, hlD]
  ring

end Conductor

/-! ## Item 3: the archimedean integrand of a test function is integrable -/

section Arch
open MeasureTheory Complex
open scoped FourierTransform ContDiff Real
open Bridge.WeilParity

/-- The cosine transform of a real `g` is the real part of the Fourier transform at `r/2π`. -/
lemma cosTransform_eq_fourier {g : ℝ → ℝ} (hg : Continuous g) (hc : HasCompactSupport g) (r : ℝ) :
    cosTransform g r = (𝓕 (fun u : ℝ => (g u : ℂ)) (r / (2 * π))).re := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  simp only [smul_eq_mul]
  have hE : Continuous (fun v : ℝ => Complex.exp (↑(-2 * π * v * (r / (2 * π))) * Complex.I)) := by
    exact Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp (by fun_prop)).mul continuous_const)
  have hg' : Continuous (fun v : ℝ => (g v : ℂ)) := Complex.continuous_ofReal.comp hg
  have hc' : HasCompactSupport (fun v : ℝ => (g v : ℂ)) :=
    hc.comp_left (g := Complex.ofReal) Complex.ofReal_zero
  have hi : Integrable
      (fun v : ℝ => Complex.exp (↑(-2 * π * v * (r / (2 * π))) * Complex.I) * (g v : ℂ)) := by
    apply Continuous.integrable_of_hasCompactSupport
    · exact hE.mul hg'
    · refine hc'.mono ?_
      intro v hv
      simp only [Function.mem_support, ne_eq, mul_eq_zero, not_or] at hv ⊢
      exact hv.2
  have h2 := integral_re hi
  simp only [RCLike.re_to_complex] at h2
  rw [← h2]
  unfold cosTransform
  congr 1
  funext v
  have : -2 * π * v * (r / (2 * π)) = -(r * v) := by field_simp
  rw [this]
  rw [Complex.mul_re, Complex.exp_ofReal_mul_I_re]
  simp only [Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, Real.cos_neg]
  ring

/-- **Decay of the cosine transform of a test function:** it is continuous and `|ĝ(r)| (1+|r|)³` is bounded
(Schwartz decay of the Fourier transform of a smooth compactly supported function). -/
lemma cosTransform_decay {g : ℝ → ℝ} (hs : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) :
    Continuous (cosTransform g) ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ r, |cosTransform g r| * (1 + |r|) ^ 3 ≤ C := by
  have hg : Continuous g := hs.continuous
  let F : SchwartzMap ℝ ℂ := (hc.comp_left (g := Complex.ofReal) Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp hs)
  have hcos : ∀ r, cosTransform g r = ((SchwartzMap.fourierTransformCLM ℂ F) (r / (2 * π))).re := by
    intro r
    rw [cosTransform_eq_fourier hg hc r]
    rfl
  set G := SchwartzMap.fourierTransformCLM ℂ F with hG
  refine ⟨?_, ?_⟩
  · have : cosTransform g = fun r => (G (r / (2 * π))).re := funext hcos
    rw [this]
    exact Complex.continuous_re.comp (G.continuous.comp (by fun_prop))
  · obtain ⟨C0, hC0⟩ := G.decay 0 0
    obtain ⟨C3, hC3⟩ := G.decay 3 0
    refine ⟨343 * 4 * (C0 + C3), ?_, fun r => ?_⟩
    · have := hC0.1
      have := hC3.1
      positivity
    · set x : ℝ := r / (2 * π) with hx
      have h0 := hC0.2 x
      have h3 := hC3.2 x
      simp only [norm_iteratedFDeriv_zero, pow_zero, one_mul, Real.norm_eq_abs] at h0 h3
      have hpi : π < 7 / 2 := by
        have := Real.pi_lt_d2
        norm_num at this ⊢
        linarith
      have hpi0 := Real.pi_pos
      have hr : |r| = 2 * π * |x| := by
        rw [hx, abs_div, abs_of_pos (by positivity : (0:ℝ) < 2 * π)]
        field_simp
      have h1 : 1 + |r| ≤ 7 * (1 + |x|) := by
        rw [hr]; nlinarith [abs_nonneg x]
      have h1' : (1 + |r|) ^ 3 ≤ 343 * (1 + |x|) ^ 3 := by
        calc (1 + |r|) ^ 3 ≤ (7 * (1 + |x|)) ^ 3 := by
              apply pow_le_pow_left₀ (by positivity) h1
          _ = 343 * (1 + |x|) ^ 3 := by ring
      have h2 : (1 + |x|) ^ 3 ≤ 4 * (1 + |x| ^ 3) := by
        nlinarith [mul_nonneg (sq_nonneg (|x| - 1)) (by positivity : (0:ℝ) ≤ 1 + |x|)]
      have hcr : |cosTransform g r| ≤ ‖G x‖ := by
        rw [hcos r]; exact Complex.abs_re_le_norm _
      have hn : 0 ≤ ‖G x‖ := norm_nonneg _
      calc |cosTransform g r| * (1 + |r|) ^ 3 ≤ ‖G x‖ * (343 * (1 + |x|) ^ 3) := by
            apply mul_le_mul hcr h1' (by positivity) hn
        _ ≤ ‖G x‖ * (343 * (4 * (1 + |x| ^ 3))) := by
            gcongr
        _ = 343 * 4 * (‖G x‖ + |x| ^ 3 * ‖G x‖) := by ring
        _ ≤ 343 * 4 * (C0 + C3) := by
            gcongr

/-- The Weil archimedean weight is Mathlib's digamma at `¼ + ir/2`. -/
lemma archWeight_eq_digamma (r : ℝ) :
    archWeight r = (Complex.digamma (1 / 4 + ((r / 2 : ℝ) : ℂ) * I)).re := rfl

/-- **The digamma bound** `|Re ψ(¼ + ir/2)| ≤ (59 + |γ|) + log(|r|/2 + 2)`, from the sharp positive-strip estimate
`BrandtBridge.Ostmann.sharp_digamma_strip`. -/
theorem archWeight_abs_le (r : ℝ) :
    |archWeight r| ≤ (59 + |Real.eulerMascheroniConstant|) + Real.log (|r| / 2 + 2) := by
  set z : ℂ := 1 / 4 + ((r / 2 : ℝ) : ℂ) * I with hz
  have hre : z.re = 1 / 4 := by simp [hz]
  have him : z.im = r / 2 := by simp [hz]
  have h := BrandtBridge.Ostmann.sharp_digamma_strip z (by rw [hre]; norm_num) (by rw [hre]; norm_num)
  rw [him, abs_div, abs_two] at h
  have h1 : ‖Complex.digamma z‖ ≤ Real.log (|r| / 2 + 2) + (59 + |Real.eulerMascheroniConstant|) := by
    have hx : (1 : ℝ) ≤ |r| / 2 + 2 := by linarith [abs_nonneg r]
    have hL : ‖((Real.log (|r| / 2 + 2) : ℝ) : ℂ)‖ = Real.log (|r| / 2 + 2) := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hx)]
    calc ‖Complex.digamma z‖ = ‖(Complex.digamma z - ((Real.log (|r| / 2 + 2) : ℝ) : ℂ)) +
          ((Real.log (|r| / 2 + 2) : ℝ) : ℂ)‖ := by rw [sub_add_cancel]
      _ ≤ ‖Complex.digamma z - ((Real.log (|r| / 2 + 2) : ℝ) : ℂ)‖ +
          ‖((Real.log (|r| / 2 + 2) : ℝ) : ℂ)‖ := norm_add_le _ _
      _ ≤ _ := by rw [hL]; linarith
  rw [archWeight_eq_digamma]
  calc |(Complex.digamma z).re| ≤ ‖Complex.digamma z‖ := Complex.abs_re_le_norm _
    _ ≤ _ := by linarith

/-- The archimedean weight is continuous (`Γ` is holomorphic and nonzero on `Re > 0`). -/
lemma continuous_archWeight : Continuous archWeight := by
  have hD : DifferentiableOn ℂ Complex.Gamma {z : ℂ | 0 < z.re} := by
    intro z hz
    apply DifferentiableAt.differentiableWithinAt
    apply Complex.differentiableAt_Gamma
    intro m hm
    have : (0 : ℝ) < z.re := hz
    rw [hm] at this
    simp at this
    linarith [(Nat.cast_nonneg m : (0:ℝ) ≤ m)]
  have hopen : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hA := (hD.analyticOnNhd hopen).deriv
  have hdig : ContinuousOn (fun z => deriv Complex.Gamma z / Complex.Gamma z) {z : ℂ | 0 < z.re} :=
    hA.continuousOn.div (hD.continuousOn) (fun z hz => Complex.Gamma_ne_zero_of_re_pos hz)
  have hline : Continuous (fun r : ℝ => (1 / 4 : ℂ) + ((r / 2 : ℝ) : ℂ) * I) := by fun_prop
  have hmem : ∀ r : ℝ, (1 / 4 : ℂ) + ((r / 2 : ℝ) : ℂ) * I ∈ {z : ℂ | 0 < z.re} := by
    intro r; simp
  have := (hdig.comp_continuous hline hmem)
  exact Complex.continuous_re.comp this

/-- **The linear envelope** `|Re ψ(¼ + ir/2)| ≤ K (1 + |r|)`. -/
lemma archWeight_abs_le_linear (r : ℝ) :
    |archWeight r| ≤ (60 + |Real.eulerMascheroniConstant|) * (1 + |r|) := by
  have h := archWeight_abs_le r
  have hl : Real.log (|r| / 2 + 2) ≤ |r| / 2 + 2 - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  have hγ := abs_nonneg Real.eulerMascheroniConstant
  have hr := abs_nonneg r
  nlinarith

lemma integrable_of_bounds {a b : ℝ → ℝ} (ha : Continuous a) (hb : Continuous b) (C K : ℝ)
    (hC : ∀ r, |a r| * (1 + |r|) ^ 3 ≤ C) (hK : ∀ r, |b r| ≤ K * (1 + |r|)) :
    Integrable (fun r => a r * b r) := by
  have hint : Integrable (fun r : ℝ => (1 + ‖r‖) ^ (-(2:ℝ))) := by
    apply integrable_one_add_norm
    simp
  refine Integrable.mono' (hint.const_mul (C * K)) (ha.aestronglyMeasurable.mul hb.aestronglyMeasurable) ?_
  refine Filter.Eventually.of_forall (fun r => ?_)
  have hpos : 0 < 1 + |r| := by positivity
  have h1 : (1 + ‖r‖) ^ (-(2:ℝ)) = ((1 + |r|) ^ 2)⁻¹ := by
    rw [Real.norm_eq_abs, Real.rpow_neg hpos.le]
    norm_cast
  rw [h1, Real.norm_eq_abs, abs_mul]
  have hC' : |a r| ≤ C / (1 + |r|) ^ 3 := by
    rw [le_div_iff₀ (by positivity)]; exact hC r
  have hCn : 0 ≤ C := le_trans (by positivity) (hC r)
  have hKn : 0 ≤ K := by
    have := hK 0
    simp at this
    linarith [abs_nonneg (b 0)]
  calc |a r| * |b r| ≤ (C / (1 + |r|) ^ 3) * (K * (1 + |r|)) :=
        mul_le_mul hC' (hK r) (abs_nonneg _) (by positivity)
    _ = C * K * ((1 + |r|) ^ 2)⁻¹ := by field_simp

/-- **The archimedean integrand of a test function is integrable.** `IsTest f` gives Schwartz decay of the cosine
transform (`cosTransform_decay`, order 3 suffices), and `Re ψ(¼ + ir/2)` grows like `log |r|`
(`archWeight_abs_le`, from `BrandtBridge.Ostmann.sharp_digamma_strip`; the linear envelope suffices). No hypothesis on the
digamma bound is needed. -/
theorem archIntegrable_of_isTest (f : ℝ → ℝ) (hf : IsTest f) : ArchIntegrable f := by
  obtain ⟨hcont, C, _, hC⟩ := cosTransform_decay hf.1 hf.2
  exact integrable_of_bounds hcont continuous_archWeight C _ hC archWeight_abs_le_linear

/-- The convolution square of a test function is a test function. -/
theorem isTest_conv {g : ℝ → ℝ} (hg : IsTest g) : IsTest (conv g g) := by
  rw [conv_eq_convolution]
  have hneg : ContDiff ℝ ∞ (fun t : ℝ => g (-t)) := hg.1.comp contDiff_neg
  have hnegc : HasCompactSupport (fun t : ℝ => g (-t)) := hg.2.comp_homeomorph (Homeomorph.neg ℝ)
  refine ⟨?_, hg.2.convolution (ContinuousLinearMap.lsmul ℝ ℝ) hnegc⟩
  exact hnegc.contDiff_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ)
    (hg.1.continuous.locallyIntegrable) hneg

/-- **`ArchIntegrable` of every convolution square**: the `harch` hypothesis of `weilPositive_of_sectors`. -/
theorem archIntegrable_conv {g : ℝ → ℝ} (hg : IsTest g) : ArchIntegrable (conv g g) :=
  archIntegrable_of_isTest _ (isTest_conv hg)

end Arch

end Bridge.FreeItems

end

end BrandtBridge

#print axioms BrandtBridge.DigammaSeries.hasSum_digamma_of_re_pos
#print axioms BrandtBridge.Ostmann.sharp_digamma_strip
#print axioms BrandtBridge.Bridge.FreeItems.logDeriv_F_conductor
#print axioms BrandtBridge.Bridge.FreeItems.archWeight_abs_le
#print axioms BrandtBridge.Bridge.FreeItems.archIntegrable_of_isTest
#print axioms BrandtBridge.Bridge.FreeItems.archIntegrable_conv
