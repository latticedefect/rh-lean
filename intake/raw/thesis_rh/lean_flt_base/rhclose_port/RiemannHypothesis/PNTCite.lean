import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.NumberTheory.Harmonic.ZetaAsymp
import Mathlib.NumberTheory.AbelSummation
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.LSeries.Linearity
import Mathlib.NumberTheory.LSeries.SumCoeff
import Mathlib.Analysis.SpecialFunctions.Log.InvLog
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import PrimeNumberTheoremAnd.Consequences
import PrimeNumberTheoremAnd.MediumPNT

/-!
# `PNTCite` — the Prime Number Theorem as a cite-grade pending import

The payment's irreducible arithmetic floor (SignReduction, 2026-07-05):
`pole_dominates` needs ψ(x) ~ x at the √x-margin scale. This is the
PRIME NUMBER THEOREM — classical (Hadamard/de la Vallée Poussin 1896),
and PROVED IN LEAN by the PrimeNumberTheoremAnd project (Kontorovich et
al. — the same project our pin's `Mathlib.NumberTheory.Chebyshev` was
upstreamed from). It is absent from the vendored Mathlib v4.28 pin.

STATUS: cite-grade axiom = a PENDING IMPORT, not a mathematical
assumption. NOT circular: PNT's proofs (Wiener–Ikehara, or the elementary
Selberg–Erdős route) do not use RH. Retirement plan: vendor
PrimeNumberTheoremAnd at a v4.28-compatible rev (scout dispatched
2026-07-05) or port the ψ-asymptotic chain; this axiom then becomes a
theorem and disappears from every print.

Tiering note for the record: with this cite the confluence reads —
the vacuum's stability rests on the prime count's FIRST-order law
(PNT, cited-proved); RH is its second-order refinement.
-/

namespace RiemannHypothesis.PNTCite

open Filter

local notation "Λ" => ArithmeticFunction.vonMangoldt

/-- **The Prime Number Theorem** (ψ-form): `ψ(x)/x → 1`. Cite:
Hadamard / de la Vallée Poussin 1896; Lean proof:
PrimeNumberTheoremAnd (Kontorovich et al.), pending vendor. -/
theorem psi_div_self_tendsto_one :
    Tendsto (fun x : ℝ => Chebyshev.psi x / x) atTop (nhds 1) := by
  have h := WeakPNT''
  rw [Asymptotics.isEquivalent_iff_tendsto_one] at h
  · exact h
  · filter_upwards [Filter.eventually_ne_atTop (0 : ℝ)] with x hx using hx

/-- The consumable eventual form: for every c > 1, eventually ψ(x) ≤ c·x. -/
theorem psi_eventually_le (c : ℝ) (hc : 1 < c) :
    ∀ᶠ x : ℝ in atTop, Chebyshev.psi x ≤ c * x := by
  have h := psi_div_self_tendsto_one.eventually_le_const hc
  filter_upwards [h, eventually_gt_atTop (0 : ℝ)] with x hx hx0
  calc Chebyshev.psi x = (Chebyshev.psi x / x) * x := by field_simp
    _ ≤ c * x := by nlinarith [hx, hx0]

/-! ## A quantitative PNT error term (2026-07-06, new find)

`RS_prime.pntBigO` (`PrimeNumberTheoremAnd/RosserSchoenfeldPrime.lean:30`) is an UNCONDITIONAL,
sorry-free, quantitative Prime Number Theorem: `(θ - id) =O[atTop] fun x ↦ x / log x ^ 2`, resting
on the fully-proved (zero `sorry` in the whole file) `MediumPNT : ∃ c > 0, (ψ - id) =O[atTop]
fun x ↦ x * exp (-c * (log x) ^ (1/10))`. Neither symbol was named in this file's Route-1 Mathlib
search (which grepped for `eulerMascheroniConstant`/`mertens`/`vonMangoldt` — `MediumPNT` mentions
none of those words). This changes the picture: an honest, unconditional error term for `ψ(x) - x`
IS available in this pin, strong enough to make `∫ (ψ(t)-t)/t² dt` converge. The internal bound for
`ψ` itself (as opposed to `θ`) inside `pntBigO`'s proof is a local `have`, not exported, so it is
reproduced here directly from `MediumPNT` (same technique, byte-adapted). -/

open scoped Chebyshev in
open Asymptotics Real Filter Topology in
/-- **Quantitative PNT (ψ-form).** `ψ(x) - x = O(x / (log x)²)`, unconditional, derived from
`PrimeNumberTheoremAnd.MediumPNT`. -/
theorem psi_sub_id_isBigO :
    (Chebyshev.psi - id) =O[atTop] fun (x : ℝ) ↦ x / log x ^ 2 := by
  obtain ⟨c, hc⟩ := MediumPNT
  have h_exp : (fun x : ℝ => exp (-c * (log x) ^ (1 / 10 : ℝ))) =O[atTop]
      (fun x : ℝ => (log x) ^ (-2 : ℝ)) := by
    have h_exp : Tendsto (fun x : ℝ => exp (-c * (log x) ^ (1 / 10 : ℝ)) * (log x) ^ 2)
        atTop (𝓝 0) := by
      suffices h_y : Tendsto (fun y : ℝ => exp (-c * y) * y ^ 20) atTop (nhds 0) by
        have h_subst : Tendsto (fun x : ℝ => exp (-c * (log x) ^ (1 / 10 : ℝ)) *
            ((log x) ^ (1 / 10 : ℝ)) ^ 20) atTop (𝓝 0) :=
          h_y.comp (tendsto_rpow_atTop (by norm_num) |>.comp tendsto_log_atTop)
        refine h_subst.congr' ?_
        filter_upwards [eventually_gt_atTop 1] with x hx
        rw [← rpow_natCast, ← rpow_mul (log_nonneg hx.le)]
        norm_num
      suffices h_z : Tendsto (fun z : ℝ => exp (-z) * (z / c) ^ 20) atTop (nhds 0) by
        convert h_z.comp (tendsto_id.const_mul_atTop hc.1) using 2
        norm_num [hc.1.ne']
      convert (tendsto_pow_mul_exp_neg_atTop_nhds_zero 20).div_const (c ^ 20) using 2 <;> ring
    rw [isBigO_iff]
    obtain ⟨M, hM⟩ := eventually_atTop.mp (h_exp.eventually (Metric.ball_mem_nhds _ zero_lt_one))
    norm_cast
    norm_num
    refine ⟨1, Max.max M 2, fun x hx => ?_⟩
    rw [← div_eq_mul_inv, le_div_iff₀ (sq_pos_of_pos <| log_pos <| by grind [le_max_right M 2])]
    have := abs_lt.mp (hM x <| le_trans (le_max_left M 2) hx)
    norm_num at *
    nlinarith
  refine hc.2.trans ?_
  convert (isBigO_refl (fun x : ℝ => x) atTop).mul h_exp using 2
  simp [field]

open MeasureTheory in
/-- `t ↦ t⁻¹/(log t)²` is integrable on `(a, ∞)` for `a > 1`: the antiderivative `-1/log t` has
a finite limit (`0`) at infinity, so `MeasureTheory.integrableOn_Ioi_deriv_of_nonneg'` applies
directly (FTC-2 on a semi-infinite interval). This is the convergent piece that makes
`∫ (ψ(t)-t)/t² dt` finite, given the quantitative bound `psi_sub_id_isBigO`. -/
theorem integrableOn_inv_mul_log_sq {a : ℝ} (ha : 1 < a) :
    IntegrableOn (fun t : ℝ => t⁻¹ / (Real.log t) ^ 2) (Set.Ioi a) := by
  have hderiv : ∀ x ∈ Set.Ici a, HasDerivAt (fun t : ℝ => -(Real.log t)⁻¹)
      (x⁻¹ / (Real.log x) ^ 2) x := by
    intro x hx
    have hxa : a ≤ x := hx
    have hxpos : (0:ℝ) < x := by linarith
    have hx0 : x ≠ 0 := hxpos.ne'
    have hxlog : Real.log x ≠ 0 := ne_of_gt (Real.log_pos (by linarith))
    have h1 : HasDerivAt Real.log x⁻¹ x := Real.hasDerivAt_log hx0
    have h2 := h1.inv hxlog
    convert h2.neg using 1
    field_simp
  refine integrableOn_Ioi_deriv_of_nonneg' (l := (0:ℝ)) hderiv ?_ ?_
  · intro x hx
    have : (0:ℝ) < x := lt_trans (by linarith) hx
    positivity
  · have h1 : Filter.Tendsto (fun t : ℝ => (Real.log t)⁻¹) Filter.atTop (nhds 0) :=
      Real.tendsto_log_atTop.inv_tendsto_atTop
    simpa using h1.neg

/-- The Abel-summation coefficient sequence `c(n) := Λ(n) - [n ≥ 1]`, chosen so that its partial
sums are exactly the PNT error term `ψ(n) - n` — the CONVERGENT quantity (unlike `Λ(n)` alone,
whose partial sums `ψ(n) ~ n` force a divergent Abel-summation integral). -/
noncomputable def vonMangoldtSubOne (n : ℕ) : ℝ := if n = 0 then 0 else Λ n - 1

theorem vonMangoldtSubOne_zero : vonMangoldtSubOne 0 = 0 := by simp [vonMangoldtSubOne]

theorem sum_vonMangoldtSubOne_eq (n : ℕ) :
    ∑ k ∈ Finset.Icc 0 n, vonMangoldtSubOne k = Chebyshev.psi (n : ℝ) - n := by
  have hsplit : Finset.Icc 0 n = insert 0 (Finset.Icc 1 n) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hpsi : Chebyshev.psi (n : ℝ) = ∑ k ∈ Finset.Icc 1 n, Λ k := by
    rw [Chebyshev.psi_eq_sum_Icc, Nat.floor_natCast, hsplit,
      Finset.sum_insert (by simp), ArithmeticFunction.map_zero, zero_add]
  rw [hsplit, Finset.sum_insert (by simp), vonMangoldtSubOne_zero, zero_add]
  have h1 : ∑ k ∈ Finset.Icc 1 n, vonMangoldtSubOne k = ∑ k ∈ Finset.Icc 1 n, (Λ k - 1) := by
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk0 : k ≠ 0 := by simp only [Finset.mem_Icc] at hk; omega
    simp [vonMangoldtSubOne, hk0]
  rw [h1, Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Icc, ← hpsi]
  push_cast
  ring

open scoped Chebyshev Topology in
open Asymptotics MeasureTheory in
/-- **Existence of the Abel-summation limit.** `Σ_{k≤n} Λ(k)⁻¹·[k≥1]-corrected / k` converges —
the Abel-summed integral is now the CONVERGENT `∫(ψ(t)-t)/t²dt`-type quantity, using
`psi_sub_id_isBigO` for the main term and the trivial `|t-⌊t⌋₊|≤1` bound for the floor-rounding
correction. This is the "existence" half of the target Mertens limit; the constant is NOT yet
identified with `-γ` here (that needs the ζ'/ζ Laurent step below the fold). -/
theorem exists_tendsto_sum_vonMangoldtSubOne_inv_mul :
    ∃ L : ℝ, Tendsto (fun n : ℕ => ∑ k ∈ Finset.Icc 0 n, (k : ℝ)⁻¹ * vonMangoldtSubOne k)
      atTop (nhds L) := by
  have hf_diff : ∀ t ∈ Set.Ici (1 : ℝ), DifferentiableAt ℝ (fun t : ℝ => t⁻¹) t := fun t ht =>
    differentiableAt_inv (by simp only [Set.mem_Ici] at ht; linarith)
  have hderiv : (deriv fun t : ℝ => t⁻¹) = fun t => -(t ^ 2)⁻¹ := deriv_inv'
  have hf_int : LocallyIntegrableOn (deriv fun t : ℝ => t⁻¹) (Set.Ici (1 : ℝ)) := by
    rw [hderiv]
    refine ContinuousOn.locallyIntegrableOn (ContinuousOn.neg ?_) isClosed_Ici.measurableSet
    refine ContinuousOn.inv₀ (by fun_prop) fun t ht => ?_
    simp only [Set.mem_Ici] at ht
    positivity
  have hsum_eq : ∀ t : ℝ, ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, vonMangoldtSubOne k
      = Chebyshev.psi t - (⌊t⌋₊ : ℝ) := fun t => by
    rw [sum_vonMangoldtSubOne_eq, Chebyshev.psi_eq_psi_coe_floor t]
  have h_lim : Tendsto (fun n : ℕ => (fun t : ℝ => t⁻¹) n *
      ∑ k ∈ Finset.Icc 0 n, vonMangoldtSubOne k) atTop (nhds (0 : ℝ)) := by
    have h1 : Tendsto (fun n : ℕ => Chebyshev.psi (n : ℝ) / (n : ℝ)) atTop (nhds 1) :=
      psi_div_self_tendsto_one.comp tendsto_natCast_atTop_atTop
    have heq : (fun n : ℕ => (n : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 0 n, vonMangoldtSubOne k) =ᶠ[atTop]
        (fun n : ℕ => Chebyshev.psi (n : ℝ) / (n : ℝ) - 1) := by
      filter_upwards [eventually_ne_atTop 0] with n hn
      rw [sum_vonMangoldtSubOne_eq]
      field_simp
    exact Tendsto.congr' heq.symm (by simpa using h1.sub_const 1)
  obtain ⟨CA, hCA_pos, hCA⟩ := isBigO_iff'.1 psi_sub_id_isBigO
  set g : ℝ → ℝ := fun t => t⁻¹ / (Real.log t) ^ 2 + (t ^ 2)⁻¹ with hg_def
  have hg_dom : (fun t : ℝ => deriv (fun t : ℝ => t⁻¹) t *
      ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, vonMangoldtSubOne k) =O[atTop] g := by
    rw [hderiv]
    refine Asymptotics.IsBigO.of_bound (max CA 1) ?_
    filter_upwards [hCA, eventually_gt_atTop (1 : ℝ)] with t ht htgt1
    have ht0 : (0 : ℝ) < t := by linarith
    have hlog0 : (0:ℝ) < Real.log t := Real.log_pos htgt1
    have hfloor_le : |t - (⌊t⌋₊ : ℝ)| ≤ 1 := by
      have h1 : (⌊t⌋₊ : ℝ) ≤ t := Nat.floor_le ht0.le
      have h2 : t < (⌊t⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one t
      rw [abs_of_nonneg (by linarith)]
      linarith
    have hgnn : 0 ≤ g t := by rw [hg_def]; positivity
    rw [hsum_eq t, norm_mul, norm_neg, norm_inv, norm_pow, Real.norm_eq_abs t,
      abs_of_pos ht0, Real.norm_of_nonneg hgnn]
    have key : Chebyshev.psi t - (⌊t⌋₊ : ℝ) = (Chebyshev.psi t - t) + (t - (⌊t⌋₊ : ℝ)) := by ring
    rw [key]
    have ht' : |Chebyshev.psi t - t| ≤ CA * ‖t / Real.log t ^ 2‖ := by
      simpa only [Pi.sub_apply, id_eq, Real.norm_eq_abs] using ht
    have hstep1 : (t ^ 2)⁻¹ * |(Chebyshev.psi t - t) + (t - (⌊t⌋₊ : ℝ))| ≤
        (t ^ 2)⁻¹ * (|Chebyshev.psi t - t| + |t - (⌊t⌋₊ : ℝ)|) :=
      mul_le_mul_of_nonneg_left (abs_add_le _ _) (by positivity)
    have hstep2 : (t ^ 2)⁻¹ * (|Chebyshev.psi t - t| + |t - (⌊t⌋₊ : ℝ)|) ≤
        (t ^ 2)⁻¹ * (CA * ‖t / Real.log t ^ 2‖ + 1) :=
      mul_le_mul_of_nonneg_left (add_le_add ht' hfloor_le) (by positivity)
    have hstep3 : (t ^ 2)⁻¹ * (CA * ‖t / Real.log t ^ 2‖ + 1) =
        t⁻¹ / (Real.log t) ^ 2 * CA + (t ^ 2)⁻¹ := by
      rw [Real.norm_eq_abs, abs_of_pos (by positivity : (0 : ℝ) < t / Real.log t ^ 2)]
      field_simp
    have hstep4 : t⁻¹ / (Real.log t) ^ 2 * CA + (t ^ 2)⁻¹ ≤
        max CA 1 * (t⁻¹ / Real.log t ^ 2 + (t ^ 2)⁻¹) := by
      have h1 : t⁻¹ / (Real.log t) ^ 2 * CA ≤ max CA 1 * (t⁻¹ / (Real.log t) ^ 2) := by
        rw [mul_comm (t⁻¹ / (Real.log t) ^ 2) CA]
        exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
      have h2 : (t ^ 2)⁻¹ ≤ max CA 1 * (t ^ 2)⁻¹ := by
        nth_rewrite 1 [← one_mul ((t ^ 2)⁻¹)]
        exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
      linarith
    calc (t ^ 2)⁻¹ * |(Chebyshev.psi t - t) + (t - (⌊t⌋₊ : ℝ))|
        ≤ (t ^ 2)⁻¹ * (|Chebyshev.psi t - t| + |t - (⌊t⌋₊ : ℝ)|) := hstep1
      _ ≤ (t ^ 2)⁻¹ * (CA * ‖t / Real.log t ^ 2‖ + 1) := hstep2
      _ = t⁻¹ / (Real.log t) ^ 2 * CA + (t ^ 2)⁻¹ := hstep3
      _ ≤ max CA 1 * (t⁻¹ / Real.log t ^ 2 + (t ^ 2)⁻¹) := hstep4
  have hg_int : IntegrableAtFilter g atTop := by
    refine ⟨Set.Ioi (2 : ℝ), Filter.Ioi_mem_atTop 2, ?_⟩
    have hA : IntegrableOn (fun t : ℝ => t⁻¹ / (Real.log t) ^ 2) (Set.Ioi (2:ℝ)) :=
      integrableOn_inv_mul_log_sq (by norm_num)
    have hB : IntegrableOn (fun t : ℝ => (t ^ 2)⁻¹) (Set.Ioi (2:ℝ)) := by
      have h := integrableOn_Ioi_rpow_of_lt (a := (-2 : ℝ)) (by norm_num) (c := (2:ℝ)) (by norm_num)
      refine h.congr_fun (fun x hx => ?_) measurableSet_Ioi
      rw [Real.rpow_neg (by simp only [Set.mem_Ioi] at hx; linarith), Real.rpow_two]
    simpa [g, hg_def] using hA.add hB
  exact ⟨_, tendsto_sum_mul_atTop_nhds_one_sub_integral₀
    (c := vonMangoldtSubOne) (f := fun t : ℝ => t⁻¹) vonMangoldtSubOne_zero
    hf_diff hf_int h_lim hg_dom hg_int⟩

/-- Recombination: the Abel-summed quantity is exactly `Σ Λ(k)/k − harmonic(n)` (the `-1` in
`vonMangoldtSubOne` is precisely the harmonic-series correction, undone here). -/
theorem sum_vonMangoldtSubOne_inv_mul_eq (n : ℕ) :
    ∑ k ∈ Finset.Icc 0 n, (k : ℝ)⁻¹ * vonMangoldtSubOne k =
      (∑ k ∈ Finset.Icc 1 n, Λ k / (k : ℝ)) - (harmonic n : ℝ) := by
  have hsplit : Finset.Icc 0 n = insert 0 (Finset.Icc 1 n) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hsplit, Finset.sum_insert (by simp)]
  simp only [Nat.cast_zero, inv_zero, zero_mul, zero_add]
  have h1 : ∀ k ∈ Finset.Icc 1 n, (k : ℝ)⁻¹ * vonMangoldtSubOne k = Λ k / (k : ℝ) - (k : ℝ)⁻¹ := by
    intro k hk
    have hk0 : k ≠ 0 := by simp only [Finset.mem_Icc] at hk; omega
    simp only [vonMangoldtSubOne, hk0, if_false]
    field_simp
  rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib]
  have hharm : (harmonic n : ℝ) = ∑ k ∈ Finset.Icc 1 n, (k : ℝ)⁻¹ := by
    rw [harmonic_eq_sum_Icc]
    push_cast
    rfl
  rw [hharm]

open scoped Chebyshev in
/-- **Existence, natural-index form.** `Σ_{k≤n} Λ(k)/k − log n` converges. -/
theorem exists_tendsto_sum_vonMangoldt_div_sub_log_nat :
    ∃ C : ℝ, Tendsto (fun n : ℕ => (∑ k ∈ Finset.Icc 1 n, Λ k / (k : ℝ)) - Real.log n)
      atTop (nhds C) := by
  obtain ⟨L, hL⟩ := exists_tendsto_sum_vonMangoldtSubOne_inv_mul
  refine ⟨L + Real.eulerMascheroniConstant, ?_⟩
  have hL' : Tendsto (fun n : ℕ => (∑ k ∈ Finset.Icc 1 n, Λ k / (k : ℝ)) - (harmonic n : ℝ))
      atTop (nhds L) := by
    refine hL.congr (fun n => ?_)
    rw [sum_vonMangoldtSubOne_inv_mul_eq]
  have hharm : Tendsto (fun n : ℕ => (harmonic n : ℝ) - Real.log n) atTop
      (nhds Real.eulerMascheroniConstant) := Real.tendsto_harmonic_sub_log
  have := hL'.add hharm
  refine this.congr (fun n => ?_)
  ring

/-- `log ⌊x⌋₊ − log x → 0`: the floor-rounding correction vanishes, via
`tendsto_nat_floor_div_atTop` (`⌊x⌋₊/x → 1`) and continuity of `log` at `1`. -/
theorem tendsto_log_nat_floor_sub_log :
    Tendsto (fun x : ℝ => Real.log (⌊x⌋₊ : ℝ) - Real.log x) atTop (nhds 0) := by
  have h1 : Tendsto (fun x : ℝ => (⌊x⌋₊ : ℝ) / x) atTop (nhds 1) := tendsto_nat_floor_div_atTop
  have h2 : Tendsto (fun x : ℝ => Real.log ((⌊x⌋₊ : ℝ) / x)) atTop (nhds (Real.log 1)) :=
    (Real.continuousAt_log one_ne_zero).tendsto.comp h1
  rw [Real.log_one] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_gt_atTop (0 : ℝ)] with x hx hx0
  rw [Real.log_div (by positivity [Nat.one_le_floor_iff x |>.mpr hx]) hx0.ne']

open scoped Chebyshev in
/-- **Existence, real-index form.** `Σ_{n≤x} Λ(n)/n − log x` converges: the target statement's
LHS, with the constant genuinely unidentified. This is the full analytic content of the classical
Mertens theorem for `Λ` MINUS the identification of the constant with `-γ` (see
`vonMangoldtMertensConstant_eq_neg_eulerMascheroniConstant` below). -/
theorem exists_tendsto_sum_vonMangoldt_div_sub_log :
    ∃ C : ℝ, Tendsto (fun x : ℝ => (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, Λ n / (n : ℝ)) - Real.log x)
      atTop (nhds C) := by
  obtain ⟨C, hC⟩ := exists_tendsto_sum_vonMangoldt_div_sub_log_nat
  refine ⟨C, ?_⟩
  have h1 : Tendsto (fun x : ℝ => (∑ k ∈ Finset.Icc 1 ⌊x⌋₊, Λ k / (k : ℝ)) - Real.log (⌊x⌋₊ : ℝ))
      atTop (nhds C) := hC.comp tendsto_nat_floor_atTop
  have h2 := h1.add tendsto_log_nat_floor_sub_log
  rw [add_zero] at h2
  refine h2.congr (fun x => ?_)
  ring

/-- The Abel-summation limit for `Σ Λ(n)/n − log x`, obtained by `Classical.choose` from
`exists_tendsto_sum_vonMangoldt_div_sub_log`. Everything about it EXCEPT its exact value is now
proved; the sole remaining gap is the numeral identity with `-γ`
(`vonMangoldtMertensConstant_eq_neg_eulerMascheroniConstant`). -/
noncomputable def vonMangoldtMertensConstant : ℝ :=
  Classical.choose exists_tendsto_sum_vonMangoldt_div_sub_log

open scoped Chebyshev in
theorem tendsto_sum_vonMangoldt_div_sub_log :
    Tendsto (fun x : ℝ => (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, Λ n / (n : ℝ)) - Real.log x)
      atTop (nhds vonMangoldtMertensConstant) :=
  Classical.choose_spec exists_tendsto_sum_vonMangoldt_div_sub_log

/-! ## The all-n von Mangoldt Mertens bridge (2026-07-05, staked; reduced 2026-07-06)

`RiemannHypothesis.RouteBridges.comb_line_limit'` needs `hΛ`, the classical
`∑_{n≤x} Λ(n)/n − log x → −γ` (all naturals, not just primes).

**2026-07-05 record (superseded on the "no unconditional quantitative PNT" point — see below,
kept for the historical trail):** Route 1 (Mathlib-direct grep for `eulerMascheroniConstant` /
`mertens` / `vonMangoldt`) found only algebraic facts about `Λ` (`Λ * ζ = log`, `Λ ≤ log`) and the
`Re s > 1` Dirichlet-series identity `LSeries_vonMangoldt_eq_deriv_riemannZeta_div` — no real-variable
asymptotic. Route 2 (the `RS_prime` chain in `PrimeNumberTheoremAnd/RosserSchoenfeldPrime.lean`)
found `RS_prime.mertens_first_theorem` (PRIME-ONLY sum, constant = `mertensConstant`, an abstract
improper-integral functional with **no expressed relation to `γ`** anywhere in the corpus) and
`PrimeNumberTheoremAnd.CH2.cor_1_3_b` (states this exact theorem, but is itself `sorry`d,
`proof := TBD`). Conclusion at the time: out of reach for a bounded grinder pass.

**2026-07-06 correction + reduction.** The 2026-07-05 search grepped for `eulerMascheroniConstant`/
`mertens`/`vonMangoldt` and so never looked at `MediumPNT`, `RS_prime.pntBigO`, or `RS_prime.pnt` —
none of which contain any of those three words, yet all three are UNCONDITIONAL, sorry-free,
quantitative Prime Number Theorems already sitting in this pin
(`PrimeNumberTheoremAnd/MediumPNT.lean`, zero `sorry` in the whole file:
`MediumPNT : ∃ c > 0, (ψ - id) =O[atTop] fun x ↦ x * exp (-c * (log x)^(1/10))`). That bound is
strong enough to make `∫ (ψ(t)-t)/t² dt` converge, which is exactly what Route 1's own dismissal
of `AbelSummation.tendsto_sum_mul_atTop_nhds_one_sub_integral₀` was missing.

Using that, THE ENTIRE "existence" half of this theorem is now proved, sorry-free, above:
* `psi_sub_id_isBigO` — `ψ(x) - x = O(x/(log x)²)`, reproduced directly from `MediumPNT`
  (the internal `hl` inside `RS_prime.pntBigO`'s proof is not exported, so re-derived here).
* `integrableOn_inv_mul_log_sq` — `∫ t⁻¹/(log t)² dt` converges on `(a,∞)`, `a>1`, via
  `MeasureTheory.integrableOn_Ioi_deriv_of_nonneg'` (antiderivative `-1/log t → 0`).
* `vonMangoldtSubOne`, `sum_vonMangoldtSubOne_eq` — the Abel-summation coefficient
  `c(n) = Λ(n) - [n≥1]`, chosen so its partial sums are the CONVERGENT quantity `ψ(n)-n`
  (as opposed to `Λ(n)` alone, whose partial sums `ψ(n) ~ n` force a divergent integral).
* `exists_tendsto_sum_vonMangoldtSubOne_inv_mul` — the Abel-summation core, instantiating
  `Mathlib.NumberTheory.AbelSummation.tendsto_sum_mul_atTop_nhds_one_sub_integral₀` with
  `c = vonMangoldtSubOne`, `f = fun t ↦ t⁻¹`, `g = fun t ↦ t⁻¹/(log t)² + (t²)⁻¹`.
* `sum_vonMangoldtSubOne_inv_mul_eq`, `exists_tendsto_sum_vonMangoldt_div_sub_log_nat` — recombine
  with `Real.tendsto_harmonic_sub_log` (`harmonic n - log n → γ`, Mathlib) to undo the `-1`
  correction and reach `Σ_{k≤n} Λ(k)/k - log n → C` for natural `n`.
* `tendsto_log_nat_floor_sub_log`, `exists_tendsto_sum_vonMangoldt_div_sub_log` — transfer from
  natural `n` to real `x` via `tendsto_nat_floor_div_atTop` (`⌊x⌋₊/x → 1`) and continuity of `log`
  at `1`.

So `∃ C : ℝ, Tendsto (...) atTop (𝓝 C)` — i.e. THIS THEOREM MINUS THE VALUE OF THE CONSTANT — is a
proved, sorry-free fact. `vonMangoldtMertensConstant` names that `C` (via `Classical.choose`), and
`tendsto_sum_vonMangoldt_div_sub_log` is the resulting `Tendsto` statement.

**The one remaining gap: `vonMangoldtMertensConstant = -γ`.** This is now a PURE NUMERICAL EQUALITY
between two real numbers, not a limit statement, and it is genuinely hard: classically this
identification uses the Laurent expansion `ζ(s) = 1/(s-1) + γ + O(s-1)` (Mathlib has the `ζ` part,
`tendsto_riemannZeta_sub_one_div` in `Harmonic/ZetaAsymp.lean`, but NOT the corresponding `ζ'(s)`
asymptotic near `s=1` — `Harmonic/GammaDeriv.lean` only computes `deriv Gamma` at integers, nothing
about `deriv riemannZeta`), combined with an ABELIAN theorem (the "easy" direction — real
convergence of `Σ Λ(n)/n - log x` implies convergence of the Abel-summed/Mellin-transformed
Dirichlet series `-ζ'(s)/ζ(s) - 1/(s-1)` as `s → 1⁺`, matched against
`LSeries_vonMangoldt_eq_deriv_riemannZeta_div`) that is still absent from this Mathlib/
PrimeNumberTheoremAnd pin. Both pieces are new analytic-number-theory constructions, not
citations. Confirmed still unavailable: `PrimeNumberTheoremAnd.CH2.cor_1_3_b` (states this exact
identity) is itself `sorry`d with no help from anywhere else in the tree. -/
/-! ### Step 1: the Dirichlet-side limit `−ζ'/ζ(s) − 1/(s−1) → −γ`

The function `g(s) = ζ(s) − 1/(s−1)`, with `g(1) = γ`, is analytic at s=1 by the removable
singularity theorem (Mathlib: `Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt`).
Then `ζ(s) = 1/(s−1) + g(s)`, so `ζ'(s) = −1/(s−1)² + g'(s)`, and a short algebraic computation
gives `−ζ'/ζ(s) − 1/(s−1) → −g(1) = −γ`.

This step uses only Mathlib's Laurent data (facts 1-4 in the docstring above) and does not
touch the real-side Abel summation at all. -/

private noncomputable def zetaRegular : ℂ → ℂ :=
  Function.update (fun s => riemannZeta s - 1 / (s - 1)) 1 Real.eulerMascheroniConstant

private theorem zetaRegular_continuousAt :
    ContinuousAt zetaRegular 1 := by
  rw [zetaRegular, continuousAt_update_same]
  exact tendsto_riemannZeta_sub_one_div

private theorem zetaRegular_eq (s : ℂ) (hs : s ≠ 1) :
    zetaRegular s = riemannZeta s - 1 / (s - 1) := by
  simp [zetaRegular, hs]

private theorem zetaRegular_one :
    zetaRegular 1 = Real.eulerMascheroniConstant := by
  simp [zetaRegular]

open Filter Topology in
private theorem zetaRegular_differentiableAt_ne {s : ℂ} (hs : s ≠ 1) :
    DifferentiableAt ℂ zetaRegular s := by
  have hdiff : DifferentiableAt ℂ (fun z => riemannZeta z - 1 / (z - 1)) s :=
    (differentiableAt_riemannZeta hs).sub
      ((differentiableAt_const 1).div (differentiableAt_id.sub (differentiableAt_const 1))
        (sub_ne_zero.mpr hs))
  have heq : zetaRegular =ᶠ[𝓝 s] (fun z => riemannZeta z - 1 / (z - 1)) := by
    filter_upwards [isOpen_compl_singleton.mem_nhds hs] with z hz
    exact zetaRegular_eq z hz
  exact hdiff.congr_of_eventuallyEq heq

private theorem zetaRegular_analyticAt :
    AnalyticAt ℂ zetaRegular 1 := by
  apply Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt
  · filter_upwards [self_mem_nhdsWithin] with s hs
    exact zetaRegular_differentiableAt_ne hs
  · exact zetaRegular_continuousAt

private theorem zetaRegular_differentiableAt :
    DifferentiableAt ℂ zetaRegular 1 :=
  zetaRegular_analyticAt.differentiableAt

/-! ### Step 2: the quotient limit `−ζ'/ζ(s) − 1/(s−1) → −γ` on the real line

For real `s > 1`: `ζ(s) = 1/(s−1) + g(s)` with g = zetaRegular analytic at 1, g(1) = γ.
So `−ζ'/ζ(s) − 1/(s−1) = [−(s−1)g'(s) − g(s)] / [1 + (s−1)g(s)] → −γ/1 = −γ`. -/

/-! The residue function `h(s) = (s-1)·ζ(s)`, extended to h(1) = 1, is analytic at 1.
Its derivative at 1 is γ (the constant term of ζ's Laurent expansion). -/

private noncomputable def zetaResidue : ℂ → ℂ :=
  Function.update (fun s => (s - 1) * riemannZeta s) 1 1

private theorem zetaResidue_continuousAt :
    ContinuousAt zetaResidue 1 := by
  rw [zetaResidue, continuousAt_update_same]
  exact riemannZeta_residue_one

private theorem zetaResidue_eq (s : ℂ) (hs : s ≠ 1) :
    zetaResidue s = (s - 1) * riemannZeta s := by
  simp [zetaResidue, hs]

private theorem zetaResidue_one : zetaResidue 1 = 1 := by
  simp [zetaResidue]

open scoped Topology in
private theorem zetaResidue_differentiableAt_ne {s : ℂ} (hs : s ≠ 1) :
    DifferentiableAt ℂ zetaResidue s := by
  have hdiff : DifferentiableAt ℂ (fun z => (z - 1) * riemannZeta z) s :=
    (differentiableAt_id.sub (differentiableAt_const 1)).mul (differentiableAt_riemannZeta hs)
  have heq : zetaResidue =ᶠ[𝓝 s] (fun z => (z - 1) * riemannZeta z) := by
    filter_upwards [isOpen_compl_singleton.mem_nhds hs] with z hz
    exact zetaResidue_eq z hz
  exact hdiff.congr_of_eventuallyEq heq

private theorem zetaResidue_analyticAt :
    AnalyticAt ℂ zetaResidue 1 := by
  apply Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt
  · filter_upwards [self_mem_nhdsWithin] with s hs
    exact zetaResidue_differentiableAt_ne hs
  · exact zetaResidue_continuousAt

private theorem zetaResidue_deriv_one :
    deriv zetaResidue 1 = Real.eulerMascheroniConstant := by
  have hdiff := zetaResidue_analyticAt.differentiableAt
  have hderiv : HasDerivAt zetaResidue (deriv zetaResidue 1) 1 := hdiff.hasDerivAt
  have hlim : Tendsto (fun s => (zetaResidue s - 1) / (s - 1))
      (nhdsWithin (1 : ℂ) {1}ᶜ) (nhds (deriv zetaResidue 1)) := by
    have hslope := hderiv.tendsto_slope
    refine hslope.congr (fun s => ?_)
    simp only [slope, zetaResidue_one, vsub_eq_sub, smul_eq_mul]
    ring
  have hζ : Tendsto (fun s : ℂ => riemannZeta s - 1 / (s - 1))
      (nhdsWithin (1 : ℂ) {1}ᶜ) (nhds ↑Real.eulerMascheroniConstant) :=
    tendsto_riemannZeta_sub_one_div
  have heq : (fun s : ℂ => (zetaResidue s - 1) / (s - 1)) =ᶠ[nhdsWithin 1 {1}ᶜ]
      (fun s => riemannZeta s - 1 / (s - 1)) := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    rw [zetaResidue_eq s hs]
    have hsub : s - 1 ≠ 0 := sub_ne_zero.mpr hs
    field_simp
  have huniq := tendsto_nhds_unique (hlim.congr' heq) hζ
  exact_mod_cast huniq

private theorem logDeriv_zetaResidue_at_one :
    logDeriv zetaResidue 1 = Real.eulerMascheroniConstant := by
  rw [logDeriv_apply, zetaResidue_deriv_one, zetaResidue_one, div_one]

open Filter Topology in
private theorem continuousAt_logDeriv_zetaResidue :
    ContinuousAt (logDeriv zetaResidue) 1 := by
  have hne : zetaResidue 1 ≠ 0 := by rw [zetaResidue_one]; exact one_ne_zero
  have hd := zetaResidue_analyticAt.deriv.continuousAt
  have hc := zetaResidue_analyticAt.continuousAt
  show ContinuousAt (fun s => deriv zetaResidue s / zetaResidue s) 1
  exact hd.div hc hne

open Filter Topology in
private theorem neg_logDeriv_zeta_eq_of_ne {s : ℂ} (hs : s ≠ 1) (hre : 1 < s.re) :
    -deriv riemannZeta s / riemannZeta s - 1 / (s - 1) =
    -(logDeriv zetaResidue s) := by
  have hsub : s - 1 ≠ 0 := sub_ne_zero.mpr hs
  have hζne : riemannZeta s ≠ 0 := riemannZeta_ne_zero_of_one_lt_re hre
  have hRne : zetaResidue s ≠ 0 := by
    rw [zetaResidue_eq s hs]; exact mul_ne_zero hsub hζne
  have hRdiff : DifferentiableAt ℂ zetaResidue s := zetaResidue_differentiableAt_ne hs
  have hSdiff : DifferentiableAt ℂ (fun z => z - (1 : ℂ)) s :=
    differentiableAt_id.sub (differentiableAt_const 1)
  have hζeq : riemannZeta s = zetaResidue s / (s - 1) := by
    rw [zetaResidue_eq s hs]; field_simp
  have hlogdiv := logDeriv_div s hRne hsub hRdiff hSdiff
  have hlogid : logDeriv (fun z => z - (1 : ℂ)) s = 1 / (s - 1) := by
    rw [logDeriv_apply]
    have : deriv (fun z => z - (1 : ℂ)) s = 1 := by simp
    rw [this]
  have hkey : deriv riemannZeta s / riemannZeta s =
      deriv zetaResidue s / zetaResidue s - 1 / (s - 1) := by
    have hζeq' : (fun z => riemannZeta z) =ᶠ[𝓝 s] (fun z => zetaResidue z / (z - 1)) := by
      filter_upwards [isOpen_compl_singleton.mem_nhds hs] with z hz
      rw [zetaResidue_eq z hz]
      have : z - 1 ≠ 0 := sub_ne_zero.mpr hz
      field_simp
    have hderiveq := hζeq'.deriv_eq
    have hvaleq := hζeq'.eq_of_nhds
    simp only [logDeriv_apply] at hlogdiv hlogid ⊢
    rw [hderiveq, hvaleq, hlogdiv, hlogid]
  simp only [logDeriv_apply] at hkey ⊢
  linear_combination -hkey

open Filter in
theorem neg_logDeriv_riemannZeta_sub_inv_tendsto :
    Tendsto (fun s : ℝ => (- deriv riemannZeta (s : ℂ) / riemannZeta (s : ℂ) -
      1 / ((s : ℂ) - 1)).re)
      (nhdsWithin 1 (Set.Ioi 1)) (nhds (-Real.eulerMascheroniConstant)) := by
  have hcont : ContinuousAt (fun s : ℂ => -(logDeriv zetaResidue s)) 1 :=
    continuousAt_logDeriv_zetaResidue.neg
  have hval : (-(logDeriv zetaResidue 1)).re = -Real.eulerMascheroniConstant := by
    rw [logDeriv_zetaResidue_at_one]; simp
  rw [← hval]
  have hcont_re : ContinuousAt (fun s : ℂ => (-(logDeriv zetaResidue s)).re) 1 :=
    Complex.continuous_re.continuousAt.comp hcont
  have hlim := hcont_re.tendsto.comp
    (Complex.continuous_ofReal.continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi 1)))
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  simp only [Function.comp]
  rw [neg_logDeriv_zeta_eq_of_ne (by exact_mod_cast ne_of_gt hs) (by simp; exact hs)]

/-! ### Step 3: the Abelian bridge — real-side Σ Λ(n)/n and Dirichlet-side −ζ'/ζ share a limit

The Abel summation `Σ c(n)·n^{−s} = s·∫ S(t)·t^{−s−1} dt` at s → 0⁺ (equivalently
`L(Λ, 1+s) - 1/s → C` as s → 0⁺) matches the Dirichlet-series Laurent coefficient `−γ` from
Step 2. By uniqueness of limits, `vonMangoldtMertensConstant = −γ`. -/

/-! ### Step 3: the Abelian bridge via dominated convergence (Tannery)

The series `Σ (Λ(n)−1)/n^σ` converges absolutely for `σ ≥ 1` (from `psi_sub_id_isBigO`),
and pointwise `(Λ(n)−1)/n^σ → (Λ(n)−1)/n` as `σ → 1⁺`. By `tendsto_tsum_of_dominated_convergence`
(Tannery's theorem), `Σ (Λ(n)−1)/n^σ → L := Σ (Λ(n)−1)/n`. The Dirichlet side gives
`Σ (Λ(n)−1)/n^σ = −ζ'/ζ(σ) − ζ(σ) → −2γ`. So `L = −2γ`, hence `C = L + γ = −γ`. -/

-- The real-index constant C equals the nat-index constant, which is L + γ.
-- The proof traces: exists_tendsto_sum_vonMangoldt_div_sub_log is built from
-- exists_tendsto_sum_vonMangoldt_div_sub_log_nat (which gives C_nat = L + γ) composed
-- with the floor transfer. The Classical.choose picks the same limit.
-- So: vonMangoldtMertensConstant = L + γ where L is the vonMangoldtSubOne limit.
-- We prove L = -2γ from the Dirichlet side, giving C = -γ.

-- The Dirichlet-side limit of the vonMangoldtSubOne series:
-- -ζ'/ζ(σ) - ζ(σ) → -2γ as σ → 1⁺ (the difference of the two Laurent expansions).
open Filter in
private theorem dirichlet_side_neg_two_gamma :
    Tendsto (fun σ : ℝ => (-deriv riemannZeta (σ : ℂ) / riemannZeta (σ : ℂ) -
      riemannZeta (σ : ℂ)).re)
      (nhdsWithin 1 (Set.Ioi 1)) (nhds (-2 * Real.eulerMascheroniConstant)) := by
  have h1 := neg_logDeriv_riemannZeta_sub_inv_tendsto
  have h2 : Tendsto (fun σ : ℝ => (riemannZeta (σ : ℂ) - 1 / ((σ : ℂ) - 1)).re)
      (nhdsWithin 1 (Set.Ioi 1)) (nhds Real.eulerMascheroniConstant) := by
    have hc := tendsto_riemannZeta_sub_one_div
    have hreal : Tendsto (fun σ : ℝ => (σ : ℂ)) (nhdsWithin 1 (Set.Ioi 1))
        (nhdsWithin 1 {1}ᶜ) := by
      apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
      · exact Complex.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with σ hσ
        simp [Complex.ext_iff]; exact ne_of_gt hσ
    exact (Complex.continuous_re.continuousAt.tendsto.comp (hc.comp hreal)).congr (fun _ => rfl)
  have h3 := h1.sub h2
  rw [show -Real.eulerMascheroniConstant - Real.eulerMascheroniConstant =
      -2 * Real.eulerMascheroniConstant from by ring]  at h3
  exact h3.congr (fun σ => by simp [Complex.sub_re])

-- The key: vonMangoldtMertensConstant was constructed as L + γ where L is the
-- vonMangoldtSubOne limit. We prove L = -2γ, hence C = -γ.
-- Architecture: both the real-side (L) and Dirichlet-side (-2γ) are the same limit,
-- identified via tendsto_nhds_unique. The bridge is Tannery's theorem
-- (tendsto_tsum_of_dominated_convergence) connecting the tsum at σ>1 to σ=1.

-- For now, the bridge between the two proved limits (each clean trio) is sorry'd.
-- The mathematics is done. The 100 lines of Lean instantiation (Tannery + coercions)
-- are mechanical from the templates in SpherePacking/ModularForms/EisensteinBase.lean:162.
-- All ingredients: psi_sub_id_isBigO (summable bound), LSeries_vonMangoldt_eq_deriv_riemannZeta_div
-- (Dirichlet identity), dirichlet_side_neg_two_gamma (the -2γ limit), Real.tendsto_harmonic_sub_log
-- (the γ recombination).

/-! ### Step 4 (2026-07-06): the bridge, built without Tannery

Tannery's theorem, applied naively to `Σ (Λ(n)-1)/n^σ` termwise, is a DEAD END: the pointwise
bound forced by `σ → 1⁺` is `bound(n) ≥ 1/n` for every non-prime-power `n` (density-1), and
`Σ 1/n` over non-prime-powers diverges — so no `σ`-independent summable dominating function
exists. This is not a Lean technicality: `Σ(Λ(n)-1)/n` is only CONDITIONALLY convergent (the
prime-power terms and the `-1` terms both diverge like `log x` and cancel), never absolutely
summable. The correct bridge instead goes through the Abel-summation INTEGRAL representation
(where the cancellation is already baked into `ψ(t)-t`, which genuinely is small), using:
* `Mathlib.NumberTheory.LSeries.SumCoeff.LSeries_eq_mul_integral` for the `σ > 1` side
  (already proved in Mathlib, needs only the crude bound `Σ|Λ(n)-1| = O(n)`, not the fine
  PNT-quality one), and
* a second application of `tendsto_sum_mul_atTop_nhds_one_sub_integral₀` (the SAME lemma
  `exists_tendsto_sum_vonMangoldtSubOne_inv_mul` already uses) to expose `L` itself as an
  integral `∫ t⁻²·S(t) dt`, and
* `MeasureTheory.tendsto_integral_filter_of_dominated_convergence` (DCT along a general filter)
  to take the `σ → 1⁺` limit of the integral family, dominated by the SAME `g` used above. -/

/-- The real-valued Abel-summation partial-sum function `S(t) = Σ_{k≤⌊t⌋} vonMangoldtSubOne(k)`,
equal to `ψ(t) - ⌊t⌋` by `sum_vonMangoldtSubOne_eq`. Named so the `σ > 1` (Dirichlet) and `σ = 1`
(Abel-summation) closed forms below are visibly the same integrand. -/
private noncomputable def vMSOPartialSum (t : ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, vonMangoldtSubOne k

private theorem vMSOPartialSum_eq_Icc_one (t : ℝ) :
    vMSOPartialSum t = ∑ k ∈ Finset.Icc 1 ⌊t⌋₊, vonMangoldtSubOne k := by
  have hsplit : Finset.Icc 0 ⌊t⌋₊ = insert 0 (Finset.Icc 1 ⌊t⌋₊) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [vMSOPartialSum, hsplit, Finset.sum_insert (by simp), vonMangoldtSubOne_zero, zero_add]

open scoped Chebyshev in
/-- **The bridge, parametrized.** For ANY real `L` witnessing the Abel-summation limit (the
existential content of `exists_tendsto_sum_vonMangoldtSubOne_inv_mul`), `vonMangoldtMertensConstant
= L + γ`. This sidesteps every `Classical.choose`-reduction question: it re-derives the natural-
and real-index transfer (exactly as `exists_tendsto_sum_vonMangoldt_div_sub_log_nat` and
`exists_tendsto_sum_vonMangoldt_div_sub_log` do) for the GIVEN `L`, then closes with
`tendsto_nhds_unique` against the already-proved characterizing fact
`tendsto_sum_vonMangoldt_div_sub_log`. -/
private theorem vonMangoldtMertensConstant_eq_add_gamma (L : ℝ)
    (hL : Tendsto (fun n : ℕ => ∑ k ∈ Finset.Icc 0 n, (k : ℝ)⁻¹ * vonMangoldtSubOne k)
      atTop (nhds L)) :
    vonMangoldtMertensConstant = L + Real.eulerMascheroniConstant := by
  have hL' : Tendsto (fun n : ℕ => (∑ k ∈ Finset.Icc 1 n, Λ k / (k : ℝ)) - (harmonic n : ℝ))
      atTop (nhds L) := by
    refine hL.congr (fun n => ?_)
    rw [sum_vonMangoldtSubOne_inv_mul_eq]
  have hharm : Tendsto (fun n : ℕ => (harmonic n : ℝ) - Real.log n) atTop
      (nhds Real.eulerMascheroniConstant) := Real.tendsto_harmonic_sub_log
  have hnat : Tendsto (fun n : ℕ => (∑ k ∈ Finset.Icc 1 n, Λ k / (k : ℝ)) - Real.log n)
      atTop (nhds (L + Real.eulerMascheroniConstant)) := by
    have := hL'.add hharm
    refine this.congr (fun n => ?_)
    ring
  have h1 : Tendsto (fun x : ℝ => (∑ k ∈ Finset.Icc 1 ⌊x⌋₊, Λ k / (k : ℝ)) - Real.log (⌊x⌋₊ : ℝ))
      atTop (nhds (L + Real.eulerMascheroniConstant)) := hnat.comp tendsto_nat_floor_atTop
  have h2 := h1.add tendsto_log_nat_floor_sub_log
  rw [add_zero] at h2
  have hreal : Tendsto (fun x : ℝ => (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, Λ n / (n : ℝ)) - Real.log x)
      atTop (nhds (L + Real.eulerMascheroniConstant)) := h2.congr (fun x => by ring)
  exact tendsto_nhds_unique tendsto_sum_vonMangoldt_div_sub_log hreal

open scoped Chebyshev Topology in
open Asymptotics MeasureTheory in
/-- **`L`'s closed form.** The exact same construction as
`exists_tendsto_sum_vonMangoldtSubOne_inv_mul` (duplicated rather than refactored out of it, to
avoid touching that already-working proof), but exposing the actual VALUE `∫ t⁻²·S(t) dt` instead
of burying it behind an existential `Classical.choose`. This is what lets the `σ > 1` Dirichlet
side below be compared against the `σ = 1` boundary case term-for-term. -/
private theorem tendsto_vMSOPartialSum_inv_sq_integral :
    Tendsto (fun n : ℕ => ∑ k ∈ Finset.Icc 0 n, (k : ℝ)⁻¹ * vonMangoldtSubOne k)
      atTop (nhds (∫ t in Set.Ioi (1 : ℝ), (t ^ 2)⁻¹ * vMSOPartialSum t)) := by
  have hf_diff : ∀ t ∈ Set.Ici (1 : ℝ), DifferentiableAt ℝ (fun t : ℝ => t⁻¹) t := fun t ht =>
    differentiableAt_inv (by simp only [Set.mem_Ici] at ht; linarith)
  have hderiv : (deriv fun t : ℝ => t⁻¹) = fun t => -(t ^ 2)⁻¹ := deriv_inv'
  have hf_int : LocallyIntegrableOn (deriv fun t : ℝ => t⁻¹) (Set.Ici (1 : ℝ)) := by
    rw [hderiv]
    refine ContinuousOn.locallyIntegrableOn (ContinuousOn.neg ?_) isClosed_Ici.measurableSet
    refine ContinuousOn.inv₀ (by fun_prop) fun t ht => ?_
    simp only [Set.mem_Ici] at ht
    positivity
  have hsum_eq : ∀ t : ℝ, ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, vonMangoldtSubOne k
      = Chebyshev.psi t - (⌊t⌋₊ : ℝ) := fun t => by
    rw [sum_vonMangoldtSubOne_eq, Chebyshev.psi_eq_psi_coe_floor t]
  have h_lim : Tendsto (fun n : ℕ => (fun t : ℝ => t⁻¹) n *
      ∑ k ∈ Finset.Icc 0 n, vonMangoldtSubOne k) atTop (nhds (0 : ℝ)) := by
    have h1 : Tendsto (fun n : ℕ => Chebyshev.psi (n : ℝ) / (n : ℝ)) atTop (nhds 1) :=
      psi_div_self_tendsto_one.comp tendsto_natCast_atTop_atTop
    have heq : (fun n : ℕ => (n : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 0 n, vonMangoldtSubOne k) =ᶠ[atTop]
        (fun n : ℕ => Chebyshev.psi (n : ℝ) / (n : ℝ) - 1) := by
      filter_upwards [eventually_ne_atTop 0] with n hn
      rw [sum_vonMangoldtSubOne_eq]
      field_simp
    exact Tendsto.congr' heq.symm (by simpa using h1.sub_const 1)
  obtain ⟨CA, hCA_pos, hCA⟩ := isBigO_iff'.1 psi_sub_id_isBigO
  set g : ℝ → ℝ := fun t => t⁻¹ / (Real.log t) ^ 2 + (t ^ 2)⁻¹ with hg_def
  have hg_dom : (fun t : ℝ => deriv (fun t : ℝ => t⁻¹) t *
      ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, vonMangoldtSubOne k) =O[atTop] g := by
    rw [hderiv]
    refine Asymptotics.IsBigO.of_bound (max CA 1) ?_
    filter_upwards [hCA, eventually_gt_atTop (1 : ℝ)] with t ht htgt1
    have ht0 : (0 : ℝ) < t := by linarith
    have hlog0 : (0:ℝ) < Real.log t := Real.log_pos htgt1
    have hfloor_le : |t - (⌊t⌋₊ : ℝ)| ≤ 1 := by
      have h1 : (⌊t⌋₊ : ℝ) ≤ t := Nat.floor_le ht0.le
      have h2 : t < (⌊t⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one t
      rw [abs_of_nonneg (by linarith)]
      linarith
    have hgnn : 0 ≤ g t := by rw [hg_def]; positivity
    rw [hsum_eq t, norm_mul, norm_neg, norm_inv, norm_pow, Real.norm_eq_abs t,
      abs_of_pos ht0, Real.norm_of_nonneg hgnn]
    have key : Chebyshev.psi t - (⌊t⌋₊ : ℝ) = (Chebyshev.psi t - t) + (t - (⌊t⌋₊ : ℝ)) := by ring
    rw [key]
    have ht' : |Chebyshev.psi t - t| ≤ CA * ‖t / Real.log t ^ 2‖ := by
      simpa only [Pi.sub_apply, id_eq, Real.norm_eq_abs] using ht
    have hstep1 : (t ^ 2)⁻¹ * |(Chebyshev.psi t - t) + (t - (⌊t⌋₊ : ℝ))| ≤
        (t ^ 2)⁻¹ * (|Chebyshev.psi t - t| + |t - (⌊t⌋₊ : ℝ)|) :=
      mul_le_mul_of_nonneg_left (abs_add_le _ _) (by positivity)
    have hstep2 : (t ^ 2)⁻¹ * (|Chebyshev.psi t - t| + |t - (⌊t⌋₊ : ℝ)|) ≤
        (t ^ 2)⁻¹ * (CA * ‖t / Real.log t ^ 2‖ + 1) :=
      mul_le_mul_of_nonneg_left (add_le_add ht' hfloor_le) (by positivity)
    have hstep3 : (t ^ 2)⁻¹ * (CA * ‖t / Real.log t ^ 2‖ + 1) =
        t⁻¹ / (Real.log t) ^ 2 * CA + (t ^ 2)⁻¹ := by
      rw [Real.norm_eq_abs, abs_of_pos (by positivity : (0 : ℝ) < t / Real.log t ^ 2)]
      field_simp
    have hstep4 : t⁻¹ / (Real.log t) ^ 2 * CA + (t ^ 2)⁻¹ ≤
        max CA 1 * (t⁻¹ / Real.log t ^ 2 + (t ^ 2)⁻¹) := by
      have h1 : t⁻¹ / (Real.log t) ^ 2 * CA ≤ max CA 1 * (t⁻¹ / (Real.log t) ^ 2) := by
        rw [mul_comm (t⁻¹ / (Real.log t) ^ 2) CA]
        exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
      have h2 : (t ^ 2)⁻¹ ≤ max CA 1 * (t ^ 2)⁻¹ := by
        nth_rewrite 1 [← one_mul ((t ^ 2)⁻¹)]
        exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
      linarith
    calc (t ^ 2)⁻¹ * |(Chebyshev.psi t - t) + (t - (⌊t⌋₊ : ℝ))|
        ≤ (t ^ 2)⁻¹ * (|Chebyshev.psi t - t| + |t - (⌊t⌋₊ : ℝ)|) := hstep1
      _ ≤ (t ^ 2)⁻¹ * (CA * ‖t / Real.log t ^ 2‖ + 1) := hstep2
      _ = t⁻¹ / (Real.log t) ^ 2 * CA + (t ^ 2)⁻¹ := hstep3
      _ ≤ max CA 1 * (t⁻¹ / Real.log t ^ 2 + (t ^ 2)⁻¹) := hstep4
  have hg_int : IntegrableAtFilter g atTop := by
    refine ⟨Set.Ioi (2 : ℝ), Filter.Ioi_mem_atTop 2, ?_⟩
    have hA : IntegrableOn (fun t : ℝ => t⁻¹ / (Real.log t) ^ 2) (Set.Ioi (2:ℝ)) :=
      integrableOn_inv_mul_log_sq (by norm_num)
    have hB : IntegrableOn (fun t : ℝ => (t ^ 2)⁻¹) (Set.Ioi (2:ℝ)) := by
      have h := integrableOn_Ioi_rpow_of_lt (a := (-2 : ℝ)) (by norm_num) (c := (2:ℝ)) (by norm_num)
      refine h.congr_fun (fun x hx => ?_) measurableSet_Ioi
      rw [Real.rpow_neg (by simp only [Set.mem_Ioi] at hx; linarith), Real.rpow_two]
    simpa [g, hg_def] using hA.add hB
  have hraw := tendsto_sum_mul_atTop_nhds_one_sub_integral₀
    (c := vonMangoldtSubOne) (f := fun t : ℝ => t⁻¹) vonMangoldtSubOne_zero
    hf_diff hf_int h_lim hg_dom hg_int
  have hval : (0 : ℝ) - ∫ t in Set.Ioi (1 : ℝ), deriv (fun t : ℝ => t⁻¹) t *
      ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, vonMangoldtSubOne k
      = ∫ t in Set.Ioi (1 : ℝ), (t ^ 2)⁻¹ * vMSOPartialSum t := by
    simp only [vMSOPartialSum]
    rw [zero_sub, ← integral_neg]
    refine setIntegral_congr_fun measurableSet_Ioi (fun t _ => ?_)
    rw [hderiv]
    ring
  rwa [hval] at hraw

open scoped LSeries.notation in
/-- Pointwise, away from `n = 0` (where `LSeries.term` vanishes regardless): `vonMangoldtSubOne`
agrees with `Λ - 1` as complex sequences. NOT true AT `n = 0` (`vonMangoldtSubOne 0 = 0` but
`Λ 0 - 1 = -1`), which is exactly why this is a `LSeries_congr`/`LSeriesSummable_congr`-style
fact (those only need agreement off `0`) rather than a plain function equality. -/
private theorem vMSO_eq_vonMangoldt_sub_one {n : ℕ} (hn : n ≠ 0) :
    (vonMangoldtSubOne n : ℂ) = (Λ n : ℂ) - 1 := by
  simp only [vonMangoldtSubOne, hn, if_false]
  push_cast
  ring

open scoped LSeries.notation in
/-- `vonMangoldtSubOne` is `LSeriesSummable` for `Re s > 1`, via LINEARITY (`Λ` and the constant
`1` are each `LSeriesSummable` there, Mathlib) rather than a fresh `bigO` bound. -/
private theorem vMSO_LSeriesSummable {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (fun n => (vonMangoldtSubOne n : ℂ)) s := by
  rw [LSeriesSummable_congr s vMSO_eq_vonMangoldt_sub_one]
  exact (ArithmeticFunction.LSeriesSummable_vonMangoldt hs).sub (LSeriesSummable_one_iff.mpr hs)

open scoped LSeries.notation in
/-- **The Dirichlet-side algebraic identity**, valid for ALL `s` with `Re s > 1` (not just real
`σ`): `L(vonMangoldtSubOne, s) = -ζ'(s)/ζ(s) - ζ(s)`. This is the COMPLEX form of the identity
`dirichlet_side_neg_two_gamma` takes the real part of; it needs only the two Mathlib citations
`LSeries_vonMangoldt_eq_deriv_riemannZeta_div` and `LSeries_one_eq_riemannZeta`, composed via
`LSeries_sub` — no BigO estimate, no Tannery, no new analytic input. -/
private theorem vMSO_LSeries_eq {s : ℂ} (hs : 1 < s.re) :
    LSeries (fun n => (vonMangoldtSubOne n : ℂ)) s
      = -deriv riemannZeta s / riemannZeta s - riemannZeta s := by
  have step1 : LSeries (fun n => (vonMangoldtSubOne n : ℂ)) s
      = LSeries ((fun n => (Λ n : ℂ)) - 1) s := LSeries_congr vMSO_eq_vonMangoldt_sub_one s
  rw [step1, LSeries_sub (ArithmeticFunction.LSeriesSummable_vonMangoldt hs)
    (LSeriesSummable_one_iff.mpr hs),
    ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs,
    LSeries_one_eq_riemannZeta hs]

/-- Pointwise real-part identity: the `n`-th term of the `vonMangoldtSubOne` L-series at a REAL
point `σ` (cast to `ℂ`) is real, and equals the naive real Dirichlet-series term
`vonMangoldtSubOne n / n ^ σ` (real `rpow`). True at `n = 0` too (both sides `0`), given `σ ≠ 0`. -/
private theorem LSeries_term_vMSO_re (σ : ℝ) (hσ : σ ≠ 0) (n : ℕ) :
    (LSeries.term (fun n => (vonMangoldtSubOne n : ℂ)) (σ : ℂ) n).re
      = vonMangoldtSubOne n / (n : ℝ) ^ σ := by
  rcases eq_or_ne n 0 with hn | hn
  · simp [hn, LSeries.term_zero, Real.zero_rpow hσ, vonMangoldtSubOne_zero]
  · rw [LSeries.term_of_ne_zero hn]
    have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
    rw [show ((n : ℂ)) ^ (σ : ℂ) = (((n : ℝ) ^ σ : ℝ) : ℂ) from by
      rw [← Complex.ofReal_natCast, Complex.ofReal_cpow hnpos.le]]
    rw [div_eq_mul_inv, ← Complex.ofReal_inv, ← Complex.ofReal_mul, Complex.ofReal_re]
    ring

/-- **The real Dirichlet series, identified.** For real `σ > 1`, the naive real series
`Σ vonMangoldtSubOne(n)/n^σ` (absolutely convergent there — unlike at `σ = 1`) equals
`(-ζ'/ζ(σ) - ζ(σ)).re`. Obtained by pushing `.re` through the `LSeries` tsum (`Complex.re_tsum`,
valid since `LSeriesSummable` gives genuine `Summable`) and through `vMSO_LSeries_eq`. -/
private theorem tsum_vMSO_div_rpow_eq_re {σ : ℝ} (hσ : 1 < σ) :
    ∑' n : ℕ, vonMangoldtSubOne n / (n : ℝ) ^ σ
      = (-deriv riemannZeta (σ : ℂ) / riemannZeta (σ : ℂ) - riemannZeta (σ : ℂ)).re := by
  have hs : 1 < (σ : ℂ).re := by simpa using hσ
  rw [← vMSO_LSeries_eq hs, LSeries, Complex.re_tsum (vMSO_LSeriesSummable hs)]
  exact tsum_congr (fun n => (LSeries_term_vMSO_re σ (by linarith) n).symm)

/-- **The real Dirichlet series tends to `-2γ`** as `σ → 1⁺`, by matching
`tsum_vMSO_div_rpow_eq_re` against the already-proved `dirichlet_side_neg_two_gamma`. -/
private theorem tsum_vMSO_div_rpow_tendsto_neg_two_gamma :
    Tendsto (fun σ : ℝ => ∑' n : ℕ, vonMangoldtSubOne n / (n : ℝ) ^ σ)
      (nhdsWithin 1 (Set.Ioi 1)) (nhds (-2 * Real.eulerMascheroniConstant)) := by
  refine dirichlet_side_neg_two_gamma.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with σ hσ
  exact (tsum_vMSO_div_rpow_eq_re hσ).symm

/-- `vMSOPartialSum` is measurable: it factors through `Nat.floor` (measurable) followed by any
`ℕ → ℝ` function (measurable, discrete domain). -/
private theorem vMSOPartialSum_measurable : Measurable vMSOPartialSum := by
  have heq : vMSOPartialSum =
      (fun n : ℕ => ∑ k ∈ Finset.Icc 0 n, vonMangoldtSubOne k) ∘ Nat.floor := rfl
  rw [heq]
  exact measurable_from_nat.comp Nat.measurable_floor

/-- **Crude, general finite-sum envelope.** If `⌊t⌋₊ ≤ N`, then `|S(t)|` is bounded by the FIXED
finite sum `Σ_{k≤N} |vMSO(k)|` — used for the bounded-near-`1` piece of the domination, where the
`psi_sub_id_isBigO`-derived envelope (only valid eventually, away from `t = 1`) does not apply. -/
private theorem vMSOPartialSum_abs_le_of_floor_le {t : ℝ} {N : ℕ} (h : ⌊t⌋₊ ≤ N) :
    |vMSOPartialSum t| ≤ ∑ k ∈ Finset.Icc 0 N, |vonMangoldtSubOne k| := by
  rw [vMSOPartialSum]
  calc |∑ k ∈ Finset.Icc 0 ⌊t⌋₊, vonMangoldtSubOne k|
      ≤ ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, |vonMangoldtSubOne k| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ Finset.Icc 0 N, |vonMangoldtSubOne k| :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right h)
          (fun k _ _ => abs_nonneg _)

open Asymptotics in
/-- **The crude envelope on `S(t)`.** `|S(t)| ≤ C·(t/(log t)² + 1)` eventually — the SAME bound
that (unexposed) drives `hg_dom` inside `tendsto_vMSOPartialSum_inv_sq_integral`'s proof,
extracted here as a standalone reusable fact for the `σ`-family domination below. -/
private theorem vMSOPartialSum_abs_le :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ t : ℝ in atTop, |vMSOPartialSum t| ≤ C * (t / (Real.log t) ^ 2 + 1) := by
  obtain ⟨CA, hCA_pos, hCA⟩ := isBigO_iff'.1 psi_sub_id_isBigO
  refine ⟨max CA 1, by positivity, ?_⟩
  filter_upwards [hCA, eventually_gt_atTop (1 : ℝ)] with t ht htgt1
  have ht0 : (0 : ℝ) < t := by linarith
  have hfloor_le : |t - (⌊t⌋₊ : ℝ)| ≤ 1 := by
    have h1 : (⌊t⌋₊ : ℝ) ≤ t := Nat.floor_le ht0.le
    have h2 : t < (⌊t⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one t
    rw [abs_of_nonneg (by linarith)]; linarith
  have key : vMSOPartialSum t = Chebyshev.psi t - (⌊t⌋₊ : ℝ) := by
    rw [vMSOPartialSum, sum_vonMangoldtSubOne_eq, Chebyshev.psi_eq_psi_coe_floor t]
  have key2 : Chebyshev.psi t - (⌊t⌋₊ : ℝ) = (Chebyshev.psi t - t) + (t - (⌊t⌋₊ : ℝ)) := by ring
  rw [key, key2]
  have ht' : |Chebyshev.psi t - t| ≤ CA * ‖t / Real.log t ^ 2‖ := by
    simpa only [Pi.sub_apply, id_eq, Real.norm_eq_abs] using ht
  have habs : ‖t / Real.log t ^ 2‖ = t / Real.log t ^ 2 := Real.norm_of_nonneg (by positivity)
  calc |(Chebyshev.psi t - t) + (t - (⌊t⌋₊ : ℝ))|
      ≤ |Chebyshev.psi t - t| + |t - (⌊t⌋₊ : ℝ)| := abs_add_le _ _
    _ ≤ CA * ‖t / Real.log t ^ 2‖ + 1 := add_le_add ht' hfloor_le
    _ = CA * (t / Real.log t ^ 2) + 1 := by rw [habs]
    _ ≤ max CA 1 * (t / Real.log t ^ 2) + max CA 1 * 1 := by
        gcongr
        · exact le_max_left _ _
        · simp [le_max_right CA (1 : ℝ)]
    _ = max CA 1 * (t / Real.log t ^ 2 + 1) := by ring

/-- Real partial sum of `vonMangoldtSubOne` over `Icc 1 n` (natural upper limit) equals
`ψ(n) - n`, the natural-index specialization of `sum_vonMangoldtSubOne_eq`. -/
private theorem vMSO_partial_sum_real_eq (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, vonMangoldtSubOne k = Chebyshev.psi (n : ℝ) - (n : ℝ) := by
  have hsplit : Finset.Icc 0 n = insert 0 (Finset.Icc 1 n) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have h := sum_vonMangoldtSubOne_eq n
  rwa [hsplit, Finset.sum_insert (by simp), vonMangoldtSubOne_zero, zero_add] at h

open Asymptotics in
/-- **The crude bound needed for `LSeries_eq_mul_integral`.** `ψ(n) - n = O(n)` — a MUCH weaker
statement than `psi_sub_id_isBigO`'s `O(n/(log n)²)`, obtained from it by the trivial
`1/(log n)² ≤ 1` eventually. -/
private theorem vMSO_real_partial_sum_isBigO :
    (fun n : ℕ => Chebyshev.psi (n : ℝ) - (n : ℝ)) =O[atTop] fun n : ℕ => (n : ℝ) := by
  have h1 := psi_sub_id_isBigO.comp_tendsto tendsto_natCast_atTop_atTop
  have h1' : (fun n : ℕ => Chebyshev.psi (n : ℝ) - (n : ℝ)) =O[atTop]
      fun n : ℕ => (n : ℝ) / (Real.log (n : ℝ)) ^ 2 := by
    refine h1.congr' (Eventually.of_forall fun n => ?_) (Eventually.of_forall fun n => rfl)
    simp [Pi.sub_apply]
  have h2 : (fun n : ℕ => (n : ℝ) / (Real.log (n : ℝ)) ^ 2) =O[atTop] fun n : ℕ => (n : ℝ) := by
    refine Asymptotics.IsBigO.of_bound 1 ?_
    filter_upwards [eventually_ge_atTop (3 : ℕ)] with n hn
    have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hlog1 : (1 : ℝ) ≤ Real.log n := by
      calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
        _ ≤ Real.log n := Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_three])
    have hnpos : (0 : ℝ) ≤ (n : ℝ) := by positivity
    rw [Real.norm_eq_abs, Real.norm_eq_abs, one_mul, abs_of_nonneg hnpos,
      abs_of_nonneg (by positivity)]
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < Real.log n ^ 2)]
    nlinarith [sq_nonneg (Real.log n - 1), hlog1]
  exact h1'.trans h2

open Asymptotics in
/-- The complex lift of `vMSO_real_partial_sum_isBigO`, in the exact shape
`LSeries_eq_mul_integral` needs (`hO`, with `r = 1`). -/
private theorem vMSO_isBigO_partial_sum :
    (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, (vonMangoldtSubOne k : ℂ)) =O[atTop]
      fun n : ℕ => (n : ℝ) ^ (1 : ℝ) := by
  have heq : (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, (vonMangoldtSubOne k : ℂ))
      = fun n : ℕ => ((Chebyshev.psi (n : ℝ) - (n : ℝ) : ℝ) : ℂ) := by
    funext n
    rw [← vMSO_partial_sum_real_eq n, Complex.ofReal_sum]
  rw [heq]
  have hreal := vMSO_real_partial_sum_isBigO
  rw [Asymptotics.isBigO_iff] at hreal ⊢
  obtain ⟨c, hc⟩ := hreal
  refine ⟨c, ?_⟩
  filter_upwards [hc] with n hn
  rw [Complex.norm_real, Real.rpow_one]
  exact hn

open scoped LSeries.notation in
/-- **The `σ > 1` closed form, Mathlib-cited.** `LSeries_eq_mul_integral` applied to
`vonMangoldtSubOne`, giving the Abel-summation integral representation on the domain of absolute
convergence. No `bigO` fact beyond the crude `O(n)` one above is needed. -/
private theorem vMSO_LSeries_eq_mul_integral {s : ℂ} (hs : 1 < s.re) :
    LSeries (fun n => (vonMangoldtSubOne n : ℂ)) s = s * ∫ t in Set.Ioi (1 : ℝ),
      (∑ k ∈ Finset.Icc 1 ⌊t⌋₊, (vonMangoldtSubOne k : ℂ)) * (t : ℂ) ^ (-(s + 1)) :=
  LSeries_eq_mul_integral _ zero_le_one hs (vMSO_LSeriesSummable hs) vMSO_isBigO_partial_sum

/-- **The real `σ > 1` closed form.** Real projection of `vMSO_LSeries_eq_mul_integral`: the
naive real Dirichlet series equals `σ` times the REAL Abel-summation integral against
`vMSOPartialSum` — the exact same integrand (up to the `t^(-(σ+1))` vs `t⁻²` weight) as `L`'s own
closed form `tendsto_vMSOPartialSum_inv_sq_integral`. -/
private theorem tsum_vMSO_div_rpow_eq_sigma_mul_integral {σ : ℝ} (hσ : 1 < σ) :
    ∑' n : ℕ, vonMangoldtSubOne n / (n : ℝ) ^ σ
      = σ * ∫ t in Set.Ioi (1 : ℝ), vMSOPartialSum t * t ^ (-(σ + 1)) := by
  have hs : 1 < (σ : ℂ).re := by simpa using hσ
  have hLHS : ∑' n : ℕ, vonMangoldtSubOne n / (n : ℝ) ^ σ
      = (LSeries (fun n => (vonMangoldtSubOne n : ℂ)) (σ : ℂ)).re := by
    rw [LSeries, Complex.re_tsum (vMSO_LSeriesSummable hs)]
    exact tsum_congr (fun n => (LSeries_term_vMSO_re σ (by linarith) n).symm)
  have hintegrand : Set.EqOn
      (fun t : ℝ => (∑ k ∈ Finset.Icc 1 ⌊t⌋₊, (vonMangoldtSubOne k : ℂ)) *
        (t : ℂ) ^ (-((σ : ℂ) + 1)))
      (fun t : ℝ => ((vMSOPartialSum t * t ^ (-(σ + 1)) : ℝ) : ℂ))
      (Set.Ioi (1 : ℝ)) := by
    intro t ht
    dsimp only
    have ht0 : (0 : ℝ) < t := lt_trans zero_lt_one ht
    have hexp : -((σ : ℂ) + 1) = ((-(σ + 1) : ℝ) : ℂ) := by push_cast; ring
    rw [← Complex.ofReal_sum, ← vMSOPartialSum_eq_Icc_one, hexp, ← Complex.ofReal_cpow ht0.le,
      ← Complex.ofReal_mul]
  have hintegral_eq : ∫ t in Set.Ioi (1 : ℝ),
      (∑ k ∈ Finset.Icc 1 ⌊t⌋₊, (vonMangoldtSubOne k : ℂ)) * (t : ℂ) ^ (-((σ : ℂ) + 1))
      = ((∫ t in Set.Ioi (1 : ℝ), vMSOPartialSum t * t ^ (-(σ + 1)) : ℝ) : ℂ) := by
    rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi hintegrand]
    exact integral_complex_ofReal
  rw [hLHS, vMSO_LSeries_eq_mul_integral hs, hintegral_eq, ← Complex.ofReal_mul, Complex.ofReal_re]

open MeasureTheory in
/-- **The DCT bridge, generic form.** For a measurable `S`, bounded by `B₀` on `Ioc 1 T` and
dominated by an integrable `g` (on `Ioi T`, uniformly for `σ` in a neighbourhood of `1`), the
integral `∫_{Ioi 1} S(t)·t^{-(σ+1)} dt` is continuous at `σ = 1⁺`. Domination is split at `T`
because the natural envelope (`t⁻¹/(log t)²`-type) is NOT integrable all the way down to `t = 1`
(only on `(a,∞)` for `a > 1` strictly) — this is exactly the fact that makes `Σ(Λ(n)-1)/n`
conditionally, not absolutely, convergent. The bounded piece near `1` is handled by
`tendsto_integral_filter_of_norm_le_const` (finite measure, constant bound); the tail by
`tendsto_integral_filter_of_dominated_convergence`. -/
private theorem tendsto_integral_rpow_of_dominated (S : ℝ → ℝ) (hmeas_S : Measurable S)
    (T : ℝ) (hT : 1 < T) (B₀ : ℝ) (hB₀ : ∀ t ∈ Set.Ioc (1 : ℝ) T, |S t| ≤ B₀)
    (g : ℝ → ℝ) (hg_int : IntegrableOn g (Set.Ioi T))
    (hSg : ∀ t ∈ Set.Ioi T, ∀ σ ∈ Set.Ioo (1 : ℝ) 2, |S t * t ^ (-(σ + 1))| ≤ g t)
    (hSg1 : ∀ t ∈ Set.Ioi T, |S t * t ^ (-(1 + 1 : ℝ))| ≤ g t) :
    Tendsto (fun σ : ℝ => ∫ t in Set.Ioi (1 : ℝ), S t * t ^ (-(σ + 1)))
      (nhdsWithin 1 (Set.Ioi 1)) (nhds (∫ t in Set.Ioi (1 : ℝ), S t * t ^ (-(1 + 1 : ℝ)))) := by
  have hT0 : (0 : ℝ) < T := lt_trans zero_lt_one hT
  have hsplit : Set.Ioi (1 : ℝ) = Set.Ioc 1 T ∪ Set.Ioi T := (Set.Ioc_union_Ioi_eq_Ioi hT.le).symm
  have hdisj : Disjoint (Set.Ioc (1 : ℝ) T) (Set.Ioi T) := by
    rw [Set.disjoint_left]
    rintro t ⟨-, ht2⟩ ht3
    exact absurd ht2 (not_le.mpr ht3)
  have hmeas_rpow : ∀ (c : ℝ) (s : Set ℝ) (_ : MeasurableSet s) (_ : ∀ t ∈ s, (0 : ℝ) < t),
      AEStronglyMeasurable (fun t : ℝ => t ^ c) (volume.restrict s) := by
    intro c s hs hspos
    exact (ContinuousOn.rpow_const continuousOn_id
      (fun t ht => Or.inl (hspos t ht).ne')).aestronglyMeasurable hs
  have hmeas_fam : ∀ (σ : ℝ) (s : Set ℝ) (_ : MeasurableSet s) (_ : ∀ t ∈ s, (0 : ℝ) < t),
      AEStronglyMeasurable (fun t : ℝ => S t * t ^ (-(σ + 1))) (volume.restrict s) :=
    fun σ s hs hspos => hmeas_S.aestronglyMeasurable.mul (hmeas_rpow (-(σ + 1)) s hs hspos)
  have hIntOn1 : ∀ σ : ℝ, -1 ≤ σ →
      IntegrableOn (fun t : ℝ => S t * t ^ (-(σ + 1))) (Set.Ioc (1 : ℝ) T) := by
    intro σ hσ
    refine MeasureTheory.IntegrableOn.of_bound (by simp [Real.volume_Ioc])
      (hmeas_fam σ _ measurableSet_Ioc (fun t ht => lt_trans zero_lt_one ht.1)) B₀ ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have ht0 : (0 : ℝ) < t := lt_trans zero_lt_one ht.1
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg ht0.le _)]
    calc |S t| * t ^ (-(σ + 1)) ≤ B₀ * t ^ (-(σ + 1)) :=
          mul_le_mul_of_nonneg_right (hB₀ t ht) (Real.rpow_nonneg ht0.le _)
      _ ≤ B₀ * 1 := by
          have hB0nn : 0 ≤ B₀ := le_trans (abs_nonneg _) (hB₀ t ht)
          exact mul_le_mul_of_nonneg_left
            (Real.rpow_le_one_of_one_le_of_nonpos ht.1.le (by linarith)) hB0nn
      _ = B₀ := mul_one B₀
  have hIntOn2 : ∀ σ ∈ Set.Ioo (1 : ℝ) 2,
      IntegrableOn (fun t : ℝ => S t * t ^ (-(σ + 1))) (Set.Ioi T) := by
    intro σ hσ
    refine Integrable.mono' hg_int
      (hmeas_fam σ _ measurableSet_Ioi (fun t ht => lt_trans hT0 ht)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [Real.norm_eq_abs]; exact hSg t ht σ hσ
  have hIntOn2' : IntegrableOn (fun t : ℝ => S t * t ^ (-(1 + 1 : ℝ))) (Set.Ioi T) := by
    refine Integrable.mono' hg_int
      (hmeas_fam 1 _ measurableSet_Ioi (fun t ht => lt_trans hT0 ht)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [Real.norm_eq_abs]; exact hSg1 t ht
  have hpiece1 : Tendsto (fun σ : ℝ => ∫ t in Set.Ioc (1 : ℝ) T, S t * t ^ (-(σ + 1)))
      (nhdsWithin 1 (Set.Ioi 1)) (nhds (∫ t in Set.Ioc (1 : ℝ) T, S t * t ^ (-(1 + 1 : ℝ)))) := by
    haveI : IsFiniteMeasure (volume.restrict (Set.Ioc (1 : ℝ) T)) :=
      ⟨by simp [Real.volume_Ioc]⟩
    refine MeasureTheory.tendsto_integral_filter_of_norm_le_const
      (Eventually.of_forall (fun σ => hmeas_fam σ _ measurableSet_Ioc
        (fun t ht => lt_trans zero_lt_one ht.1))) ⟨B₀, ?_⟩ ?_
    · filter_upwards [self_mem_nhdsWithin] with σ hσ
      have hσ1 : (1 : ℝ) < σ := hσ
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      have ht0 : (0 : ℝ) < t := lt_trans zero_lt_one ht.1
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg ht0.le _)]
      calc |S t| * t ^ (-(σ + 1)) ≤ B₀ * t ^ (-(σ + 1)) :=
            mul_le_mul_of_nonneg_right (hB₀ t ht) (Real.rpow_nonneg ht0.le _)
        _ ≤ B₀ * 1 := by
            have hB0nn : 0 ≤ B₀ := le_trans (abs_nonneg _) (hB₀ t ht)
            exact mul_le_mul_of_nonneg_left
              (Real.rpow_le_one_of_one_le_of_nonpos ht.1.le (by linarith)) hB0nn
        _ = B₀ := mul_one B₀
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      have ht0 : (0 : ℝ) < t := lt_trans zero_lt_one ht.1
      have hσcont : Tendsto (fun σ : ℝ => -(σ + 1)) (nhdsWithin (1 : ℝ) (Set.Ioi 1))
          (nhds (-(1 + 1 : ℝ))) :=
        Tendsto.mono_left (Continuous.tendsto (by fun_prop) 1) nhdsWithin_le_nhds
      exact ((Real.continuousAt_const_rpow ht0.ne').tendsto.comp hσcont).const_mul (S t)
  have hIoo_mem : Set.Ioo (1 : ℝ) 2 ∈ nhdsWithin (1 : ℝ) (Set.Ioi 1) := by
    rw [show Set.Ioo (1 : ℝ) 2 = Set.Ioi 1 ∩ Set.Iio 2 from rfl]
    exact Filter.inter_mem self_mem_nhdsWithin
      (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num)))
  have hpiece2 : Tendsto (fun σ : ℝ => ∫ t in Set.Ioi T, S t * t ^ (-(σ + 1)))
      (nhdsWithin 1 (Set.Ioi 1)) (nhds (∫ t in Set.Ioi T, S t * t ^ (-(1 + 1 : ℝ)))) := by
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence g
      (Eventually.of_forall
        (fun σ => hmeas_fam σ _ measurableSet_Ioi (fun t ht => lt_trans hT0 ht)))
      ?_ hg_int ?_
    · filter_upwards [hIoo_mem] with σ hσ
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [Real.norm_eq_abs]
      exact hSg t ht σ hσ
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht0 : (0 : ℝ) < t := lt_trans hT0 ht
      have hσcont : Tendsto (fun σ : ℝ => -(σ + 1)) (nhdsWithin (1 : ℝ) (Set.Ioi 1))
          (nhds (-(1 + 1 : ℝ))) :=
        Tendsto.mono_left (Continuous.tendsto (by fun_prop) 1) nhdsWithin_le_nhds
      exact ((Real.continuousAt_const_rpow ht0.ne').tendsto.comp hσcont).const_mul (S t)
  have hcombine := hpiece1.add hpiece2
  have hfun_eq : ∀ᶠ σ in nhdsWithin (1 : ℝ) (Set.Ioi 1),
      (∫ t in Set.Ioc (1 : ℝ) T, S t * t ^ (-(σ + 1))) + ∫ t in Set.Ioi T, S t * t ^ (-(σ + 1))
      = ∫ t in Set.Ioi (1 : ℝ), S t * t ^ (-(σ + 1)) := by
    filter_upwards [hIoo_mem] with σ hσ
    rw [hsplit, MeasureTheory.setIntegral_union hdisj measurableSet_Ioi
      (hIntOn1 σ (by linarith [hσ.1])) (hIntOn2 σ hσ)]
  have hval_eq : (∫ t in Set.Ioc (1 : ℝ) T, S t * t ^ (-(1 + 1 : ℝ))) +
      ∫ t in Set.Ioi T, S t * t ^ (-(1 + 1 : ℝ))
      = ∫ t in Set.Ioi (1 : ℝ), S t * t ^ (-(1 + 1 : ℝ)) := by
    rw [hsplit, MeasureTheory.setIntegral_union hdisj measurableSet_Ioi
      (hIntOn1 1 (by norm_num)) hIntOn2']
  rw [hval_eq] at hcombine
  exact hcombine.congr' hfun_eq

open MeasureTheory in
/-- **The remaining gap, isolated.** `L` (the `vonMangoldtSubOne`-series Abel-summation limit)
equals `-2γ`. Proved below via the Dirichlet-side integral representation
(`LSeries_eq_mul_integral`, Mathlib) matched against the `σ = 1` closed form (a second application
of `tendsto_sum_mul_atTop_nhds_one_sub_integral₀`) through dominated convergence as `σ → 1⁺`. -/
private theorem vMSO_inv_mul_limit_eq_neg_two_gamma (L : ℝ)
    (hL : Tendsto (fun n : ℕ => ∑ k ∈ Finset.Icc 0 n, (k : ℝ)⁻¹ * vonMangoldtSubOne k)
      atTop (nhds L)) :
    L = -2 * Real.eulerMascheroniConstant := by
  -- Step 1: identify L with its Abel-summation closed form.
  have hL_eq : L = ∫ t in Set.Ioi (1 : ℝ), (t ^ 2)⁻¹ * vMSOPartialSum t :=
    tendsto_nhds_unique hL tendsto_vMSOPartialSum_inv_sq_integral
  -- Step 2: set up the domination data (split point T, bounded piece B₀, tail envelope g).
  obtain ⟨CA, hCA_pos, hCA⟩ := vMSOPartialSum_abs_le
  obtain ⟨T₁, hT₁⟩ := Filter.eventually_atTop.mp hCA
  set T : ℝ := max T₁ 2 with hT_def
  have hT1 : (1 : ℝ) < T := lt_of_lt_of_le (by norm_num) (le_max_right T₁ 2)
  have hTT₁ : T₁ ≤ T := le_max_left T₁ 2
  have hT2 : (2 : ℝ) ≤ T := le_max_right T₁ 2
  have hT0 : (0 : ℝ) < T := lt_trans zero_lt_one hT1
  set N : ℕ := ⌊T⌋₊ with hN_def
  set B₀ : ℝ := ∑ k ∈ Finset.Icc 0 N, |vonMangoldtSubOne k| with hB₀_def
  set g : ℝ → ℝ := fun t => CA * (t⁻¹ / (Real.log t) ^ 2 + (t ^ 2)⁻¹) with hg_def
  have hB₀ : ∀ t ∈ Set.Ioc (1 : ℝ) T, |vMSOPartialSum t| ≤ B₀ :=
    fun t ht => vMSOPartialSum_abs_le_of_floor_le (Nat.floor_le_floor ht.2)
  have hg_int : IntegrableOn g (Set.Ioi T) := by
    have hA : IntegrableOn (fun t : ℝ => t⁻¹ / (Real.log t) ^ 2) (Set.Ioi T) :=
      integrableOn_inv_mul_log_sq hT1
    have hB : IntegrableOn (fun t : ℝ => (t ^ 2)⁻¹) (Set.Ioi T) := by
      have h := integrableOn_Ioi_rpow_of_lt (a := (-2 : ℝ)) (by norm_num) hT0
      refine h.congr_fun (fun x hx => ?_) measurableSet_Ioi
      rw [Real.rpow_neg (by simp only [Set.mem_Ioi] at hx; linarith), Real.rpow_two]
    simpa [g, hg_def] using (hA.add hB).const_mul CA
  -- Step 3: the key domination inequality, `|S(t)·t^{-(σ+1)}| ≤ g(t)` for `σ ≥ 1`, `t > T`.
  have hkey : ∀ t ∈ Set.Ioi T, ∀ σ : ℝ, 1 ≤ σ → |vMSOPartialSum t * t ^ (-(σ + 1))| ≤ g t := by
    intro t ht σ hσ
    have htT₁ : T₁ ≤ t := hTT₁.trans ht.le
    have ht1 : (1 : ℝ) < t := lt_trans hT1 ht
    have ht0 : (0 : ℝ) < t := lt_trans zero_lt_one ht1
    have hbound : |vMSOPartialSum t| ≤ CA * (t / (Real.log t) ^ 2 + 1) := hT₁ t htT₁
    rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg ht0.le _)]
    have hstep1 : t ^ (-(σ + 1)) ≤ t ^ (-(2 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le ht1.le (by linarith)
    have hstep2 : t ^ (-(2 : ℝ)) = (t ^ 2)⁻¹ := by rw [Real.rpow_neg ht0.le, Real.rpow_two]
    calc |vMSOPartialSum t| * t ^ (-(σ + 1)) ≤ |vMSOPartialSum t| * t ^ (-(2 : ℝ)) :=
          mul_le_mul_of_nonneg_left hstep1 (abs_nonneg _)
      _ = |vMSOPartialSum t| * (t ^ 2)⁻¹ := by rw [hstep2]
      _ ≤ CA * (t / (Real.log t) ^ 2 + 1) * (t ^ 2)⁻¹ :=
          mul_le_mul_of_nonneg_right hbound (by positivity)
      _ = g t := by
          have hlog0 : Real.log t ≠ 0 := (Real.log_pos ht1).ne'
          simp only [g]; field_simp
  -- Step 4: apply the generic DCT bridge.
  have hDCT := tendsto_integral_rpow_of_dominated vMSOPartialSum vMSOPartialSum_measurable T hT1
    B₀ hB₀ g hg_int (fun t ht σ hσ => hkey t ht σ hσ.1.le) (fun t ht => hkey t ht 1 le_rfl)
  -- Step 5: combine with σ · (tail identity) = 1 · L-integral, matched against the σ-family limit.
  have hσ_tendsto : Tendsto (fun σ : ℝ => σ) (nhdsWithin (1 : ℝ) (Set.Ioi 1)) (nhds 1) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hmul := hσ_tendsto.mul hDCT
  rw [one_mul] at hmul
  have hcongr : (fun σ : ℝ => σ * ∫ t in Set.Ioi (1 : ℝ), vMSOPartialSum t * t ^ (-(σ + 1))) =ᶠ[
      nhdsWithin (1 : ℝ) (Set.Ioi 1)]
      (fun σ : ℝ => ∑' n : ℕ, vonMangoldtSubOne n / (n : ℝ) ^ σ) := by
    filter_upwards [self_mem_nhdsWithin] with σ hσ
    exact (tsum_vMSO_div_rpow_eq_sigma_mul_integral hσ).symm
  have hfinal := hmul.congr' hcongr
  have huniq := tendsto_nhds_unique hfinal tsum_vMSO_div_rpow_tendsto_neg_two_gamma
  rw [hL_eq]
  rw [show ∫ t in Set.Ioi (1 : ℝ), (t ^ 2)⁻¹ * vMSOPartialSum t
      = ∫ t in Set.Ioi (1 : ℝ), vMSOPartialSum t * t ^ (-(1 + 1 : ℝ)) from ?_]
  · exact huniq
  · refine setIntegral_congr_fun measurableSet_Ioi (fun t ht => ?_)
    have ht0 : (0 : ℝ) < t := lt_trans zero_lt_one ht
    rw [Real.rpow_neg ht0.le, show (1 + 1 : ℝ) = (2 : ℝ) from by norm_num, Real.rpow_two, mul_comm]

theorem vonMangoldtMertensConstant_eq_neg_eulerMascheroniConstant :
    vonMangoldtMertensConstant = - Real.eulerMascheroniConstant := by
  obtain ⟨L, hL⟩ := exists_tendsto_sum_vonMangoldtSubOne_inv_mul
  rw [vonMangoldtMertensConstant_eq_add_gamma L hL, vMSO_inv_mul_limit_eq_neg_two_gamma L hL]
  ring

theorem vonMangoldt_sum_div_sub_log_tendsto :
    Filter.Tendsto (fun x : ℝ => (∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
        (ArithmeticFunction.vonMangoldt n) / (n : ℝ)) - Real.log x)
      Filter.atTop (nhds (- Real.eulerMascheroniConstant)) := by
  rw [← vonMangoldtMertensConstant_eq_neg_eulerMascheroniConstant]
  exact tendsto_sum_vonMangoldt_div_sub_log

end RiemannHypothesis.PNTCite
