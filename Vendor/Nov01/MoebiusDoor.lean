-- VENDORED from intake/raw/plans_2026-11-01/thesis_xi/MoebiusDoor.lean@01dd1d1 (whole file; from new-physics thesis_final/16_riemann_hypothesis/lean_rh_final/RHClose/MoebiusDoor.lean @ new-physics d2df593fa; namespaces renamed): the module laid out at Gate A as Plans.Nov01.MoebiusDoor, minus the
-- declarations frozen in ['Def_RH_Thesis_MoebiusDoor'], namespaces {'RiemannHypothesis': 'RH.Thesis', 'RHClose': 'RH.Thesis'} applied, node theorems renamed `_vendored`.
-- Generator: scripts/pipeline/vendor.py unit24. Do not edit; regenerate.
import Vendor.Nov01.Xi
import Vendor.Nov01.XiConj
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.LSeries.Deriv
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.NumberTheory.AbelSummation
import Mathlib.Analysis.MellinTransform
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Convex.Basic
import Definitions.Def_RH_Thesis_MoebiusDoor
import Definitions.Def_RH_Thesis_Xi

/-
Copyright (c) 2026 the Brandt-FCC-Kerr framework authors.
Released under Apache 2.0 license.
-/

/-!
# RH.Thesis.MoebiusDoor — square-root cancellation of the Möbius sums implies RH (the comma residual as a door)

**REBUILD RULE (verbatim, binds this file).** SEARCH SPHERE PACKING FIRST — the vendored
Sphere-Packing-Lean corpus (and Mathlib under it) almost always already contains or has
REDUCED what you are about to build. Before any build, derivation, or agent dispatch:
(1) search the corpus under MATHEMATICAL names (not our project names — the nomenclature
differs); (2) name the corpus file whose reduction the work stands on; (3) if no file can be
named, the search has not happened — stop and search. Absence claims require an exhaustive
SHOWN search (terms listed). THE THIRD CORPUS: our own sibling namespaces — `ClassicalRH/`
(incl. `Confluence/`), `RiemannHypothesis/`, `PrimeNumberTheoremAnd/` under `lean_rh_final` —
are corpora under the SAME rule. Every search sweeps them; every absence claim covers them.

**This file stands on (names verified by `lean_local_search`, 2026-09-03):**
- Mathlib `NumberTheory/LSeries/Dirichlet.lean`: `ArithmeticFunction.LSeries_zeta_mul_Lseries_moebius`
  (`L(ζ,s)·L(μ,s) = 1` for `1 < Re s`), `LSeries_one_mul_Lseries_moebius`,
  `ArithmeticFunction.LSeriesSummable_moebius_iff`, `ArithmeticFunction.LSeries_zeta_eq_riemannZeta`.
- Mathlib `NumberTheory/AbelSummation.lean`: `sum_mul_eq_sub_sub_integral_mul` (Abel summation:
  `Σ_{n≤x} c n f n = (Σ_{n≤x} c n) f x − ∫₁ˣ (Σ_{n≤t} c n) f'(t) dt`).
- Mathlib `Analysis/MellinTransform.lean`: `mellin`, `mellin_differentiableAt_of_isBigO_rpow`
  (analyticity of a Mellin transform from `O(x^a)`, `O(x^b)` bounds at `∞` and `0`).
- Mathlib `NumberTheory/LSeries/Deriv.lean`: `LSeries_analyticOnNhd`; `NumberTheory/LSeries/Basic.lean`:
  `LSeriesSummable_of_le_const_mul_rpow`.
- Mathlib `Analysis/Analytic/Uniqueness.lean`: `AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq`.
- `RiemannHypothesis/Zeros.lean`: `IsNontrivialZero s ↔ ζ s = 0 ∧ 0 < Re s ∧ Re s < 1` (as a structure/∧),
  `RiemannHypothesis`; `RiemannHypothesis/Xi.lean`: `Xi.xi`, `Xi.xi_zero_iff_vendored`; the functional equation
  `xi (1 - s) = xi s` (derive inline from `completedRiemannZeta₀_one_sub` as `TypedDoorUnsatisfiable.lean`
  did, or reuse a tree lemma if one exists — grep `one_sub` in `Xi.lean`, `XiConj.lean`).
- The record: `14_number_theory/proof_comma_uniformity.md` §5 (RH ⟺ the comma constant `C(S) = exp(o(k))`),
  ledger 2026-09-03t (the comma character is the Liouville sign). This file is the Möbius form of that
  residual as a kernel hypothesis with a PROVED door; searched `Mertens`, `moebius.*sum`, `M(x)`,
  `sqrt.*cancellation`, `Liouville.*partial` across the three corpora: no such door exists (Mathlib has the
  L-series identity `L(ζ)L(μ) = 1` only for `Re s > 1`, and no partial-sum-to-analytic-continuation lemma).

## The argument (classical: Titchmarsh §14.25 direction "M(x) = O(x^{½+ε}) ⇒ RH")

Let `M(x) = Σ_{n ≤ x} μ(n)`. Assume `MertensSqrt`: for every `ε > 0`, `|M(x)| ≤ C_ε x^{½+ε}`.
1. Abel summation: for `Re s > 1`, `Σ_{n≤x} μ(n) n^{-s} = M(x) x^{-s} + s ∫₁ˣ M(t) t^{-s-1} dt`; letting
   `x → ∞` (the boundary term dies since `|M(x)| ≤ x`), `L(μ, s) = s ∫₁^∞ M(t) t^{-s-1} dt =: F(s)`.
2. Under `MertensSqrt`, `F` is holomorphic on `Re s > ½`: the integrand is `O(t^{½+ε-Re s-1})`, integrable
   for `Re s > ½ + ε`; differentiability via `mellin_differentiableAt_of_isBigO_rpow` (write the integral as a
   Mellin transform of `t ↦ M(t)·1_{t≥1}` at `-s`), or by hand (dominated differentiation).
3. On `Re s > 1`, `ζ(s)·F(s) = ζ(s)·L(μ,s) = 1` (`LSeries_zeta_mul_Lseries_moebius`, `LSeries_zeta_eq_riemannZeta`).
   Both sides are analytic on the connected open set `{Re s > ½} \ {1}`, so `ζ·F = 1` there
   (`AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq`; connectedness: the punctured half-plane).
4. Hence `ζ(s) ≠ 0` for `½ < Re s < 1`. The functional equation (`xi (1-s) = xi s`, `xi_zero_iff_vendored`) reflects a
   nontrivial zero at `s` to one at `1 - s`, so `Re s ≥ ½` as well: `Re s = ½`. That is `RiemannHypothesis`.

Order of work for the so-rry-filler: `mertens_abs_le_vendored` → `abel_moebius_vendored` → `moebiusIntegral_eq_LSeries_vendored` →
`moebiusIntegral_differentiableOn_vendored` → `zeta_mul_moebiusIntegral_eq_one_vendored` → `riemannZeta_ne_zero_of_half_lt_re_vendored` →
`nontrivialZero_one_sub_vendored` → `rh_of_mertensSqrt_vendored`.
-/

namespace RH.Thesis.MoebiusDoor

open Complex Filter Topology MeasureTheory
open scoped ArithmeticFunction.Moebius

noncomputable section







/-- The trivial bound `|M(x)| ≤ x` (each `|μ(n)| ≤ 1`). -/
theorem mertens_abs_le_vendored {x : ℝ} (hx : 1 ≤ x) : |(mertens x : ℝ)| ≤ x := by
  unfold mertens
  push_cast
  calc |(∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (μ n : ℝ))| ≤ ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, |(μ n : ℝ)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro n _
        have := ArithmeticFunction.abs_moebius_le_one (n := n)
        exact_mod_cast this
    _ = (Finset.Icc 1 ⌊x⌋₊).card := by simp
    _ ≤ x := by
        rw [Nat.card_Icc]
        have h1 : ((⌊x⌋₊ + 1 - 1 : ℕ) : ℝ) ≤ x := by
          have heq : ⌊x⌋₊ + 1 - 1 = ⌊x⌋₊ := by omega
          rw [heq]
          exact Nat.floor_le (by linarith)
        exact h1




/-- `M(t) = Σ_{k=0}^{⌊t⌋} μ(k)` (the `k = 0` term vanishes, so this agrees with `mertens`;
stated this way to match the sum convention of `sum_mul_eq_sub_integral_mul₀`). -/
theorem mertens_eq_sum_Icc_zero (t : ℝ) :
    (mertens t : ℂ) = ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, (μ k : ℂ) := by
  unfold mertens
  push_cast
  have hset : Finset.Icc 0 ⌊t⌋₊ = insert 0 (Finset.Icc 1 ⌊t⌋₊) := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  rw [hset, Finset.sum_insert (by simp)]
  simp

/-- **Abel summation for the Möbius sums**: for `x ≥ 1` and `s ≠ 0`,
`Σ_{n ≤ x} μ(n) n^{-s} = M(x) x^{-s} + s ∫₁ˣ M(t) t^{-s-1} dt`, via `sum_mul_eq_sub_integral_mul₀`
with `c = μ`, `f t = t^{-s}`, `f' t = -s t^{-s-1}` (Abel summation's natural shape: sum over
`Icc 0 ⌊x⌋₊` — equal to `Icc 1 ⌊x⌋₊` since `μ 0 = 0` — and integral over `Ioc 1 x` rather than
`Icc 1 x`, a measure-zero difference; `hs0 : s ≠ 0` added since `sum_mul_eq_sub_integral_mul₀`'s
underlying derivative lemma `Complex.deriv_ofReal_cpow_const` needs the exponent nonzero, and every
downstream use has `Re s > 1/2 > 0`). -/
theorem abel_moebius_vendored (s : ℂ) (hs0 : s ≠ 0) {x : ℝ} (hx : 1 ≤ x) :
    ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (μ n : ℂ) * (n : ℂ) ^ (-s) =
      (mertens x : ℂ) * (x : ℂ) ^ (-s) +
        s * ∫ t in Set.Ioc (1 : ℝ) x, (mertens t : ℂ) * (t : ℂ) ^ (-s - 1) := by
  have hlhs : ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (μ n : ℂ) * (n : ℂ) ^ (-s) =
      ∑ n ∈ Finset.Icc 0 ⌊x⌋₊, (n : ℂ) ^ (-s) * (μ n : ℂ) := by
    have hset : Finset.Icc 0 ⌊x⌋₊ = insert 0 (Finset.Icc 1 ⌊x⌋₊) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hset, Finset.sum_insert (by simp)]
    simp [mul_comm]
  rw [hlhs]
  have hf_diff : ∀ t ∈ Set.Icc (1 : ℝ) x, DifferentiableAt ℝ (fun t : ℝ => (t : ℂ) ^ (-s)) t := by
    intro t ht
    have ht0 : t ≠ 0 := by have := ht.1; linarith
    exact (hasDerivAt_ofReal_cpow_const ht0 (neg_ne_zero.mpr hs0)).differentiableAt
  have heqOn : Set.EqOn (deriv (fun t : ℝ => (t : ℂ) ^ (-s)))
      (fun t => -s * (t : ℂ) ^ (-s - 1)) (Set.Icc (1 : ℝ) x) := by
    intro t ht
    have ht0 : t ≠ 0 := by have := ht.1; linarith
    exact Complex.deriv_ofReal_cpow_const ht0 (neg_ne_zero.mpr hs0)
  have hcont : ContinuousOn (fun t : ℝ => -s * (t : ℂ) ^ (-s - 1)) (Set.Icc (1 : ℝ) x) := by
    intro t ht
    have ht0 : t ≠ 0 := by have := ht.1; linarith
    have h1 : ContinuousAt (fun t : ℝ => (t : ℂ) ^ (-s - 1)) t :=
      continuousAt_ofReal_cpow_const t (-s - 1) (Or.inr ht0)
    exact ContinuousAt.continuousWithinAt (Filter.Tendsto.const_mul (-s) h1)
  have hf_int : IntegrableOn (deriv (fun t : ℝ => (t : ℂ) ^ (-s))) (Set.Icc (1 : ℝ) x) :=
    (ContinuousOn.integrableOn_compact isCompact_Icc hcont).congr_fun_ae
      (Filter.EventuallyEq.symm (ae_restrict_of_forall_mem measurableSet_Icc heqOn))
  have key := sum_mul_eq_sub_integral_mul₀ (f := fun t : ℝ => (t : ℂ) ^ (-s))
    (c := fun n : ℕ => (μ n : ℂ)) (by simp) x hf_diff hf_int
  simp only [Complex.ofReal_natCast] at key
  rw [key]
  have heqI : ∫ t in Set.Ioc (1 : ℝ) x, deriv (fun t : ℝ => (t : ℂ) ^ (-s)) t *
        ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, (μ k : ℂ) =
      ∫ t in Set.Ioc (1 : ℝ) x, -s * ((mertens t : ℂ) * (t : ℂ) ^ (-s - 1)) := by
    apply MeasureTheory.setIntegral_congr_fun measurableSet_Ioc
    intro t ht
    dsimp only
    have ht1 : (1 : ℝ) < t := ht.1
    have ht0 : t ≠ 0 := by linarith
    rw [Complex.deriv_ofReal_cpow_const ht0 (neg_ne_zero.mpr hs0), ← mertens_eq_sum_Icc_zero]
    ring
  rw [heqI, MeasureTheory.integral_const_mul, ← mertens_eq_sum_Icc_zero]
  ring

/-- For `Re s > 1` the integral representation agrees with the L-series of `μ`
(`x → ∞` in `abel_moebius_vendored`; the boundary term is `O(x^{1 - Re s}) → 0` by `mertens_abs_le_vendored`). -/
theorem moebiusIntegral_eq_LSeries_vendored {s : ℂ} (hs : 1 < s.re) :
    moebiusIntegral s = LSeries (fun n => (μ n : ℂ)) s := by
  have hs0 : s ≠ 0 := by
    intro h; rw [h] at hs; norm_num at hs
  have habel : ∀ N : ℕ, 1 ≤ N →
      ∑ n ∈ Finset.Icc 1 N, (μ n : ℂ) * (n : ℂ) ^ (-s) =
        (mertens (N : ℝ) : ℂ) * (N : ℂ) ^ (-s) +
          s * ∫ t in Set.Ioc (1 : ℝ) (N : ℝ), (mertens t : ℂ) * (t : ℂ) ^ (-s - 1) := by
    intro N hN
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have := abel_moebius_vendored s hs0 (x := (N : ℝ)) hN1
    simpa [Nat.floor_natCast] using this
  have hLHS : Tendsto (fun N : ℕ => ∑ n ∈ Finset.Icc 1 N, (μ n : ℂ) * (n : ℂ) ^ (-s)) atTop
      (𝓝 (LSeries (fun n => (μ n : ℂ)) s)) := by
    have hsum : LSeriesSummable (fun n => (μ n : ℂ)) s :=
      ArithmeticFunction.LSeriesSummable_moebius_iff.mpr hs
    have htend := hsum.hasSum.tendsto_sum_nat
    have heqsum : ∀ N : ℕ, ∑ i ∈ Finset.range (N + 1), LSeries.term (fun n => (μ n : ℂ)) s i =
        ∑ n ∈ Finset.Icc 1 N, (μ n : ℂ) * (n : ℂ) ^ (-s) := by
      intro N
      have hrw : Finset.range (N + 1) = Finset.Icc 0 N := by
        ext k; simp only [Finset.mem_range, Finset.mem_Icc]; omega
      rw [hrw]
      have hset : Finset.Icc 0 N = insert 0 (Finset.Icc 1 N) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hset, Finset.sum_insert (by simp), LSeries.term_zero, zero_add]
      apply Finset.sum_congr rfl
      intro n hn
      have hn0 : n ≠ 0 := by simp at hn; omega
      rw [LSeries.term_of_ne_zero hn0, Complex.cpow_neg, div_eq_mul_inv]
    have hcomp : Tendsto (fun N : ℕ => N + 1) atTop atTop := tendsto_add_atTop_nat 1
    exact (htend.comp hcomp).congr heqsum
  have hBoundary : Tendsto (fun N : ℕ => (mertens (N : ℝ) : ℂ) * (N : ℂ) ^ (-s)) atTop (𝓝 0) := by
    have hb : ∀ᶠ N : ℕ in atTop,
        ‖(mertens (N : ℝ) : ℂ) * (N : ℂ) ^ (-s)‖ ≤ (N : ℝ) ^ (1 - s.re) := by
      filter_upwards [eventually_ge_atTop 1] with N hN
      have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      have hNpos : 0 < N := by omega
      have h0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hNpos
      rw [norm_mul, Complex.norm_natCast_cpow_of_pos hNpos]
      have hre : (-s).re = -(s.re) := by simp
      rw [hre]
      have hb1 : ‖(mertens (N : ℝ) : ℂ)‖ ≤ (N : ℝ) := by
        rw [Complex.norm_intCast]; exact mertens_abs_le_vendored hN1
      have hexp : (1 : ℝ) + (-(s.re)) = 1 - s.re := by ring
      have heq1 := Real.rpow_add h0 1 (-(s.re))
      rw [hexp, Real.rpow_one] at heq1
      calc ‖(mertens (N : ℝ) : ℂ)‖ * (N : ℝ) ^ (-(s.re)) ≤ (N : ℝ) * (N : ℝ) ^ (-(s.re)) :=
            mul_le_mul_of_nonneg_right hb1 (Real.rpow_nonneg h0.le _)
        _ = (N : ℝ) ^ (1 - s.re) := heq1.symm
    have hzero : Tendsto (fun N : ℕ => (N : ℝ) ^ (1 - s.re)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun x : ℝ => x ^ (-(s.re - 1))) atTop (𝓝 0) :=
        tendsto_rpow_neg_atTop (by linarith)
      have h2 : Tendsto (fun N : ℕ => (N : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
      have := h1.comp h2
      simpa [Function.comp_def, show -(s.re - 1) = 1 - s.re by ring] using this
    exact squeeze_zero_norm' hb hzero
  have hIntOn : IntegrableOn (fun t : ℝ => (mertens t : ℂ) * (t : ℂ) ^ (-s - 1)) (Set.Ioi (1 : ℝ)) := by
    have hmeas : Measurable (fun t : ℝ => (mertens t : ℂ)) := by
      have hg : Measurable (fun m : ℕ => ((∑ n ∈ Finset.Icc 1 m, μ n : ℤ) : ℂ)) :=
        measurable_from_nat
      have hf : Measurable (fun t : ℝ => ⌊t⌋₊) := Nat.measurable_floor
      exact hg.comp hf
    have hcont : ContinuousOn (fun t : ℝ => (t : ℂ) ^ (-s - 1)) (Set.Ioi (1 : ℝ)) := by
      intro t ht
      have ht1 : (1 : ℝ) < t := ht
      exact (continuousAt_ofReal_cpow_const t (-s - 1) (Or.inr (by linarith))).continuousWithinAt
    have hmeas2 : AEStronglyMeasurable (fun t : ℝ => (mertens t : ℂ) * (t : ℂ) ^ (-s - 1))
        (volume.restrict (Set.Ioi (1 : ℝ))) :=
      (hmeas.aestronglyMeasurable.mono_measure Measure.restrict_le_self).mul
        (hcont.aestronglyMeasurable measurableSet_Ioi)
    have hb2 : (-s - 1).re = -(s.re) - 1 := by simp
    have hbdd : ∀ᵐ t ∂(volume.restrict (Set.Ioi (1 : ℝ))),
        ‖(mertens t : ℂ) * (t : ℂ) ^ (-s - 1)‖ ≤ t ^ (-(s.re)) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht1 : (1 : ℝ) < t := ht
      have h0 : (0 : ℝ) < t := by linarith
      rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos h0, hb2]
      have hb1 : ‖(mertens t : ℂ)‖ ≤ t := by
        rw [Complex.norm_intCast]; exact mertens_abs_le_vendored ht1.le
      have hexp : (1 : ℝ) + (-(s.re) - 1) = -(s.re) := by ring
      have heq1 := Real.rpow_add h0 1 (-(s.re) - 1)
      rw [hexp, Real.rpow_one] at heq1
      calc ‖(mertens t : ℂ)‖ * t ^ (-(s.re) - 1) ≤ t * t ^ (-(s.re) - 1) :=
            mul_le_mul_of_nonneg_right hb1 (Real.rpow_nonneg h0.le _)
        _ = t ^ (-(s.re)) := heq1.symm
    have hg : Integrable (fun t : ℝ => t ^ (-(s.re))) (volume.restrict (Set.Ioi (1 : ℝ))) :=
      integrableOn_Ioi_rpow_of_lt (by linarith) one_pos
    exact hg.mono' hmeas2 hbdd
  have hIntegral : Tendsto (fun N : ℕ => s * ∫ t in Set.Ioc (1 : ℝ) (N : ℝ),
        (mertens t : ℂ) * (t : ℂ) ^ (-s - 1)) atTop (𝓝 (moebiusIntegral s)) := by
    unfold moebiusIntegral
    apply Tendsto.const_mul
    have h1 := intervalIntegral_tendsto_integral_Ioi (1 : ℝ) hIntOn
      (tendsto_natCast_atTop_atTop (R := ℝ))
    have h2 : (fun N : ℕ => ∫ t in (1 : ℝ)..(N : ℝ), (mertens t : ℂ) * (t : ℂ) ^ (-s - 1)) =ᶠ[atTop]
        (fun N : ℕ => ∫ t in Set.Ioc (1 : ℝ) (N : ℝ), (mertens t : ℂ) * (t : ℂ) ^ (-s - 1)) := by
      filter_upwards [eventually_ge_atTop 1] with N hN
      have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      rw [intervalIntegral.integral_of_le hN1]
    exact h1.congr' h2
  have hRHS : Tendsto (fun N : ℕ => ∑ n ∈ Finset.Icc 1 N, (μ n : ℂ) * (n : ℂ) ^ (-s)) atTop
      (𝓝 (moebiusIntegral s)) := by
    have hsum := hBoundary.add hIntegral
    rw [zero_add] at hsum
    refine hsum.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    exact (habel N hN).symm
  exact tendsto_nhds_unique hRHS hLHS

/-- Indicator packaging of `mertens` vanishing below `1`, used to view `moebiusIntegral` as
(a multiple of) a Mellin transform `mellin mf (-s)` and invoke
`mellin_differentiableAt_of_isBigO_rpow`. -/
def mf : ℝ → ℂ := Set.indicator (Set.Ioi (1 : ℝ)) (fun t => (mertens t : ℂ))

theorem mf_meas : Measurable mf := by
  unfold mf
  apply Measurable.indicator _ measurableSet_Ioi
  have hg : Measurable (fun m : ℕ => ((∑ n ∈ Finset.Icc 1 m, μ n : ℤ) : ℂ)) := measurable_from_nat
  have hf : Measurable (fun t : ℝ => ⌊t⌋₊) := Nat.measurable_floor
  exact hg.comp hf

theorem mf_bound_abs (t : ℝ) : ‖mf t‖ ≤ |t| := by
  unfold mf
  by_cases h1 : t ∈ Set.Ioi (1 : ℝ)
  · rw [Set.indicator_of_mem h1, Complex.norm_intCast]
    calc |(mertens t : ℝ)| ≤ t := mertens_abs_le_vendored h1.le
      _ ≤ |t| := le_abs_self t
  · rw [Set.indicator_of_notMem h1]; simp

theorem mf_locallyIntegrable : LocallyIntegrableOn mf (Set.Ioi (0 : ℝ)) := by
  have hbase : LocallyIntegrableOn (fun t : ℝ => |t|) (Set.Ioi (0 : ℝ)) :=
    (continuous_abs.locallyIntegrable).locallyIntegrableOn _
  refine hbase.mono_enorm mf_meas.aestronglyMeasurable ?_
  filter_upwards with t
  exact enorm_le_iff_norm_le.mpr (by simpa using mf_bound_abs t)

theorem mf_eventuallyEq_zero : mf =ᶠ[𝓝[>] (0 : ℝ)] 0 := by
  have h : Set.Iio (1 : ℝ) ∈ 𝓝[>] (0 : ℝ) :=
    nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num))
  filter_upwards [h] with t ht
  have hnotmem : t ∉ Set.Ioi (1 : ℝ) := by
    simp only [Set.mem_Iio] at ht
    simp only [Set.mem_Ioi, not_lt]
    linarith
  show mf t = 0
  unfold mf
  exact Set.indicator_of_notMem hnotmem _

/-- `mf` is `O(t^(-b))` near `0`, for any `b`, since it vanishes there (it is supported on
`Set.Ioi 1`). -/
theorem mf_isBigO_bot (b : ℝ) : mf =O[𝓝[>] (0 : ℝ)] (fun t : ℝ => t ^ (-b)) := by
  calc mf =ᶠ[𝓝[>] (0 : ℝ)] 0 := mf_eventuallyEq_zero
    _ =O[𝓝[>] (0 : ℝ)] (fun t : ℝ => t ^ (-b)) := Asymptotics.isBigO_zero _ _

/-- `mf` is `O(t^(1/2+ε))` at `∞`, under `MertensSqrt ε`. -/
theorem mf_isBigO_top (h : MertensSqrt) (ε : ℝ) (hε : 0 < ε) :
    mf =O[atTop] (fun t : ℝ => t ^ (-(-(1 / 2 + ε)))) := by
  obtain ⟨C, hC, hbnd⟩ := h ε hε
  rw [Asymptotics.isBigO_iff]
  refine ⟨C, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
  have hval : ‖mf t‖ ≤ |(mertens t : ℝ)| := by
    unfold mf
    by_cases hmem : t ∈ Set.Ioi (1 : ℝ)
    · rw [Set.indicator_of_mem hmem, Complex.norm_intCast]
    · rw [Set.indicator_of_notMem hmem]; simp
  have hpow : (0 : ℝ) ≤ t ^ (1 / 2 + ε : ℝ) := Real.rpow_nonneg (by linarith) _
  calc ‖mf t‖ ≤ |(mertens t : ℝ)| := hval
    _ ≤ C * t ^ (1 / 2 + ε : ℝ) := hbnd t ht
    _ = C * ‖t ^ (-(-(1 / 2 + ε)) : ℝ)‖ := by rw [neg_neg, Real.norm_of_nonneg hpow]

/-- `mellin mf w` recovers the tail integral `∫ t in Ioi 1, M(t) t^(w-1)`, since `mf` is
`mertens` on `Ioi 1` and `0` below (using `MeasureTheory.setIntegral_indicator`). -/
theorem mellin_mf_eq (w : ℂ) :
    mellin mf w = ∫ t in Set.Ioi (1 : ℝ), (mertens t : ℂ) * (t : ℂ) ^ (w - 1) := by
  unfold mellin mf
  have heq : (fun t : ℝ => (t : ℂ) ^ (w - 1) •
        Set.indicator (Set.Ioi (1 : ℝ)) (fun t => (mertens t : ℂ)) t) =
      Set.indicator (Set.Ioi (1 : ℝ)) (fun t => (t : ℂ) ^ (w - 1) * (mertens t : ℂ)) := by
    funext t
    by_cases h1 : t ∈ Set.Ioi (1 : ℝ)
    · rw [Set.indicator_of_mem h1, Set.indicator_of_mem h1, smul_eq_mul]
    · rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem h1, smul_eq_mul, mul_zero]
  rw [heq, MeasureTheory.setIntegral_indicator measurableSet_Ioi]
  have hint : Set.Ioi (0 : ℝ) ∩ Set.Ioi (1 : ℝ) = Set.Ioi (1 : ℝ) := by
    ext t; simp only [Set.mem_inter_iff, Set.mem_Ioi]
    exact ⟨fun h => h.2, fun h => ⟨by linarith, h⟩⟩
  rw [hint]
  apply MeasureTheory.setIntegral_congr_fun measurableSet_Ioi
  intro t _
  ring

/-- `moebiusIntegral s` is `s` times the Mellin transform of `mf` at `-s` (unconditional identity
of `moebiusIntegral`'s and `mellin`'s defining integrals, matching `w - 1 = -s - 1`). -/
theorem moebiusIntegral_eq_mellin (s : ℂ) : moebiusIntegral s = s * mellin mf (-s) := by
  unfold moebiusIntegral
  rw [mellin_mf_eq]

/-- Under `MertensSqrt`, `F` is holomorphic on `Re s > ½`: write `F(s) = s · mellin mf (-s)` and
apply `mellin_differentiableAt_of_isBigO_rpow` (`mf = O(t^{1/2+ε})` at `∞` from `MertensSqrt ε`
with `ε` chosen so `1/2 + ε < Re s₀`; `mf = O(t^{-b})` near `0` trivially, since `mf` vanishes
there), then compose with `s ↦ -s` and multiply by `id` (product rule). -/
theorem moebiusIntegral_differentiableOn_vendored (h : MertensSqrt) :
    DifferentiableOn ℂ moebiusIntegral {s : ℂ | 1 / 2 < s.re} := by
  intro s₀ hs₀
  simp only [Set.mem_setOf_eq] at hs₀
  refine DifferentiableAt.differentiableWithinAt ?_
  set ε : ℝ := (s₀.re - 1 / 2) / 2 with hεdef
  have hε : 0 < ε := by rw [hεdef]; linarith
  have hfc : LocallyIntegrableOn mf (Set.Ioi (0 : ℝ)) := mf_locallyIntegrable
  have hf_top : mf =O[atTop] (fun t : ℝ => t ^ (-(-(1 / 2 + ε)))) := mf_isBigO_top h ε hε
  have hs_top : (-s₀).re < -(1 / 2 + ε) := by
    rw [Complex.neg_re]; linarith
  have hf_bot : mf =O[𝓝[>] (0 : ℝ)] (fun t : ℝ => t ^ (-((-s₀).re - 1))) := mf_isBigO_bot _
  have hs_bot : (-s₀).re - 1 < (-s₀).re := by linarith
  have hMellinDiff : DifferentiableAt ℂ (mellin mf) (-s₀) :=
    mellin_differentiableAt_of_isBigO_rpow hfc hf_top hs_top hf_bot hs_bot
  have hfun : moebiusIntegral = fun s : ℂ => s * mellin mf (-s) :=
    funext moebiusIntegral_eq_mellin
  rw [hfun]
  have h1 : DifferentiableAt ℂ (fun s : ℂ => -s) s₀ := by fun_prop
  have h2 : DifferentiableAt ℂ (fun s : ℂ => mellin mf (-s)) s₀ := hMellinDiff.comp s₀ h1
  have h3 : DifferentiableAt ℂ (fun s : ℂ => s) s₀ := by fun_prop
  exact h3.mul h2

/-- `ζ(s) · F(s) = 1` on `{Re s > ½} \ {1}`: true on `Re s > 1` by
`LSeries_zeta_mul_Lseries_moebius`, extended by the identity theorem. To avoid proving
preconnectedness of the punctured half-plane `{Re s > ½} \ {1}` (a genuine topological fact but
awkward to formalize directly), the extension goes through two convex open half-plane pieces
`Vp := {Re s>½, Im s>0}` and `Vm := {Re s>½, Im s<0}` (each excludes `1` automatically since
`Im 1 = 0`, and each is preconnected being convex), and a continuity argument along
`s + i/n → s` for the remaining real-axis case `Im s = 0`. -/
theorem zeta_mul_moebiusIntegral_eq_one_vendored (h : MertensSqrt) {s : ℂ} (hs : 1 / 2 < s.re) (hs1 : s ≠ 1) :
    riemannZeta s * moebiusIntegral s = 1 := by
  have hbase : ∀ w : ℂ, 1 < w.re → riemannZeta w * moebiusIntegral w = 1 := by
    intro w hw
    rw [moebiusIntegral_eq_LSeries_vendored hw, ← ArithmeticFunction.LSeries_zeta_eq_riemannZeta hw]
    exact ArithmeticFunction.LSeries_zeta_mul_Lseries_moebius hw
  have hkey : ∀ (V : Set ℂ), Convex ℝ V → IsOpen V → V ⊆ {s : ℂ | 1 / 2 < s.re} → (1 : ℂ) ∉ V →
      ∀ z₀ ∈ V, 1 < z₀.re →
      Set.EqOn (fun w => riemannZeta w * moebiusIntegral w) (fun _ => 1) V := by
    intro V hconv hopen hsub h1notin z₀ hz₀V hz₀
    have hAnalyticZeta : AnalyticOnNhd ℂ riemannZeta V := by
      apply DifferentiableOn.analyticOnNhd _ hopen
      intro w hw
      refine (differentiableAt_riemannZeta ?_).differentiableWithinAt
      intro he; apply h1notin; rw [← he]; exact hw
    have hAnalyticF : AnalyticOnNhd ℂ moebiusIntegral V :=
      ((moebiusIntegral_differentiableOn_vendored h).mono hsub).analyticOnNhd hopen
    have hAnalyticProd : AnalyticOnNhd ℂ (fun w => riemannZeta w * moebiusIntegral w) V :=
      hAnalyticZeta.mul hAnalyticF
    have hAnalyticOne : AnalyticOnNhd ℂ (fun _ : ℂ => (1 : ℂ)) V := analyticOnNhd_const
    have heventually : (fun w => riemannZeta w * moebiusIntegral w) =ᶠ[𝓝 z₀] (fun _ => (1 : ℂ)) := by
      have hnbhd : {w : ℂ | 1 < w.re} ∈ 𝓝 z₀ :=
        IsOpen.mem_nhds (isOpen_lt continuous_const Complex.continuous_re) hz₀
      filter_upwards [hnbhd] with w hw
      exact hbase w hw
    exact AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq hAnalyticProd hAnalyticOne
      hconv.isPreconnected hz₀V heventually
  have hVpconvex : Convex ℝ {s : ℂ | 1 / 2 < s.re ∧ 0 < s.im} := by
    have h1 : {s : ℂ | 1 / 2 < s.re ∧ 0 < s.im} =
        (Complex.reLm ⁻¹' (Set.Ioi (1 / 2 : ℝ))) ∩ (Complex.imLm ⁻¹' (Set.Ioi (0 : ℝ))) := by
      ext s; simp [Complex.reLm, Complex.imLm]
    rw [h1]
    exact ((convex_Ioi _).linear_preimage _).inter ((convex_Ioi _).linear_preimage _)
  have hVpopen : IsOpen {s : ℂ | 1 / 2 < s.re ∧ 0 < s.im} :=
    IsOpen.inter (isOpen_lt continuous_const Complex.continuous_re)
      (isOpen_lt continuous_const Complex.continuous_im)
  have hVmconvex : Convex ℝ {s : ℂ | 1 / 2 < s.re ∧ s.im < 0} := by
    have h1 : {s : ℂ | 1 / 2 < s.re ∧ s.im < 0} =
        (Complex.reLm ⁻¹' (Set.Ioi (1 / 2 : ℝ))) ∩ (Complex.imLm ⁻¹' (Set.Iio (0 : ℝ))) := by
      ext s; simp [Complex.reLm, Complex.imLm]
    rw [h1]
    exact ((convex_Ioi _).linear_preimage _).inter ((convex_Iio _).linear_preimage _)
  have hVmopen : IsOpen {s : ℂ | 1 / 2 < s.re ∧ s.im < 0} :=
    IsOpen.inter (isOpen_lt continuous_const Complex.continuous_re)
      (isOpen_lt Complex.continuous_im continuous_const)
  have hVp : ∀ w : ℂ, (1 / 2 < w.re ∧ 0 < w.im) → riemannZeta w * moebiusIntegral w = 1 :=
    hkey {s : ℂ | 1 / 2 < s.re ∧ 0 < s.im} hVpconvex hVpopen (fun w hw => hw.1)
      (by norm_num) (2 + I) (by norm_num) (by norm_num)
  have hVm : ∀ w : ℂ, (1 / 2 < w.re ∧ w.im < 0) → riemannZeta w * moebiusIntegral w = 1 :=
    hkey {s : ℂ | 1 / 2 < s.re ∧ s.im < 0} hVmconvex hVmopen (fun w hw => hw.1)
      (by norm_num) (2 - I) (by norm_num) (by norm_num)
  rcases lt_trichotomy s.im 0 with him | him | him
  · exact hVm s ⟨hs, him⟩
  · -- real axis case (`Im s = 0`): continuity along `s + i/n → s`
    have hcontZeta : ContinuousAt riemannZeta s :=
      (differentiableAt_riemannZeta hs1).continuousAt
    have hcontF : ContinuousAt moebiusIntegral s := by
      have hop : IsOpen {s : ℂ | 1 / 2 < s.re} := isOpen_lt continuous_const Complex.continuous_re
      exact ((moebiusIntegral_differentiableOn_vendored h).continuousOn).continuousAt (hop.mem_nhds hs)
    have hcontProd : ContinuousAt (fun w => riemannZeta w * moebiusIntegral w) s :=
      hcontZeta.mul hcontF
    set g : ℕ → ℂ := fun n => s + ((1 : ℝ) / (n + 1) : ℝ) * I with hgdef
    have hgtends : Tendsto g atTop (𝓝 s) := by
      have h0 : Tendsto (fun n : ℕ => ((1 : ℝ) / (n + 1) : ℝ)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      have h2 : Tendsto (fun n : ℕ => (((1 : ℝ) / (n + 1) : ℝ) : ℂ) * I) atTop (𝓝 (0 * I)) := by
        apply Tendsto.mul_const
        exact_mod_cast (Complex.continuous_ofReal.tendsto' 0 0 rfl).comp h0
      simp only [zero_mul] at h2
      have h3 := Tendsto.const_add s h2
      simpa [hgdef] using h3
    have hgre : ∀ n, (g n).re = s.re := by
      intro n
      show (s + ((1 : ℝ) / (n + 1) : ℝ) * I).re = s.re
      rw [Complex.add_re, Complex.mul_re]
      simp only [Complex.ofReal_re, Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im,
        mul_one, sub_zero, add_zero]
    have hgim : ∀ n, (g n).im = (1 : ℝ) / (n + 1) := by
      intro n
      show (s + ((1 : ℝ) / (n + 1) : ℝ) * I).im = (1 : ℝ) / (n + 1)
      rw [Complex.add_im, Complex.mul_im]
      simp only [Complex.ofReal_re, Complex.I_im, mul_one, Complex.ofReal_im, Complex.I_re,
        mul_zero, add_zero, him, zero_add]
    have hgmem : ∀ n, 1 / 2 < (g n).re ∧ 0 < (g n).im := by
      intro n
      rw [hgre, hgim]
      exact ⟨hs, by positivity⟩
    have hconst : ∀ n, riemannZeta (g n) * moebiusIntegral (g n) = 1 := fun n => hVp (g n) (hgmem n)
    have hlim1 : Tendsto (fun n => riemannZeta (g n) * moebiusIntegral (g n)) atTop (𝓝 1) := by
      simp_rw [hconst]; exact tendsto_const_nhds
    have hlim2 : Tendsto (fun n => riemannZeta (g n) * moebiusIntegral (g n)) atTop
        (𝓝 (riemannZeta s * moebiusIntegral s)) := Filter.Tendsto.comp hcontProd hgtends
    exact tendsto_nhds_unique hlim2 hlim1
  · exact hVp s ⟨hs, him⟩

/-- **No zeros of `ζ` in `½ < Re s < 1` under `MertensSqrt`.** -/
theorem riemannZeta_ne_zero_of_half_lt_re_vendored (h : MertensSqrt) {s : ℂ} (hs : 1 / 2 < s.re) (hs1 : s.re < 1) :
    riemannZeta s ≠ 0 := by
  intro hz
  have hs1' : s ≠ 1 := by intro he; rw [he] at hs1; norm_num at hs1
  have := zeta_mul_moebiusIntegral_eq_one_vendored h hs hs1'
  rw [hz, zero_mul] at this
  exact absurd this (by norm_num)

/-- A nontrivial zero reflects to a nontrivial zero: `xi (1 - s) = xi s` and `Xi.xi_zero_iff_vendored`. -/
theorem nontrivialZero_one_sub_vendored {s : ℂ} (hs : RH.Thesis.IsNontrivialZero s) :
    RH.Thesis.IsNontrivialZero (1 - s) := by
  have hone_sub : RH.Thesis.Xi.xi (1 - s) = RH.Thesis.Xi.xi s := by
    unfold RH.Thesis.Xi.xi
    rw [completedRiemannZeta₀_one_sub]
    ring
  rw [← RH.Thesis.Xi.xi_zero_iff_vendored] at hs
  rw [← RH.Thesis.Xi.xi_zero_iff_vendored, hone_sub]
  exact hs

/-- **The Möbius door.** Square-root cancellation of the Möbius sums implies the Riemann Hypothesis. -/
theorem rh_of_mertensSqrt_vendored (h : MertensSqrt) : RH.Thesis.RiemannHypothesis := by
  intro s hs
  rcases lt_trichotomy s.re (1 / 2) with hlt | heq | hgt
  · exfalso
    have hs' := nontrivialZero_one_sub_vendored hs
    have hre' : (1 - s).re = 1 - s.re := by simp
    have h1 : 1 / 2 < (1 - s).re := by rw [hre']; linarith
    have h2 : (1 - s).re < 1 := by rw [hre']; linarith [hs.2.1]
    exact riemannZeta_ne_zero_of_half_lt_re_vendored h h1 h2 hs'.1
  · exact heq
  · exfalso
    exact riemannZeta_ne_zero_of_half_lt_re_vendored h hgt hs.2.2 hs.1

end

end RH.Thesis.MoebiusDoor
