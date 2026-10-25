/-
Copyright (c) 2026 the Brandt-FCC-Kerr framework authors.
Released under Apache 2.0 license.
-/
import RiemannHypothesis.ThetaLeeYang
import Mathlib.NumberTheory.ModularForms.DedekindEta
import Mathlib.Analysis.Normed.Module.MultipliableUniformlyOn
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Meromorphic.Order
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.RemovableSingularity

/-!
# RHClose.ThetaZerosLattice — the zero set of `jacobiTheta₂ (·) τ` is exactly the lattice
`½ + τ/2 + ℤ + ℤτ` (the triple-product converse, proved without the triple product)

**REBUILD RULE (verbatim, binds this file).** SEARCH SPHERE PACKING FIRST — the vendored
Sphere-Packing-Lean corpus (and Mathlib under it) almost always already contains or has
REDUCED what you are about to build. Before any build, derivation, or agent dispatch:
(1) search the corpus under MATHEMATICAL names (not our project names — the nomenclature
differs); (2) name the corpus file whose reduction the work stands on; (3) if no file can be
named, the search has not happened — stop and search. Absence claims require an exhaustive
SHOWN search (terms listed). THE THIRD CORPUS: our own sibling namespaces — `ClassicalRH/`
(incl. `Confluence/`), `RiemannHypothesis/`, `PrimeNumberTheoremAnd/` under `lean_rh_final` —
are corpora under the SAME rule. Every search sweeps them; every absence claim covers them.

**The search (2026-09-03, main session; terms `triple product`, `tripleProduct`,
`jacobiTheta.*tprod`, `theta.*∏'`, `jacobi.*product formula` over Mathlib, `SpherePacking/`,
`ClassicalRH/`, `RiemannHypothesis/`, `PrimeNumberTheoremAnd/`):** no Jacobi triple product and
no theta zero-set theorem anywhere (confirming `ThetaLeeYang.lean`'s own two-round search). What
DOES exist and is the template for this file:
- `Mathlib.NumberTheory.ModularForms.DedekindEta`: the infinite product `∏' n, (1 - eta_q n z)`
  with `one_sub_eta_q_ne_zero`, `summable_eta_q`, `multipliableLocallyUniformlyOn_eta`,
  `eta_tprod_ne_zero`, `differentiableAt_eta_tprod`, `summable_logDeriv_one_sub_eta_q`,
  `tsum_logDeriv_eta_q` — every analytic fact about `∏ (1 + q^k w^{±1})` below is that file's
  argument with `1 - q^{n+1}` replaced by `1 + q^{2m+1} e^{±2πiz}`.
- `Mathlib.Analysis.Normed.Module.MultipliableUniformlyOn`: `hasProdLocallyUniformlyOn_nat_one_add`,
  `multipliableLocallyUniformlyOn_nat_one_add` (locally uniform convergence of `∏ (1 + f_m)` from a
  summable majorant).
- `SpherePacking/ModularForms/Eta.lean` (`eta_tprod_ne_zero`, `eta_differentiableAt`,
  `prod_tendstoUniformlyOn_tprod'`) and `SpherePacking/ModularForms/Delta/ImagAxis.lean`
  (`Complex.cexp_tsum_eq_tprod_func`): the corpus's own copies of the same machinery.
- `Mathlib.NumberTheory.ModularForms.JacobiTheta.TwoVariable`: `jacobiTheta₂`,
  `hasSum_jacobiTheta₂_term`, `differentiableAt_jacobiTheta₂_fst`, `jacobiTheta₂_add_left`
  (`θ(z+1) = θ(z)`), `jacobiTheta₂_add_left'` (`θ(z+τ) = exp(-πi(τ+2z)) θ(z)`).
- `RiemannHypothesis/ThetaLeeYang.lean` (S16): `jacobiTheta₂_half_add_half_tau`,
  `jacobiTheta₂_zero_lattice` (θ vanishes ON the lattice), `theta_half_periods` (θ(0;τ) ≠ 0),
  the Prop `ThetaZerosLattice` (the converse, the target of this file), and
  `theta_zeros_re_half (h : ThetaZerosLattice) …`.
- `SpherePacking/ModularForms/JacobiTheta.lean` (1307 lines, already imported by three rh_final
  files): `Θ₂`, `Θ₃`, `Θ₄` as `jacobiTheta₂` at `0`, `½`, and the `τ/2`-type point
  (`Θ₃_as_jacobiTheta₂`, `Θ₄_as_jacobiTheta₂`, `Θ₂_as_jacobiTheta₂`), Jacobi's identity
  `H₂ + H₄ = H₃` and `Delta_eq_H₂_H₃_H₄` (both by the weight-4 / weight-12 dimension argument),
  and the thetanull nonvanishing `H₂_ne_zero`, `H₃_ne_zero`, `H₄_ne_zero` on all of `ℍ` — the
  source of `theta_half_periods`. Searched there and in `SpherePacking/Dim24/MagicFunction/B/
  Zeros.lean`, `Psi/*`, `Contour/MobiusInv/*`, `Dim24/ModularForms/Varphi.lean` for any statement
  about zeros of `jacobiTheta₂` in the `z`-variable: none (grep `jacobiTheta₂ .* = 0`,
  `≠ 0`); the corpus knows the thetanulls, not the `z`-zero set.
- Mathlib analytic/meromorphic order: `analyticOrderAt`, `analyticOrderAt_mul`,
  `AnalyticAt.analyticOrderAt_sub_eq_one_of_deriv_ne_zero`, `analyticOrderAt_ne_zero`,
  `meromorphicOrderAt_mul`, `meromorphicOrderAt_inv`; removable singularities:
  `Complex.differentiableOn_update_limUnder_of_bddAbove`; Liouville:
  `Differentiable.apply_eq_apply_of_bounded`.

## The route (no triple product identity needed for the zero set)

Fix `τ` with `Im τ > 0`, write `q = e^{πiτ}` (`|q| < 1`) and `w = e^{2πiz}`. Define the product
`P(z) = ∏_{m ≥ 0} (1 + q^{2m+1} w)(1 + q^{2m+1} w⁻¹)` (`thetaProd`).

1. `P` is entire in `z` (locally uniform convergence: `‖q^{2m+1} w^{±1}‖ ≤ |q|^{2m+1} e^{2π|Im z|}`
   is summable on compacts — `hasProdLocallyUniformlyOn_nat_one_add`; then differentiability of a
   locally uniform limit of entire finite products, as in `differentiableAt_eta_tprod`).
2. `P(z + 1) = P(z)` (`w ↦ w`), and `P(z + τ) = e^{-πi(τ+2z)} P(z)`: under `w ↦ q² w` the first
   family shifts `m ↦ m+1` (losing the factor `1 + q w`) and the second shifts `m ↦ m-1`
   (gaining `1 + q⁻¹ w⁻¹ = (q w)⁻¹ (1 + q w)`), so `P(z+τ) = (q w)⁻¹ P(z)`. THE SAME multiplier as
   `jacobiTheta₂_add_left'`.
3. Zeros of `P`: a convergent product of nonvanishing factors with summable logs is nonzero
   (`eta_tprod_ne_zero`'s argument, `Complex.cexp_tsum_eq_tprod`), so `P(z) = 0` iff some factor
   vanishes iff `w = -q^{∓(2m+1)}` iff `z ∈ ½ + τ/2 + ℤ + ℤτ`. Each zero is SIMPLE: at such `z₀`
   exactly one factor vanishes (distinct `|q|^{±(2m+1)}` moduli), that factor has nonzero
   derivative there, and the product of the other factors is nonzero (`analyticOrderAt_mul`,
   `AnalyticAt.analyticOrderAt_sub_eq_one_of_deriv_ne_zero`).
4. `θ` vanishes on the lattice (`jacobiTheta₂_zero_lattice`), so at every zero `z₀` of `P` the
   order of `θ` is `≥ 1 =` the order of `P`, hence `θ/P` has a removable singularity at `z₀`
   (`meromorphicOrderAt_mul`/`_inv` give order `≥ 0`, or directly
   `Complex.differentiableOn_update_limUnder_of_bddAbove` with the bound `|θ/P| ≤ C` near `z₀`
   from `θ(z)/(z-z₀) → θ'(z₀)` and `P(z)/(z-z₀) → P'(z₀) ≠ 0`). So `F := θ/P` extends to an
   entire function with `θ = F · P` everywhere.
5. `F(z+1) = F(z)` and `F(z+τ) = F(z)` (the multipliers of `θ` and `P` cancel). A doubly periodic
   entire function is bounded (continuous on the compact parallelogram `{a + bτ : a, b ∈ [0,1]}`,
   and every `z` is congruent to a point of it), hence constant by Liouville
   (`Differentiable.apply_eq_apply_of_bounded`): `θ = c · P` with `c = θ(0)/P(0) ≠ 0`
   (`theta_half_periods`: `θ(0;τ) ≠ 0`; `P(0) ≠ 0` by step 3).
6. Therefore the zeros of `θ(·;τ)` are exactly the zeros of `P`: `ThetaZerosLattice` holds, and
   `ThetaLeeYang.theta_zeros_re_half` becomes unconditional.

Order of work for the sorry-filler: `thetaFactor_ne_zero_iff` → `summable_norm_thetaFactor_sub_one`
→ `thetaProd_ne_zero_of_forall_factor_ne_zero` → `thetaProd_eq_zero_iff` →
`thetaProd_zero_iff_lattice` → `thetaProd_differentiable` → `thetaProd_add_one` →
`thetaProd_add_tau` → `analyticOrderAt_thetaProd_eq_one` → `exists_entire_ratio` →
`ratio_periodic` → `ratio_const` → `jacobiTheta₂_eq_const_mul_thetaProd` →
`thetaZerosLattice_holds` → `theta_zeros_re_half_unconditional`.
-/

namespace RHClose.ThetaZerosLattice

open Complex Filter Topology
open scoped Real

noncomputable section

/-- One factor pair of the product: `(1 + q^{2m+1} e^{2πiz})(1 + q^{2m+1} e^{-2πiz})`,
`q = e^{πiτ}`. -/
def thetaFactor (τ z : ℂ) (m : ℕ) : ℂ :=
  (1 + Complex.exp (π * I * (2 * m + 1) * τ + 2 * π * I * z)) *
    (1 + Complex.exp (π * I * (2 * m + 1) * τ - 2 * π * I * z))

/-- The product `P(z) = ∏_{m ≥ 0} thetaFactor τ z m`. -/
def thetaProd (τ z : ℂ) : ℂ := ∏' m : ℕ, thetaFactor τ z m

/-- The lattice `½ + τ/2 + ℤ + ℤτ`. -/
def OnLattice (τ z : ℂ) : Prop := ∃ m n : ℤ, z = 1 / 2 + τ / 2 + m + n * τ

/-! ## Step 3a: where a single factor vanishes -/

/-- `1 + e^{u} = 0 ↔ u ∈ πi + 2πiℤ`; applied to both factors: `thetaFactor τ z m = 0` iff
`z = ½ + (2m+1)τ/2 + k` or `z = ½ - (2m+1)τ/2 + k` for some `k : ℤ`
(`Complex.exp_eq_neg_one_iff` or `Complex.exp_eq_exp_iff_exists_int` with `exp (πi) = -1`). -/
theorem thetaFactor_eq_zero_iff (τ z : ℂ) (m : ℕ) :
    thetaFactor τ z m = 0 ↔
      ∃ k : ℤ, z = 1 / 2 + (2 * m + 1) * τ / 2 + k ∨ z = 1 / 2 - (2 * m + 1) * τ / 2 + k := by
  have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hI2 : (2 * (π : ℂ) * I) ≠ 0 := by simp [hpi, Complex.I_ne_zero]
  have hzero_iff : ∀ u : ℂ, (1 : ℂ) + Complex.exp u = 0 ↔ ∃ k : ℤ, u = π * I + k * (2 * π * I) := by
    intro u
    have h1 : (1 : ℂ) + Complex.exp u = 0 ↔ Complex.exp u = -1 := by
      constructor <;> intro h <;> linear_combination h
    rw [h1, ← Complex.exp_pi_mul_I, Complex.exp_eq_exp_iff_exists_int]
  unfold thetaFactor
  rw [mul_eq_zero, hzero_iff, hzero_iff]
  constructor
  · rintro (⟨k, hk⟩ | ⟨k, hk⟩)
    · refine ⟨k, Or.inr ?_⟩
      have heq : 2 * π * I * z = 2 * π * I * (1 / 2 - (2 * m + 1) * τ / 2 + (k : ℂ)) := by
        linear_combination hk
      exact mul_left_cancel₀ hI2 heq
    · refine ⟨-k - 1, Or.inl ?_⟩
      have heq :
          2 * π * I * z = 2 * π * I * (1 / 2 + (2 * m + 1) * τ / 2 + ((-k - 1 : ℤ) : ℂ)) := by
        push_cast; linear_combination -hk
      exact mul_left_cancel₀ hI2 heq
  · rintro ⟨k, hk | hk⟩
    · exact Or.inr ⟨-k - 1, by rw [hk]; push_cast; ring⟩
    · exact Or.inl ⟨k, by rw [hk]; ring⟩

/-- A factor zero is a lattice point, and every lattice point is a factor zero for exactly the
`m` with `2m + 1 = |2n + 1|` where `z = ½ + τ/2 + k + nτ`. -/
theorem exists_factor_zero_iff_onLattice {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    (∃ m : ℕ, thetaFactor τ z m = 0) ↔ OnLattice τ z := by
  simp_rw [thetaFactor_eq_zero_iff]
  unfold OnLattice
  constructor
  · rintro ⟨m, k, hk | hk⟩
    · exact ⟨k, m, by rw [hk]; push_cast; ring⟩
    · exact ⟨k, -(m : ℤ) - 1, by rw [hk]; push_cast; ring⟩
  · rintro ⟨M, N, hz⟩
    by_cases hN : 0 ≤ N
    · obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le hN
      exact ⟨m, M, Or.inl (by rw [hz, hm]; push_cast; ring)⟩
    · have hle : (0 : ℤ) ≤ -N - 1 := by omega
      obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le hle
      have hN' : N = -(m : ℤ) - 1 := by omega
      exact ⟨m, M, Or.inr (by rw [hz, hN']; push_cast; ring)⟩

/-! ## Step 1/3b: convergence, nonvanishing off the factor zeros -/

/-- Generalized majorant: for any real bound `M` on `z.im` (both signs), `‖thetaFactor τ z m - 1‖`
is at most `2 * exp(2πM) * exp(-πτ.im(2m+1)) + exp(2πM)² * exp(-πτ.im·2(2m+1))`. Extracted so it
can be instantiated pointwise (`M = |z.im|`, `summable_norm_thetaFactor_sub_one`) and uniformly
over a compact set (`M = sSup` of `|·.im|` on `K`, `hasProdLocallyUniformlyOn_thetaFactor`). -/
private lemma norm_thetaFactor_sub_one_le (τ z : ℂ) (M : ℝ) (hM1 : z.im ≤ M) (hM2 : -z.im ≤ M)
    (m : ℕ) :
    ‖thetaFactor τ z m - 1‖ ≤
      2 * Real.exp (2 * π * M) * Real.exp (-π * τ.im * (2 * m + 1)) +
        Real.exp (2 * π * M) ^ 2 * Real.exp (-π * τ.im * (2 * (2 * m + 1))) := by
  set C : ℝ := Real.exp (2 * π * M) with hC_def
  have hthetaFactor_eq : thetaFactor τ z m - 1 =
      Complex.exp (π * I * (2 * m + 1) * τ + 2 * π * I * z) +
      Complex.exp (π * I * (2 * m + 1) * τ - 2 * π * I * z) +
      Complex.exp (π * I * (2 * m + 1) * τ + 2 * π * I * z) *
        Complex.exp (π * I * (2 * m + 1) * τ - 2 * π * I * z) := by
    unfold thetaFactor; ring
  have hre1 : (π * I * (2 * m + 1) * τ + 2 * π * I * z).re ≤
      -π * τ.im * (2 * m + 1) + 2 * π * M := by
    have heq : (π : ℂ) * I * (2 * m + 1) * τ + 2 * π * I * z
        = (π : ℂ) * I * ((2 * m + 1) * τ + 2 * z) := by ring
    rw [heq]
    have h : ((π : ℂ) * I * ((2 * m + 1) * τ + 2 * z)).re
        = -π * ((2 * m + 1) * τ + 2 * z).im := by simp [Complex.mul_re, Complex.mul_im]
    rw [h]
    have him : ((2 * (m : ℂ) + 1) * τ + 2 * z).im = (2 * (m : ℝ) + 1) * τ.im + 2 * z.im := by
      simp
    rw [him]
    ring_nf
    nlinarith [mul_le_mul_of_nonneg_left hM2 Real.pi_pos.le]
  have hre2 : (π * I * (2 * m + 1) * τ - 2 * π * I * z).re ≤
      -π * τ.im * (2 * m + 1) + 2 * π * M := by
    have heq : (π : ℂ) * I * (2 * m + 1) * τ - 2 * π * I * z
        = (π : ℂ) * I * ((2 * m + 1) * τ - 2 * z) := by ring
    rw [heq]
    have h : ((π : ℂ) * I * ((2 * m + 1) * τ - 2 * z)).re
        = -π * ((2 * m + 1) * τ - 2 * z).im := by simp [Complex.mul_re, Complex.mul_im]
    rw [h]
    have him : ((2 * (m : ℂ) + 1) * τ - 2 * z).im = (2 * (m : ℝ) + 1) * τ.im - 2 * z.im := by
      simp
    rw [him]
    ring_nf
    nlinarith [mul_le_mul_of_nonneg_left hM1 Real.pi_pos.le]
  have hnorm1 : ‖Complex.exp (π * I * (2 * m + 1) * τ + 2 * π * I * z)‖ ≤
      Real.exp (-π * τ.im * (2 * m + 1)) * C := by
    rw [Complex.norm_exp]
    calc Real.exp (π * I * (2 * m + 1) * τ + 2 * π * I * z).re
        ≤ Real.exp (-π * τ.im * (2 * m + 1) + 2 * π * M) := Real.exp_le_exp.mpr hre1
      _ = Real.exp (-π * τ.im * (2 * m + 1)) * C := by rw [Real.exp_add]
  have hnorm2 : ‖Complex.exp (π * I * (2 * m + 1) * τ - 2 * π * I * z)‖ ≤
      Real.exp (-π * τ.im * (2 * m + 1)) * C := by
    rw [Complex.norm_exp]
    calc Real.exp (π * I * (2 * m + 1) * τ - 2 * π * I * z).re
        ≤ Real.exp (-π * τ.im * (2 * m + 1) + 2 * π * M) := Real.exp_le_exp.mpr hre2
      _ = Real.exp (-π * τ.im * (2 * m + 1)) * C := by rw [Real.exp_add]
  have hnormprod : ‖Complex.exp (π * I * (2 * m + 1) * τ + 2 * π * I * z) *
        Complex.exp (π * I * (2 * m + 1) * τ - 2 * π * I * z)‖ ≤
      C ^ 2 * Real.exp (-π * τ.im * (2 * (2 * m + 1))) := by
    rw [norm_mul]
    have hexp1nn : (0 : ℝ) ≤ Real.exp (-π * τ.im * (2 * m + 1)) * C := by positivity
    have hmm := mul_le_mul hnorm1 hnorm2 (norm_nonneg _) hexp1nn
    have heq2 :
        (Real.exp (-π * τ.im * (2 * m + 1)) * C) * (Real.exp (-π * τ.im * (2 * m + 1)) * C)
          = C ^ 2 * Real.exp (-π * τ.im * (2 * (2 * m + 1))) := by
      have h1 : Real.exp (-π * τ.im * (2 * m + 1)) * Real.exp (-π * τ.im * (2 * m + 1))
          = Real.exp (-π * τ.im * (2 * (2 * m + 1))) := by
        rw [← Real.exp_add]; ring_nf
      calc (Real.exp (-π * τ.im * (2 * m + 1)) * C) * (Real.exp (-π * τ.im * (2 * m + 1)) * C)
          = (Real.exp (-π * τ.im * (2 * m + 1)) * Real.exp (-π * τ.im * (2 * m + 1))) * C ^ 2 := by
            ring
        _ = Real.exp (-π * τ.im * (2 * (2 * m + 1))) * C ^ 2 := by rw [h1]
        _ = C ^ 2 * Real.exp (-π * τ.im * (2 * (2 * m + 1))) := by ring
    rw [← heq2]
    exact hmm
  calc ‖thetaFactor τ z m - 1‖ = ‖Complex.exp (π * I * (2 * m + 1) * τ + 2 * π * I * z) +
        Complex.exp (π * I * (2 * m + 1) * τ - 2 * π * I * z) +
        Complex.exp (π * I * (2 * m + 1) * τ + 2 * π * I * z) *
          Complex.exp (π * I * (2 * m + 1) * τ - 2 * π * I * z)‖ := by rw [hthetaFactor_eq]
    _ ≤ ‖Complex.exp (π * I * (2 * m + 1) * τ + 2 * π * I * z) +
          Complex.exp (π * I * (2 * m + 1) * τ - 2 * π * I * z)‖ +
        ‖Complex.exp (π * I * (2 * m + 1) * τ + 2 * π * I * z) *
          Complex.exp (π * I * (2 * m + 1) * τ - 2 * π * I * z)‖ := norm_add_le _ _
    _ ≤ (‖Complex.exp (π * I * (2 * m + 1) * τ + 2 * π * I * z)‖ +
          ‖Complex.exp (π * I * (2 * m + 1) * τ - 2 * π * I * z)‖) +
        ‖Complex.exp (π * I * (2 * m + 1) * τ + 2 * π * I * z) *
          Complex.exp (π * I * (2 * m + 1) * τ - 2 * π * I * z)‖ := by
          gcongr; exact norm_add_le _ _
    _ ≤ (Real.exp (-π * τ.im * (2 * m + 1)) * C + Real.exp (-π * τ.im * (2 * m + 1)) * C) +
        C ^ 2 * Real.exp (-π * τ.im * (2 * (2 * m + 1))) := by gcongr
    _ = 2 * C * Real.exp (-π * τ.im * (2 * m + 1)) +
        C ^ 2 * Real.exp (-π * τ.im * (2 * (2 * m + 1))) := by ring

/-- The majorant: `‖thetaFactor τ z m - 1‖ ≤ 3 · |q|^{2m+1} · e^{2π|Im z|}` (for
`|q|^{2m+1} e^{2π |Im z|} ≤ 1`, say), summable in `m` since `|q| = e^{-π Im τ} < 1`. State the
bound in whatever form `hasProdLocallyUniformlyOn_nat_one_add` needs on a compact `K`. -/
theorem summable_norm_thetaFactor_sub_one {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    Summable (fun m : ℕ => ‖thetaFactor τ z m - 1‖) := by
  have hc : -π * τ.im < 0 := by nlinarith [Real.pi_pos]
  have hbound := norm_thetaFactor_sub_one_le τ z |z.im| (le_abs_self _) (neg_le_abs _)
  have hsum1 : Summable (fun m : ℕ =>
      2 * Real.exp (2 * π * |z.im|) * Real.exp (-π * τ.im * (2 * m + 1))) := by
    apply Summable.mul_left
    exact Real.summable_exp_nat_mul_of_ge hc (f := fun m => 2 * (m : ℝ) + 1) (by intro i; nlinarith)
  have hsum2 : Summable (fun m : ℕ =>
      Real.exp (2 * π * |z.im|) ^ 2 * Real.exp (-π * τ.im * (2 * (2 * m + 1)))) := by
    apply Summable.mul_left
    exact Real.summable_exp_nat_mul_of_ge hc (f := fun m => 2 * (2 * (m : ℝ) + 1))
      (by intro i; nlinarith)
  exact Summable.of_nonneg_of_le (fun m => norm_nonneg _) hbound (hsum1.add hsum2)

/-- Locally uniform convergence of the finite products to `thetaProd τ` on all of `ℂ`
(`hasProdLocallyUniformlyOn_nat_one_add` with `f m z = thetaFactor τ z m - 1`, `K = univ`). -/
theorem hasProdLocallyUniformlyOn_thetaFactor {τ : ℂ} (hτ : 0 < τ.im) :
    HasProdLocallyUniformlyOn (fun m : ℕ => fun z : ℂ => thetaFactor τ z m) (thetaProd τ)
      Set.univ := by
  have heq : (fun m : ℕ => fun z : ℂ => thetaFactor τ z m)
      = (fun m : ℕ => fun z : ℂ => 1 + (thetaFactor τ z m - 1)) := by
    funext m z; ring
  rw [heq]
  apply hasProdLocallyUniformlyOn_of_forall_compact isOpen_univ
  intro K _ hKcompact
  by_cases hKe : K.Nonempty
  · have hcont : ContinuousOn (fun z : ℂ => |z.im|) K := by fun_prop
    obtain ⟨z₀, hz₀, hSup, HB⟩ := hKcompact.exists_sSup_image_eq_and_ge hKe hcont
    have hc : -π * τ.im < 0 := by nlinarith [Real.pi_pos]
    have hbound : ∀ m : ℕ, ∀ x ∈ K, ‖thetaFactor τ x m - 1‖ ≤
        2 * Real.exp (2 * π * |z₀.im|) * Real.exp (-π * τ.im * (2 * m + 1)) +
          Real.exp (2 * π * |z₀.im|) ^ 2 * Real.exp (-π * τ.im * (2 * (2 * m + 1))) := by
      intro m x hx
      have hxb := HB x hx
      exact norm_thetaFactor_sub_one_le τ x |z₀.im|
        (le_trans (le_abs_self x.im) hxb)
        (le_trans (neg_le_abs x.im) hxb) m
    have hu_summable : Summable (fun m : ℕ =>
        2 * Real.exp (2 * π * |z₀.im|) * Real.exp (-π * τ.im * (2 * m + 1)) +
          Real.exp (2 * π * |z₀.im|) ^ 2 * Real.exp (-π * τ.im * (2 * (2 * m + 1)))) := by
      have hsum1 : Summable (fun m : ℕ =>
          2 * Real.exp (2 * π * |z₀.im|) * Real.exp (-π * τ.im * (2 * m + 1))) := by
        apply Summable.mul_left
        exact Real.summable_exp_nat_mul_of_ge hc (f := fun m => 2 * (m : ℝ) + 1)
          (by intro i; nlinarith)
      have hsum2 : Summable (fun m : ℕ =>
          Real.exp (2 * π * |z₀.im|) ^ 2 * Real.exp (-π * τ.im * (2 * (2 * m + 1)))) := by
        apply Summable.mul_left
        exact Real.summable_exp_nat_mul_of_ge hc (f := fun m => 2 * (2 * (m : ℝ) + 1))
          (by intro i; nlinarith)
      exact hsum1.add hsum2
    have hthing := hu_summable.hasProdUniformlyOn_nat_one_add hKcompact
      (by filter_upwards with n x hx using hbound n x hx)
      (fun n => by unfold thetaFactor; fun_prop)
    have hgeq : (fun x : ℂ => ∏' i : ℕ, (1 + (thetaFactor τ x i - 1))) = thetaProd τ := by
      funext x; unfold thetaProd; congr 1; funext i; ring
    rwa [hgeq] at hthing
  · rw [hasProdUniformlyOn_iff_tendstoUniformlyOn]
    simpa [Set.not_nonempty_iff_eq_empty.mp hKe] using tendstoUniformlyOn_empty

/-- `thetaProd τ` is entire: locally uniform limit of the entire finite products
(`differentiableAt_eta_tprod`'s argument). -/
theorem thetaProd_differentiable {τ : ℂ} (hτ : 0 < τ.im) : Differentiable ℂ (thetaProd τ) := by
  have hopen : IsOpen (Set.univ : Set ℂ) := isOpen_univ
  have hdiff : DifferentiableOn ℂ (thetaProd τ) Set.univ := by
    apply (hasProdLocallyUniformlyOn_thetaFactor hτ).differentiableOn ?_ hopen
    filter_upwards with s
    simpa [Finset.prod_fn] using
      DifferentiableOn.finset_prod (u := s)
        (f := fun i (z : ℂ) => thetaFactor τ z i)
        (fun i _ => by unfold thetaFactor; fun_prop)
  intro z
  exact (hdiff z (Set.mem_univ z)).differentiableAt (hopen.mem_nhds (Set.mem_univ z))

/-- If no factor vanishes at `z`, the product is nonzero (`eta_tprod_ne_zero`'s argument:
`Complex.cexp_tsum_eq_tprod` with `Summable (fun m => log (thetaFactor τ z m))`). -/
theorem thetaProd_ne_zero_of_forall_factor_ne_zero {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ)
    (h : ∀ m : ℕ, thetaFactor τ z m ≠ 0) : thetaProd τ z ≠ 0 := by
  unfold thetaProd
  have heq : (fun m : ℕ => thetaFactor τ z m) = fun m => 1 + (thetaFactor τ z m - 1) := by
    funext m; ring
  rw [heq]
  exact tprod_one_add_ne_zero_of_summable (fun i => by simpa using h i)
    (summable_norm_thetaFactor_sub_one hτ z)

/-- `thetaProd τ z = 0 ↔ ∃ m, thetaFactor τ z m = 0` (⇐: `tprod_eq_zero_of_...`, a vanishing
factor kills a multipliable product — check `Multipliable.tprod_eq_zero` / `tprod_eq_zero_iff`
in Mathlib, else via the finite partial products). -/
theorem thetaProd_eq_zero_iff {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    thetaProd τ z = 0 ↔ ∃ m : ℕ, thetaFactor τ z m = 0 := by
  constructor
  · intro hz
    by_contra hne
    push_neg at hne
    exact thetaProd_ne_zero_of_forall_factor_ne_zero hτ z hne hz
  · intro hex
    unfold thetaProd
    exact tprod_of_exists_eq_zero hex

/-- **The zero set of the product is the lattice.** -/
theorem thetaProd_zero_iff_lattice {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    thetaProd τ z = 0 ↔ OnLattice τ z := by
  rw [thetaProd_eq_zero_iff hτ, exists_factor_zero_iff_onLattice hτ]

/-! ## Step 2: quasi-periodicity of the product -/

theorem thetaFactor_add_one (τ z : ℂ) (m : ℕ) : thetaFactor τ (z + 1) m = thetaFactor τ z m := by
  unfold thetaFactor
  have h1 : Complex.exp (π * I * (2 * m + 1) * τ + 2 * π * I * (z + 1))
      = Complex.exp (π * I * (2 * m + 1) * τ + 2 * π * I * z) := by
    have heq : π * I * (2 * m + 1) * τ + 2 * π * I * (z + 1)
        = (π * I * (2 * m + 1) * τ + 2 * π * I * z) + 2 * π * I := by ring
    rw [heq, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  have h2 : Complex.exp (π * I * (2 * m + 1) * τ - 2 * π * I * (z + 1))
      = Complex.exp (π * I * (2 * m + 1) * τ - 2 * π * I * z) := by
    have heq : π * I * (2 * m + 1) * τ - 2 * π * I * (z + 1)
        = (π * I * (2 * m + 1) * τ - 2 * π * I * z) - 2 * π * I := by ring
    rw [heq, Complex.exp_sub, Complex.exp_two_pi_mul_I]
    ring
  rw [h1, h2]

theorem thetaProd_add_one (τ z : ℂ) : thetaProd τ (z + 1) = thetaProd τ z := by
  unfold thetaProd
  exact tprod_congr (fun m => thetaFactor_add_one τ z m)

/-- The `+`-family factor alone, `1 + q^{2m+1} e^{2πiz}`, as a NAMED (not inline-lambda)
function: keeping it opaque is what makes `tprod_eq_zero_mul'`'s unification with the shifted
family fast (an inline lambda forces an expensive higher-order/cast defeq check). -/
def plusFactor (τ z : ℂ) (m : ℕ) : ℂ := 1 + Complex.exp (π * I * (2 * m + 1) * τ + 2 * π * I * z)

/-- The `-`-family factor alone, `1 + q^{2m+1} e^{-2πiz}`. -/
def minusFactor (τ z : ℂ) (m : ℕ) : ℂ := 1 + Complex.exp (π * I * (2 * m + 1) * τ - 2 * π * I * z)

private lemma thetaFactor_eq_mul (τ z : ℂ) (m : ℕ) :
    thetaFactor τ z m = plusFactor τ z m * minusFactor τ z m := rfl

private lemma summable_norm_exp_plus {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    Summable (fun m : ℕ => ‖Complex.exp (π * I * (2 * m + 1) * τ + 2 * π * I * z)‖) := by
  have hc : -π * τ.im < 0 := by nlinarith [Real.pi_pos]
  have heq : (fun m : ℕ => ‖Complex.exp (π * I * (2 * m + 1) * τ + 2 * π * I * z)‖)
      = fun m : ℕ => Real.exp (-2 * π * z.im) * Real.exp (-π * τ.im * (2 * m + 1)) := by
    funext m
    rw [Complex.norm_exp]
    have heqre : (π * I * (2 * m + 1) * τ + 2 * π * I * z).re
        = -2 * π * z.im + -π * τ.im * (2 * m + 1) := by
      have heq2 : (π : ℂ) * I * (2 * m + 1) * τ + 2 * π * I * z
          = (π : ℂ) * I * ((2 * m + 1) * τ + 2 * z) := by ring
      rw [heq2]
      have h : ((π : ℂ) * I * ((2 * m + 1) * τ + 2 * z)).re
          = -π * ((2 * m + 1) * τ + 2 * z).im := by simp [Complex.mul_re, Complex.mul_im]
      rw [h]
      have him : ((2 * (m : ℂ) + 1) * τ + 2 * z).im = (2 * (m : ℝ) + 1) * τ.im + 2 * z.im := by
        simp
      rw [him]; ring
    rw [heqre, Real.exp_add]
  rw [heq]
  apply Summable.mul_left
  exact Real.summable_exp_nat_mul_of_ge hc (f := fun m => 2 * (m : ℝ) + 1) (by intro i; nlinarith)

private lemma summable_norm_exp_minus {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    Summable (fun m : ℕ => ‖Complex.exp (π * I * (2 * m + 1) * τ - 2 * π * I * z)‖) := by
  have hc : -π * τ.im < 0 := by nlinarith [Real.pi_pos]
  have heq : (fun m : ℕ => ‖Complex.exp (π * I * (2 * m + 1) * τ - 2 * π * I * z)‖)
      = fun m : ℕ => Real.exp (2 * π * z.im) * Real.exp (-π * τ.im * (2 * m + 1)) := by
    funext m
    rw [Complex.norm_exp]
    have heqre : (π * I * (2 * m + 1) * τ - 2 * π * I * z).re
        = 2 * π * z.im + -π * τ.im * (2 * m + 1) := by
      have heq2 : (π : ℂ) * I * (2 * m + 1) * τ - 2 * π * I * z
          = (π : ℂ) * I * ((2 * m + 1) * τ - 2 * z) := by ring
      rw [heq2]
      have h : ((π : ℂ) * I * ((2 * m + 1) * τ - 2 * z)).re
          = -π * ((2 * m + 1) * τ - 2 * z).im := by simp [Complex.mul_re, Complex.mul_im]
      rw [h]
      have him : ((2 * (m : ℂ) + 1) * τ - 2 * z).im = (2 * (m : ℝ) + 1) * τ.im - 2 * z.im := by
        simp
      rw [him]; ring
    rw [heqre, Real.exp_add]
  rw [heq]
  apply Summable.mul_left
  exact Real.summable_exp_nat_mul_of_ge hc (f := fun m => 2 * (m : ℝ) + 1) (by intro i; nlinarith)

private lemma multipliable_plusFactor {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    Multipliable (plusFactor τ z) := by
  unfold plusFactor
  exact multipliable_one_add_of_summable (summable_norm_exp_plus hτ z)

private lemma multipliable_minusFactor {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    Multipliable (minusFactor τ z) := by
  unfold minusFactor
  exact multipliable_one_add_of_summable (summable_norm_exp_minus hτ z)

private lemma multipliable_plusFactor_tail {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    Multipliable (fun m : ℕ => plusFactor τ z (m + 1)) := by
  unfold plusFactor
  apply multipliable_one_add_of_summable
  exact (summable_norm_exp_plus hτ z).comp_injective (add_left_injective 1)

private lemma multipliable_minusFactor_tail {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    Multipliable (fun m : ℕ => minusFactor τ z (m + 1)) := by
  unfold minusFactor
  apply multipliable_one_add_of_summable
  exact (summable_norm_exp_minus hτ z).comp_injective (add_left_injective 1)

private lemma tprod_plusFactor_eq (τ z : ℂ) (hτ : 0 < τ.im) :
    (∏' m : ℕ, plusFactor τ z m) = plusFactor τ z 0 * ∏' m : ℕ, plusFactor τ z (m + 1) :=
  tprod_eq_zero_mul' (f := plusFactor τ z) (multipliable_plusFactor_tail hτ z)

private lemma tprod_minusFactor_eq (τ z : ℂ) (hτ : 0 < τ.im) :
    (∏' m : ℕ, minusFactor τ z m) = minusFactor τ z 0 * ∏' m : ℕ, minusFactor τ z (m + 1) :=
  tprod_eq_zero_mul' (f := minusFactor τ z) (multipliable_minusFactor_tail hτ z)

/-- `P(z + τ) = e^{-πi(τ + 2z)} · P(z)`: the first family reindexes `m ↦ m + 1` (dropping the
`m = 0` factor `1 + q e^{2πiz}`), the second reindexes `m ↦ m - 1` (gaining
`1 + q⁻¹ e^{-2πiz} = (q e^{2πiz})⁻¹ (1 + q e^{2πiz})`). Prove on finite partial products and pass
to the limit, or via `tprod_eq_zero_mul`/`Multipliable.tprod_eq_mul_tprod_ite`-type shifts. -/
theorem thetaProd_add_tau {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    thetaProd τ (z + τ) = Complex.exp (-(π * I * (τ + 2 * z))) * thetaProd τ z := by
  have hMa : Multipliable (plusFactor τ z) := multipliable_plusFactor hτ z
  have hMb : Multipliable (minusFactor τ z) := multipliable_minusFactor hτ z
  have hMa' : Multipliable (plusFactor τ (z + τ)) := multipliable_plusFactor hτ (z + τ)
  have hMb' : Multipliable (minusFactor τ (z + τ)) := multipliable_minusFactor hτ (z + τ)
  have hthetaProd_z : thetaProd τ z = (∏' m, plusFactor τ z m) * ∏' m, minusFactor τ z m := by
    unfold thetaProd
    rw [show (fun m : ℕ => thetaFactor τ z m)
        = fun m => plusFactor τ z m * minusFactor τ z m from rfl, ← hMa.tprod_mul hMb]
  have hthetaProd_zτ : thetaProd τ (z + τ) =
      (∏' m, plusFactor τ (z + τ) m) * ∏' m, minusFactor τ (z + τ) m := by
    unfold thetaProd
    rw [show (fun m : ℕ => thetaFactor τ (z + τ) m)
        = fun m => plusFactor τ (z + τ) m * minusFactor τ (z + τ) m from rfl,
      ← hMa'.tprod_mul hMb']
  have ha'_eq : (fun m : ℕ => plusFactor τ (z + τ) m) = fun m => plusFactor τ z (m + 1) := by
    funext m; unfold plusFactor; congr 2; push_cast; ring
  have hApeel : (∏' m : ℕ, plusFactor τ z m) =
      plusFactor τ z 0 * ∏' m : ℕ, plusFactor τ z (m + 1) := tprod_plusFactor_eq τ z hτ
  have hb'succ_eq :
      (fun m : ℕ => minusFactor τ (z + τ) (m + 1)) = fun m => minusFactor τ z m := by
    funext m; unfold minusFactor; congr 2; push_cast; ring
  have hBpeel : (∏' m : ℕ, minusFactor τ (z + τ) m) =
      minusFactor τ (z + τ) 0 * ∏' m : ℕ, minusFactor τ (z + τ) (m + 1) :=
    tprod_minusFactor_eq τ (z + τ) hτ
  rw [hb'succ_eq] at hBpeel
  have hb'0 : minusFactor τ (z + τ) 0 =
      Complex.exp (-(π * I * τ + 2 * π * I * z)) * plusFactor τ z 0 := by
    unfold minusFactor plusFactor
    have hexp0 : Complex.exp (π * I * (2 * (0 : ℕ) + 1) * τ + 2 * π * I * z)
        = Complex.exp (π * I * τ + 2 * π * I * z) := by congr 1; push_cast; ring
    have hexp0' : Complex.exp (π * I * (2 * (0 : ℕ) + 1) * τ - 2 * π * I * (z + τ))
        = Complex.exp (-(π * I * τ + 2 * π * I * z)) := by congr 1; push_cast; ring
    rw [hexp0, hexp0', Complex.exp_neg]
    have hw : Complex.exp (π * I * τ + 2 * π * I * z) ≠ 0 := Complex.exp_ne_zero _
    field_simp
    ring
  rw [ha'_eq] at hthetaProd_zτ
  rw [hApeel] at hthetaProd_z
  rw [hBpeel, hb'0] at hthetaProd_zτ
  rw [hthetaProd_zτ, hthetaProd_z]
  have hexpeq :
      Complex.exp (-(π * I * (τ + 2 * z))) = Complex.exp (-(π * I * τ + 2 * π * I * z)) := by
    congr 1; ring
  rw [hexpeq]
  ring

/-! ## Step 3c: simplicity of the zeros -/

/-- Locally uniform convergence of the SHIFTED family `m ↦ thetaFactor τ z (m+N)`, for any shift
`N : ℕ` (`N = 0` recovers `hasProdLocallyUniformlyOn_thetaFactor`). Same majorant argument. -/
private lemma hasProdLocallyUniformlyOn_thetaFactor_shift {τ : ℂ} (hτ : 0 < τ.im) (N : ℕ) :
    HasProdLocallyUniformlyOn (fun m : ℕ => fun z : ℂ => thetaFactor τ z (m + N))
      (fun z => ∏' m : ℕ, thetaFactor τ z (m + N)) Set.univ := by
  have heq : (fun m : ℕ => fun z : ℂ => thetaFactor τ z (m + N))
      = (fun m : ℕ => fun z : ℂ => 1 + (thetaFactor τ z (m + N) - 1)) := by
    funext m z; ring
  rw [heq]
  apply hasProdLocallyUniformlyOn_of_forall_compact isOpen_univ
  intro K _ hKcompact
  by_cases hKe : K.Nonempty
  · have hcont : ContinuousOn (fun z : ℂ => |z.im|) K := by fun_prop
    obtain ⟨z₀, hz₀, hSup, HB⟩ := hKcompact.exists_sSup_image_eq_and_ge hKe hcont
    have hc : -π * τ.im < 0 := by nlinarith [Real.pi_pos]
    have hbound : ∀ m : ℕ, ∀ x ∈ K, ‖thetaFactor τ x (m + N) - 1‖ ≤
        2 * Real.exp (2 * π * |z₀.im|) * Real.exp (-π * τ.im * (2 * ((m + N : ℕ) : ℝ) + 1)) +
          Real.exp (2 * π * |z₀.im|) ^ 2 *
            Real.exp (-π * τ.im * (2 * (2 * ((m + N : ℕ) : ℝ) + 1))) := by
      intro m x hx
      have hxb := HB x hx
      exact norm_thetaFactor_sub_one_le τ x |z₀.im|
        (le_trans (le_abs_self x.im) hxb)
        (le_trans (neg_le_abs x.im) hxb) (m + N)
    have hNnn : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
    have hu_summable : Summable (fun m : ℕ =>
        2 * Real.exp (2 * π * |z₀.im|) * Real.exp (-π * τ.im * (2 * ((m + N : ℕ) : ℝ) + 1)) +
          Real.exp (2 * π * |z₀.im|) ^ 2 *
            Real.exp (-π * τ.im * (2 * (2 * ((m + N : ℕ) : ℝ) + 1)))) := by
      have hsum1 : Summable (fun m : ℕ =>
          2 * Real.exp (2 * π * |z₀.im|) * Real.exp (-π * τ.im * (2 * ((m + N : ℕ) : ℝ) + 1))) := by
        apply Summable.mul_left
        exact Real.summable_exp_nat_mul_of_ge hc (f := fun m => 2 * (((m + N : ℕ)) : ℝ) + 1)
          (by intro i; push_cast; nlinarith)
      have hsum2 : Summable (fun m : ℕ =>
          Real.exp (2 * π * |z₀.im|) ^ 2 *
            Real.exp (-π * τ.im * (2 * (2 * ((m + N : ℕ) : ℝ) + 1)))) := by
        apply Summable.mul_left
        exact Real.summable_exp_nat_mul_of_ge hc (f := fun m => 2 * (2 * (((m + N : ℕ)) : ℝ) + 1))
          (by intro i; push_cast; nlinarith)
      exact hsum1.add hsum2
    have hthing := hu_summable.hasProdUniformlyOn_nat_one_add hKcompact
      (by filter_upwards with n x hx using hbound n x hx)
      (fun n => by unfold thetaFactor; fun_prop)
    have hgeq : (fun x : ℂ => ∏' i : ℕ, (1 + (thetaFactor τ x (i + N) - 1))) =
        (fun z => ∏' m : ℕ, thetaFactor τ z (m + N)) := by
      funext x; congr 1; funext i; ring
    rwa [hgeq] at hthing
  · rw [hasProdUniformlyOn_iff_tendstoUniformlyOn]
    simpa [Set.not_nonempty_iff_eq_empty.mp hKe] using tendstoUniformlyOn_empty

/-- The shifted family's product is entire, same argument as `thetaProd_differentiable`. -/
private lemma thetaFactor_shift_differentiable {τ : ℂ} (hτ : 0 < τ.im) (N : ℕ) :
    Differentiable ℂ (fun z => ∏' m : ℕ, thetaFactor τ z (m + N)) := by
  have hopen : IsOpen (Set.univ : Set ℂ) := isOpen_univ
  have hdiff : DifferentiableOn ℂ (fun z => ∏' m : ℕ, thetaFactor τ z (m + N)) Set.univ := by
    apply (hasProdLocallyUniformlyOn_thetaFactor_shift hτ N).differentiableOn ?_ hopen
    filter_upwards with s
    simpa [Finset.prod_fn] using
      DifferentiableOn.finset_prod (u := s)
        (f := fun i (z : ℂ) => thetaFactor τ z (i + N))
        (fun i _ => by unfold thetaFactor; fun_prop)
  intro z
  exact (hdiff z (Set.mem_univ z)).differentiableAt (hopen.mem_nhds (Set.mem_univ z))

/-- `plusFactor τ z m = 0 ↔ z = ½ - (2m+1)τ/2 + k` (half of `thetaFactor_eq_zero_iff`, isolated
to the `+`-family alone; needed to distinguish which of the two sub-factors of `thetaFactor`
vanishes at a given lattice point). -/
private lemma plusFactor_eq_zero_iff (τ z : ℂ) (m : ℕ) :
    plusFactor τ z m = 0 ↔ ∃ k : ℤ, z = 1 / 2 - (2 * m + 1) * τ / 2 + k := by
  have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hI2 : (2 * (π : ℂ) * I) ≠ 0 := by simp [hpi, Complex.I_ne_zero]
  unfold plusFactor
  have h1 : (1 : ℂ) + Complex.exp (π * I * (2 * m + 1) * τ + 2 * π * I * z) = 0 ↔
      Complex.exp (π * I * (2 * m + 1) * τ + 2 * π * I * z) = -1 := by
    constructor <;> intro h <;> linear_combination h
  rw [h1, ← Complex.exp_pi_mul_I, Complex.exp_eq_exp_iff_exists_int]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have heq : 2 * π * I * z = 2 * π * I * (1 / 2 - (2 * m + 1) * τ / 2 + (k : ℂ)) := by
      linear_combination hk
    exact mul_left_cancel₀ hI2 heq
  · rintro ⟨k, hk⟩
    exact ⟨k, by rw [hk]; ring⟩

/-- `minusFactor τ z m = 0 ↔ z = ½ + (2m+1)τ/2 + k` (the `-`-family analogue). -/
private lemma minusFactor_eq_zero_iff (τ z : ℂ) (m : ℕ) :
    minusFactor τ z m = 0 ↔ ∃ k : ℤ, z = 1 / 2 + (2 * m + 1) * τ / 2 + k := by
  have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hI2 : (2 * (π : ℂ) * I) ≠ 0 := by simp [hpi, Complex.I_ne_zero]
  unfold minusFactor
  have h1 : (1 : ℂ) + Complex.exp (π * I * (2 * m + 1) * τ - 2 * π * I * z) = 0 ↔
      Complex.exp (π * I * (2 * m + 1) * τ - 2 * π * I * z) = -1 := by
    constructor <;> intro h <;> linear_combination h
  rw [h1, ← Complex.exp_pi_mul_I, Complex.exp_eq_exp_iff_exists_int]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨-k - 1, ?_⟩
    have heq : 2 * π * I * z = 2 * π * I * (1 / 2 + (2 * m + 1) * τ / 2 + ((-k - 1 : ℤ) : ℂ)) := by
      push_cast; linear_combination -hk
    exact mul_left_cancel₀ hI2 heq
  · rintro ⟨k, hk⟩
    refine ⟨-k - 1, by rw [hk]; push_cast; ring⟩

/-- Uniqueness of the integer pair `(M,N)` in a lattice representation `z = M + Nτ`, from
`Im τ > 0` making `(1,τ)` an `ℝ`-basis of `ℂ`. -/
private lemma onLattice_rep_unique {τ : ℂ} (hτ : 0 < τ.im) {M N M' N' : ℤ}
    (h : (M : ℂ) + N * τ = (M' : ℂ) + N' * τ) : M = M' ∧ N = N' := by
  have himeq : ((M : ℂ) + N * τ).im = ((M' : ℂ) + N' * τ).im := by rw [h]
  simp only [Complex.add_im, Complex.mul_im, Complex.intCast_im, Complex.intCast_re] at himeq
  have hNeq : (N : ℝ) * τ.im = (N' : ℝ) * τ.im := by linarith [himeq]
  have hN : N = N' := by
    have := mul_right_cancel₀ (ne_of_gt hτ) hNeq
    exact_mod_cast this
  subst hN
  have hreeq : ((M : ℂ) + N * τ).re = ((M' : ℂ) + N * τ).re := by rw [h]
  simp only [Complex.add_re, Complex.mul_re, Complex.intCast_im, Complex.intCast_re] at hreeq
  have hM : (M : ℝ) = (M' : ℝ) := by linarith [hreeq]
  exact ⟨by exact_mod_cast hM, rfl⟩

/-- The two sub-factors of `thetaFactor τ · m` never vanish simultaneously (their zero loci are
the `N = -(m+1)` and `N = m` lattice cosets, which are disjoint since `-(m+1) < 0 ≤ m`). -/
private lemma not_plus_and_minus_zero {τ : ℂ} (hτ : 0 < τ.im) {z : ℂ} {m : ℕ}
    (hp : plusFactor τ z m = 0) (hm : minusFactor τ z m = 0) : False := by
  obtain ⟨k₁, hk1⟩ := (plusFactor_eq_zero_iff τ z m).mp hp
  obtain ⟨k₂, hk2⟩ := (minusFactor_eq_zero_iff τ z m).mp hm
  have heq : (k₁ : ℂ) + ((-(m : ℤ) - 1 : ℤ) : ℂ) * τ = (k₂ : ℂ) + ((m : ℤ) : ℂ) * τ := by
    have e1 : z = 1 / 2 + τ / 2 + (k₁ : ℂ) + ((-(m : ℤ) - 1 : ℤ) : ℂ) * τ := by
      rw [hk1]; push_cast; ring
    have e2 : z = 1 / 2 + τ / 2 + (k₂ : ℂ) + ((m : ℤ) : ℂ) * τ := by rw [hk2]; push_cast; ring
    linear_combination e1.symm.trans e2
  have hN := (onLattice_rep_unique hτ heq).2
  omega

/-- The index `m` at which `thetaFactor τ z ·` vanishes is unique (Step 3c's simplicity
statement, isolated from the analytic-order computation). -/
private lemma thetaFactor_zero_unique {τ : ℂ} (hτ : 0 < τ.im) {z : ℂ} {m₁ m₂ : ℕ}
    (h1 : thetaFactor τ z m₁ = 0) (h2 : thetaFactor τ z m₂ = 0) : m₁ = m₂ := by
  rw [thetaFactor_eq_mul] at h1 h2
  rcases mul_eq_zero.mp h1 with hp1 | hm1 <;> rcases mul_eq_zero.mp h2 with hp2 | hm2
  · obtain ⟨k₁, hk1⟩ := (plusFactor_eq_zero_iff τ z m₁).mp hp1
    obtain ⟨k₂, hk2⟩ := (plusFactor_eq_zero_iff τ z m₂).mp hp2
    have heq : (k₁ : ℂ) + ((-(m₁ : ℤ) - 1 : ℤ) : ℂ) * τ = (k₂ : ℂ) + ((-(m₂ : ℤ) - 1 : ℤ) : ℂ) * τ := by
      have e1 : z = 1 / 2 + τ / 2 + (k₁ : ℂ) + ((-(m₁ : ℤ) - 1 : ℤ) : ℂ) * τ := by
        rw [hk1]; push_cast; ring
      have e2 : z = 1 / 2 + τ / 2 + (k₂ : ℂ) + ((-(m₂ : ℤ) - 1 : ℤ) : ℂ) * τ := by
        rw [hk2]; push_cast; ring
      linear_combination e1.symm.trans e2
    have hN := (onLattice_rep_unique hτ heq).2
    omega
  · exfalso
    obtain ⟨k₁, hk1⟩ := (plusFactor_eq_zero_iff τ z m₁).mp hp1
    obtain ⟨k₂, hk2⟩ := (minusFactor_eq_zero_iff τ z m₂).mp hm2
    have heq : (k₁ : ℂ) + ((-(m₁ : ℤ) - 1 : ℤ) : ℂ) * τ = (k₂ : ℂ) + ((m₂ : ℤ) : ℂ) * τ := by
      have e1 : z = 1 / 2 + τ / 2 + (k₁ : ℂ) + ((-(m₁ : ℤ) - 1 : ℤ) : ℂ) * τ := by
        rw [hk1]; push_cast; ring
      have e2 : z = 1 / 2 + τ / 2 + (k₂ : ℂ) + ((m₂ : ℤ) : ℂ) * τ := by rw [hk2]; push_cast; ring
      linear_combination e1.symm.trans e2
    have hN := (onLattice_rep_unique hτ heq).2
    omega
  · exfalso
    obtain ⟨k₁, hk1⟩ := (minusFactor_eq_zero_iff τ z m₁).mp hm1
    obtain ⟨k₂, hk2⟩ := (plusFactor_eq_zero_iff τ z m₂).mp hp2
    have heq : (k₁ : ℂ) + ((m₁ : ℤ) : ℂ) * τ = (k₂ : ℂ) + ((-(m₂ : ℤ) - 1 : ℤ) : ℂ) * τ := by
      have e1 : z = 1 / 2 + τ / 2 + (k₁ : ℂ) + ((m₁ : ℤ) : ℂ) * τ := by rw [hk1]; push_cast; ring
      have e2 : z = 1 / 2 + τ / 2 + (k₂ : ℂ) + ((-(m₂ : ℤ) - 1 : ℤ) : ℂ) * τ := by
        rw [hk2]; push_cast; ring
      linear_combination e1.symm.trans e2
    have hN := (onLattice_rep_unique hτ heq).2
    omega
  · obtain ⟨k₁, hk1⟩ := (minusFactor_eq_zero_iff τ z m₁).mp hm1
    obtain ⟨k₂, hk2⟩ := (minusFactor_eq_zero_iff τ z m₂).mp hm2
    have heq : (k₁ : ℂ) + ((m₁ : ℤ) : ℂ) * τ = (k₂ : ℂ) + ((m₂ : ℤ) : ℂ) * τ := by
      have e1 : z = 1 / 2 + τ / 2 + (k₁ : ℂ) + ((m₁ : ℤ) : ℂ) * τ := by rw [hk1]; push_cast; ring
      have e2 : z = 1 / 2 + τ / 2 + (k₂ : ℂ) + ((m₂ : ℤ) : ℂ) * τ := by rw [hk2]; push_cast; ring
      linear_combination e1.symm.trans e2
    have := (onLattice_rep_unique hτ heq).2
    exact_mod_cast this

private lemma deriv_plusFactor (τ z : ℂ) (m : ℕ) :
    deriv (fun w => plusFactor τ w m) z
      = 2 * π * I * Complex.exp (π * I * (2 * m + 1) * τ + 2 * π * I * z) := by
  unfold plusFactor
  have h1 : HasDerivAt (fun w : ℂ => π * I * (2 * m + 1) * τ + 2 * π * I * w) (2 * π * I) z := by
    have := (hasDerivAt_id z).const_mul (2 * π * I)
    simpa using this.const_add (π * I * (2 * m + 1) * τ)
  have h2 := (Complex.hasDerivAt_exp (π * I * (2 * m + 1) * τ + 2 * π * I * z)).comp z h1
  have h3 := (hasDerivAt_const z (1 : ℂ)).add h2
  simpa [Function.comp, mul_comm] using h3.deriv

private lemma deriv_minusFactor (τ z : ℂ) (m : ℕ) :
    deriv (fun w => minusFactor τ w m) z
      = -(2 * π * I) * Complex.exp (π * I * (2 * m + 1) * τ - 2 * π * I * z) := by
  unfold minusFactor
  have h1 : HasDerivAt (fun w : ℂ => π * I * (2 * m + 1) * τ - 2 * π * I * w) (-(2 * π * I)) z := by
    have := (hasDerivAt_id z).const_mul (2 * π * I)
    simpa using this.const_sub (π * I * (2 * m + 1) * τ)
  have h2 := (Complex.hasDerivAt_exp (π * I * (2 * m + 1) * τ - 2 * π * I * z)).comp z h1
  have h3 := (hasDerivAt_const z (1 : ℂ)).add h2
  simpa [Function.comp, mul_comm] using h3.deriv

private lemma analyticAt_plusFactor (τ z : ℂ) (m : ℕ) :
    AnalyticAt ℂ (fun w => plusFactor τ w m) z := by
  apply Differentiable.analyticAt; unfold plusFactor; fun_prop

private lemma analyticAt_minusFactor (τ z : ℂ) (m : ℕ) :
    AnalyticAt ℂ (fun w => minusFactor τ w m) z := by
  apply Differentiable.analyticAt; unfold minusFactor; fun_prop

private lemma analyticOrderAt_plusFactor_eq_one {τ z₀ : ℂ} {m : ℕ}
    (hz : plusFactor τ z₀ m = 0) : analyticOrderAt (fun w => plusFactor τ w m) z₀ = 1 := by
  have hf' : deriv (fun w => plusFactor τ w m) z₀ ≠ 0 := by
    rw [deriv_plusFactor]
    have h1 : Complex.exp (π * I * (2 * m + 1) * τ + 2 * π * I * z₀) ≠ 0 := Complex.exp_ne_zero _
    have h2 : (2 : ℂ) * π * I ≠ 0 := by
      have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      simp [hpi, Complex.I_ne_zero]
    exact mul_ne_zero h2 h1
  have hthis := (analyticAt_plusFactor τ z₀ m).analyticOrderAt_sub_eq_one_of_deriv_ne_zero hf'
  simp only [hz, sub_zero] at hthis
  exact hthis

private lemma analyticOrderAt_minusFactor_eq_one {τ z₀ : ℂ} {m : ℕ}
    (hz : minusFactor τ z₀ m = 0) : analyticOrderAt (fun w => minusFactor τ w m) z₀ = 1 := by
  have hf' : deriv (fun w => minusFactor τ w m) z₀ ≠ 0 := by
    rw [deriv_minusFactor]
    have h1 : Complex.exp (π * I * (2 * m + 1) * τ - 2 * π * I * z₀) ≠ 0 := Complex.exp_ne_zero _
    have h2 : -(2 * π * I) ≠ (0 : ℂ) := by
      have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      simp [hpi, Complex.I_ne_zero]
    exact mul_ne_zero h2 h1
  have hthis := (analyticAt_minusFactor τ z₀ m).analyticOrderAt_sub_eq_one_of_deriv_ne_zero hf'
  simp only [hz, sub_zero] at hthis
  exact hthis

private lemma analyticOrderAt_eq_zero_of_ne_zero {f : ℂ → ℂ} {z₀ : ℂ}
    (hf : AnalyticAt ℂ f z₀) (hz : f z₀ ≠ 0) : analyticOrderAt f z₀ = 0 :=
  analyticOrderAt_eq_zero.mpr (Or.inr hz)

/-- At a zero `z₀`, exactly one factor vanishes and it does so to first order, the others being
nonzero: `analyticOrderAt (thetaProd τ) z₀ = 1`. -/
theorem analyticOrderAt_thetaProd_eq_one {τ : ℂ} (hτ : 0 < τ.im) {z₀ : ℂ}
    (hz₀ : thetaProd τ z₀ = 0) : analyticOrderAt (thetaProd τ) z₀ = 1 := by
  obtain ⟨m₀, hm₀⟩ := (thetaProd_eq_zero_iff hτ z₀).mp hz₀
  set N := m₀ + 1 with hN_def
  have hm₀mem : m₀ ∈ Finset.range N := Finset.self_mem_range_succ m₀
  have hMshift : ∀ z : ℂ, Multipliable (fun n : ℕ => thetaFactor τ z (n + N)) := by
    intro z
    have h := (summable_norm_thetaFactor_sub_one hτ z).comp_injective (add_left_injective N)
    have heq2 : (fun m : ℕ => thetaFactor τ z (m + N))
        = fun m => 1 + (thetaFactor τ z (m + N) - 1) := by funext m; ring
    rw [heq2]
    exact multipliable_one_add_of_summable h
  have hsplit : ∀ z : ℂ, thetaProd τ z =
      (∏ i ∈ Finset.range N, thetaFactor τ z i) * ∏' i, thetaFactor τ z (i + N) := by
    intro z
    show (∏' m : ℕ, thetaFactor τ z m) = _
    exact (hMshift z).prod_mul_tprod_nat_mul'.symm
  have hsplit_fun : thetaProd τ = (fun z => ∏ i ∈ Finset.range N, thetaFactor τ z i) *
      (fun z => ∏' i, thetaFactor τ z (i + N)) := funext hsplit
  have htail_ne : (∏' i, thetaFactor τ z₀ (i + N)) ≠ 0 := by
    have hne : ∀ i : ℕ, thetaFactor τ z₀ (i + N) ≠ 0 := by
      intro i hcontra
      have := thetaFactor_zero_unique hτ hcontra hm₀
      omega
    have heq2 : (fun m : ℕ => thetaFactor τ z₀ (m + N))
        = fun m => 1 + (thetaFactor τ z₀ (m + N) - 1) := by funext m; ring
    rw [heq2]
    exact tprod_one_add_ne_zero_of_summable (fun i => by simpa using hne i)
      ((summable_norm_thetaFactor_sub_one hτ z₀).comp_injective (add_left_injective N))
  have htail_an : AnalyticAt ℂ (fun z => ∏' i, thetaFactor τ z (i + N)) z₀ :=
    (thetaFactor_shift_differentiable hτ N).analyticAt z₀
  have htail_order : analyticOrderAt (fun z => ∏' i, thetaFactor τ z (i + N)) z₀ = 0 :=
    analyticOrderAt_eq_zero_of_ne_zero htail_an htail_ne
  have hfin_diff : Differentiable ℂ (fun z => ∏ i ∈ Finset.range N, thetaFactor τ z i) := by
    simpa [Finset.prod_fn] using
      Differentiable.finset_prod (u := Finset.range N)
        (f := fun i (z : ℂ) => thetaFactor τ z i)
        (fun i _ => by unfold thetaFactor; fun_prop)
  have hfin_an : AnalyticAt ℂ (fun z => ∏ i ∈ Finset.range N, thetaFactor τ z i) z₀ :=
    hfin_diff.analyticAt z₀
  have hfin_eq : (fun z => ∏ i ∈ Finset.range N, thetaFactor τ z i)
      = (fun z => thetaFactor τ z m₀) *
        (fun z => ∏ i ∈ (Finset.range N).erase m₀, thetaFactor τ z i) := by
    funext z
    exact (Finset.mul_prod_erase (Finset.range N) (thetaFactor τ z) hm₀mem).symm
  have hrest_diff :
      Differentiable ℂ (fun z => ∏ i ∈ (Finset.range N).erase m₀, thetaFactor τ z i) := by
    simpa [Finset.prod_fn] using
      Differentiable.finset_prod (u := (Finset.range N).erase m₀)
        (f := fun i (z : ℂ) => thetaFactor τ z i)
        (fun i _ => by unfold thetaFactor; fun_prop)
  have hrest_an : AnalyticAt ℂ (fun z => ∏ i ∈ (Finset.range N).erase m₀, thetaFactor τ z i) z₀ :=
    hrest_diff.analyticAt z₀
  have hrest_ne : (∏ i ∈ (Finset.range N).erase m₀, thetaFactor τ z₀ i) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro i hi
    have hine : i ≠ m₀ := (Finset.mem_erase.mp hi).1
    intro hcontra
    exact hine (thetaFactor_zero_unique hτ hcontra hm₀)
  have hrest_order : analyticOrderAt
      (fun z => ∏ i ∈ (Finset.range N).erase m₀, thetaFactor τ z i) z₀ = 0 :=
    analyticOrderAt_eq_zero_of_ne_zero hrest_an hrest_ne
  have hm0_an : AnalyticAt ℂ (fun z => thetaFactor τ z m₀) z₀ := by
    rw [show (fun z => thetaFactor τ z m₀) = (fun z => plusFactor τ z m₀) *
        (fun z => minusFactor τ z m₀) from rfl]
    exact (analyticAt_plusFactor τ z₀ m₀).mul (analyticAt_minusFactor τ z₀ m₀)
  have hm0_order : analyticOrderAt (fun z => thetaFactor τ z m₀) z₀ = 1 := by
    rw [thetaFactor_eq_mul] at hm₀
    rcases mul_eq_zero.mp hm₀ with hp | hm
    · have ho1 := analyticOrderAt_plusFactor_eq_one hp
      have ho2 : analyticOrderAt (fun w => minusFactor τ w m₀) z₀ = 0 := by
        apply analyticOrderAt_eq_zero_of_ne_zero (analyticAt_minusFactor τ z₀ m₀)
        intro hm2
        exact not_plus_and_minus_zero hτ hp hm2
      rw [show (fun z => thetaFactor τ z m₀) = (fun z => plusFactor τ z m₀) *
          (fun z => minusFactor τ z m₀) from rfl]
      rw [analyticOrderAt_mul (analyticAt_plusFactor τ z₀ m₀) (analyticAt_minusFactor τ z₀ m₀),
        ho1, ho2]
      simp
    · have ho2 := analyticOrderAt_minusFactor_eq_one hm
      have ho1 : analyticOrderAt (fun w => plusFactor τ w m₀) z₀ = 0 := by
        apply analyticOrderAt_eq_zero_of_ne_zero (analyticAt_plusFactor τ z₀ m₀)
        intro hp2
        exact not_plus_and_minus_zero hτ hp2 hm
      rw [show (fun z => thetaFactor τ z m₀) = (fun z => plusFactor τ z m₀) *
          (fun z => minusFactor τ z m₀) from rfl]
      rw [analyticOrderAt_mul (analyticAt_plusFactor τ z₀ m₀) (analyticAt_minusFactor τ z₀ m₀),
        ho1, ho2]
      simp
  have hfin_order : analyticOrderAt (fun z => ∏ i ∈ Finset.range N, thetaFactor τ z i) z₀ = 1 := by
    rw [hfin_eq, analyticOrderAt_mul hm0_an hrest_an, hm0_order, hrest_order]
    simp
  rw [hsplit_fun, analyticOrderAt_mul hfin_an htail_an, hfin_order, htail_order]
  simp

/-! ## Step 4: the ratio `θ/P` is entire -/

/-- Near a lattice point `z₀`, the ratio `θ/P` is bounded on a punctured neighbourhood: `P`
factors as `(z-z₀) * g z` with `g` analytic and `g z₀ ≠ 0` (from `analyticOrderAt_thetaProd_eq_one`
via `AnalyticAt.analyticOrderAt_eq_natCast`), and `θ(z)/(z-z₀) → θ'(z₀)` (since `θ(z₀) = 0` and `θ`
is differentiable, via `HasDerivAt.tendsto_slope`), so `θ/P = (θ(z)/(z-z₀))/g(z)` stays bounded. -/
private lemma bounded_ratio_near_lattice_point {τ z₀ : ℂ} (hτ : 0 < τ.im)
    (hz₀ : thetaProd τ z₀ = 0) :
    ∃ s ∈ 𝓝 z₀, (∀ z ∈ s \ {z₀}, thetaProd τ z ≠ 0) ∧
      BddAbove ((norm ∘ (fun z => jacobiTheta₂ z τ / thetaProd τ z)) '' (s \ {z₀})) := by
  have hPan : AnalyticAt ℂ (thetaProd τ) z₀ := (thetaProd_differentiable hτ).analyticAt z₀
  obtain ⟨g, hg_an, hg_ne, hg_eq⟩ :=
    (hPan.analyticOrderAt_eq_natCast (n := 1)).mp (analyticOrderAt_thetaProd_eq_one hτ hz₀)
  simp only [pow_one, smul_eq_mul] at hg_eq
  have hθ_deriv : HasDerivAt (jacobiTheta₂ · τ) (jacobiTheta₂' z₀ τ) z₀ :=
    hasDerivAt_jacobiTheta₂_fst z₀ hτ
  have hslope := hθ_deriv.tendsto_slope
  have hθz₀ : jacobiTheta₂ z₀ τ = 0 := by
    obtain ⟨m, n, hmn⟩ := (thetaProd_zero_iff_lattice hτ z₀).mp hz₀
    rw [hmn]; exact RiemannHypothesis.ThetaLeeYang.jacobiTheta₂_zero_lattice τ m n
  have hgcont : ContinuousAt g z₀ := hg_an.continuousAt
  have hslope_bdd : ∀ᶠ z in 𝓝[≠] z₀, ‖slope (jacobiTheta₂ · τ) z₀ z‖ ≤ ‖jacobiTheta₂' z₀ τ‖ + 1 := by
    have h5 := hslope.eventually (Metric.ball_mem_nhds (jacobiTheta₂' z₀ τ) one_pos)
    filter_upwards [h5] with z hz
    have h6 : dist (slope (jacobiTheta₂ · τ) z₀ z) (jacobiTheta₂' z₀ τ) < 1 := hz
    calc ‖slope (jacobiTheta₂ · τ) z₀ z‖
        ≤ ‖jacobiTheta₂' z₀ τ‖ + dist (slope (jacobiTheta₂ · τ) z₀ z) (jacobiTheta₂' z₀ τ) := by
          rw [dist_eq_norm]
          calc ‖slope (jacobiTheta₂ · τ) z₀ z‖
              = ‖jacobiTheta₂' z₀ τ + (slope (jacobiTheta₂ · τ) z₀ z - jacobiTheta₂' z₀ τ)‖ := by
                ring_nf
            _ ≤ ‖jacobiTheta₂' z₀ τ‖ + ‖slope (jacobiTheta₂ · τ) z₀ z - jacobiTheta₂' z₀ τ‖ :=
                norm_add_le _ _
      _ ≤ ‖jacobiTheta₂' z₀ τ‖ + 1 := by linarith
  have hg_bdd : ∀ᶠ z in 𝓝[≠] z₀, ‖g z₀‖ / 2 < ‖g z‖ := by
    have hnormcont : ContinuousAt (fun z => ‖g z‖) z₀ := hgcont.norm
    have h2 : ‖g z₀‖ / 2 < ‖g z₀‖ := by
      have := norm_pos_iff.mpr hg_ne; linarith
    have h3 := hnormcont.eventually (eventually_gt_nhds h2)
    exact h3.filter_mono nhdsWithin_le_nhds
  have hg_ne_nhds : ∀ᶠ z in 𝓝 z₀, g z ≠ 0 := hgcont.eventually_ne hg_ne
  have hcomb : ∀ᶠ z in 𝓝[≠] z₀,
      thetaProd τ z ≠ 0 ∧
        ‖jacobiTheta₂ z τ / thetaProd τ z‖ ≤ (‖jacobiTheta₂' z₀ τ‖ + 1) / (‖g z₀‖ / 2) := by
    have hg_eq' : ∀ᶠ z in 𝓝[≠] z₀, thetaProd τ z = (z - z₀) * g z :=
      hg_eq.filter_mono nhdsWithin_le_nhds
    have hg_ne_nhds' : ∀ᶠ z in 𝓝[≠] z₀, g z ≠ 0 := hg_ne_nhds.filter_mono nhdsWithin_le_nhds
    filter_upwards [hg_eq', hg_ne_nhds', hslope_bdd, hg_bdd, self_mem_nhdsWithin]
      with z heq hgz hsl hgb hzne
    have hzz₀ : z ≠ z₀ := hzne
    have hPne : thetaProd τ z ≠ 0 := by
      rw [heq]; exact mul_ne_zero (sub_ne_zero.mpr hzz₀) hgz
    refine ⟨hPne, ?_⟩
    have hgpos : (0 : ℝ) < ‖g z₀‖ / 2 := by positivity
    have hslope_eq : slope (jacobiTheta₂ · τ) z₀ z = jacobiTheta₂ z τ / (z - z₀) := by
      simp [slope, vsub_eq_sub, hθz₀, div_eq_inv_mul]
    rw [hslope_eq] at hsl
    rw [heq, show jacobiTheta₂ z τ / ((z - z₀) * g z) = (jacobiTheta₂ z τ / (z - z₀)) / g z from
      div_mul_eq_div_div _ _ _, norm_div]
    calc ‖jacobiTheta₂ z τ / (z - z₀)‖ / ‖g z‖
        ≤ (‖jacobiTheta₂' z₀ τ‖ + 1) / ‖g z‖ := by gcongr
      _ ≤ (‖jacobiTheta₂' z₀ τ‖ + 1) / (‖g z₀‖ / 2) := by
          apply div_le_div_of_nonneg_left (by positivity) hgpos hgb.le
  rw [eventually_nhdsWithin_iff] at hcomb
  obtain ⟨s, hs_mem, hs_sub⟩ := Filter.eventually_iff_exists_mem.mp hcomb
  refine ⟨s, hs_mem, fun z hz => (hs_sub z hz.1 (by simpa using hz.2)).1, ?_⟩
  refine ⟨(‖jacobiTheta₂' z₀ τ‖ + 1) / (‖g z₀‖ / 2), ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  exact (hs_sub z hz.1 (by simpa using hz.2)).2

/-- There is an entire `F` with `θ(z;τ) = F z · P(z)` for all `z`. Off the lattice `F = θ/P`;
at a lattice point both vanish, `P` to order exactly one, so the singularity is removable
(`Complex.differentiableOn_update_limUnder_of_bddAbove`, or the meromorphic-order API:
`meromorphicOrderAt (θ/P) z₀ ≥ 0`). -/
theorem exists_entire_ratio {τ : ℂ} (hτ : 0 < τ.im) :
    ∃ F : ℂ → ℂ, Differentiable ℂ F ∧ ∀ z : ℂ, jacobiTheta₂ z τ = F z * thetaProd τ z := by
  classical
  set F₀ : ℂ → ℂ := fun z => jacobiTheta₂ z τ / thetaProd τ z with hF₀_def
  set F : ℂ → ℂ := fun z => if thetaProd τ z = 0 then limUnder (𝓝[≠] z) F₀ else F₀ z with hF_def
  refine ⟨F, ?_, ?_⟩
  · intro z₀
    by_cases hz₀ : thetaProd τ z₀ = 0
    · obtain ⟨s, hs_mem, hs_ne, hs_bdd⟩ := bounded_ratio_near_lattice_point hτ hz₀
      have hd : DifferentiableOn ℂ F₀ (s \ {z₀}) := by
        intro z hz
        exact (DifferentiableAt.div (differentiableAt_jacobiTheta₂_fst z hτ)
          ((thetaProd_differentiable hτ) z) (hs_ne z hz)).differentiableWithinAt
      have hupdate := Complex.differentiableOn_update_limUnder_of_bddAbove hs_mem hd hs_bdd
      have hFeq : ∀ z ∈ s, F z = Function.update F₀ z₀ (limUnder (𝓝[≠] z₀) F₀) z := by
        intro z hz
        by_cases hzz : z = z₀
        · subst hzz
          simp [hF_def, hz₀]
        · rw [Function.update_of_ne hzz]
          simp only [hF_def]
          rw [if_neg (hs_ne z ⟨hz, hzz⟩)]
      exact ((hupdate.congr hFeq).differentiableAt hs_mem)
    · have hPcont : ContinuousAt (thetaProd τ) z₀ :=
        (thetaProd_differentiable hτ).continuous.continuousAt
      have hopen : {z : ℂ | thetaProd τ z ≠ 0} ∈ 𝓝 z₀ := hPcont.eventually_ne hz₀
      have heqOn : F =ᶠ[𝓝 z₀] F₀ := by
        filter_upwards [hopen] with z hz
        simp only [hF_def, hF₀_def]
        rw [if_neg hz]
      have hd0 : DifferentiableAt ℂ F₀ z₀ :=
        DifferentiableAt.div (differentiableAt_jacobiTheta₂_fst z₀ hτ)
          ((thetaProd_differentiable hτ) z₀) hz₀
      exact hd0.congr_of_eventuallyEq heqOn
  · intro z
    by_cases hz : thetaProd τ z = 0
    · have hθz : jacobiTheta₂ z τ = 0 := by
        obtain ⟨m, n, hmn⟩ := (thetaProd_zero_iff_lattice hτ z).mp hz
        rw [hmn]; exact RiemannHypothesis.ThetaLeeYang.jacobiTheta₂_zero_lattice τ m n
      rw [hθz, hz, mul_zero]
    · show jacobiTheta₂ z τ = F z * thetaProd τ z
      rw [hF_def]
      simp only [if_neg hz, hF₀_def]
      field_simp

/-! ## Step 5: doubly periodic entire ⇒ constant -/

/-- Any `F` as in `exists_entire_ratio` is `1`- and `τ`-periodic (the multipliers cancel; off the
lattice divide, on the lattice use continuity / density of the complement). -/
theorem ratio_periodic {τ : ℂ} (hτ : 0 < τ.im) {F : ℂ → ℂ} (hF : Differentiable ℂ F)
    (hθ : ∀ z : ℂ, jacobiTheta₂ z τ = F z * thetaProd τ z) :
    (∀ z, F (z + 1) = F z) ∧ (∀ z, F (z + τ) = F z) := by
  have hS : Set.Countable {z : ℂ | OnLattice τ z} := by
    have heq : {z : ℂ | OnLattice τ z}
        = Set.range (fun p : ℤ × ℤ => 1 / 2 + τ / 2 + (p.1 : ℂ) + (p.2 : ℂ) * τ) := by
      ext z
      simp only [Set.mem_setOf_eq, Set.mem_range, OnLattice]
      constructor
      · rintro ⟨m, n, h⟩; exact ⟨(m, n), h.symm⟩
      · rintro ⟨⟨m, n⟩, h⟩; exact ⟨m, n, h.symm⟩
    rw [heq]
    exact Set.countable_range _
  have hdense : Dense ({z : ℂ | OnLattice τ z}ᶜ) := hS.dense_compl ℂ
  constructor
  · have key : Set.EqOn (fun z => F (z + 1)) F {z : ℂ | OnLattice τ z}ᶜ := by
      intro z hz
      simp only [Set.mem_compl_iff, Set.mem_setOf_eq] at hz
      have hPz_ne : thetaProd τ z ≠ 0 := fun h => hz ((thetaProd_zero_iff_lattice hτ z).mp h)
      have h1 := hθ (z + 1)
      rw [jacobiTheta₂_add_left, thetaProd_add_one, hθ z] at h1
      exact (mul_right_cancel₀ hPz_ne h1).symm
    have hcont1 : Continuous (fun z => F (z + 1)) := hF.continuous.comp (by fun_prop)
    have hext := Continuous.ext_on hdense hcont1 hF.continuous key
    exact fun z => congrFun hext z
  · have key : Set.EqOn (fun z => F (z + τ)) F {z : ℂ | OnLattice τ z}ᶜ := by
      intro z hz
      simp only [Set.mem_compl_iff, Set.mem_setOf_eq] at hz
      have hPz_ne : thetaProd τ z ≠ 0 := fun h => hz ((thetaProd_zero_iff_lattice hτ z).mp h)
      have hcexp_ne : Complex.exp (-(π * I * (τ + 2 * z))) ≠ 0 := Complex.exp_ne_zero _
      have h1 := hθ (z + τ)
      rw [jacobiTheta₂_add_left', thetaProd_add_tau hτ, hθ z] at h1
      have h2 : Complex.exp (-π * I * (τ + 2 * z)) = Complex.exp (-(π * I * (τ + 2 * z))) := by
        congr 1; ring
      rw [h2] at h1
      have h3 : Complex.exp (-(π * I * (τ + 2 * z))) * thetaProd τ z ≠ 0 :=
        mul_ne_zero hcexp_ne hPz_ne
      have h4 : F z * (Complex.exp (-(π * I * (τ + 2 * z))) * thetaProd τ z) =
          F (z + τ) * (Complex.exp (-(π * I * (τ + 2 * z))) * thetaProd τ z) := by
        rw [← mul_assoc, ← mul_assoc]; linear_combination h1
      exact (mul_right_cancel₀ h3 h4).symm
    have hcont2 : Continuous (fun z => F (z + τ)) := hF.continuous.comp (by fun_prop)
    have hext := Continuous.ext_on hdense hcont2 hF.continuous key
    exact fun z => congrFun hext z

/-- A doubly periodic entire function is bounded, hence constant (Liouville). Boundedness: every
`z` is `z₀ + m + nτ` with `z₀` in the compact parallelogram `{a + bτ : a, b ∈ [0,1]}`
(`Im τ > 0` makes `(1, τ)` a real basis), and `F` is continuous there. -/
theorem ratio_const {τ : ℂ} (hτ : 0 < τ.im) {F : ℂ → ℂ} (hF : Differentiable ℂ F)
    (h1 : ∀ z, F (z + 1) = F z) (hτp : ∀ z, F (z + τ) = F z) :
    ∀ z w : ℂ, F z = F w := by
  have hper1 : Function.Periodic F (1 : ℂ) := h1
  have hperτ : Function.Periodic F τ := hτp
  have hF_int1 : ∀ (z : ℂ) (m : ℤ), F (z + m) = F z := by
    intro z m
    have h := hper1.sub_int_mul_eq (x := z) (-m)
    rwa [show z - ((-m : ℤ) : ℂ) * 1 = z + (m : ℂ) by push_cast; ring] at h
  have hF_intτ : ∀ (z : ℂ) (n : ℤ), F (z + n * τ) = F z := by
    intro z n
    have h := hperτ.sub_int_mul_eq (x := z) (-n)
    rwa [show z - ((-n : ℤ) : ℂ) * τ = z + (n : ℂ) * τ by push_cast; ring] at h
  set K : Set ℂ := (fun p : ℝ × ℝ => (p.1 : ℂ) + (p.2 : ℂ) * τ) ''
      ((Set.Icc (0 : ℝ) (1 : ℝ)) ×ˢ (Set.Icc (0 : ℝ) (1 : ℝ))) with hK_def
  have hK_compact : IsCompact K := by
    apply IsCompact.image _ (by fun_prop)
    exact (isCompact_Icc.prod isCompact_Icc)
  have hFK_bounded : Bornology.IsBounded (F '' K) := (hK_compact.image hF.continuous).isBounded
  have hrange_sub : Set.range F ⊆ F '' K := by
    rintro _ ⟨z, rfl⟩
    have hτim_ne : τ.im ≠ 0 := ne_of_gt hτ
    set y : ℝ := z.im / τ.im with hy_def
    set x : ℝ := z.re - y * τ.re with hx_def
    have hzeq : z = (x : ℂ) + (y : ℂ) * τ := by
      apply Complex.ext
      · simp [hx_def, Complex.add_re, Complex.mul_re]
      · simp [hy_def, Complex.add_im, Complex.mul_im]
        field_simp
    set m : ℤ := ⌊x⌋ with hm_def
    set n : ℤ := ⌊y⌋ with hn_def
    refine ⟨((Int.fract x : ℝ) : ℂ) + ((Int.fract y : ℝ) : ℂ) * τ,
      ⟨(Int.fract x, Int.fract y), ⟨⟨Int.fract_nonneg x, (Int.fract_lt_one x).le⟩,
        ⟨Int.fract_nonneg y, (Int.fract_lt_one y).le⟩⟩, rfl⟩, ?_⟩
    have hxfrac : ((Int.fract x : ℝ) : ℂ) = (x : ℂ) - (m : ℂ) := by
      rw [Int.fract]; push_cast; ring
    have hyfrac : ((Int.fract y : ℝ) : ℂ) = (y : ℂ) - (n : ℂ) := by
      rw [Int.fract]; push_cast; ring
    rw [hxfrac, hyfrac]
    have step1 : F (z + ((-n : ℤ) : ℂ) * τ + ((-m : ℤ) : ℂ)) = F (z + ((-n : ℤ) : ℂ) * τ) :=
      hF_int1 (z + ((-n : ℤ) : ℂ) * τ) (-m)
    have step2 : F (z + ((-n : ℤ) : ℂ) * τ) = F z := hF_intτ z (-n)
    have goal_eq : ((x : ℂ) - m) + ((y : ℂ) - n) * τ
        = z + ((-n : ℤ) : ℂ) * τ + ((-m : ℤ) : ℂ) := by
      rw [hzeq]; push_cast; ring
    rw [goal_eq, step1, step2]
  exact fun z w => hF.apply_eq_apply_of_bounded (hFK_bounded.subset hrange_sub) z w

/-- **`θ(·;τ) = c · P` with `c ≠ 0`.** -/
theorem jacobiTheta₂_eq_const_mul_thetaProd {τ : ℂ} (hτ : 0 < τ.im) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ z : ℂ, jacobiTheta₂ z τ = c * thetaProd τ z := by
  obtain ⟨F, hF, hθ⟩ := exists_entire_ratio hτ
  obtain ⟨hp1, hpτ⟩ := ratio_periodic hτ hF hθ
  have hconst := ratio_const hτ hF hp1 hpτ
  refine ⟨F 0, fun hc => ?_, fun z => by rw [hθ z, hconst z 0]⟩
  have h0 := hθ 0
  rw [hc, zero_mul] at h0
  exact (RiemannHypothesis.ThetaLeeYang.theta_half_periods ⟨τ, hτ⟩).1 h0

/-! ## Step 6: the target -/

/-- **The triple-product converse.** Every zero of `jacobiTheta₂ (·) τ`, `Im τ > 0`, lies on
`½ + τ/2 + ℤ + ℤτ`. Discharges `RiemannHypothesis.ThetaLeeYang.ThetaZerosLattice`. -/
theorem thetaZerosLattice_holds : RiemannHypothesis.ThetaLeeYang.ThetaZerosLattice := by
  intro τ hτ z hz
  obtain ⟨c, hc, hθ⟩ := jacobiTheta₂_eq_const_mul_thetaProd hτ
  have heq : (0 : ℂ) = c * thetaProd τ z := by rw [← hz]; exact hθ z
  have hPz : thetaProd τ z = 0 := (mul_eq_zero.mp heq.symm).resolve_left hc
  exact (thetaProd_zero_iff_lattice hτ z).mp hPz

/-- **The theta chain is Lee–Yang on `Re z = ½ + ℤ`, unconditionally** (S16's
`theta_zeros_re_half` with its hypothesis discharged by `thetaZerosLattice_holds`). -/
theorem theta_zeros_re_half_unconditional {τ : ℂ} (hτ : 0 < τ.im) (hre : τ.re = 0)
    {z : ℂ} (hz : jacobiTheta₂ z τ = 0) : ∃ m : ℤ, z.re = 1 / 2 + m :=
  RiemannHypothesis.ThetaLeeYang.theta_zeros_re_half thetaZerosLattice_holds hτ hre hz

end

end RHClose.ThetaZerosLattice
