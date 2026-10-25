/-
Copyright (c) 2026 the Brandt-FCC-Kerr framework authors.
Released under Apache 2.0 license.
-/
import RiemannHypothesis.PoleCombDominance

/-!
# `RHClose.PoleCombLimit` — landing `poleSharp − combSharp → +∞`

**REBUILD RULE (verbatim, binds this file).** SEARCH SPHERE PACKING FIRST — the vendored
Sphere-Packing-Lean corpus (and Mathlib under it) almost always already contains or has
REDUCED what you are about to build. Before any build, derivation, or agent dispatch:
(1) search the corpus under MATHEMATICAL names (not our project names — the nomenclature
differs); (2) name the corpus file whose reduction the work stands on; (3) if no file can be
named, the search has not happened — stop and search. Absence claims require an exhaustive
SHOWN search (terms listed). THE THIRD CORPUS: our own sibling namespaces — `ClassicalRH/`
(incl. `Confluence/`), `RiemannHypothesis/`, `PrimeNumberTheoremAnd/` under `lean_rh_final` —
are corpora under the SAME rule. Every search sweeps them; every absence claim covers them.

**Shown search.** `grep -rn "poleSharp\|combSharp"` across `RHClose/`, `RiemannHypothesis/`,
`ClassicalRH/`, `PrimeNumberTheoremAnd/`, `SpherePacking/`: hits ONLY inside
`RiemannHypothesis/PoleCombDominance.lean` itself — this composition has not been attempted
anywhere in the tree. The polynomial-vs-exponential tool this file stands on IS in the corpus:
`Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics.tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero`
(`x ^ s * exp (-b * x) → 0` for `b > 0`), the exact fact `SpherePacking.ForMathlib.ExpBounds.
exists_bound_pow_mul_exp_neg_mul` (`SpherePacking/ForMathlib/ExpBounds.lean:18`) itself wraps
(that file's version only extracts a uniform bound, not the limit — so the limit lemma is used
here directly rather than through that wrapper). `SpherePacking/ForMathlib/SpecificLimits.lean`
was read and contains only `Summable`-flavoured facts (`summable_pow_shift_mul_exp` etc.), not
`atTop`-limit facts, so it is not used.

## Context

`RiemannHypothesis.PoleCombDominance.combSharp_eq` gives the exact algebraic decomposition
`combSharp L = e^{L/2}·Σ_{n≤e^L}Λ(n)/n − e^{-L/2}·ψ(e^L)`, proven with zero `sorry`. Its own
docstring flags that composing this with the two PNT inputs
(`RiemannHypothesis.PNTCite.vonMangoldt_sum_div_sub_log_tendsto` and
`RiemannHypothesis.PNTCite.psi_div_self_tendsto_one`, both proven, zero `sorry`) into
`poleSharp − combSharp → +∞` was not landed. This file lands it.

## What this file proves

`poleSharp_sub_combSharp_atTop : Tendsto (fun L => poleSharp L - combSharp L) atTop atTop`.

**Strategy used** (the ratio route suggested in the dispatch): an exact closed-form identity
`poleSharp_sub_combSharp_eq` rewrites `poleSharp L - combSharp L` entirely in terms of
`Real.exp L`, `Real.exp (-L)`, `Real.exp (L/2)`, and two named "error" functions `mertensError`
and `psiError` (each provably `→ 0`, standing directly on the two cited PNT facts). Dividing by
`Real.exp L` and taking the limit gives `Tendsto (fun L => (poleSharp L - combSharp L) /
Real.exp L) atTop (nhds (1/2))` (`tendsto_ratio_half`) — the `e^{L/2}·L` term is killed by
`Mathlib`'s `tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero` (polynomial beaten by exponential).
Since `1/2 > 1/4`, eventually the ratio exceeds `1/4`, giving an eventual lower bound
`poleSharp L - combSharp L ≥ (1/4)·Real.exp L`, and `(1/4)·Real.exp L → atTop`, so
`Filter.tendsto_atTop_mono'` finishes.

## Honest scope

Zero `sorry`, zero `axiom`. Everything above the two cited PNT facts
(`vonMangoldt_sum_div_sub_log_tendsto`, `psi_div_self_tendsto_one`) and Mathlib's exponential
asymptotics is proved in this file.
-/

namespace RHClose.PoleCombLimit

open Filter RiemannHypothesis.PoleCombDominance RiemannHypothesis.PNTCite

/-- **Mertens error**: how far `Σ_{n≤e^L} Λ(n)/n` sits from `L - γ`. Tends to `0`
(`tendsto_mertensError`), standing on `PNTCite.vonMangoldt_sum_div_sub_log_tendsto`. -/
noncomputable def mertensError (L : ℝ) : ℝ :=
  ((∑ n ∈ Finset.Icc 1 ⌊Real.exp L⌋₊, (ArithmeticFunction.vonMangoldt n) / (n : ℝ)) - L)
    - (-Real.eulerMascheroniConstant)

/-- **PNT error**: how far `ψ(e^L)/e^L` sits from `1`. Tends to `0` (`tendsto_psiError`),
standing on `PNTCite.psi_div_self_tendsto_one`. -/
noncomputable def psiError (L : ℝ) : ℝ :=
  Chebyshev.psi (Real.exp L) / Real.exp L - 1

theorem mertensError_spec (L : ℝ) :
    (∑ n ∈ Finset.Icc 1 ⌊Real.exp L⌋₊, (ArithmeticFunction.vonMangoldt n) / (n : ℝ))
      = L - Real.eulerMascheroniConstant + mertensError L := by
  unfold mertensError; ring

theorem psiError_spec (L : ℝ) :
    Chebyshev.psi (Real.exp L) = Real.exp L * (1 + psiError L) := by
  unfold psiError
  have hpos : Real.exp L ≠ 0 := (Real.exp_pos _).ne'
  field_simp
  ring

theorem tendsto_mertensError : Tendsto mertensError atTop (nhds 0) := by
  have h : Tendsto (fun L : ℝ => (∑ n ∈ Finset.Icc 1 ⌊Real.exp L⌋₊,
      (ArithmeticFunction.vonMangoldt n) / (n : ℝ)) - Real.log (Real.exp L)) atTop
      (nhds (-Real.eulerMascheroniConstant)) :=
    vonMangoldt_sum_div_sub_log_tendsto.comp Real.tendsto_exp_atTop
  simp only [Real.log_exp] at h
  have h3 := h.sub_const (-Real.eulerMascheroniConstant)
  rw [sub_self] at h3
  exact h3

theorem tendsto_psiError : Tendsto psiError atTop (nhds 0) := by
  have h : Tendsto (fun L : ℝ => Chebyshev.psi (Real.exp L) / Real.exp L) atTop (nhds 1) :=
    psi_div_self_tendsto_one.comp Real.tendsto_exp_atTop
  have h2 := h.sub_const 1
  rw [sub_self] at h2
  exact h2

/-! ## Exponential decay helpers -/

theorem tendsto_L_div_two_atTop : Tendsto (fun L : ℝ => L / 2) atTop atTop :=
  (tendsto_div_const_atTop_of_pos (show (0:ℝ) < 2 by norm_num)).2 tendsto_id

theorem tendsto_exp_neg_L_div_two : Tendsto (fun L : ℝ => Real.exp (-(L / 2))) atTop (nhds 0) :=
  Real.tendsto_exp_neg_atTop_nhds_zero.comp tendsto_L_div_two_atTop

theorem tendsto_exp_neg_L : Tendsto (fun L : ℝ => Real.exp (-L)) atTop (nhds 0) :=
  Real.tendsto_exp_neg_atTop_nhds_zero

theorem tendsto_L_mul_exp_neg_L_div_two :
    Tendsto (fun L : ℝ => L * Real.exp (-(L / 2))) atTop (nhds 0) := by
  have h := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (1 : ℝ) (1 / 2) (by norm_num)
  simp only [Real.rpow_one] at h
  refine h.congr (fun x => ?_)
  rw [show (-(1/2) * x : ℝ) = -(x / 2) from by ring]

/-! ## The exact algebraic identity -/

theorem poleSharp_sub_combSharp_eq (L : ℝ) :
    poleSharp L - combSharp L =
      Real.exp L / 2 - 1 + Real.exp (-L) / 2
        - Real.exp (L / 2) * (L - Real.eulerMascheroniConstant - 1 + mertensError L - psiError L) := by
  unfold poleSharp
  have hw2 : Real.exp (L / 2) * Real.exp (L / 2) = Real.exp L := by
    rw [← Real.exp_add]; ring_nf
  have hnegLsq : Real.exp (-(L / 2)) * Real.exp (-(L / 2)) = Real.exp (-L) := by
    rw [← Real.exp_add]; ring_nf
  have hprod : Real.exp (L / 2) * Real.exp (-(L / 2)) = 1 := by
    rw [← Real.exp_add]; norm_num
  rw [combSharp_eq, show (-L / 2 : ℝ) = -(L / 2) from by ring, Real.sinh_eq, mertensError_spec,
    psiError_spec, ← hw2, ← hnegLsq]
  linear_combination (Real.exp (L / 2) * (1 + psiError L) - 1) * hprod

/-! ## The ratio limit and the conclusion -/

theorem tendsto_two_L_atTop : Tendsto (fun L : ℝ => 2 * L) atTop atTop :=
  tendsto_id.const_mul_atTop (show (0:ℝ) < 2 by norm_num)

theorem tendsto_exp_neg_two_L : Tendsto (fun L : ℝ => Real.exp (-(2 * L))) atTop (nhds 0) :=
  Real.tendsto_exp_neg_atTop_nhds_zero.comp tendsto_two_L_atTop

/-- Rewriting `(poleSharp L - combSharp L)/exp L` entirely in terms of the two error functions
and pure exponential-decay atoms, ready for termwise `Tendsto`. -/
theorem ratio_eq (L : ℝ) :
    (poleSharp L - combSharp L) / Real.exp L =
      1 / 2 - (Real.exp L)⁻¹ + Real.exp (-(2 * L)) / 2
        - L * Real.exp (-(L / 2)) + (Real.eulerMascheroniConstant + 1) * Real.exp (-(L / 2))
        - mertensError L * Real.exp (-(L / 2)) + psiError L * Real.exp (-(L / 2)) := by
  rw [poleSharp_sub_combSharp_eq]
  have hpos : Real.exp L ≠ 0 := (Real.exp_pos _).ne'
  have h1 : Real.exp (-L) = Real.exp L * Real.exp (-(2 * L)) := by
    rw [← Real.exp_add]; ring_nf
  have h2 : Real.exp (L / 2) = Real.exp L * Real.exp (-(L / 2)) := by
    rw [← Real.exp_add]; ring_nf
  rw [h1, h2]
  field_simp
  ring

theorem tendsto_ratio_half :
    Tendsto (fun L : ℝ => (poleSharp L - combSharp L) / Real.exp L) atTop (nhds (1 / 2)) := by
  have hinv : Tendsto (fun L : ℝ => (Real.exp L)⁻¹) atTop (nhds 0) :=
    tendsto_exp_neg_L.congr (fun L => Real.exp_neg L)
  have hC : Tendsto (fun L : ℝ => Real.exp (-(2 * L)) / 2) atTop (nhds 0) := by
    have h := tendsto_exp_neg_two_L.div_const 2
    simpa using h
  have hLD : Tendsto (fun L : ℝ => L * Real.exp (-(L / 2))) atTop (nhds 0) :=
    tendsto_L_mul_exp_neg_L_div_two
  have hconstD : Tendsto (fun L : ℝ => (Real.eulerMascheroniConstant + 1) * Real.exp (-(L / 2)))
      atTop (nhds 0) := by
    have h := tendsto_exp_neg_L_div_two.const_mul (Real.eulerMascheroniConstant + 1)
    simpa using h
  have he1D : Tendsto (fun L : ℝ => mertensError L * Real.exp (-(L / 2))) atTop (nhds 0) := by
    have h := tendsto_mertensError.mul tendsto_exp_neg_L_div_two
    simpa using h
  have he2D : Tendsto (fun L : ℝ => psiError L * Real.exp (-(L / 2))) atTop (nhds 0) := by
    have h := tendsto_psiError.mul tendsto_exp_neg_L_div_two
    simpa using h
  have hsum := (((((tendsto_const_nhds (x := (1:ℝ)/2)).sub hinv).add hC).sub hLD).add hconstD).sub
    he1D
  have hsum2 := hsum.add he2D
  have heq : (1/2 - 0 + 0 - 0 + 0 - 0 + 0 : ℝ) = 1 / 2 := by norm_num
  rw [heq] at hsum2
  refine hsum2.congr (fun L => ?_)
  rw [ratio_eq L]

theorem poleSharp_sub_combSharp_atTop :
    Tendsto (fun L : ℝ => poleSharp L - combSharp L) atTop atTop := by
  have hev : ∀ᶠ L in atTop, (1 / 4 : ℝ) < (poleSharp L - combSharp L) / Real.exp L :=
    (tendsto_order.1 tendsto_ratio_half).1 (1 / 4) (by norm_num)
  have hquarter : Tendsto (fun L : ℝ => (1 / 4 : ℝ) * Real.exp L) atTop atTop :=
    Real.tendsto_exp_atTop.const_mul_atTop (show (0:ℝ) < 1 / 4 by norm_num)
  have hle : (fun L : ℝ => (1 / 4 : ℝ) * Real.exp L) ≤ᶠ[atTop]
      (fun L : ℝ => poleSharp L - combSharp L) := by
    filter_upwards [hev] with L hL
    have hpos : 0 < Real.exp L := Real.exp_pos L
    rw [lt_div_iff₀ hpos] at hL
    linarith
  exact tendsto_atTop_mono' atTop hle hquarter

end RHClose.PoleCombLimit
