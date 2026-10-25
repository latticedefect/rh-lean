/-
# BandKernel — the `(x₁,T,J) = (2.99, 45, 45)` base instance, hypotheses discharged where
possible in the kernel

Dispatch (2026-09-02). Target: assemble `MatrixBlock.stability_band_of_matrix` at the
concrete instance `x₀ = 299/100`, `T₀ = 45`, `J₀ = 45`, `lam = 2437/10¹¹` (the receipt
`sage/_out/265_lean_hypotheses_certificate.json` values), discharge every hypothesis
provable in the kernel, and compose the result with `WidthInduction.rh_of_base_and_step`.

**REBUILD RULE (verbatim).** SEARCH SPHERE PACKING FIRST — the vendored Sphere-Packing-Lean
corpus (and Mathlib under it) almost always already contains or has REDUCED what you are
about to build. Before any build, derivation, or agent dispatch: (1) search the corpus
under MATHEMATICAL names (not our project names — the nomenclature differs); (2) name the
corpus file whose reduction the work stands on; (3) if no file can be named, the search has
not happened — stop and search. Absence claims require an exhaustive SHOWN search (terms
listed). THE THIRD CORPUS: `ClassicalRH/`, `RiemannHypothesis/`, `PrimeNumberTheoremAnd/`
under `lean_rh_final` are corpora under the SAME rule.

## Job 1 — the search (full account)

**Certified numerics for `log`/`exp`/`π`, found and used.** `Mathlib.Analysis.Complex.
Exponential`: `Real.log_le_sub_one_of_pos {x} (hx : 0 < x) : log x ≤ x - 1` and
`Real.log_lt_sub_one_of_pos (hx1 : 0 < x) (hx2 : x ≠ 1) : log x < x - 1`
(`Analysis/SpecialFunctions/Log/Basic.lean:38,85`); `Real.sum_le_exp_of_nonneg`,
`Real.quadratic_le_exp_of_nonneg`, `Real.exp_bound`, `Real.exp_bound'` (same file, exact
`exp`-series truncation bounds). `Mathlib.Analysis.Complex.ExponentialBounds`:
`Real.exp_one_gt_d9 : 2.7182818283 < exp 1`, `Real.exp_one_lt_d9`, `Real.log_two_gt_d9 :
0.6931471803 < log 2`, `Real.log_two_lt_d9 : log 2 < 0.6931471808` (decimal-digit certified
bounds via `exp_approx_start`/`exp_1_approx_succ_eq`/`exp_approx_end'`, a hand-built
Cauchy-tail machine — not a general tactic). `Mathlib.Analysis.Real.Pi.Bounds`:
`Real.pi_gt_three`, `Real.pi_lt_four`, `Real.pi_gt_d2 : 3.14 < π`, `Real.pi_lt_d2 : π <
3.15`, up to `Real.pi_gt_d20`/`Real.pi_lt_d20` (sqrtTwoAddSeries machine). `Mathlib.
NumberTheory.Harmonic.EulerMascheroni`: `Real.one_half_lt_eulerMascheroniConstant : 1/2 <
γ`, `Real.eulerMascheroniConstant_lt_two_thirds : γ < 2/3` — the ONLY numeric bracket on `γ`
anywhere in Mathlib (loose: `[0.5, 0.667]` against the true `0.5772…`).

**The SpherePacking corpus's own numeric-inequality machine, confirmed by direct read.**
`SpherePacking/Dim24/Inequalities/AppendixA/*` and `.../Ineq2/*` (dozens of files) prove
every transcendental numeric bound by hand: `RBounds.lean`, `ExpBounds.lean`,
`PhiCoeffBounds.lean`, `RemainderBound.lean`, `PiBoundsAndTruncCompare.lean`,
`ExactTruncPosRigorous/Common.lean` all chain `Real.pi_gt_d2/d6/d20`, `Real.pi_lt_d2/d6/d20`,
`Real.pi_gt_three`, `Real.pi_lt_four` directly into `nlinarith`/`norm_num` — e.g.
`SpherePacking/Dim24/MagicFunction/F/Sign/SignConditions.lean:250` (`have hpi : Real.pi <
3.15 := Real.pi_lt_d2`), `SpherePacking/Dim24/Inequalities/AppendixA/RBounds.lean:55,62`.
There is no general certified-numerics ENGINE (no `IntervalArith`, no `native_decide`-based
interval tactic, no `bound`/`polyrith` usage) anywhere in the corpus — grepped
`IntervalArith`, `native_decide`, `Polynomial.*eval.*bound` (zero hits); the "Interval" hits

**CORRECTION 2026-09-04, itself corrected the same day.** The "zero hits" for `native_decide` is
FALSE, but my first correction overstated the count: I wrote "25 files", which counted docstring
MENTIONS. The accurate figure is **8 files contain the string; 4 use it as a tactic** —
`ClassicalRH/DelignePSD167.lean:108,112`, `ClassicalRH/SharpRamanujan167.lean:144,148`,
`ClassicalRH/OnoSaad.lean:107-110` (four `example`s, not theorems), and
`PrimeNumberTheoremAnd/Chebyshev.lean:511` — i.e. 5 load-bearing theorem uses. Note also that the
ORIGINAL sentence's scope was the SpherePacking corpus, where `native_decide` genuinely has zero
occurrences. Both the original claim (by scope) and my correction (by count) were imprecise. In particular `ClassicalRH/DelignePSD167.lean:108,112`
uses it to certify an exact rational LDLᵀ factorisation and pivot nonnegativity, yielding
`deligne_psd_167 : M167R.PosSemidef` for a 15×15 matrix — i.e. a working
positive-semidefiniteness certificate of exactly the shape `hM` needs, at a third the size. It does
not transfer directly (that matrix is INTEGER; `blockMat`'s entries carry `cosh` and `archKernel`
and are transcendental), and `native_decide` is compiler-trusted rather than kernel-checked — but
the claim that no such engine exists in the corpus is wrong. See `RHClose/PROOF-PATH.md`.
in the corpus (`ForMathlib/IntervalIntegral.lean`, `Contour/Segments.lean`, etc.) are
Mathlib's `intervalIntegral` theory (integration over an interval), NOT interval
ARITHMETIC/certified rounding. Every sphere-packing numeric bound is a bespoke rational
chain off the `d`-lemmas above, same as our own corpus.

**Digamma — the explicit answer to the dispatch's question.** `Mathlib.Analysis.
SpecialFunctions.Gamma.Digamma` (62 lines total) has exactly five facts: `digamma_zero`,
`digamma_one = -γ`, `digamma_one_half = -2log2-γ`, `digamma_apply_add_one` (the recursion
`ψ(s+1)=ψ(s)+1/s`), `meromorphic_digamma`. No Stirling/asymptotic expansion, no numeric
bound at any argument off `{0,½,1}`, no error-bounded truncation. `Mathlib.Analysis.
SpecialFunctions.Stirling` — read in full — is `n!`-asymptotics (`stirlingSeq`,
`le_factorial_stirling`, `Real.log_stirlingSeq*`) and shares NOTHING with digamma; it does
not apply here. Our own corpus: `RiemannHypothesis/DigammaQuarter.lean` (read whole, this
dispatch) supplies Gauss's theorem `ψ(¼) = -γ - π/2 - 3log2` via duplication + reflection
`logDeriv` identities — an EXACT closed form, but only at `s = ¼` (equivalently `archKernel
0`); it does not touch `archKernel 45`. `RiemannHypothesis/ArchKernel.lean` (read in full)
supplies `archKernel_strictMonoOn` (monotone on `[0,∞)`), `archKernel_tendsto_atTop`
(qualitative, no rate), `existsUnique_archKernel_root` (a unique positive root exists — no
numeric bound on it is proved in Lean; the docstring's "6.2898…" is prose, not a theorem).
`RiemannHypothesis/ArchIntegrability.lean` supplies `archKernel_growth : ∃ C₀ C₁, ∀ τ ≥ 1,
|archKernel τ| ≤ C₀ + C₁τ²` — an EXISTENTIAL upper bound with unnamed constants, useless for
a numeric lower bound at `τ = 45`. `RiemannHypothesis/HeisenbergGate.lean` (already in the
tree, 2026-08-31 dispatch, read for this search) states explicitly in its own header: "no
new digamma asymptotic is proved in this file," after confirming absence of `Wirtinger`,
`Poincare.*inequality`, `Sobolev` (1-D) machinery that a digamma error-bound derivation
might have used. Grepped the whole tree (`RiemannHypothesis`, `ClassicalRH`,
`PrimeNumberTheoremAnd`, `SpherePacking`) for `archKernel 45`, `archKernel 6`, `archKernel
7`, `archKernel 22`, `0 < archKernel`, `archKernel.*> 0` — zero hits besides the abstract
existence witness inside `existsUnique_archKernel_root`'s own proof (not extractable to a
literal bound without doing the numerics that don't exist).

**Explicit answer:** NO tool — in Mathlib, in the vendored SpherePacking corpus, or in our
own `RiemannHypothesis`/`ClassicalRH`/`PrimeNumberTheoremAnd` corpora — gives a rigorous,
kernel-checkable numeric bound on `Complex.digamma (1/4 + τ/2·I)` (`= archKernel τ + log π`)
for any `τ > 0` beyond the qualitative facts above. In particular there is NO bound of any
kind on `Complex.digamma (1/4 + 22.5·I)` (`archKernel 45`) — no asymptotic Stirling-type
expansion with certified remainder exists for digamma anywhere in this build.

**A corpus file whose reduction THIS dispatch stands on.** `RiemannHypothesis/
ConcreteLevels.lean` (committed `be6f63a`, read in full, NOT touched by this dispatch)
ALREADY proves `stability_band_299` at exactly this instance (`x₁ = 299/100`, `T = J = 45`),
discharging `hJ`/`hJh` in the kernel via `halfWidth_le` (`Real.log_sqrt` +
`Real.log_le_sub_one_of_pos`, the *same* `log`-bound route this dispatch was asked to
reinvent with an `exp(1.1)` argument) and `taylor_range_of_le`, leaving exactly `hM, hδ, hS`
as hypotheses. Per the rebuild rule this file STANDS ON that reduction rather than
reproving it — `import RiemannHypothesis.ConcreteLevels` below, `hJ`/`hJh` are not restated.

## Job 2 — what is discharged here, what is dropped

**Discharged in the kernel:** `hx₀ : 1 < x₀`, `hT₀ : 0 < T₀`, `hlam : 0 ≤ lam` (all
`norm_num`); `hJ`, `hJh` (inherited, not restated, from `ConcreteLevels.stability_band_299`).

**Dropped — `hM`.** The `45×45` matrix pencil `∀ c, lam·cᵀGc ≤ cᵀMc` with `M_{jk} =
2·M₀(w^{2j})M₀(w^{2k}) + μ·G_{jk} + (1/π)∫₀^{45} ĉ_j ĉ_k (m_x-μ)`. Each entry is an
elementary integral (`monoCosh`, `monoCos`), but positive-semidefiniteness of the assembled
`45×45` pencil — whose off-diagonal structure depends on `farFloor x₀ 45 = archKernel 45 -
2·combMass x₀`, i.e. on the SAME undischargeable digamma value — needs a certified
numeric-linear-algebra engine (interval eigenvalue bound or equivalent). No such engine
exists in this build (Job 1). Discharged outside the kernel only, by
`sage/265_lean_hypotheses_certificate.sage` (arb, 200/256-bit).

**Dropped — `hδ`.** `tailLoss (halfWidth x₀) x₀ 45 45 ≤ farFloor x₀ 45`. `tailLoss` is
astronomically small (`(2·45)! = 90!` in the denominator, receipt `ε_c ≈ 2.5×10⁻¹³`), so
this reduces to `farFloor x₀ 45 = archKernel 45 - 2·combMass x₀ > (≈0)`, i.e. essentially
`archKernel 45 ≳ 2·combMass(299/100)`. `combMass (299/100)` IS kernel-computable
(`⌊2.99⌋ = 2`, one term `Λ(2)·2^{-1/2} = (log 2)/√2 ≈ 0.4901`) but `archKernel 45 = Re ψ(¼ +
22.5i) - log π` is not: Job 1 found no bound of any kind. The precise missing fact: a
rigorous lower bound `archKernel 45 > c` for any `c ≥ 2·combMass(299/100) ≈ 0.9803` (the
receipt's actual value is `archKernel 45 ≈ 1.96876`; `Re ψ(¼+22.5i) > 3.1` — used since
`log π < 1.15` — comfortably suffices but is far more than the `hδ` alone needs).

**Dropped — `hS`.** `crossConst(...)² ≤ lam·(farFloor x₀ 45 - tailLoss(...))`. Same
dependency: the RHS needs the same `archKernel 45` lower bound as `hδ` (the receipt shows
`crossConst ≈ 2.78×10⁻¹¹`, so the LHS is negligible and this too reduces to `farFloor x₀ 45
> 0` with a hair more margin than `hδ` alone).

**What monotonicity alone gives (kernel-checked, demonstrably insufficient).**
`TheSwing.archKernel_ge_zero_value` (`archKernel 0 ≤ archKernel τ` for `τ ≥ 0`) plus
`archKernel_zero_closed` (`archKernel 0 = -γ - π/2 - 3log2 - log π`, EXACT, Gauss's theorem)
give `archKernel 45 ≥ archKernel 0`, and a concrete numeral bound on `archKernel 0` from the
`d9`/`d2`/`eulerMascheroni` lemmas above. This is genuinely proved below
(`archKernel_45_ge_neg_seven`) — and it is nowhere near enough: `archKernel 0 > -7` while
`hδ`/`hS` need `archKernel 45 ≳ 0.98`, a full seven units above the only kernel-provable
floor. The gap is exactly the missing digamma asymptotic named in Job 1.

## Tier

Everything up to and including `archKernel_45_ge_neg_seven` is theorem-grade, kernel-checked,
`sorry`-free. `stability_band_299` and `rh_of_band_299_and_step` below are CONDITIONAL:
`hM`, `hδ`, `hS` remain explicit hypotheses (Computation-grade only, arb-certified outside
the kernel by the cited Sage receipt), exactly inheriting `ConcreteLevels.stability_band_299`'s
own status. Additive only — no existing file touched.
-/
import RiemannHypothesis.ConcreteLevels
import RiemannHypothesis.WidthInduction
import RiemannHypothesis.DigammaQuarter

set_option maxHeartbeats 1000000

namespace RiemannHypothesis.BandKernel

open RiemannHypothesis.WindowL2 RiemannHypothesis.FiniteCertificate RiemannHypothesis.MatrixBlock

/-! ## The target instance -/

/-- `x₀ = 2.99` — the base level of the certified band. -/
noncomputable def x₀ : ℝ := 299 / 100

/-- `T₀ = 45` — the Ball/Legendre cutoff. -/
noncomputable def T₀ : ℝ := 45

/-- `J₀ = 45` — the finite block size. -/
def J₀ : ℕ := 45

/-- `λ = 2.437 × 10⁻⁸`, the certified block eigenvalue floor
(`lam_cert_block`, `sage/_out/265_lean_hypotheses_certificate.json`). -/
noncomputable def lam : ℝ := 2437 / 10 ^ 11

theorem hx₀ : (1 : ℝ) < x₀ := by unfold x₀; norm_num

theorem hT₀ : (0 : ℝ) < T₀ := by unfold T₀; norm_num

theorem hlam : (0 : ℝ) ≤ lam := by unfold lam; norm_num

/-! ## `hJ`, `hJh` — not restated

These are discharged in the kernel already, inside `ConcreteLevels.stability_band_299`
(`ConcreteLevels.halfWidth_le` + `ConcreteLevels.taylor_range_of_le`, off `Real.log_sqrt`
and `Real.log_le_sub_one_of_pos`): `halfWidth (299/100) ≤ 3/4` since `299/100 ≤ (7/4)²`, so
`(45 · 3/4)² = 1139.0625 ≤ 4186 = (91·92)/2` and `(3/8)² ≤ 4186`. Reused verbatim below. -/

/-! ## What monotonicity + the exact value at `0` give — genuine, and insufficient -/

/-- `archKernel 45 ≥ archKernel 0` from `archKernel_strictMonoOn`
(`TheSwing.archKernel_ge_zero_value`). -/
theorem archKernel_45_ge_archKernel_0 : archKernel 0 ≤ archKernel 45 :=
  TheSwing.archKernel_ge_zero_value (by norm_num)

/-- A concrete numeral floor on `archKernel 0`, from Gauss's theorem
(`archKernel_zero_closed`) plus `Real.eulerMascheroniConstant_lt_two_thirds`,
`Real.pi_lt_d2`, `Real.log_lt_sub_one_of_pos`. **Not sufficient**: `hδ`/`hS` need
`archKernel 45 ≳ 0.98`, seven units above this floor — see the docstring above. -/
theorem archKernel_0_gt_neg_seven : (-7 : ℝ) < archKernel 0 := by
  rw [archKernel_zero_closed]
  have hγ : Real.eulerMascheroniConstant < 2 / 3 := Real.eulerMascheroniConstant_lt_two_thirds
  have hπ : Real.pi < 3.15 := Real.pi_lt_d2
  have hlog2 : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  have hπ1 : (1 : ℝ) < Real.pi := by linarith [Real.pi_gt_three]
  have hlogπ : Real.log Real.pi < Real.pi - 1 := Real.log_lt_sub_one_of_pos Real.pi_pos hπ1.ne'
  linarith

/-- Composed: the only numeral floor on `archKernel 45` provable in this build. -/
theorem archKernel_45_ge_neg_seven : (-7 : ℝ) < archKernel 45 :=
  lt_of_lt_of_le archKernel_0_gt_neg_seven archKernel_45_ge_archKernel_0

/-! ## The assembled conditional theorem at `(2.99, 45, 45)`

Stands on `ConcreteLevels.stability_band_299` verbatim (its `hJ`/`hJh` are already
discharged inside that theorem's own proof); restates only with the named `x₀ T₀ J₀ lam`
and the local `hlam`. -/

/-- **Stability on `(1, 2.99]`, conditional on the finite block (`hM`) and the two
numeric comparisons (`hδ`, `hS`) — arb-certified outside the kernel, digamma-blocked
inside it (Job 1).** -/
theorem stability_band_299
    (hM : ∀ c : Fin J₀ → ℝ,
      lam * (∑ j, ∑ k, c j * c k * gram (halfWidth x₀) J₀ j k)
        ≤ ∑ j, ∑ k, c j * c k * blockMat x₀ T₀ (halfWidth x₀) J₀ j k)
    (hδ : tailLoss (halfWidth x₀) x₀ T₀ J₀ ≤ StabilityBand.farFloor x₀ T₀)
    (hS : crossConst (halfWidth x₀) x₀ T₀ J₀ ^ 2
      ≤ lam * (StabilityBand.farFloor x₀ T₀ - tailLoss (halfWidth x₀) x₀ T₀ J₀)) :
    ∀ y : ℝ, 1 < y → y ≤ x₀ → ∀ g : ℝ → ℝ, IsWindow y g → 0 ≤ weilForm y g :=
  ConcreteLevels.stability_band_299 hlam hM hδ hS

/-! ## Composition with the width induction -/

/-- **`(hM, hδ, hS)` at `(2.99,45,45)` plus the flank step up a geometric ladder of ratio
`c` ⟹ RH.** Composes `stability_band_299` above (the base, on `(1, 2.99]`) with
`WidthInduction.rh_of_base_and_step` (the percolation step, reused verbatim). -/
theorem rh_of_band_299_and_step {c : ℝ} (hc : 1 < c)
    (hM : ∀ cc : Fin J₀ → ℝ,
      lam * (∑ j, ∑ k, cc j * cc k * gram (halfWidth x₀) J₀ j k)
        ≤ ∑ j, ∑ k, cc j * cc k * blockMat x₀ T₀ (halfWidth x₀) J₀ j k)
    (hδ : tailLoss (halfWidth x₀) x₀ T₀ J₀ ≤ StabilityBand.farFloor x₀ T₀)
    (hS : crossConst (halfWidth x₀) x₀ T₀ J₀ ^ 2
      ≤ lam * (StabilityBand.farFloor x₀ T₀ - tailLoss (halfWidth x₀) x₀ T₀ J₀))
    (hstep : ∀ n, WidthInduction.StepCondition
      (WidthInduction.rung x₀ c n) (WidthInduction.rung x₀ c (n + 1))) :
    ∀ s : ℂ, IsNontrivialZero s → s.re = 1 / 2 :=
  WidthInduction.rh_of_base_and_step hx₀ hc
    (fun y hy hyle => stability_band_299 hM hδ hS y hy hyle) hstep

end RiemannHypothesis.BandKernel
