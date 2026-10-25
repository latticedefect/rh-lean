import RiemannHypothesis.PinningLemma
import RiemannHypothesis.CombFloor

/-!
# `CombBound` — the log-form comb bound: its consumer, its ceiling, its floor, and the tilt

`PinningLemma.lean` reduced Connes §6.6(i) to one dimensionless inequality `(1 + ρ)^4 < K` and
named the residual analytic fact:

> `Σ_{n ≤ x}` (relative size of the `n`-th tooth) `= O(1/log λ)`.

This file attacks that statement. It does **not** close it. What it does is make every word of it
a definition or a theorem in the kernel, supply the **consumer** the phrase never had, prove the
**ceiling** and the **floor** of the ratio, and cash the Rankin tilt: the sum's ceiling drops from
`e^{L/2}` to `L`.

## The rebuild rule, discharged (terms shown)

Vendored `SpherePacking/` (829 `.lean` files) grepped under mathematical names:
`vonMangoldt` — 0 hits; `Chebyshev` — 0; `Mertens` — 0; `primeCounting` — 0; `Nat.Prime` — 2 hits,
both Niemeier/Golay combinatorics (`ExtremalCoeffTwo.lean`, `LeechParityCode.lean`), no prime
sums; `Abel`/`summation_by_parts` — hits are the `abel` tactic and abelian groups, no partial
summation; `eigenvalue` — 1 file (`Dim24/MagicFunction/B/Eigen/PermJ5.lean`, a permutation
eigenvector, not perturbation theory); `perturbation`/`minimax`/`Courant` — 0. **Confirmed
absence, terms listed**: the corpus carries no prime sums, no partial summation, and no
eigenvalue-perturbation content.

`log_le_sub_one|add_one_le_exp` — 3 corpus files
(`Dim24/Inequalities/AppendixA/RBounds.lean:64`,
`Dim24/Inequalities/VarphiNeg/LeOne/Trunc/ExactTruncPosRigorous/Term4LowerBound.lean:70`,
`Dim8/MagicFunction/g/CohnElkies/AnotherIntegral/A/Parametric.lean:171`), each *using* Mathlib's
`Real.log_le_sub_one_of_pos` / `Real.add_one_le_exp`. **That is the reduction Parts A, C and the
harmonic bound of Part D stand on**: `Mathlib/Analysis/SpecialFunctions/Log/Basic.lean`, one
convexity inequality, used in both directions (`log (1+ρ) ≤ ρ` and `u/(1+u) ≤ log (1+u)`) and a
third time for the harmonic sum. The arithmetic stands on
`Mathlib/NumberTheory/Chebyshev.lean` (`Chebyshev.psi_le_const_mul_self`) through the tree's own
`RiemannHypothesis/CombFloor.lean` (`sum_vonMangoldt_div_sqrt_le`, `abel_Icc`); the chart, the
teeth and `RelClose` are `RiemannHypothesis/PinningLemma.lean`; `autocorr`/`primeComb` and the
support-vanishing method are `RiemannHypothesis/WeilForm.lean`
(`autocorr_eq_zero_of_window`, whose proof shape Part D reuses at a free radius).

## Part B — the consumer the named fact never had

`PinningLemma` proved that teeth accumulate additively in the rapidity chart
(`rapidity_dist_telescope`) and that a chain of rapidity steps summing below `γ` preserves order
(`strictMono_of_teeth`), but it never joined that to `RelClose` and eigenvalues: its only
eigenvalue-level criterion, `pinning_of_ratio`, takes **one** perturbation of relative size `ρ`.
`strictAnti_of_teeth_relClose` is the missing link:

    (∀ k, ν 0 (k+1) · K ≤ ν 0 k)  →  (∀ i < N, ∀ k, RelClose (ρ i) (ν i k) (ν (i+1) k))
      →  exp (4 · Σ_{i<N} ρ i) < K  →  StrictAnti (ν N)

`N` teeth, applied one at a time, cost **the sum of their relative sizes** and nothing else; the
single-tooth budget `(1+ρ)^4 < K` is the `N = 1` case of `exp (4 Σ ρ) < K`, since `1+ρ ≤ e^ρ`. So
`Σ_{n ≤ x} ρ_n` is now literally the quantity the pinning criterion consumes.

## Part C — the heart: why the answer is `1/log λ` and not `1/(anything else)`

Landau–Widom makes the ladder's rapidity spacing `Θ(1/log λ)`, i.e. `K λ ≈ 1 + c/log λ`. Feed that
into `exp (4S) < K` with `S ≤ κ/log λ` and the whole statement collapses to a comparison of two
constants:

    `exp_four_lt_of_invLog` :  4κ < c  ∧  log λ > 4κc/(c − 4κ)  →  exp (4S) < K.

The factor `4` is exactly the `(1+ρ)^4` of the pinning criterion. **This is the precise content of
"a `1/log λ` relative bound matches a `Θ(1/log λ)` ladder": the comb's constant `κ` must beat a
quarter of the ladder's constant `c`, and beyond an explicit level threshold nothing else is
needed.** `strictAnti_of_invLog_teeth` composes it with Part B, so the named fact — in the exact
form the ledger stated it — implies §6.6(i)'s two clauses at every large scale.

## Part D — the ratio has a ceiling and a floor, and the tilt moves the ceiling

"Relative size" needs a denominator. The file carries it as a free parameter `D` (`combRel x D g
= (Σ_{n ≤ x} |tooth n g|)/D`) and proves both sides of the target:

* **the ceiling, untilted** (`combAbs_le`, from `CombFloor.sum_vonMangoldt_div_sqrt_le`):
  `Σ |tooth| ≤ 2(log 4 + 4)·‖A_g‖_∞·√x` — mass `e^{L/2}`, exponential in `L = log x`;
* **the ceiling, tilted** (`combAbs_le_of_criticalDecay`): on windows whose autocorrelation decays
  at the critical rate, `|A_g(t)| ≤ A e^{−|t|/2}`, the same Abel/Chebyshev machinery gives
  `Σ |tooth| ≤ (log 4 + 4)·A·(1 + log x)` — **mass `L`, linear**. The gain is exactly `e^{L/2} → L`;
* **the ceiling saturates** (`combAbs_le_of_radius`): a window of *radius* `r` feeds no tooth past
  `n = e^{2r}` at **any** level (`tooth_eq_zero_of_radius`, from the support law at a free radius),
  so its comb mass is bounded by `2(log 4 + 4)·A·e^r` **independently of `x`**;
* **the floor** (`log_mul_abs_tooth_le_of_combRel_le`): a single non-vanishing tooth already forces
  `log x · |tooth n g| ≤ κ·D`;
* **the honest negative** (`not_combRel_le_of_bounded_scale`, `exists_level_combRel_fails`): if the
  reference scale is **bounded**, the log-form bound is **false** at every large level, as soon as
  one tooth is nonzero. The target is therefore *not* a statement that the comb is small — it is a
  statement that the scale grows. This is the 230 measurement ("the comb is the cancellation
  partner; it is not small in absolute terms") as a theorem rather than a receipt.

Together, **the sandwich**: for a fixed window of radius `r` the log-form comb bound holds at every
level once the reference scale grows like `C·log x` with `κC ≥ 2(log 4 + 4)Ae^r`
(`combRel_logScale_of_radius`), and fails at every large level if the scale is bounded
(`exists_level_combRel_fails`) — so on that class the target **is** the statement `D ≍ log λ`, both
constants explicit. On the level-tied critical-decay class the same two clauses squeeze the scale
between `L` and `L²` (`combRel_le_of_criticalDecay`). Either way the residual content is a
*growth* law for the reference scale, and it is polynomial in `L`, not exponential and not
exp-small.

### The tilt, and why `τ = 1/2`

The Rankin move is to reweight the teeth by `n^{−τ}` and optimise `τ` against the ladder. Here the
untilted weight is `n^{−1/2}` and the tilted Dirichlet exponent is `1/2 + τ`; the Chebyshev bound
`ψ(t) ≤ (log 4 + 4)t` makes the partial-summation kernel `Σ_k ψ(k)(k^{−s} − (k+1)^{−s})` behave
like `x^{1−s}` for `s < 1` and like the harmonic sum for `s = 1`. So `τ = 1/2` is forced: it is the
unique tilt that lands the exponent on `1`, where the mass stops growing like a power and becomes
`log x`. `combTiltAbs` is that tilted comb (`Σ |tooth n g|/√n`) and `combTiltAbs_le` is its exact
law. In this tree the tilt is not an artifice: `n^{−1/2}·n^{−1/2} = n^{−1}` is the *critical*
weight, "minimal exactly at `σ = 1/2`" in `WeilForm.lean`'s own audit line, so tilting by `n^{−1/2}`
is the same operation as passing to a window with critically decaying autocorrelation — which is
why `combAbs_le_of_criticalDecay` and `combTiltAbs_le` are the same theorem twice.

## What is NOT proved, stated so it cannot be laundered

* **The named fact is not proved at full uniformity, and this file does not claim it.**
  `TeethPinningInput` carries it as a `Prop` — never an axiom — with every quantifier, and
  `pinning_of_teethInput` derives §6.6(i) from it. Its hard field is `comb`.
* **The bridge from tooth sizes to `RelClose` is not proved and is not provable here.** `RelClose`
  is a *multiplicative* statement about eigenvalues, including exp-small ones; deducing it from an
  absolute bound on `|tooth n g|` needs a form-order domination `T_n ≼ ρ_n · A` plus a min–max
  step, and eigenvalue interlacing is absent from both corpora (audited in `PinningLemma.lean`,
  re-searched here). The `teeth` field of `TeethPinningInput` is exactly that un-discharged bridge,
  and it is stated as a hypothesis on the eigenvalue sequences, not smuggled through a norm.
* **No reference scale is exhibited.** `D` is a parameter throughout. Part D proves what `D` must
  do (grow at least like `log λ`, and `(log λ)²` is enough on the critical class); it does not
  prove that any object of the Weil form does it. The candidate named in the ledger is the
  Landau–Widom transition-band count; it is cited nowhere below and used by no statement.

Tier: Theorem-grade for everything proved (pure trio, audited); the reading of `D` as the
transition-band count is identification-grade and appears only in this prose. Additive only: no
existing file is touched, `RiemannHypothesis.lean` is deliberately not edited.
-/

namespace RiemannHypothesis.CombBound

open RiemannHypothesis.PinningLemma
open scoped ArithmeticFunction

/-! ## Part A — one convexity inequality, both ways -/

/-- `log (1 + ρ) ≤ ρ`. -/
theorem log_one_add_le {ρ : ℝ} (hρ : 0 ≤ ρ) : Real.log (1 + ρ) ≤ ρ := by
  have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + ρ by linarith)
  linarith

/-- `u/(1 + u) ≤ log (1 + u)` — the same inequality read at `(1+u)⁻¹`. -/
theorem le_log_one_add {u : ℝ} (hu : 0 ≤ u) : u / (1 + u) ≤ Real.log (1 + u) := by
  have h1 : (0 : ℝ) < 1 + u := by linarith
  have h2 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (1 + u)⁻¹ by positivity)
  rw [Real.log_inv] at h2
  have h3 : (1 + u)⁻¹ - 1 = -(u / (1 + u)) := by field_simp; ring
  rw [h3] at h2
  linarith

theorem sum_log_one_add_le {ρ : ℕ → ℝ} (hρ : ∀ i, 0 ≤ ρ i) (N : ℕ) :
    ∑ i ∈ Finset.range N, Real.log (1 + ρ i) ≤ ∑ i ∈ Finset.range N, ρ i :=
  Finset.sum_le_sum fun i _ => log_one_add_le (hρ i)

/-- `√y = exp ((log y)/2)` for `y > 0` — the dictionary between the tilt `n^{−1/2}` and the
critical decay rate `e^{−|t|/2}`. -/
theorem sqrt_eq_exp_half_log {y : ℝ} (hy : 0 < y) : Real.sqrt y = Real.exp (Real.log y / 2) := by
  have hs : Real.exp (Real.log y / 2) * Real.exp (Real.log y / 2) = y := by
    rw [← Real.exp_add, show Real.log y / 2 + Real.log y / 2 = Real.log y from by ring,
      Real.exp_log hy]
  calc Real.sqrt y = Real.sqrt (Real.exp (Real.log y / 2) * Real.exp (Real.log y / 2)) := by rw [hs]
    _ = Real.exp (Real.log y / 2) := Real.sqrt_mul_self (Real.exp_pos _).le

/-! ## Part B — the multi-tooth pinning criterion, in relative form -/

/-- **THE TOOTH-BY-TOOTH PINNING CRITERION, ON EIGENVALUES.** `N` teeth applied one at a time,
the `i`-th moving every rung by the relative factor `1 + ρ i`, cannot reorder a ladder whose
consecutive ratio is `K`, provided `exp (4 · Σ ρ i) < K`. Only the **sum** of the relative sizes
occurs; no absolute eigenvalue scale occurs anywhere.

This is the consumer of `Σ_{n ≤ x}` (relative tooth size): `PinningLemma.strictMono_of_teeth` did
the chart bookkeeping, `PinningLemma.pinning_of_ratio` did the single perturbation, and this joins
them. -/
theorem strictAnti_of_teeth_relClose {ν : ℕ → ℕ → ℝ} {ρ : ℕ → ℝ} {K : ℝ} {N : ℕ}
    (hpos : ∀ i k, 0 < ν i k) (hlt : ∀ i k, ν i k < 1) (hK : 1 ≤ K) (hρ : ∀ i, 0 ≤ ρ i)
    (hratio : ∀ k, ν 0 (k + 1) * K ≤ ν 0 k)
    (hstep : ∀ i, i < N → ∀ k, RelClose (ρ i) (ν i k) (ν (i + 1) k))
    (hbudget : Real.exp (4 * ∑ i ∈ Finset.range N, ρ i) < K) :
    StrictAnti (ν N) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hlogK : 4 * (∑ i ∈ Finset.range N, ρ i) < Real.log K := by
    have h := Real.log_lt_log (Real.exp_pos _) hbudget
    rwa [Real.log_exp] at h
  have hgap : ∀ k, 2 * (Real.log K / (2 * Real.pi))
      ≤ rapidity (ν 0 (k + 1)) - rapidity (ν 0 k) := by
    intro k
    have h := rapidity_gap_ge_log hK (hpos 0 (k + 1)) (hlt 0 (k + 1)) (hlt 0 k) (hratio k)
    rw [show 2 * (Real.log K / (2 * Real.pi)) = Real.log K / Real.pi from by field_simp]
    exact h
  have hstep' : ∀ i, i < N → ∀ k,
      |rapidity (ν (i + 1) k) - rapidity (ν i k)| ≤ 2 * Real.log (1 + ρ i) / Real.pi :=
    fun i hi k => abs_rapidity_sub_le_of_relClose (hρ i) (hpos i k) (hlt i k)
      (hpos (i + 1) k) (hlt (i + 1) k) (hstep i hi k)
  have hbud : (∑ i ∈ Finset.range N, 2 * Real.log (1 + ρ i) / Real.pi)
      < Real.log K / (2 * Real.pi) := by
    have hT := sum_log_one_add_le hρ N
    have hsum : (∑ i ∈ Finset.range N, 2 * Real.log (1 + ρ i) / Real.pi)
        = 2 * (∑ i ∈ Finset.range N, Real.log (1 + ρ i)) / Real.pi := by
      rw [← Finset.sum_div, ← Finset.mul_sum]
    rw [hsum, div_lt_div_iff₀ hpi (by positivity)]
    nlinarith [mul_lt_mul_of_pos_right hlogK hpi, mul_le_mul_of_nonneg_right hT hpi.le]
  exact strictAnti_of_rapidity_strictMono (fun k => hpos N k) (fun k => hlt N k)
    (strictMono_of_teeth (b := fun i k => rapidity (ν i k)) hgap hstep' hbud)

/-- **Simple and even, tooth by tooth** — Connes §6.6(i)'s two clauses under the summed relative
tooth budget. -/
theorem teeth_simple_and_even {ν : ℕ → ℕ → ℝ} {ρ : ℕ → ℝ} {p : ℕ → ℤ} {K : ℝ} {N : ℕ}
    (hp : ∀ k, p k = (-1) ^ k)
    (hpos : ∀ i k, 0 < ν i k) (hlt : ∀ i k, ν i k < 1) (hK : 1 ≤ K) (hρ : ∀ i, 0 ≤ ρ i)
    (hratio : ∀ k, ν 0 (k + 1) * K ≤ ν 0 k)
    (hstep : ∀ i, i < N → ∀ k, RelClose (ρ i) (ν i k) (ν (i + 1) k))
    (hbudget : Real.exp (4 * ∑ i ∈ Finset.range N, ρ i) < K) :
    Function.Injective (ν N) ∧ ∀ k : ℕ, (∀ j, ν N j ≤ ν N k) → k = 0 ∧ p k = 1 := by
  have hA := strictAnti_of_teeth_relClose hpos hlt hK hρ hratio hstep hbudget
  exact ⟨hA.injective, fun k hk => ⟨argmax_eq_zero hA hk, argmax_parity_even hp hA hk⟩⟩

/-! ## Part C — the heart: `O(1/log λ)` against `Θ(1/log λ)` -/

/-- **THE CONSTANT COMPARISON.** If the summed relative tooth size is at most `κ/L` and the
ladder's consecutive ratio is at least `1 + c/L` (Landau–Widom's transition-band spacing), the
pinning budget `exp (4S) < K` closes **iff the constants compare**: `4κ < c`, beyond the explicit
level threshold `L > 4κc/(c − 4κ)`. The `4` is the `(1+ρ)^4` of the pinning criterion. -/
theorem exp_four_lt_of_invLog {S K L c κ : ℝ} (hκ : 0 < κ) (hc : 4 * κ < c) (hL : 0 < L)
    (hthr : 4 * κ * c / (c - 4 * κ) < L) (hSle : S ≤ κ / L)
    (hKge : 1 + c / L ≤ K) : Real.exp (4 * S) < K := by
  have hc0 : 0 < c := by linarith
  have hd : 0 < c - 4 * κ := by linarith
  have hLc : 0 < L + c := by linarith
  have hu : 0 < c / L := by positivity
  have hK0 : (0 : ℝ) < K := by linarith
  have hcross : 4 * κ * c < L * (c - 4 * κ) := by
    rw [div_lt_iff₀ hd] at hthr; linarith
  have hkey : 4 * κ / L < c / (L + c) := by
    rw [div_lt_div_iff₀ hL hLc]
    nlinarith [hcross]
  have hlog : c / (L + c) ≤ Real.log (1 + c / L) := by
    have h := le_log_one_add hu.le
    have he : c / L / (1 + c / L) = c / (L + c) := by
      field_simp
    rwa [he] at h
  have hlogK : Real.log (1 + c / L) ≤ Real.log K := Real.log_le_log (by positivity) hKge
  have hmul : 4 * S ≤ 4 * κ / L := by
    rw [show (4 : ℝ) * κ / L = 4 * (κ / L) from by ring]; linarith
  have h4S : 4 * S < Real.log K := by linarith
  calc Real.exp (4 * S) < Real.exp (Real.log K) := Real.exp_lt_exp.mpr h4S
    _ = K := Real.exp_log hK0

/-- **THE NAMED FACT, CONSUMED.** The log-form comb bound (`Σ ρ ≤ κ/L`) together with the
Landau–Widom spacing (`K ≥ 1 + c/L`) and the constant comparison `4κ < c` orders the perturbed
ladder at every level beyond `4κc/(c − 4κ)`. -/
theorem strictAnti_of_invLog_teeth {ν : ℕ → ℕ → ℝ} {ρ : ℕ → ℝ} {K L c κ : ℝ} {N : ℕ}
    (hpos : ∀ i k, 0 < ν i k) (hlt : ∀ i k, ν i k < 1) (hρ : ∀ i, 0 ≤ ρ i)
    (hratio : ∀ k, ν 0 (k + 1) * K ≤ ν 0 k)
    (hstep : ∀ i, i < N → ∀ k, RelClose (ρ i) (ν i k) (ν (i + 1) k))
    (hκ : 0 < κ) (hc : 4 * κ < c) (hL : 0 < L) (hthr : 4 * κ * c / (c - 4 * κ) < L)
    (hcomb : (∑ i ∈ Finset.range N, ρ i) ≤ κ / L)
    (hspacing : 1 + c / L ≤ K) : StrictAnti (ν N) := by
  have hK : 1 ≤ K := by
    have hc0 : (0 : ℝ) < c := by linarith
    have : (0 : ℝ) < c / L := div_pos hc0 hL
    linarith
  exact strictAnti_of_teeth_relClose hpos hlt hK hρ hratio hstep
    (exp_four_lt_of_invLog hκ hc hL hthr hcomb hspacing)

/-! ## Part D — the ratio: its ceiling, its tilt, its floor -/

/-- `Σ_{n ≤ x} |tooth n g|` — the comb's **absolute mass**, the numerator of every relative
statement below. By `abs_primeComb_le_combAbs` it dominates the tree's own `primeComb`, and by
`combAbs_eq_primeComb_of_nonneg` it *equals* it on nonnegative windows, where no cancellation is
available. -/
noncomputable def combAbs (x : ℝ) (g : ℝ → ℝ) : ℝ := ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, |tooth n g|

/-- The **relative comb** at reference scale `D` — the left-hand side of the named missing fact,
`Σ_{n ≤ x}` (relative size of the `n`-th tooth). `D` is a free parameter everywhere. -/
noncomputable def combRel (x D : ℝ) (g : ℝ → ℝ) : ℝ := combAbs x g / D

/-- The **tilted comb**: the Rankin reweighting `n^{−1/2}` of the teeth, moving the Dirichlet
exponent from `1/2` to `1`. -/
noncomputable def combTiltAbs (x : ℝ) (g : ℝ → ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, |tooth n g| / Real.sqrt n

theorem combAbs_nonneg (x : ℝ) (g : ℝ → ℝ) : 0 ≤ combAbs x g :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem abs_primeComb_le_combAbs (x : ℝ) (g : ℝ → ℝ) : |primeComb x g| ≤ combAbs x g := by
  rw [primeComb_eq_sum_tooth]
  exact Finset.abs_sum_le_sum_abs _ _

theorem tooth_nonneg_of_nonneg {g : ℝ → ℝ} (hg : ∀ w, 0 ≤ g w) (n : ℕ) : 0 ≤ tooth n g := by
  rw [tooth]
  refine mul_nonneg (div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.sqrt_nonneg _)) ?_
  unfold autocorr
  exact MeasureTheory.integral_nonneg fun w => mul_nonneg (hg w) (hg _)

/-- **No cancellation is available on nonnegative windows**: there the absolute mass *is* the
comb. The triangle inequality of `abs_primeComb_le_combAbs` is then an equality, so on that class
the log-form bound is exactly a bound on `primeComb`. -/
theorem combAbs_eq_primeComb_of_nonneg {g : ℝ → ℝ} (hg : ∀ w, 0 ≤ g w) (x : ℝ) :
    combAbs x g = primeComb x g := by
  rw [combAbs, primeComb_eq_sum_tooth]
  exact Finset.sum_congr rfl fun n _ => abs_of_nonneg (tooth_nonneg_of_nonneg hg n)

theorem abs_tooth_le {g : ℝ → ℝ} {A : ℝ} (hA : ∀ t, |autocorr g t| ≤ A) (n : ℕ) :
    |tooth n g| ≤ Λ n / Real.sqrt n * A := by
  have hw : (0 : ℝ) ≤ Λ n / Real.sqrt n :=
    div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.sqrt_nonneg _)
  rw [tooth, abs_mul, abs_of_nonneg hw]
  exact mul_le_mul_of_nonneg_left (hA _) hw

/-- **THE CEILING, UNTILTED.** `Σ_{n ≤ x} |tooth n g| ≤ 2(log 4 + 4)·A·√x` — the comb's absolute
mass grows like `e^{L/2}`. Stands on `CombFloor.sum_vonMangoldt_div_sqrt_le` (Abel summation
against Chebyshev's `ψ(t) ≤ (log 4 + 4)t`). -/
theorem combAbs_le {g : ℝ → ℝ} {A : ℝ} (hA : ∀ t, |autocorr g t| ≤ A) {x : ℝ} (hx : 1 ≤ x) :
    combAbs x g ≤ 2 * (Real.log 4 + 4) * A * Real.sqrt x := by
  have hA0 : 0 ≤ A := le_trans (abs_nonneg _) (hA 0)
  calc combAbs x g ≤ ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, Λ n / Real.sqrt n * A :=
        Finset.sum_le_sum fun n _ => abs_tooth_le hA n
    _ = (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, Λ n / Real.sqrt n) * A := by rw [Finset.sum_mul]
    _ ≤ (2 * (Real.log 4 + 4) * Real.sqrt x) * A :=
        mul_le_mul_of_nonneg_right (CombFloor.sum_vonMangoldt_div_sqrt_le x hx) hA0
    _ = 2 * (Real.log 4 + 4) * A * Real.sqrt x := by ring

/-! ### The tilt: `τ = 1/2` lands the Dirichlet exponent on `1`, and the mass becomes `log x` -/

/-- The harmonic bound, from the same convexity inequality as Part A:
`Σ_{k=1}^{N−1} 1/(k+1) ≤ log N`. -/
theorem harmonic_shift_le_log : ∀ N : ℕ, 1 ≤ N →
    ∑ k ∈ Finset.Ico 1 N, (1 : ℝ) / (k + 1) ≤ Real.log N := by
  intro N
  induction N with
  | zero => intro h; exact absurd h (by omega)
  | succ M ih =>
    intro _
    rcases Nat.eq_zero_or_pos M with hM | hM
    · subst hM; simp
    · have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
      have hM1 : (0 : ℝ) < (M : ℝ) + 1 := by linarith
      have hstep : (1 : ℝ) / ((M : ℝ) + 1) ≤ Real.log ((M : ℝ) + 1) - Real.log M := by
        have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (M : ℝ) / ((M : ℝ) + 1) by positivity)
        rw [Real.log_div (ne_of_gt hM0) (ne_of_gt hM1)] at h
        have he : (M : ℝ) / ((M : ℝ) + 1) - 1 = -(1 / ((M : ℝ) + 1)) := by field_simp; ring
        rw [he] at h
        linarith
      have hprev := ih hM
      rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ M)]
      push_cast
      linarith

/-- **THE TILTED LAW.** `Σ_{n ≤ N} Λ(n)/n ≤ (log 4 + 4)(1 + log N)` — the Rankin tilt at `τ = 1/2`
puts the Dirichlet exponent at `1`, where Abel summation against `ψ(t) ≤ (log 4 + 4)t` gives the
harmonic sum instead of a power of `N`. Same machinery as
`CombFloor.nat_vonMangoldt_div_sqrt_le`, one exponent to the right. -/
theorem nat_vonMangoldt_div_self_le {N : ℕ} (hN : 1 ≤ N) :
    ∑ n ∈ Finset.Icc 1 N, Λ n / (n : ℝ) ≤ (Real.log 4 + 4) * (1 + Real.log N) := by
  have hbridge : ∀ k : ℕ, ∑ n ∈ Finset.Icc 1 k, Λ n = Chebyshev.psi (k : ℝ) := by
    intro k
    have hset : Finset.Icc 1 k = Finset.Ioc 0 k := by
      ext n; simp only [Finset.mem_Icc, Finset.mem_Ioc]; omega
    unfold Chebyshev.psi
    rw [Nat.floor_natCast, hset]
  set C := Real.log 4 + 4 with hC
  have hCnn : 0 ≤ C := by rw [hC]; positivity
  have hAbound : ∀ k : ℕ, (∑ n ∈ Finset.Icc 1 k, Λ n) ≤ C * k := by
    intro k; rw [hbridge k]; exact Chebyshev.psi_le_const_mul_self (by positivity)
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have habel := CombFloor.abel_Icc (fun n => (Λ n : ℝ)) (fun n => 1 / (n : ℝ)) N
  push_cast at habel
  rw [show (∑ n ∈ Finset.Icc 1 N, Λ n / (n : ℝ))
        = ∑ n ∈ Finset.Icc 1 N, (Λ n : ℝ) * (1 / (n : ℝ)) from by
      apply Finset.sum_congr rfl; intro n _; rw [mul_one_div]]
  rw [habel]
  have hterm1 : (∑ n ∈ Finset.Icc 1 N, Λ n) * (1 / (N : ℝ)) ≤ C := by
    calc (∑ n ∈ Finset.Icc 1 N, Λ n) * (1 / (N : ℝ))
        ≤ (C * N) * (1 / (N : ℝ)) := mul_le_mul_of_nonneg_right (hAbound N) (by positivity)
      _ = C := by field_simp
  have hterm2 : (∑ k ∈ Finset.Ico 1 N, (∑ n ∈ Finset.Icc 1 k, Λ n)
        * (1 / (k : ℝ) - 1 / ((k : ℝ) + 1))) ≤ C * Real.log N := by
    calc (∑ k ∈ Finset.Ico 1 N, (∑ n ∈ Finset.Icc 1 k, Λ n)
            * (1 / (k : ℝ) - 1 / ((k : ℝ) + 1)))
        ≤ ∑ k ∈ Finset.Ico 1 N, C * (1 / ((k : ℝ) + 1)) := by
          refine Finset.sum_le_sum fun k hk => ?_
          rw [Finset.mem_Ico] at hk
          have hk0 : (0 : ℝ) < k := by exact_mod_cast hk.1
          have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by linarith
          have hwk : 1 / (k : ℝ) - 1 / ((k : ℝ) + 1) = 1 / ((k : ℝ) * ((k : ℝ) + 1)) := by
            field_simp; ring
          rw [hwk]
          calc (∑ n ∈ Finset.Icc 1 k, Λ n) * (1 / ((k : ℝ) * ((k : ℝ) + 1)))
              ≤ (C * k) * (1 / ((k : ℝ) * ((k : ℝ) + 1))) :=
                mul_le_mul_of_nonneg_right (hAbound k) (by positivity)
            _ = C * (1 / ((k : ℝ) + 1)) := by field_simp
      _ = C * ∑ k ∈ Finset.Ico 1 N, (1 : ℝ) / ((k : ℝ) + 1) := by rw [Finset.mul_sum]
      _ ≤ C * Real.log N :=
          mul_le_mul_of_nonneg_left (harmonic_shift_le_log N hN) hCnn
  have : C + C * Real.log N = C * (1 + Real.log N) := by ring
  linarith [hterm1, hterm2]

/-- The tilted law at a real cutoff. -/
theorem sum_vonMangoldt_div_self_le {x : ℝ} (hx : 1 ≤ x) :
    ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, Λ n / (n : ℝ) ≤ (Real.log 4 + 4) * (1 + Real.log x) := by
  have hfl : 1 ≤ ⌊x⌋₊ := Nat.le_floor (by exact_mod_cast hx)
  have hCnn : (0 : ℝ) ≤ Real.log 4 + 4 := by positivity
  have hlog : Real.log (⌊x⌋₊ : ℝ) ≤ Real.log x :=
    Real.log_le_log (by exact_mod_cast hfl) (Nat.floor_le (by linarith))
  calc ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, Λ n / (n : ℝ)
      ≤ (Real.log 4 + 4) * (1 + Real.log (⌊x⌋₊ : ℝ)) := nat_vonMangoldt_div_self_le hfl
    _ ≤ (Real.log 4 + 4) * (1 + Real.log x) := by nlinarith [hCnn, hlog]

/-- **THE CEILING, TILTED — the exponential gain.** On windows whose autocorrelation decays at the
critical rate `|A_g(t)| ≤ A·e^{−|t|/2}`, the comb's absolute mass is **linear in `L = log x`**:

    `Σ_{n ≤ x} |tooth n g| ≤ (log 4 + 4)·A·(1 + log x)`,

against `2(log 4 + 4)·A·e^{L/2}` for a merely bounded autocorrelation (`combAbs_le`). The tilt
`n^{−1/2}` supplied by the decay is exactly the one that puts the Dirichlet exponent at `1`. -/
theorem combAbs_le_of_criticalDecay {g : ℝ → ℝ} {A : ℝ}
    (hA : ∀ t, |autocorr g t| ≤ A * Real.exp (-|t| / 2)) {x : ℝ} (hx : 1 ≤ x) :
    combAbs x g ≤ (Real.log 4 + 4) * A * (1 + Real.log x) := by
  have hA0 : 0 ≤ A := by
    have h := hA 0
    simp only [abs_zero, neg_zero, zero_div, Real.exp_zero, mul_one] at h
    exact le_trans (abs_nonneg _) h
  have hCnn : (0 : ℝ) ≤ Real.log 4 + 4 := by positivity
  have hbound : ∀ n ∈ Finset.Icc 1 ⌊x⌋₊, |tooth n g| ≤ A * (Λ n / (n : ℝ)) := by
    intro n hn
    rw [Finset.mem_Icc] at hn
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn.1
    have hn0 : (0 : ℝ) < (n : ℝ) := by linarith
    have hs : Real.sqrt (n : ℝ) = Real.exp (Real.log n / 2) := sqrt_eq_exp_half_log hn0
    have hlogn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hn1
    have habs : |Real.log (n : ℝ)| = Real.log (n : ℝ) := abs_of_nonneg hlogn
    have hdecay : A * Real.exp (-|Real.log (n : ℝ)| / 2) = A / Real.sqrt (n : ℝ) := by
      rw [habs, hs, show -Real.log (n : ℝ) / 2 = -(Real.log (n : ℝ) / 2) from by ring,
        Real.exp_neg]
      field_simp
    have hsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) :=
      Real.mul_self_sqrt (by positivity)
    have hspos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn0
    have hne : Real.sqrt (n : ℝ) ≠ 0 := ne_of_gt hspos
    have hdiv : (Λ n : ℝ) / (n : ℝ) = Λ n / Real.sqrt (n : ℝ) / Real.sqrt (n : ℝ) := by
      rw [div_div, hsq]
    have hw : (0 : ℝ) ≤ Λ n / Real.sqrt n :=
      div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.sqrt_nonneg _)
    rw [tooth, abs_mul, abs_of_nonneg hw]
    calc Λ n / Real.sqrt (n : ℝ) * |autocorr g (Real.log (n : ℝ))|
        ≤ Λ n / Real.sqrt (n : ℝ) * (A / Real.sqrt (n : ℝ)) := by
          refine mul_le_mul_of_nonneg_left ?_ hw
          rw [← hdecay]; exact hA _
      _ = A * (Λ n / (n : ℝ)) := by rw [hdiv]; field_simp
  calc combAbs x g ≤ ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, A * (Λ n / (n : ℝ)) :=
        Finset.sum_le_sum hbound
    _ = A * ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, Λ n / (n : ℝ) := by rw [Finset.mul_sum]
    _ ≤ A * ((Real.log 4 + 4) * (1 + Real.log x)) :=
        mul_le_mul_of_nonneg_left (sum_vonMangoldt_div_self_le hx) hA0
    _ = (Real.log 4 + 4) * A * (1 + Real.log x) := by ring

/-- **The tilted comb obeys the same law** — `Σ_{n ≤ x} |tooth n g|/√n ≤ (log 4 + 4)·A·(1 + log x)`
for any bounded autocorrelation. This is `combAbs_le_of_criticalDecay` read as a statement about
the *tilt* rather than about the *window class*: the two are the same operation, since the tilt
`n^{−1/2}` is precisely the critical decay `e^{−|log n|/2}`. -/
theorem combTiltAbs_le {g : ℝ → ℝ} {A : ℝ} (hA : ∀ t, |autocorr g t| ≤ A) {x : ℝ} (hx : 1 ≤ x) :
    combTiltAbs x g ≤ (Real.log 4 + 4) * A * (1 + Real.log x) := by
  have hA0 : 0 ≤ A := le_trans (abs_nonneg _) (hA 0)
  have hbound : ∀ n ∈ Finset.Icc 1 ⌊x⌋₊, |tooth n g| / Real.sqrt n ≤ A * (Λ n / (n : ℝ)) := by
    intro n hn
    rw [Finset.mem_Icc] at hn
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn.1
    have hn0 : (0 : ℝ) < (n : ℝ) := by linarith
    have hspos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn0
    have hne : Real.sqrt (n : ℝ) ≠ 0 := ne_of_gt hspos
    have hsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) :=
      Real.mul_self_sqrt (by positivity)
    have hdiv : (Λ n : ℝ) / (n : ℝ) = Λ n / Real.sqrt (n : ℝ) / Real.sqrt (n : ℝ) := by
      rw [div_div, hsq]
    have h1 : |tooth n g| ≤ Λ n / Real.sqrt n * A := abs_tooth_le hA n
    rw [div_le_iff₀ hspos]
    calc |tooth n g| ≤ Λ n / Real.sqrt (n : ℝ) * A := h1
      _ = A * (Λ n / (n : ℝ)) * Real.sqrt (n : ℝ) := by rw [hdiv]; field_simp
  calc combTiltAbs x g ≤ ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, A * (Λ n / (n : ℝ)) :=
        Finset.sum_le_sum hbound
    _ = A * ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, Λ n / (n : ℝ) := by rw [Finset.mul_sum]
    _ ≤ A * ((Real.log 4 + 4) * (1 + Real.log x)) :=
        mul_le_mul_of_nonneg_left (sum_vonMangoldt_div_self_le hx) hA0
    _ = (Real.log 4 + 4) * A * (1 + Real.log x) := by ring

/-! ### The comparison, both ways -/

/-- **THE COMPARISON, EXACTLY.** The log-form bound is the statement that the reference scale beats
the comb's mass by a factor `log x`. Nothing is hidden in the `O`. -/
theorem combRel_le_iff {x D κ : ℝ} (hx : 1 < x) (hD : 0 < D) (g : ℝ → ℝ) :
    combRel x D g ≤ κ / Real.log x ↔ Real.log x * combAbs x g ≤ κ * D := by
  have hL : 0 < Real.log x := Real.log_pos hx
  rw [combRel, div_le_div_iff₀ hD hL, mul_comm (combAbs x g) (Real.log x)]

/-- **THE SUFFICIENT SIDE, UNTILTED**: a reference scale of size `√x·log x` closes the bound. -/
theorem combRel_le_of_scale {g : ℝ → ℝ} {A x D κ : ℝ} (hA : ∀ t, |autocorr g t| ≤ A)
    (hx : 1 < x) (hD : 0 < D)
    (hscale : 2 * (Real.log 4 + 4) * A * Real.sqrt x * Real.log x ≤ κ * D) :
    combRel x D g ≤ κ / Real.log x := by
  have hL : 0 < Real.log x := Real.log_pos hx
  rw [combRel_le_iff hx hD g]
  nlinarith [combAbs_le hA hx.le, hL.le]

/-- **THE SUFFICIENT SIDE, TILTED — the exponential improvement.** On the critical-decay class a
reference scale of size `(log x)²` closes the bound, in place of `√x·log x`. -/
theorem combRel_le_of_criticalDecay {g : ℝ → ℝ} {A x D κ : ℝ}
    (hA : ∀ t, |autocorr g t| ≤ A * Real.exp (-|t| / 2)) (hx : 1 < x) (hD : 0 < D)
    (hscale : (Real.log 4 + 4) * A * (1 + Real.log x) * Real.log x ≤ κ * D) :
    combRel x D g ≤ κ / Real.log x := by
  have hL : 0 < Real.log x := Real.log_pos hx
  rw [combRel_le_iff hx hD g]
  nlinarith [combAbs_le_of_criticalDecay hA hx.le, hL.le]

/-- **THE FLOOR.** A single tooth already forces the reference scale to grow like `log x`. -/
theorem log_mul_abs_tooth_le_of_combRel_le {x D κ : ℝ} {g : ℝ → ℝ} {n : ℕ}
    (hx : 1 < x) (hD : 0 < D) (hn : n ∈ Finset.Icc 1 ⌊x⌋₊)
    (h : combRel x D g ≤ κ / Real.log x) : Real.log x * |tooth n g| ≤ κ * D := by
  have hL : 0 < Real.log x := Real.log_pos hx
  have h1 : |tooth n g| ≤ combAbs x g :=
    Finset.single_le_sum (f := fun m => |tooth m g|) (fun m _ => abs_nonneg _) hn
  have h2 := (combRel_le_iff hx hD g).mp h
  nlinarith [h1, hL.le]

/-- **THE HONEST NEGATIVE.** With a **bounded** reference scale the log-form bound is *false* at
every level past `κD/T`, as soon as one tooth has size at least `T > 0`. So the named missing fact
is not a smallness statement about the comb — the comb does not become small (230's measurement:
it is the cancellation partner of pole and arch) — it is a **growth** statement about the scale
against which "relative" is measured. -/
theorem not_combRel_le_of_bounded_scale {x D κ T : ℝ} {g : ℝ → ℝ} {n : ℕ}
    (hx : 1 < x) (hD : 0 < D) (hn : n ∈ Finset.Icc 1 ⌊x⌋₊)
    (hTle : T ≤ |tooth n g|) (hbig : κ * D < Real.log x * T) :
    ¬ combRel x D g ≤ κ / Real.log x := by
  intro h
  have hL : 0 < Real.log x := Real.log_pos hx
  have := log_mul_abs_tooth_le_of_combRel_le hx hD hn h
  nlinarith [hL.le]

/-- The negative in level form: for a bounded scale there is an explicit threshold past which the
log-form bound fails at **every** level. -/
theorem exists_level_combRel_fails {D κ T : ℝ} {g : ℝ → ℝ} {n : ℕ}
    (hD : 0 < D) (hT : 0 < T) (hTle : T ≤ |tooth n g|) (hn1 : 1 ≤ n) :
    ∃ X : ℝ, 1 < X ∧ ∀ x : ℝ, X ≤ x → ¬ combRel x D g ≤ κ / Real.log x := by
  refine ⟨max ((n : ℝ) + 1) (Real.exp (κ * D / T) + 1), ?_, ?_⟩
  · exact lt_of_lt_of_le (by linarith [Real.exp_pos (κ * D / T)]) (le_max_right _ _)
  · intro x hxX
    have hx1 : (n : ℝ) + 1 ≤ x := le_trans (le_max_left _ _) hxX
    have hx2 : Real.exp (κ * D / T) + 1 ≤ x := le_trans (le_max_right _ _) hxX
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have hxpos : (1 : ℝ) < x := by linarith [Real.exp_pos (κ * D / T)]
    have hnfl : n ∈ Finset.Icc 1 ⌊x⌋₊ := by
      rw [Finset.mem_Icc]
      exact ⟨hn1, Nat.le_floor (by linarith)⟩
    have hlog : κ * D / T < Real.log x := by
      have h := Real.log_lt_log (Real.exp_pos (κ * D / T)) (by linarith : Real.exp (κ * D / T) < x)
      rwa [Real.log_exp] at h
    refine not_combRel_le_of_bounded_scale hxpos hD hnfl hTle ?_
    rw [div_lt_iff₀ hT] at hlog
    linarith

/-! ### The comb saturates: a window of finite radius stops feeding teeth

The support law that `WeilForm.autocorr_eq_zero_of_window` proves at the level radius `log x / 2`
holds at any radius, and it truncates the comb at `n = e^{2r}` *whatever the level is*. So for a
fixed window the comb's mass is bounded **independently of `x`**, and the ceiling and the floor
then say the same thing: the reference scale must grow like `log x`, no faster and no slower. -/

/-- Autocorrelations of a function supported in `[−r, r]` vanish beyond `2r` — the support law at
a free radius (`WeilForm.autocorr_eq_zero_of_window`'s argument, unpinned from the level). -/
theorem autocorr_eq_zero_of_support {g : ℝ → ℝ} {r : ℝ} (hg : ∀ w, r < |w| → g w = 0)
    {t : ℝ} (ht : 2 * r < |t|) : autocorr g t = 0 := by
  unfold autocorr
  have key : (fun w => g w * g (w + t)) = fun _ => (0 : ℝ) := by
    funext w
    by_cases h : r < |w|
    · rw [hg w h]; ring
    · push_neg at h
      have h2 : r < |w + t| := by
        have h1 := abs_sub_abs_le_abs_sub t (w + t)
        have e1 : t - (w + t) = -w := by ring
        rw [e1, abs_neg] at h1
        linarith
      rw [hg (w + t) h2]; ring
  rw [key]
  simp

/-- **The comb truncates at `e^{2r}`**: a window of radius `r` has no tooth beyond it, at any
level. -/
theorem tooth_eq_zero_of_radius {g : ℝ → ℝ} {r : ℝ} (hr : 0 ≤ r) (hg : ∀ w, r < |w| → g w = 0)
    {n : ℕ} (hn : Real.exp (2 * r) < n) : tooth n g = 0 := by
  have hn0 : (0 : ℝ) < n := lt_trans (Real.exp_pos _) hn
  have hlog : 2 * r < Real.log (n : ℝ) := by
    have h := Real.log_lt_log (Real.exp_pos _) hn
    rwa [Real.log_exp] at h
  have habs : 2 * r < |Real.log (n : ℝ)| := by
    rw [abs_of_pos (by linarith : (0 : ℝ) < Real.log (n : ℝ))]
    exact hlog
  rw [tooth, autocorr_eq_zero_of_support hg habs, mul_zero]

/-- **THE CEILING SATURATES.** For a window of radius `r` the comb's absolute mass is bounded by
`2(log 4 + 4)·A·e^r` — **independently of the level `x`**. -/
theorem combAbs_le_of_radius {g : ℝ → ℝ} {A r : ℝ} (hr : 0 ≤ r)
    (hA : ∀ t, |autocorr g t| ≤ A) (hg : ∀ w, r < |w| → g w = 0) (x : ℝ) :
    combAbs x g ≤ 2 * (Real.log 4 + 4) * A * Real.exp r := by
  set y : ℝ := Real.exp (2 * r) with hy
  have hy1 : (1 : ℝ) ≤ y := by rw [hy]; exact Real.one_le_exp (by linarith)
  set m : ℕ := ⌊y⌋₊ with hm
  have hvanish : ∀ n ∈ Finset.Icc 1 (max ⌊x⌋₊ m), n ∉ Finset.Icc 1 m → |tooth n g| = 0 := by
    intro n hn hns
    rw [Finset.mem_Icc] at hn hns
    push_neg at hns
    have hnm : m < n := by omega
    have hcast : (m : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hnm
    have hlt : y < (n : ℝ) := lt_of_lt_of_le (by rw [hm]; exact Nat.lt_floor_add_one y) hcast
    rw [tooth_eq_zero_of_radius hr hg (by rw [← hy]; exact hlt), abs_zero]
  have h1 : combAbs x g ≤ ∑ n ∈ Finset.Icc 1 (max ⌊x⌋₊ m), |tooth n g| :=
    Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.Icc_subset_Icc_right (le_max_left _ _)) (fun _ _ _ => abs_nonneg _)
  have h2 : (∑ n ∈ Finset.Icc 1 (max ⌊x⌋₊ m), |tooth n g|) = combAbs y g :=
    (Finset.sum_subset (Finset.Icc_subset_Icc_right (le_max_right _ _)) hvanish).symm
  have h3 : combAbs y g ≤ 2 * (Real.log 4 + 4) * A * Real.sqrt y := combAbs_le hA hy1
  have h4 : Real.sqrt y = Real.exp r := by
    rw [hy, show (2 : ℝ) * r = r + r from by ring, Real.exp_add,
      Real.sqrt_mul_self (Real.exp_pos r).le]
  rw [h4] at h3
  linarith [h1, h2 ▸ h1, h3]

/-- **THE FIXED-WINDOW SANDWICH, positive half.** For a window of radius `r` the log-form comb
bound holds at **every** level as soon as the reference scale grows like `C·log x` with
`κ·C ≥ 2(log 4 + 4)·A·e^r`. Read against `exists_level_combRel_fails` (which shows a *bounded*
scale fails at every large level), the pair pins the growth of the reference scale to `log x`
exactly, with both constants explicit. -/
theorem combRel_logScale_of_radius {g : ℝ → ℝ} {A r C κ : ℝ} (hr : 0 ≤ r) (hC : 0 < C)
    (hA : ∀ t, |autocorr g t| ≤ A) (hg : ∀ w, r < |w| → g w = 0)
    (hCbig : 2 * (Real.log 4 + 4) * A * Real.exp r ≤ κ * C) :
    ∀ x : ℝ, 1 < x → combRel x (C * Real.log x) g ≤ κ / Real.log x := by
  intro x hx
  have hL : 0 < Real.log x := Real.log_pos hx
  have hD : 0 < C * Real.log x := mul_pos hC hL
  rw [combRel_le_iff hx hD g]
  have h := combAbs_le_of_radius hr hA hg x
  have hstep : Real.log x * combAbs x g ≤ Real.log x * (κ * C) :=
    mul_le_mul_of_nonneg_left (le_trans h hCbig) hL.le
  nlinarith [hstep]

/-! ## Part E — the named missing fact, carried as a `Prop`, and the reduction -/

/-- **THE NAMED MISSING FACT**, with every quantifier, carried as a `Prop` — never an axiom.

`ν lam i k` is the `k`-th rung of the ladder at scale `lam` after the first `i` teeth have been
applied: `ν lam 0` is the classical Slepian–Pollak ladder, `ν lam (N lam)` its E-map/Weil image.
`K lam` is the classical ladder's consecutive ratio, `ρ lam i` the `i`-th tooth's **relative**
size. Two fields are discharged nowhere:

* `teeth` — that each tooth acts as a *relative* (multiplicative) perturbation of every rung. This
  is the un-discharged bridge from tooth sizes to `RelClose`; it needs a form-order domination plus
  a min–max step, and eigenvalue interlacing is in neither corpus.
* `comb` — **`Σ_{i < N lam} ρ lam i ≤ κ / log lam`**: the log-form comb bound itself, the ledger's
  named missing fact verbatim.

`spacing` is the Landau–Widom transition-band input; `gap_const` is the constant comparison
`4κ < c` that Part C shows is exactly what the two rates have to satisfy. -/
structure TeethPinningInput (ν : ℝ → ℕ → ℕ → ℝ) (ρ : ℝ → ℕ → ℝ) (N : ℝ → ℕ)
    (K : ℝ → ℝ) (κ c : ℝ) : Prop where
  /-- every rung, at every stage, is a genuine eigenvalue in `(0,1)` -/
  pos : ∀ lam, 1 < lam → ∀ i k, 0 < ν lam i k
  /-- every rung, at every stage, is below `1` -/
  lt_one : ∀ lam, 1 < lam → ∀ i k, ν lam i k < 1
  /-- **Slepian–Pollak, quantitative**: consecutive classical rungs stand in ratio `K lam` -/
  ladder : ∀ lam, 1 < lam → ∀ k, ν lam 0 (k + 1) * K lam ≤ ν lam 0 k
  /-- **Landau–Widom**: the transition-band spacing makes `K lam ≥ 1 + c/log lam` -/
  spacing : ∀ lam, 1 < lam → 1 + c / Real.log lam ≤ K lam
  /-- the relative tooth sizes are sizes -/
  rho_nonneg : ∀ lam, 1 < lam → ∀ i, 0 ≤ ρ lam i
  /-- **the un-discharged bridge**: each tooth is a relative perturbation of every rung -/
  teeth : ∀ lam, 1 < lam → ∀ i, i < N lam → ∀ k,
    RelClose (ρ lam i) (ν lam i k) (ν lam (i + 1) k)
  /-- **THE LOG-FORM COMB BOUND** — the ledger's named missing fact, verbatim -/
  comb : ∀ lam, 1 < lam → (∑ i ∈ Finset.range (N lam), ρ lam i) ≤ κ / Real.log lam
  /-- the comb's constant is positive -/
  kappa_pos : 0 < κ
  /-- **the constant comparison** — the comb's rate must beat a quarter of the ladder's -/
  gap_const : 4 * κ < c

/-- **THE PINNING LEMMA, UNDER THE NAMED FACT.** Beyond the explicit level threshold
`exp (4κc/(c − 4κ))` the perturbed ladder is strictly ordered — hence simple, with its top rung at
index `0`, which carries Slepian's even parity: Connes §6.6(i)'s two clauses. -/
theorem pinning_of_teethInput {ν ρ N K κ c} (h : TeethPinningInput ν ρ N K κ c)
    {lam : ℝ} (hlam : Real.exp (4 * κ * c / (c - 4 * κ)) < lam) :
    StrictAnti (ν lam (N lam)) := by
  have hd : 0 < c - 4 * κ := by linarith [h.gap_const]
  have hthr0 : 0 < 4 * κ * c / (c - 4 * κ) := by
    have hc0 : (0 : ℝ) < c := by linarith [h.kappa_pos, h.gap_const]
    exact div_pos (mul_pos (by linarith [h.kappa_pos] : (0 : ℝ) < 4 * κ) hc0) hd
  have hlam1 : 1 < lam :=
    lt_trans (by simpa using Real.exp_lt_exp.mpr hthr0) hlam
  have hL : 0 < Real.log lam := Real.log_pos hlam1
  have hthr : 4 * κ * c / (c - 4 * κ) < Real.log lam := by
    have := Real.log_lt_log (Real.exp_pos _) hlam
    rwa [Real.log_exp] at this
  exact strictAnti_of_invLog_teeth (h.pos lam hlam1) (h.lt_one lam hlam1) (h.rho_nonneg lam hlam1)
    (h.ladder lam hlam1) (fun i hi k => h.teeth lam hlam1 i hi k) h.kappa_pos h.gap_const hL hthr
    (h.comb lam hlam1) (h.spacing lam hlam1)

/-- **§6.6(i), under the named fact**: simple minimum, even eigenvector, at every large scale. -/
theorem simple_and_even_of_teethInput {ν ρ N K κ c} (h : TeethPinningInput ν ρ N K κ c)
    {p : ℕ → ℤ} (hp : ∀ k, p k = (-1) ^ k)
    {lam : ℝ} (hlam : Real.exp (4 * κ * c / (c - 4 * κ)) < lam) :
    Function.Injective (ν lam (N lam)) ∧
      ∀ k : ℕ, (∀ j, ν lam (N lam) j ≤ ν lam (N lam) k) → k = 0 ∧ p k = 1 := by
  have hA := pinning_of_teethInput h hlam
  exact ⟨hA.injective, fun k hk => ⟨argmax_eq_zero hA hk, argmax_parity_even hp hA hk⟩⟩

/-- **Non-vacuity of the multi-tooth criterion.** Two teeth, each moving every rung by `12.5%`,
against a ladder of ratio `16`: the summed budget is `exp (4·(1/8 + 1/8)) = e < 16`, so the
criterion really does order a ladder that has been moved twice. -/
theorem teeth_nonvacuous :
    StrictAnti fun k : ℕ => (9 / 8 : ℝ) * (1 / 16) ^ (k + 1) := by
  have hp : ∀ k : ℕ, (0 : ℝ) < ((1 : ℝ) / 16) ^ (k + 1) := fun k => by positivity
  have hb : ∀ k : ℕ, ((1 : ℝ) / 16) ^ (k + 1) ≤ 1 / 16 := by
    intro k
    calc ((1 : ℝ) / 16) ^ (k + 1) ≤ ((1 : ℝ) / 16) ^ 1 :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      _ = 1 / 16 := by norm_num
  refine strictAnti_of_teeth_relClose
    (ν := fun i k => (if i = 0 then (1 : ℝ) else 9 / 8) * (1 / 16) ^ (k + 1))
    (ρ := fun _ => 1 / 8) (K := 16) (N := 2) ?_ ?_ (by norm_num) (fun _ => by norm_num) ?_ ?_ ?_
  · intro i k
    show (0 : ℝ) < (if i = 0 then (1 : ℝ) else 9 / 8) * (1 / 16) ^ (k + 1)
    split_ifs <;> positivity
  · intro i k
    show (if i = 0 then (1 : ℝ) else 9 / 8) * (1 / 16) ^ (k + 1) < 1
    split_ifs <;> nlinarith [hb k, hp k]
  · intro k
    show (if (0 : ℕ) = 0 then (1 : ℝ) else 9 / 8) * (1 / 16) ^ (k + 1 + 1) * 16
        ≤ (if (0 : ℕ) = 0 then (1 : ℝ) else 9 / 8) * (1 / 16) ^ (k + 1)
    rw [if_pos (rfl : (0 : ℕ) = 0), one_mul, one_mul, pow_succ]
    nlinarith [hp k]
  · intro i hi k
    have h1 := hp k
    have h2 := hb k
    interval_cases i
    · show RelClose (1 / 8 : ℝ) (1 * (1 / 16) ^ (k + 1)) (9 / 8 * (1 / 16) ^ (k + 1))
      exact ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩
    · show RelClose (1 / 8 : ℝ) (9 / 8 * (1 / 16) ^ (k + 1)) (9 / 8 * (1 / 16) ^ (k + 1))
      exact ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩
  · have hsum : (∑ _i ∈ Finset.range 2, (1 : ℝ) / 8) = 1 / 4 := by
      rw [Finset.sum_const, Finset.card_range]
      norm_num
    rw [hsum]
    have h1 : (4 : ℝ) * (1 / 4) = 1 := by norm_num
    rw [h1]
    calc Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
      _ < 16 := by norm_num

end RiemannHypothesis.CombBound
