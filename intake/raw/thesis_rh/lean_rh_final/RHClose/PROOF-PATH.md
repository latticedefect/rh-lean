# The route, and what has been eliminated

**Pólya energy continuation, 2026-09-06:** Six additive modules are accepted:
43 complete standard-only public axiom reports and 20 successful actual guarded
MCP requests. The actual infinite weighted identity, Lévy/prime finiteness and
cutoff limits, exact pole moment, and compact quotient domain are proved.
`PolyaWeightedIdentity.polyaGap_iff_rh` proves that the exact `1/8` gap on all
windows is equivalent to RH. This is an exact reformulation, not a proof of
the gap. The remaining substantive obligation is that sharp inequality.
See [POLYA-ENERGY-LIMIT-2026-09-06.md](POLYA-ENERGY-LIMIT-2026-09-06.md) for
statements, receipts, scope, and the saved restart point. No full project build
was run, and no Lean process is left running.

**Weighted identity and cutoff update, 2026-09-06:** Five new modules are accepted, with all 31 public axiom reports and 13 actual guarded MCP responses complete. The compact weighted Weil identity is proved, including archimedean-series summability. The actual Pólya mixed Weil remainder tends to zero against every fixed compact window. The next steps are the pole/weighted-energy limits and the sharp `1/8` entropy/Poincaré bound; RH remains unproved. Exact statements, receipts, and restart path: [`WEIGHTED-SWING-2026-09-06.md`](WEIGHTED-SWING-2026-09-06.md).

**Next swing, 2026-09-06:** `SupportOverlapBound` is accepted, including
`2*|autocorr g u| <= integral g^2` once `u` reaches the support half-width
and the resulting factor-two prime-tail improvement.
`KestenMcKayNormalizationObstruction` is accepted: the current
`SerreWeakConvergence 2` is impossible by its constant-function mass test.
Both have complete public axiom audits and guarded MCP checks. The original
KM definition remains available for comparison. The new Pólya-weighted
entropy/gap candidate and its unproved infinite-form prerequisites are
recorded in [`NEXT-SWING-2026-09-06.md`](NEXT-SWING-2026-09-06.md). Numerical
probes of the candidate are exploratory; they are not lower spectral bounds.

**Latest closing swing, 2026-09-06:** all 225 explicit quaternion-lattice
shell counts and their exact Brandt Dirichlet normalization are accepted,
with complete public axiom audits and guarded Lean MCP checks. The new
`PointSampleTransferObstruction` proves that the current `cCoef` point-sample
sequence cannot recover `primeComb 4`, even through a nonlinear map, and that
`Q5 + arch/pole side` cannot converge to the Weil form on an explicit smooth
window. This is a failure of that transfer, not an RH counterexample.
See [`CLOSING-SWING-2026-09-06.md`](CLOSING-SWING-2026-09-06.md) for accepted
receipts, the exact remaining inequality, and the translated-window candidate.
The candidate preserves autocorrelation but currently only reproduces the
existing jump energy; the sharp bound for every window and scale is open.
Use the selected-file, two-worker limits in `AGENTS.md`; historical full-build
commands below are not authorization to run a full build in this recovery.

**Current focus, 2026-09-06:** the user's entropy route joins the Brandt graph
and de Bruijn zero-flow investigations. See
[`ENTROPY-ROUTE-2026-09-06.md`](ENTROPY-ROUTE-2026-09-06.md) for the corrected
stationary weights, the graph relative-entropy checks, and the precise missing
estimate against collisions at positive heat time. Historical counts and
status descriptions below retain their original dates; they are not a fresh
full-project build report.

The Ricci/UV–IR, Ward, scalar-field, double-copy, and Krein follow-up is in
[`TUROK-ENTROPY-BRIDGE-2026-09-06.md`](TUROK-ENTROPY-BRIDGE-2026-09-06.md).
The concrete Brandt entropy module discharges all its static hypotheses.
`BrandtSquaredFlowObstruction.lean` certifies that preserving the Ward mode
does not make the naive squared generator Markov or entropy-dissipative.
Both have selected-build and full public axiom receipts; no RH conclusion
or physical identification follows from these finite results.
`EvolvingBrandtEntropy.lean` now proves entropy dissipation for symmetric
nonnegative multipliers of the actual Brandt rates, with fixed equilibrium
weights. Its nine public declarations have the same selected-build, full
manifest, and independent root MCP checks. This is the verified part of the
Ricci/entropy coupling; the arithmetic comparison remains open.

## How to read this document

Every claim below is tagged. There are exactly two tags and the distinction is not stylistic:

* **[KERNEL]** — a theorem in `RHClose/Gate.lean`. `LEAN_NUM_THREADS=4 lake build --old RHClose`
  prints its `#print axioms` line on every build. If it were false the build would fail. **These are
  the only claims in this document that cannot drift.**
* **[READ]** — read from a file's prose, a ledger entry, a numerical run, or inferred. **Verify before
  relying on it.** Claims of this kind have been wrong in this project at a measurable rate: on
  2026-09-04 alone, six statements sourced this way were retracted — an "it corrects the plan" claim
  about H-283, a circular reading of a numeric table, an extrapolation from `x ≤ 5`, a false absence
  claim about Bochner, an unverifiable gap-ratio attribution, and a rigidity claim built on a
  docstring. **Zero kernel-checked claims were retracted.**

**Known-false prose in this tree**, found by checking against the Lean (there are certainly more):

| file | claims | truth |
|---|---|---|
| `PairGram.lean:44-49` | `danger_height_bounded` shows "the danger set is bounded — hence finite by zero counting — for EVERY center, unconditionally" | The theorem is `(σ'² ≤ ¼) → ((γ'−γ)² ≤ σ'² − σ²) → |γ'−γ| ≤ ½`: four reals and `nlinarith`. No zeta, no window, no Weil form. `hdanger` is an ASSUMED configuration, not derived from any violation. **Nothing connects it to a failure of Weil positivity.** Used nowhere. `Annihilator.lean:10` and `Closed.lean:125` repeat the same false claim. |
| `BandKernel.lean:79-84` | no certified-remainder digamma expansion exists "in Mathlib, in the vendored SpherePacking corpus, or in our own corpora" | `LevyEnergy.lean:213-337` is exactly one (`archKernel_series`, `termK_nonneg`, `summable_termK`), sorry-free, in the namespace the claim says it searched. |
| `StabilityBand.lean:32-34`, `FiniteCertificate.lean:36-40` | Mathlib has no Gershgorin | `Mathlib/LinearAlgebra/Matrix/Gershgorin.lean` exists. |
| `TaperWindow.lean:30-36` | the package's bump use is "entirely through the same opaque `ContDiffBump` API… no concrete alternative construction" | `SpherePacking/ForMathlib/RadialSchwartz/Cutoff.lean:27` is one, from the same `Real.smoothTransition` primitive, ~2 months earlier. |

**Where this prose and the Lean differ, the Lean is right — including this file.**

Modelled on the FLT project's `PROOF-PATH.md`. **Where this prose and the Lean differ, the Lean is
right.** Every theorem named below is printed by `RHClose/Gate.lean` on every build; as of this writing
that is **196 theorems, all on `[propext, Classical.choice, Quot.sound]`, zero `sorryAx`, zero errors**
(`LEAN_NUM_THREADS=4 lake build --old RHClose`). Nothing here is asserted from a docstring: two formal
shown-absence claims in this tree have already been found false (`BandKernel.lean:79` on digamma,
`StabilityBand.lean:32` on Gershgorin), and one in `TaperWindow.lean` on bump constructions. Treat file
headers, including this one, as stale until checked against the kernel.

RH is **not proved**. This document exists to say precisely what is reduced, what is eliminated, and in
what strength — so that no route is re-walked.

---

## 1. What RH has been reduced to  — [KERNEL] throughout

Four equivalent forms, all `↔`, all pure trio. They are **restatements, not reductions in the FLT
sense** — unlike FLT's cascade (exponent 4, exponent 3, regular primes, `p ≥ 17`), none of these
discards cases. That is a real structural weakness of the present route and is stated as such.

* **`RHClose.ArchDominance.rh_iff_archDominatesComb`** — the sharpest form. RH ⟺ for every smooth even
  compactly supported window, `2·Σ_{n≤x} Λ(n)n^{−½}A_g(log n) ≤ 2M₀(g)² + E(g) + k(0)‖g‖²`, where
  `k(0) = ψ(¼) − log π = −5.3721834…`. **No tower, no ladder, no limit, and no quantity that grows** —
  `weilForm_eq_levy_form` shows the `2S_x‖g‖²` of the ground-state form cancels identically, so the
  `√x` that defeated earlier bounds was an artifact of writing the same divergent sum twice.
* **`RHClose.GroundEnergySequence.rh_iff_gseq_nonneg`** — RH ⟺ the antitone sequence
  `groundEnergy(n+2)` stays nonnegative. With `rh_iff_gseq_nonneg_tail` (the first `N` terms are free
  for every `N`), `rh_iff_gseq_frequently_nonneg` (nonnegative infinitely often suffices), and
  **`rh_iff_limit_nonneg`** — RH is the sign of one real number.
* **`RHClose.GraphCasimir.rh_iff_casimir_real` / `rh_iff_casimir_ge_quarter`** — RH in Casimir
  coordinates.
* **`RHClose.Reflection.rh_iff_reflect_fixed`** — RH as a fixed-point statement.

Conditional closes with a single named residual, all pure trio:
`RHClose.riemann_hypothesis_of_step_closure` (residual `TheClose.StepClosure c`, **base discharged
unconditionally** by `TheClose.stability_unconditional_band`), `riemann_hypothesis_of_representation`,
`…_of_weighted_representation`, `…_of_centered_representation`, `riemann_hypothesis_of_atomic_zero_side`
(residual priced at RH strength by its own source), and the door
`KappaNoncollapsing.rh_of_kappaLaw`: **any** lower bound `C·e^{−αx} ≤ groundEnergy x` gives RH.

---

## 2. What is ELIMINATED, and by what  — [KERNEL] where a theorem is named; [READ] where a receipt or ledger entry is cited

Each entry records a theorem, a measured result, or an explicit correction. Apply an
obstruction only under its stated hypotheses; the Hankel rejection below has been retracted.

* **Uniformly bounded spectra — dead by theorem.**
  `BoundedSpectrumObstruction.not_tendstoLocallyUniformly_of_bounded_roots`: monic degree-`N` complex
  polynomials whose roots are all real with `‖r‖ ≤ M` for one `M` cannot converge locally uniformly to
  `Ξ` under **any** rescaling. Two-point comparison at `i/2` and `3M+1`; the scaling cancels. Needs no
  zero of `ζ` and no zero-counting. Corollary `not_hermitian_door_of_bounded_spectrum`.
  **Scope:** the stated uniform root bound must be established for the proposed family.
  Fixed entries or construction from a fixed measure do not establish it.
* **The Hankel bounded-spectrum rejection — retracted (2026-09-06).** `sage/292` computed only
  through `N = 10`; the apparent plateau did not establish an all-dimension bound.
  `HankelGrowth.exists_moment_exponential_lower` now proves `moment n ≥ C·2^(2n)` for one
  `C > 0`, using the existing strict positivity of `Φ` on `[2,3]`.
  `HankelGrowth.hankel_eigenvalues_unbounded` proves that the actual tower has no uniform
  eigenvalue upper bound. The bounded-spectrum obstruction therefore does not apply.
  Symmetry, nesting, and unconditional positive semidefiniteness remain proved; convergence
  of scaled characteristic polynomials to `Ξ` remains unestablished. Raw moment Gram
  characteristic polynomials must also be distinguished from orthogonal polynomials.
* **Comb-discarding bounds — capped strictly below zero, by theorem.**
  `LevyFloor.comb_discarding_cap` / `comb_discarding_cap_neg`: once the vacuum has failed, any bound
  using only `combEnergy ≥ 0` yields at most `−2S_x < 0`. **No sharpening of the archimedean side
  rescues it.** The same argument kills bounding vacuum and comb *separately*, since the full minimiser
  is neither piece's minimiser. Measured basis: `proof.md` 2026-09-01c, P-255d — with the comb removed
  the ground energy crosses zero between `x = 2.2` and `2.3`; with it, never.
* **Critical decay — dead by a factor of 881.** `CombBound.combAbs_le_of_criticalDecay` needs
  `|A_g(t)| ≤ A e^{−|t|/2}`; `A_g(0) = ‖g‖²` **forces** `A ≥ ‖g‖²`, so the ceiling is at least
  `2(log 4 + 4)(1 + log x)` — 11.3 at `x = 1.05` rising to 28.1 — while the entire archimedean budget is
  bounded and falling (6.99 → 5.40). `sage/297`.
* **The Cohn–Elkies LP bound — not importable.** Blocked at
  `PeriodicSpherePacking.lattice : Submodule ℤ E` with `[IsZLattice]`; its Poisson step periodizes onto
  the compact torus `E/Λ`, meaningless for `{log n}`, which is not a subgroup. **No Poisson summation
  in the corpus or Mathlib admits weights.**
* **The level direction alone — dead twice over.** H-283 (`proof.md` 2026-09-02ww, Gross + Serre): every
  level-`p` quadratic witness tends to the Plancherel diagonal, the comb of `ζ(2s)`, which contains no
  zero of `ζ`. Independently: `sage/293` measures the Brandt spectral radius **locked at
  `3.000 = σ₁(2)` for every level from 11 to 383**, so the spectra are uniformly bounded and the
  obstruction above applies.
* **The Hecke-index direction alone — dead.** `sage/293`: radius `= p+1` exactly (3, 4, 6, …, 48),
  unbounded, so the obstruction is cleared — but the matrix stays `15 × 15`, the charpoly stays degree
  15, and a bounded-degree family cannot converge to `Ξ`.
* **The typed Lee–Yang door — unsatisfiable, by theorem.** `TypedDoor.typed_door_unsatisfiable`.
  Corrected doors built in its place (`LeeYangDoor.rh_of_leeYangRepresentationWeighted`, `…Centered`).
* **The `√x` in the ground-state coordinates — an artifact.** See `ArchDominance` above.
* **Squares see `ζ(2s)`, not the linear `+1`.** H-225, H-266, W3, H-283, 210: every quadratic/square
  witness converges to the comb of `ζ(2s)`. This is why the square must not be sought on the prime side.
* **`PairGram.pair_cauchy_schwarz` cannot supply `StepCondition`'s cross bound.** It derives the 2×2
  minor **from** Stability, i.e. from RH — refutation tool, not supplier. Nor can it be weakened: `g·χ`
  is a window at the inner level but `g·(1−χ)` is not, so the cross term is irreducibly between levels.
  Recorded as `RHClose.knife_pair_minor`.

### Shown absences (terms grepped; all five Lean trees and Mathlib)

`Beurling` (one unrelated Hardy-space hit) · `Vaaler` · Beurling–Selberg majorant/minorant ·
`PaleyWiener` · `exponential type` · band-limited · Hilbert-type/large-sieve inequality ·
measure-theoretic `convolution` in the corpus · `Young` · `autocorr` in `SpherePacking`.
Fejér: **Mathlib has none**; the only construction anywhere is quarantined dead code
(`PrimeNumberTheoremAnd/Unused/Fejer_…`, imported by nothing).
**Retracted absence claim:** Bochner/positive-definite functions were reported absent and are not —
`Dim24/Uniqueness/BS81/LP/PSD/` proves **Schoenberg's theorem from scratch** (Fischer inner product,
harmonic decomposition, reproducing kernel, Gram identity), degree fully general.

---

## 3. Exact strength of what has been proved  — [KERNEL]

In the FLT sense: what was obtained, and what was *not*.

* **Bounded-spectrum obstruction.** Proved: no family of real-rooted approximants with a *single*
  uniform root bound converges to `Ξ` under any rescaling. **Not proved:** anything about families whose
  bounds grow, which is the live case. The quoted rate `2πN/log N` is a **heuristic**, not a
  consequence (it assumes the `N` roots track the first `N` zeros); the theorem is qualitative only.
* **Ground-energy lower bounds.** Proved: `neg_kappa_le_groundEnergy` and
  `LevyFloor.groundEnergy_ge_levyFloor` (`4/√x − κ(x)`). **Not proved:** any lower bound that is
  positive. Both are negative and the second's advantage decays (44.5% of the deficit at `x = 2`, 0.01%
  at `x = 10⁴`, `sage/295`). They are the first lower bounds in the tree at all — the tree had only
  upper bounds, which cannot establish RH.
* **`PhiNonneg`.** Proved outright (`PhiPositivity.phiNonneg_holds`), termwise on `u ≥ 0` plus
  `polya_even`. Was a named unproved hypothesis. Makes `hankel_posSemidef` unconditional.
* **Cauchy interlacing.** Proved (`Interlacing.cauchy_interlacing`), absent from Mathlib, a leaf on the
  tree's own Courant–Fischer.
* **The theta bridge.** Proved: `ThetaBridge.theta3_eq_jacobiTheta` — the sphere-packing corpus's `Θ₃`
  **is** Mathlib's `jacobiTheta`, which our Pólya kernel is built on. Transfers eight theorems including
  `jacobiTheta_ne_zero` (**Mathlib has no nonvanishing statement**) and Jacobi's quartic identity.
  **Not proved:** anything connecting the sphere-packing *bound* to our problem.
* **Sign-controlled window.** Proved: `RiemannHypothesis.bochnerWindow_cosTransform_nonneg` —
  `0 ≤ cosTransform bochnerWindow τ` for every `τ`, the transform **itself**, from
  `𝓕(φ ⋆ φ̃) = |𝓕φ|²`. The tree previously proved only that the square is nonnegative, which is trivial.
  **Not proved:** that this window says anything about `weilForm`; `poleMoment`, `archKernel` and the
  prime comb are untouched.
* **Pole beats comb.** Proved: `PoleCombLimit.poleSharp_sub_combSharp_atTop` → `+∞`, with an exponential
  margin, closing a composition `PoleCombDominance` had left. **Only on the sharp/untapered carrier**,
  where the true problem at the same widths has margin `10⁻¹⁷`. The taper is where the difficulty is.
* **The Ihara pencil.** Proved: `RuellePencil.pencil_root_on_circle` — the Ramanujan bound forces the
  pencil's roots onto `|u| = 1/√q`; `circle_iff_re_eq_half` maps that circle to the critical line.
  **A template, not a route:** a finite graph's zeta is rational, hence killed by the obstruction above.

---

## 4. What the measurements say about method  — [READ], single numerical runs, NOT kernel-checked

`sage/297`, reading `sage/255`'s stored minimiser split: at the minimiser the archimedean budget
`pole + arch` stays within `0.036` of `|k(0)| = 5.3722` across `1.05 ≤ x ≤ 5`, while `λ_min` falls from
`1.6` to `10⁻¹³`. **The fight is between `O(1)` numbers with a margin closing from `10⁻²` to `10⁻¹³`.**
No bound of the size we can produce resolves that. **Whatever closes this must be an identity or an
exact cancellation, not an estimate** — consistent with `PairGram.lean`'s own history (every clean
landing a form/square statement, every failure an absolute bound).

Two caveats, both recorded as corrections (`proof.md` 2026-09-04z): the "five-decimal agreement" between
surplus and prime side is the identity rearranged, **not evidence**; and "nothing grows" is an
extrapolation from `x ≤ 5` only.

The corpus contains a worked argument of exactly the required shape:
`ModularForms/FG/Inequalities.lean` proves two linear inequalities with **no estimate anywhere** — the
ratio `F/G` is antitone (via a Wronskian `L₁₀ > 0`, from `serre_D 22 L₁₀` being manifestly a sum of
positive products, through the general `antiSerreDerPos`), and its cusp limit is computed **exactly** as
`18/π²`. Monotonicity plus an exact boundary value pins both signs. **We hold the antitone half**
(`groundEnergy_antitone`, `rh_iff_limit_nonneg`); the exact limit is what is missing. Noting also that
dimension 24 does **not** use this mechanism — it splits `t ≥ 1`/`t ≤ 1` and closes each by truncating
a `q`-series with a rigorous tail bound, and *that* machinery
(`norm_qseries_tail_le_of_coeffBound`, `tsum_powGeomTerm_tail_le`, `intervalLB`) is the general one.

---

## 5. What is open  — [KERNEL] for the named hypotheses; [READ] for any commentary

* **`TheClose.StepClosure c`** — flank positivity plus a cross-term Cauchy–Schwarz at every rung, on an
  unconditionally discharged base. The cross term is irreducibly between two levels.
* **The `ArchDominance` inequality** — §1, the sharpest form.
* **`BandKernel.stability_band_299`'s `hM`** — a 45×45 PSD statement. `hδ` and `hS` reduce to one
  numeral, `archKernel 45 > √2·log 2`, whose every ingredient is already proved and unassembled.
  **Legendre basis (2026-09-04, `RHClose/LegendreBlock.lean` + `sage/299`, [READ] for the numbers,
  [KERNEL] for the reductions):** in the even-Legendre basis the Gram is diagonal, `cond = 177` exactly
  (`= 4J−3`), `λ_min(M − lam·G) = 1.89e−10`, required entry tolerance `4.20e−12` (**11.4 digits**, was
  104.7 in the monomial basis); the existing arb certificate's entry radius `8.2e−20` clears it by
  `5.1e7`. Proved pure trio: `block_of_matrix_family` (any spanning family), `hM_mono_of_block`,
  `inner_legLp` (the change of basis collapses to a rational double sum). One `sorry` remains,
  `legEvenCoeff_orthogonality` — a finite identity in ℚ, verified exactly over all 1,035 pairs
  `i,k < 45`, no analysis in it. What the basis change does **not** remove: the entries of `M` are
  still digamma/spherical-Bessel integrals, and no certified truncation of those exists in any tree.
  **Receipt discrepancy:** `sage/_out/265_lean_hypotheses_certificate.json` holds two runs at
  `(299,45,45)`; `N=64` reports `lam_cert_block = 0`, `all_hypotheses = False`; only `N=160`
  certifies. `BandKernel.lean` cites "the receipt values" without naming the run.
* **`DeBruijnNewman`'s `DeBruijnLargeTime`, `NewmanMonotone`** — named classical, unproved here. **As of 2026-09-05
  they are the ONLY hypotheses on that door:** `RealRootedClosed.rh_of_lambda_nonpos' : NewmanMonotone →
  DeBruijnLargeTime → Λ ≤ 0 → RH` (pure trio) — `PolyaTransform` is `polyaTransform_holds`, and `IsClosed
  RealRootedTimes` is proved (`H_t ≠ 0`; `t_n → t₀ ⇒ H_{t_n} → H_{t₀}` locally uniformly by the majorant and
  dominated convergence; Hurwitz). The flow's construction is free, its dynamics measured; RH ⟸ Λ ≤ 0 with two
  citations, both absent from every corpus.
  **Later the same day — `RHClose/NewmanMonotone.lean` (18/18, trio): Newman's monotonicity is PROVED on the
  approximation class.** `newmanMonotone_approx : t₀ ≤ t → RealRootedApprox (H t₀) → RealRootedApprox (H t)`, by
  Hermite–Poulain on ℂ[X] with real roots, continuity of `f ↦ f + a f'` for locally uniform convergence
  (`TendstoLocallyUniformlyOn.deriv`), the Trotter approximants `∫ (1 + cu²/n)^m e^{t₀u²}Φ cos(zu) du` stepping by
  `f ↦ f − (c/n) f''` and converging to `H_{t₀+c}` (dominated convergence, `(1 + x/n)^n ≤ e^x`), and closure of the class
  under locally uniform limits. Door in flow coordinates: `rh_of_realRootedApprox_H : t₀ ≤ 0 → RealRootedApprox (H t₀) → RH`.
  The classical `NewmanMonotone` (on `RealRootedTimes`) follows from ONE named hypothesis,
  `newmanMonotone_of_approx_of_realRooted : (∀ t ∈ RealRootedTimes, RealRootedApprox (H t)) → NewmanMonotone` — the Hadamard
  direction of the Laguerre–Pólya classification, absent from Mathlib (which now has Jensen's formula and Nevanlinna's first
  main theorem, but no factorisation). Remaining citation on this door: de Bruijn 1950 (`t ≥ ½`), paper unread here.
  **Read 2026-09-05 (`Refs/papers/debruijn1950.md`, `kikimlee2009.md`); NORMALISATION CATCH:** `PolyaKernel.Phi` is Pólya's/KKL's
  `e^{2u}` kernel, so `DeBruijnNewman.H t` is KKL's `Ξ_λ` (`λ = t`), not Rodgers–Tao's `H_t` (`e^{4u}`); `Λ_RT = 4·Λ_ours` and de Bruijn's
  threshold in our `t` is **⅛** (KKL: real zeros for `λ ≥ 1/8`). `DeBruijnLargeTime` (½) is true, not sharp; `Λ ≤ 0` is scale-free.
  `RHClose/DeBruijnStrip.lean` (registered 05bb, in fill) proves Theorem 13 on the strip class — each `cosh(λu/N)` factor is one
  `waveAvg` (the cosh multiplier IS the wave door's operator) — hence `RealRootedApprox (H ⅛)`, `Λ ≤ ⅛`, `DeBruijnLargeTime` with no
  citation, and `rh_of_lambda_nonpos'' : NewmanMonotone → Λ ≤ 0 → RH` with one classical citation left.
  **Measured 2026-09-04 (`sage/300`, `302`; [READ]):** the zeros of the kernel's `H t` on `t ∈ [0, ½]` — fidelity to
  `zetazero` `2e-13`; ten real zeros at every `t`; the forward flow *equalizes* ζ's spacing (min gap `1.769 → 2.316`,
  max gap `6.887 → 6.722`, `r₁: 1.727 → 1.625`); and the zero velocities obey the Calogero–Moser law
  `ẋ_j = Σ_{y ∈ {±x_k}∖{x_j}} 2/(x_j − y)` to `0.01–0.1 %` (mirror term included). So this door's missing half —
  reality on `(0, ½]` — is a no-collision statement for the gradient flow of the log-gas energy on the zeros, and
  `Λ = 0` would follow from RH together with Rodgers–Tao's lower bound; it is not established here.
  The candidate monotone quantity on the zero side is
  that energy along heat time; on the window side it is the ground energy along width (`gseq_antitone`). Whether one
  is a transform of the other is an open identification, nothing built.
* **`Closed.lean`'s three axioms** — `stability_theorem_2026`, `tower_limit_identity_2026`,
  `scaffold_born_tower_transfer`.
  **On `tower_limit_identity_2026`'s type (2026-09-04) [KERNEL]:** `TowerLimitIdentity x` unfolds to
  `∀ g, IsWindow x g → ∃ Q : ℕ → ℝ, (∀ k, 0 ≤ Q k) ∧ Tendsto Q atTop (nhds (weilForm x g))`. Nothing
  constrains `Q`; taking `Q` constant shows this is **equivalent to Stability at `x`**. There is no
  `167`, no prime, no Brandt matrix, no trace formula in the type — the "tower" is docstring only.
  Consequence for the coordinates "level 167 fixed, Hecke index over all primes, with the involution":
  the involution is in the kernel and prime-by-prime (`fricke_involution`, `fricke_commutes`,
  `B167_eichler_relation`; on the pencil `u ↔ 1/(qu)`, which is `s ↔ 1−s` under `u = q^{−s}`), the
  per-prime half is proved (`cuspidal_on_critical_circle`, Ward, σ-localization), but the object
  `Q_k(g)` — a nonnegative number built from `B_q(167)`, `q ≤ p_k`, and the window — **has never been
  defined in Lean.** The one concrete candidate (H-256, FG three-move) was proved false. The next
  unconditional step on this route is a definition, not a theorem: write `Q_k(g)` down. `ScatteringRigidity.scattering_route_pinning_lemma` stands on
  `sorryAx` and is **not** a close.

---

## 6. Retracted

* **A rigidity/finiteness route via `PairGram.danger_height_bounded`.** Claimed on 2026-09-04 as the
  most promising non-circular route: "a failure of Weil positivity manufactures a finite configuration
  in a bounded box." **False.** The theorem is elementary arithmetic on four reals with the danger
  hypothesis ASSUMED; nothing derives it from a violation. The claim came from the lemma's docstring.
  **There is no theorem anywhere in this tree connecting a failure of Weil positivity to a bounded or
  finite set of zeros.**
* **"The level direction being dead corrects the plan"** (`proof.md` 2026-09-04n) — H-283 had it first
  and with a stronger argument. Retracted in 2026-09-04p.
* **A five-decimal agreement between the archimedean surplus and the prime side** — the levy-form
  identity rearranged, definitional, not evidence. Retracted in 2026-09-04z.
* **"Nothing in the problem grows"** — extrapolation from `1.05 ≤ x ≤ 5` only. Demoted in 2026-09-04z.
* **"Bochner / positive-definite functions are absent everywhere"** — `Dim24/Uniqueness/BS81/LP/PSD/`
  proves Schoenberg's theorem from scratch. Retracted in 2026-09-04ae.
* **A "gap ratio ≈ 1 vs ζ's 1.727" finding attributed to H-283** — not in this ledger; `grep 1.727`
  returns only the unrelated thermal constant `γ + log π`. Withdrawn in 2026-09-04q.

---

## 7. The finite-field RH (Stepanov) — [KERNEL] for the theorem; [READ] for every mapping claim

* **[KERNEL]** `riemann_hypothesis_hec` — for any finite field `F` with `q` elements, any `f ∈ F[X]`
  with `deg f = m ≥ 3`, `f` not a square over `F̄`, and `q > 6m`:
  `|q − #{(x,y) ∈ F² : y² = f(x)}| < 5·m·√q`. Printed 2026-09-04 from the built oleans of
  `lean_2/ClassicalRH/RHCurves/` (Lean v4.31.0, Mathlib `fabf563`): `[propext, Classical.choice,
  Quot.sound]`, likewise `hasse_vanishing_card_bound` and `stepanov_polynomial`. Eight files,
  4,017 lines, zero `sorry`, zero `axiom`.
* **[READ]** Provenance: Math Inc's Gauss autoformalization of Iwaniec–Kowalski Ch. 11
  (Bombieri–Stepanov), vendored 2026-06-15 at `14_number_theory/rh_proof/refs/RiemannHypothesisCurves/`,
  copied into `lean_2` 2026-06-27. Read in full in June: `LIBRARY_INVENTORY.md:308–452`.
* **[KERNEL] The mechanism, by name.** Three legs: (1) `exists_nonzero_solution_of_finrank_lt` — more
  unknowns than constraints ⇒ a nonzero auxiliary polynomial `R`; (2) `hasseDerivOp_mul_Xqpow` —
  `D^k(P·X^{jq}) = D^k(P)·X^{jq}` for `k < q`, the char-`p` fact that makes the `X^{jq}` terms free;
  (3) `hasse_vanishing_card_bound` — `R ≠ 0` vanishing to order `ℓ` on `S` ⇒ `|S|·ℓ ≤ deg R`, an
  exact divisor-degree identity. The only estimate in the whole proof is the choice `ℓ = ⌈√q⌉`.
* **[READ] Connection status in this tree: none.** Zero imports from `lean_rh_final` before 2026-09-04.
  The only registered use is `14_number_theory/rh_proof/lean/RHProof/Metaplectic.lean:198,212,302` —
  three declarations of the form `axiom … : True` carrying a 30-row analogy table
  (Stepanov ↔ CCM 2024 ↔ Shor). Those are labels, not uses.
* **[READ] Why it discharges nothing in the tower, three mismatches.** (a) The constant is `5m`, not
  `2`; the sharp bound needs rationality of the curve's zeta function plus the extension-field
  argument — no curve zeta function exists in Mathlib (terms: `HasseWeil`, `hasse_weil`,
  `card_points`, `numPoints`, `zetaFunction`; one false hit, `Combinatorics/Configuration`). (b) It
  bounds one curve's point count — the **trace** of Frobenius, the sum of the fourteen `a_p(f)` — not
  each eigenvalue; per-eigenvalue needs Eichler–Shimura, absent in Mathlib, SpherePacking and FLT
  (FLT has quaternionic `HeckeOperators/{Abstract,Concrete,Local}` and nothing on Jacobians).
  (c) `X₀(167)` has genus 14 (`10_sm_lagrangian/chapter.md:363`) and is **not hyperelliptic**:
  Ogg 1974 (BSMF 102, 449–462) lists exactly nineteen hyperelliptic `X₀(N)`,
  `N ∈ {22,23,26,28,29,30,31,33,35,37,39,40,41,46,47,48,50,59,71}`, largest 71 (verified 2026-09-04
  against numdam and Bruin–Najman arXiv:1406.0655). The "Stepanov on `X₀(p)`" plan of
  `scratch/_global/flt_math_overlap_final.md §XV` was never applicable at 167.
* **[KERNEL] The gate consumes no Ramanujan bound.** The transitive import cone of `RHClose/Gate.lean`
  (315 of our modules) reaches `ClassicalRH.SharpRamanujan167` and `ClassicalRH.DelignePSD167` but
  no gate theorem depends on their content — they would print `Lean.ofReduceBool`; the gate prints
  trio. The sharp `|λ| ≤ 2√2` at `(167, T₂)` exists concretely (`SharpRamanujan167`, rank-one-corrected
  LDLᵀ, `native_decide` — computation-grade).
* **Shown absences (2026-09-04; SpherePacking tree + its blueprint + `index/SPHEREPACKING-INDEX.tsv`,
  Mathlib v4.28, FLT).** The **valence formula** `Σ ord_p f = k/12` — terms `valence`, `k / 12`,
  `orderAt`, `order_at`, `zeroOrder`: nothing (Mathlib hits are all "equivalence"). **Hecke operators**
  on modular forms — Mathlib: zero (its one `Hecke` file, `ModularForms/Bounds.lean`, is Hecke's
  *coefficient bound* `O(n^{k/2})`, not an operator); SpherePacking: zero; FLT: quaternionic only.
  **Eichler–Shimura**, **Hasse–Weil**: zero everywhere.
* **[READ] What transfers is the shape, and the record already said where it stops.** Leg (1) exists on
  the modular side in SpherePacking (`finiteDimensional_modularForm_SL2Z`, `dim_weight_two`,
  `weight_six_one_dimensional`, `finiteDimensional_modularForm_level_one`). Leg (3) is the valence
  formula — absent. Leg (2) has no archimedean analogue; `LIBRARY_INVENTORY.md:333`, June 2026,
  verbatim: *"this is the characteristic-p magic that makes Stepanov work — it has NO analog over
  ℝ/ℂ."* That is the sentence to hold: Stepanov is the template for what a tower would have to
  supply — an operator commuting with the derivative the way Frobenius does — and no such operator
  has been written down in this tree. This matches §4: the close must be an identity, not an
  estimate, and Stepanov is an identity plus one dimension count.
* **Port — [KERNEL], 2026-09-04:** `RHClose/Curves/` — the eight files verbatim (imports rewritten,
  provenance header), built at v4.28 in dependency order, single lane, 2026-09-04 21:43–21:56. Seven
  files needed no change; `StepanovSystem.lean:708` needed `congr 2 → try congr 2` (the preceding
  `simp only` closes the goal at v4.28 — recorded in that file's header). Every Mathlib name the files
  use exists in v4.28. `riemann_hypothesis_hec` prints `[propext, Classical.choice, Quot.sound]` in
  this project's pin; the five legs are printed in `Gate.lean`. Root namespace, as in the source;
  no name collides with any declaration in the five trees (checked per name).

---

## 8. The photon line, completed — [KERNEL] for the cited theorems; classical identities checked 2026-09-04; [READ] for the reading

#### The question

The crystal at level 167 has one direction that is the same at every level and every Hecke index: the photon —
the all-ones eigenvector of every Brandt matrix, eigenvalue `q + 1` at index `q` (Ward: `row_sum_eigenvector`,
kernel), the direction whose `L`-function is `Σ σ₁(n) n^{−s} = ζ(s)ζ(s−1)` (`SigmaLocalization`, kernel, zero sorry).
H-283 placed the zeros of ζ in this channel and nowhere else in the crystal. The record's object of 2026-09-03n
asked whether the temperature mixture of a Lee–Yang partition function keeps its zeros on the line. This section
completes the photon line by hand and answers that question on it.

#### The completed photon line, exactly

The temperature mixture of the photon line is the Mellin transform of the weight-2 Eisenstein series:

    (2π)^{−s} Γ(s) ζ(s) ζ(s−1) = −(1/24) ∫₀^∞ (E₂(iy) − 1) y^{s−1} dy,        E₂(iy) − 1 = −24 Σ_{n≥1} σ₁(n) e^{−2πny}.

Four exact identities describe the integrand. Each was checked numerically on 2026-09-04 (mpmath, 30 digits):

1. **Mean energy of a free boson gas.**
   `Σ_n σ₁(n) e^{−2πny} = Σ_n n·e^{−2πny}/(1 − e^{−2πny})` — one bosonic oscillator at every integer frequency `n`,
   at inverse temperature `2πy`; the right-hand side is its mean energy `Σ_n n·⟨N_n⟩`. Checked exact (30 digits at
   `y = 0.3`). The Mellin transform of this positive function is `(2π)^{−s}Γ(s)ζ(s)ζ(s−1)` (the Bose integral,
   checked to quadrature accuracy at `s = 3` and `s = 2.5 + 4i`).

2. **The 24.** `E₂ = D log Δ` with `Δ = η²⁴`, i.e. on the imaginary axis `E₂(iy) = −(1/2π)(d/dy) log Δ(iy)`
   (checked to `2e−12` at `y = 0.7`). The `24` in `E₂ = 1 − 24Σσ₁(n)qⁿ` is the exponent of `η`: the photon line
   is the temperature-log-derivative of the partition function `1/Δ` of 24 free bosonic modes. This is the
   framework's `24 = dim Leech = tower entropy Σ N₋` (Ch11) appearing in the photon channel as a classical
   identity, not as a count.

3. **Where θ's Lee–Yang structure enters.** `η³ = θ₁'(0|τ)/2π` (Jacobi; checked at `τ = i`, mpmath's `z`
   convention drops the `π`), so `Δ = (θ₁'(0|τ)/2π)⁸` and

       E₂ = 8·D log θ₁'(0|τ).

   `θ₁(w|τ)` is Lee–Yang in the fugacity `w`: its zeros are exactly the lattice `m + nτ`, on the lines `Re w ∈ ℤ`
   for imaginary `τ` (the `½`-shifted version is `RHClose/ThetaZerosLattice`, kernel). The photon line uses the
   **slope of θ₁ at one of its zeros, the origin**, and nothing else about the zero set.

4. **The positivity.** `E₂(iy) − 1 < 0` for all `y > 0`, i.e. the integrand `24·⟨E⟩(y)` is strictly positive and
   zero-free.

#### The answer to 2026-09-03n on the photon line

The question "does the τ-mixture keep the Lee–Yang line?" presupposes an input with zeros to keep. On the photon
line the input is `⟨E⟩(y) > 0`: a positive, zero-free function. The free gas `1/Δ` has poles and no zeros; Lee–Yang's
theorem does not directly supply a zero-preservation argument for this input. The nontrivial zeros of
`ζ(s)ζ(s−1)` would lie on `Re s = ½` and `Re s = 3/2` **if RH holds**; their location is not proved by the
positivity of the input. The Mellin integral initially converges for `Re s > 2`; discussion of its zeros
outside that domain requires meromorphic continuation. This returns to a transform zero-location problem,
as in Pólya's formulation of RH (a positive kernel `Φ` whose transform is
`Ξ`; in the kernel as `PolyaKernel`, `PolyaTransform`, `phiNonneg_holds`), reached here from the crystal's own time
axis, with the theta function's Lee–Yang structure entering only through the derivative at its origin zero.

So the θ-mixture swing, taken to the end on paper, returns to the `Φ/Ξ` statement with no new input. **This is a
negative with its reason**, recorded as such: on the photon line there is no zero-preservation to prove; RH there
reads, exactly, *the Mellin transform of the free-boson mean energy vanishes only at `Re s ∈ {½, 3/2}`.*

#### What it fixes in the framework's dictionary (identification-grade, every piece exact)

| framework | classical object | status |
|---|---|---|
| photon = Ward = time | the all-ones eigenvector; eigenvalue `q + 1`; `L`-series `ζ(s)ζ(s−1)` | kernel |
| the photon's temperature mixture | `(2π)^{−s}Γ(s)ζ(s)ζ(s−1) = Mellin(⟨E⟩_{free bosons})` | classical, checked |
| `24 = dim Leech` | `E₂ = D log η²⁴`; the photon line is the log-derivative of the 24-mode partition function | classical, checked |
| the golden fold / Wick rotation | `y ↦ 1/y` on the imaginary axis; `E₂`'s quasi-modular anomaly `−(12/πy)`-type term under it | classical; the anomaly is the pole `2M₀²` of the Weil form, not yet written in these coordinates |
| Krein / ghost direction | the photon's Frobenius `diag(1, p)/√p`, non-unitary by `√p` at every prime, determinant 1 | identity |
| RH | the zeros of `Mellin(⟨E⟩)` lie on `Re s ∈ {½, 3/2}`; equivalently the photon's `√p` defects average to the line globally | open |

#### Forward connection

Two things follow for the drive. First, the Lee–Yang door (`LeeYangDoor`, `PrimonFerromagnet`) cannot be entered
from the photon line by a mixture — there is nothing to mix; whatever enters it must be built from the cusp lines
(where Lee–Yang is genuine and Ramanujan is proved) *and* the archimedean place together, which is the plan's
statement in sharper form. Second, the one row of the table still unwritten is the golden-fold row: `E₂` is
quasi-modular, its anomaly under `τ ↦ −1/τ` is the term that becomes the pole of the Weil form; writing that anomaly
in the window coordinates (`2M₀(g)²`) is a finite classical computation and is the next exact step on this line.

---

## 9. The operator — [KERNEL]

Tom, 2026-09-04/05: `U(t) = e^{−iB₂t}`, "I just gave you the operator." Two files put it in the kernel.

**`RHClose/HeckeLOperator.lean` — the tower form (complete, 13/13, pure trio, 2026-09-05).** For any
`HeckeTower H N` — `T : ℕ → Matrix (Fin H) (Fin H) ℤ` with `T 1 = 1`, commutation, Hecke multiplicativity on coprime
indices, the Ihara recursion `T_{p^{k+2}} = T_p T_{p^{k+1}} − p T_{p^k}` at good primes, nonnegative entries, and Ward at
good primes `T_p 𝟙 = (p+1)𝟙` — and prime `N`:

* `ward_all : T_n 𝟙 = σ₁(n)·𝟙` for `(n, N) = 1` (the Ward identity at every index).
* `localSeries_mul_pencil : (Σ_k T_{p^k} X^k)·(1 − T_p X + p X²) = 1` in `PowerSeries (Matrix …)` — the local Euler
  factor as a finite algebraic identity.
* `heckeL S s := Σ_{(n,N)=1} n^{−s} • T_n` (entries in `ℂ`), entrywise summable on `Re s > 2` (`heckeL_summable`).
* **`heckeL_photon_zeta : heckeL S s *ᵥ 𝟙 = (1 − N^{−s})(1 − N^{1−s}) · ζ(s)ζ(s−1) • 𝟙`** on `Re s > 2` — the
  operator's photon eigenvalue is the Eisenstein `L`-function; ζ's zeros are its singular points on the photon line.
  Proved through Mathlib's trivial Dirichlet character mod `N` (`DirichletCharacter.LFunctionTrivChar_eq_mul_riemannZeta`)
  and `SigmaLocalization`.
* `trace_partial`: the trace identity — the photon's `L`-function is the trace series minus the cusp lines'.
* At 167, on the tree's literals by kernel `decide`: Ward at `2, 3, 5, 7, 11, 13`; the recursion at `(2,0), (3,0)`;
  nonnegativity. **No inhabitant `HeckeTower 15 167` is constructed** — `T_n` for all `n` is not a Lean object in any
  corpus — so the 167 statements are finite checks and the theorems are unconditional for any tower.

What it does not decide: where those zeros are. It is the exact statement of where ζ lives in the framework's operator.

**`RHClose/BrandtUnitary.lean` — the operator itself (complete, 19/19, 2026-09-05; 11 of 12 printed theorems pure
trio, `frequency_gap` computation-grade via `SharpRamanujan167`'s `native_decide` certificate).**
`S := S2_167` cast to `ℂ`, `U t := exp(−(it)•S)`, `heat τ := exp(−τ•S2_167)`. Stated: group law; unitarity from the
Eichler relation (`(U t)ᴴ = U(−t)`, `U t ∈ unitaryGroup`); the generator `d/dt U = (−iS)U`; eigenvectors evolve by
phases of modulus one; the photon phase `U t ψ₁₆₇ = e^{−3it} ψ₁₆₇` ("Ward identity is time"); the frequency gap
`3 − |λ| ≥ 3 − 2√2 = (√2−1)²` from the sharp Ramanujan bound (`gap_pos` proved); Fricke commutes with the flow;
similarity to `e^{−iB₂t}`; heat-kernel positivity `Tr exp(−τS₂) > 0`. All proved; `hasDerivAt_U` holds with the stated
order `(−iS)·U t`; the eigenvector-through-the-exponential lemma is a `HasSum.unique` argument on the exp series.

**`RHClose/PhotonLine.lean` — the photon line (complete, 10/10, 2026-09-05; 8 theorems pure trio, the two `p = 2`
cusp statements computation-grade via `SharpRamanujan167`).** `photonCompleted s := Λ(s)·Λ(s−1)`;
`photonCompleted_two_sub` (Fricke symmetry about `Re s = 1`); **`photon_zeros_iff_rh : RiemannHypothesis ↔
∀ s, 0 < Re s → Re s < 2 → s ≠ 1 → photonCompleted s = 0 → |Re s − 1| = ½`** — RH is exactly the statement that the
photon's zeros sit half a unit off the line the cusp forms' zeros sit on; locally at `p = 2` the photon's pencil
`(1−u)(1−2u)` has roots at `Re s = 0, 1` (the weights of `H⁰ ⊕ H²`, Frobenius `diag(1,2)/√2` of determinant one) while
every cusp pencil's roots sit at `Re s = ½`. Weight reading: the photon is `H⁰ ⊕ H²` with centres `½, 3/2`, the cusp
lines `H¹` with centre `1`; RH = every factor on its own centre. **An equivalence; nothing here decides it.**

**`RHClose/FrobeniusTrace.lean` — the operator exponentiates the trace of Frobenius (complete, 12/12, 2026-09-05; all eleven
printed theorems pure trio, own print).** The Frobenius companion `F_p = [[T_p, −p],[1, 0]]` as a `2×2` block over the Hecke ring;
`frobTrace S p k := aeval (T_p) (dickson 1 p k)` — Mathlib's first-kind Dickson polynomial, i.e. `α^k + ᾱ^k`; the tower itself is
the second kind, `T_{p^k} = dickson 2 p k (T_p)`. `frobenius_sq : F² = T_p F − p`; `trace_frobenius_pow : Tr(F_p^k) = frobTrace k`;
`frobSeries_mul_pencil : (Σ_{k≥1} Tr(F_p^k) X^k)(1 − T_pX + pX²) = T_pX − 2pX²` (Newton; no tower law used);
`pencil_mul_localSeries` (two-sided inverse); `frobSeries_eq : Σ Tr(F_p^k)X^k = (T_pX − 2pX²)·Σ T_{p^k}X^k` — Tom's sentence as a
kernel identity, the logarithmic derivative of the local Euler factor without logs; `frobTrace_photon : Tr(F_p^k)𝟙 = (1 + p^k)𝟙`
(the photon Frobenius `diag(1,p)`: `1` is ζ(s)'s prime side, `p^k` is ζ(s−1)'s); `photon_frobenius_charpoly : (X−1)(X−p)`;
`frob2_167` by `decide`. Reading [READ]: this is the prime side of the explicit formula in tower coordinates,
`Σ_p Σ_k Tr(F_p^k)·log p·g(k log p)`; it says nothing about zeros.

**`RHClose/WaveDoor.lean` — the translation flow (complete, 9/9, 2026-09-05; eight printed theorems pure trio, own print).**
From de Bruijn 1950 (read whole; `Refs/papers/debruijn1950.md`): `waveAvg a f z = f(z + ia) + f(z − ia)`, i.e. `ξ(s−a) + ξ(s+a) =
2cosh(a∂)ξ`. `rh_of_waveAvg_realRooted_all : (∀ a > 0, waveAvg a Xi_line real-rooted) → RH` (Hurwitz, no Hadamard). de Bruijn's
Theorem 3 (disc-free, `λ ≥ Δ`) on real polynomials via the conjugate-pair identity `|z+iλ−r|²|z+iλ−r̄|² − |z−iλ−r|²|z−iλ−r̄|² =
8yλ((x−a)² + y² + λ² − b²)`; the strip class `StripApprox Δ`; `deBruijn_seven_four_of_stripApprox : StripApprox ½ Xi_line → ξ(s−½)+ξ(s+½)
real-rooted` — de Bruijn's (7.4), unconditional modulo Hadamard for order `< 2` (the SAME missing object as for classical
`NewmanMonotone` and `DeBruijnLargeTime`, see `Refs/papers/debruijn1950.md` §6 and `kikimlee2009.md`). RH and (7.4) are the `a = 0`
and `a = ½` endpoints of one explicit family; Theorem 13 exchanges `a² ↔ 2t` with the heat flow. Open: every `a ∈ (0, ½)`.

**`RHClose/StripApproxAlgebra.lean` + `RHClose/XiStripApprox.lean` — de Bruijn's Theorem 6 for `ξ` and his (7.4), UNCONDITIONAL
(complete, 10/10 and 13/13, 2026-09-05; all printed theorems pure trio, own print).** The Hadamard product of `ξ` was already in the
kernel (`RiemannHypothesis/Hadamard.lean`, `xi_eq_exp_mul_xiProduct`, trio). Assembled on it: `stripApprox_half_Xi_line : StripApprox
(1/2) Xi_line` — `Xi_line` is a locally uniform limit of REAL polynomials with all roots in `|Im| ≤ ½`; hence
**`deBruijn_seven_four : ∀ z, waveAvg (1/2) Xi_line z = 0 → z.im = 0`: `ξ(s − ½) + ξ(s + ½)` has all its zeros on `Re s = ½`, with no
hypothesis.** By `WaveDoor.waveAvg_realRooted_of_stripApprox` the same holds for every `a ≥ ½`. RH is the statement for every `a > 0`
(`rh_of_waveAvg_realRooted_all`). de Bruijn (1950, p.221): a proof of (7.4) "which does not use the known fact that `ζ(s) ≠ 0` for
`Re s > 1` … might open the way to the Riemann hypothesis" — ours uses it (the trivial strip is the input to the class).

**[READ, 2026-09-05] The physics heights (Ch11 receipts 103/104/108) and the missing geometric side.** Gross–Zagier at 167 is Weil's
finite-field mechanism one degree down: Hecke traces at primes ↔ a positive-definite height pairing on `J₀(167)` (Faltings–Hriljac), giving
`L′(f,1) ≥ 0` for the cusp lines. It does not reach ζ, which lives in the photon line `H⁰ ⊕ H²` where heights vanish (Manin–Drinfeld). It
does fix the shape of the object `Q_k(g)` the record asks for: a height-like Gram over the tower's Frobenius traces, positive by
construction, unbounded (passes the obstruction), matched against `Assembly`'s explicit formula for the photon line. See `proof.md` 05x.

**`RHClose/DeBruijnStrip.lean` — de Bruijn's Theorem 13 on the strip class (complete, 15/15, 2026-09-05; ten printed theorems pure trio).**
`deBruijn_strip : StripApprox Δ (H t₀) → 0 < λ ≤ Δ → StripApprox √(Δ² − λ²) (H (t₀ + λ²/2))`, by `N²` applications of the wave door's
operator (`waveAvg_Hcosh`: the `cosh(λu/N)` multiplier IS `waveAvg (λ/N)`) and the Trotter limit `cosh^{N²} → e^{λ²u²/2}`. With
`stripApprox_half_H_zero` (from `XiStripApprox`): **`realRootedApprox_H_eighth`, `lambda_le_eighth : Λ ≤ ⅛`, `deBruijnLargeTime_holds` — de Bruijn
1950 for ζ with no citation** (⅛ is ½ in Rodgers–Tao's normalisation). **The door: `rh_of_lambda_nonpos'' : NewmanMonotone → Λ ≤ 0 → RH`**, one
classical citation left — Newman 1976 on `RealRootedTimes`, equivalently the Hadamard direction for `H t` at general `t`.

**`RHClose/LambdaClass.lean` — the constant on the class; the first citation-free door (8/10, 2026-09-05).** `ApproxTimes := {t |
RealRootedApprox (H t)}`, `Lambda' := sInf ApproxTimes`. **`rh_of_lambda'_nonpos : Λ' ≤ 0 → RH`, pure trio, every input a kernel theorem**;
`lambda'_le_eighth`. Open in the file: `realRootedApprox_Xi_line_of_rh` (Hadamard at `Δ = 0` for ξ — the `XiStripApprox` assembly parametrised by
the strip would close it) and `lambda_le_lambda'` (needs Newman's `Λ > −∞`; Mathlib's `sInf` junk value at unbounded sets). RH-content:
unchanged — `Λ' ≤ 0` is RH. What changed: the reduction now has no external theorem in it.

**2026-09-05, end of night — `RH ↔ Λ' ≤ 0`, pure trio, no citation** (`LambdaClass.rh_iff_lambda'_nonpos`; `XiStripApprox.
stripApprox_Xi_line_of_bound` parametrises the ξ assembly by the strip, `realRootedApprox_Xi_line_of_rh` is its `Δ = 0` instance). `Λ' :=
sInf {t | RealRootedApprox (H t)}`, `Λ' ≤ ⅛` proved. The de Bruijn–Newman reduction is now entirely inside the kernel: Pólya's transform, the
flow's closedness, Newman on the class, de Bruijn on the class, Hadamard for ξ, Hurwitz. What is not: `Λ' ≤ 0` itself, which is RH.

**`RHClose/DeBruijnGeneral.lean` — de Bruijn's Theorem 13 for every super-Gaussian kernel (complete, 11/11, 2026-09-05; nine prints trio).**
`deBruijn_thm13`: for `K` continuous with `|K| ≤ C e^{−|u|^b}`, `b > 2`, the heat multiplier `e^{(lam²/2)u²}` moves the transform from the strip
class `Δ` to `√(Δ² − lam²)`. `Φ` is in the class (`phi_superGaussian`) and `H t = transform (heat t Φ)`. Kernel-agnostic base for Theorem 28
(products of kernels) and for Lee–Yang site measures. **`RHClose/PhaseDoor.lean`** (9/9): Theorems 3/4/5 with unit phases, `i sinh`, `cosh − c`.

**`RHClose/CanonicalForm.lean` — the class algebra from the five paper notes (complete, 21/21, 2026-09-06; 21 prints trio).**
`e^{−Bz²} ∈ StripApprox 0` for `B ≥ 0` (approximants `(1 − Bz²/m)^m`); `cos`, `sin ∈ RealRootedApprox` by the binomial approximants
`½[(1 + iz/m)^m ± (1 − iz/m)^m]`, real-rooted by `|1 + iz/m|² − |1 − iz/m|² = −4 Im z/m` (Mathlib's Euler product is pointwise only, unusable);
the partial products of the genus-1 canonical form `e^{−Bz²}∏(1 − z²/y_k²)` are in the class and so is any locally uniform limit of them
(Lieb–Sokal Lemma 3.4 = Newman–Wu Prop. 13, "⇐" half; the "⇒" half is Hadamard on the class, not attempted); Rodgers–Tao (14)–(15) in our
normalisation, `H t' z = ∫ G_{t−t'}(y) H t (z + y) dy` for `t' < t` — the flow backward in `t` is a real Gaussian convolution. Nothing here
touches `Δ`; it is the algebra a representation would flow through. Newman's `Λ > −∞` is the "⇒" half of Newman–Wu's Theorem 10 (the class
with `Λ_DN = −∞` is two-point or `φ⁴`-type, decaying no faster than `e^{−ct⁴}`, while `Φ` decays like `e^{−πe^{2|u|}}`) — one brick with the
canonical form's "⇒", not built. Next on the notes' own list: Newman's monotonicity for every super-Gaussian `K` (`RHClose/NewmanGeneral.lean`,
skeleton written 2026-09-06).

**`RHClose/NewmanGeneral.lean` — Newman's monotonicity for every super-Gaussian kernel (complete, 15/15, 2026-09-06; 15 prints trio).**
`newmanMonotone_approx_general`: for `K` continuous with `|K| ≤ Ce^{−|u|^b}`, `b > 2`, and `c₀ ≤ c`, `transform (heat c₀ K) ∈ RealRootedApprox ⇒
transform (heat c K) ∈ RealRootedApprox` — `NewmanMonotone.lean`'s Trotter argument with `Φ ↦ K` (one majorant lemma `superGaussian_majorant_pow_integrable`
replaces the model's three). The general de Bruijn–Newman constant on the class, `LambdaDN K`, is upward-closed and bounded by Theorem 13 from any strip
(`mem_approxTimesK_of_strip`, `lambdaDN_le_of_strip` with `BddBelow`); at `Φ` it is `Λ'` exactly, so **`RH ↔ LambdaDN Φ ≤ 0`** with no citation. With
`deBruijn_thm13` this is Newman–Wu 2020's general-measure framework (their §3, eq. (26)) for densities, in the kernel. Nothing about `Δ`; RH content
unchanged. Next on the notes' list: Newman–Wu Theorem 16 (weak convergence of laws ⇒ locally uniform transforms) and Proposition 18.


**2026-09-06 — Hankel correction and budget algebra (Codex/Astra with three bounded agent tasks).**
`HankelGrowth` proves a fixed exponential lower bound for the actual Pólya moments and unbounded
Hankel eigenvalues. The old uniform-spectrum rejection and the raw-Gram/orthogonal-polynomial
identification are corrected above and in the two source headers. This is a correction to an
obstruction, not a convergence proof. `LeeYangDoor.typed_door_unsatisfiable` now names the existing
completed proof in `TypedDoorUnsatisfiable`, removing the stale duplicate `sorry` without an import cycle.

`DeBruijnBudget.budgetPolynomial_admissible` proves the finite-product algebra needed by Theorem 27:
positive value at 1, negative real zeros, and inheritance of the infinite logarithmic-derivative
budget. Theorems 26/27 themselves remain targets. The actual source (de Bruijn 1950, printed
pp. 219–220) uses a degree-uniform starting strip, the reduction `f' - 2λXf`, and strong universal
factors. `PhaseDoor` now supplies corresponding strip operators; the initial strip and transform
assembly remain substantive work. The finite-product polynomial reduction is now proved by
the explicit positive quotient described below; no arrowhead-matrix construction is required.

For `LambdaClass.lambda_le_lambda'`, finiteness is sufficient but not the only route. A bridge
from real-rooted negative-time `H_t` to `RealRootedApprox (H_t)` would also settle the problematic
unbounded-infimum branch. `CanonicalForm` proves the product-to-approximation direction;
`NewmanGeneral` propagates existing class membership forward. A Hadamard bridge for `H_t` is
still needed for this alternative; no Lambda theorem was changed in this pass.

**2026-09-06 — de Bruijn's polynomial reduction for normalized finite products.**
`BudgetRootReality` proves that `P' - 2λXP` has only real zeros whenever P does and `λ > 0`.
`BudgetPositiveRoot` proves that the budget puts its unique nonnegative root a in `[0,1]`.
For `P = ∏_(ν∈s)(1+cνX)`, `BudgetReduction` defines
`g = 2λP + Σ_(ν∈s) [cν²/(1+cνa)] P_(s.erase ν)` and proves
`(X-a)g = 2λXP-P'`, `natDegree g = natDegree P`, positive values on `[0,∞)`, negative real
zeros, and `g'/g ≤ P'/P` throughout `[0,∞)`. In particular, g inherits the budget at 1.
The proof includes the empty product, repeated factors, and the endpoint `a=1`.
This is the sign-adjusted polynomial step in de Bruijn 1950, printed p.220, obtained from
a positive sum rather than a separate interlacing theorem.

Theorem 26 still needs the normalization/factorization bridge for general f, a degree-uniform
initial strip, and integration/approximation-class assembly. Theorem 27 additionally needs
the locally uniform transform limit. Both original transform targets still contain `sorry`;
the RH endpoint and the Lambda comparison are also unresolved. The requested selected axiom
audit is saved in `scripts/_land/September06AxiomAudit.out`.

All 16 public theorems in the three new reduction modules passed direct Lean axiom prints:
only `propext`, `Classical.choice`, and `Quot.sound`. Together with the preceding nine
additions/reconnected names, 25/25 checked results have no `sorryAx` dependency. The selected
module build passed. Receipts: `scripts/_land/September06ReductionAxioms.out` and
`September06Reduction.build.out`. MCP diagnostics accepted the source, but its final axiom
wrappers were inconclusive/stale; the direct Lean output is the axiom evidence.

## 2026-09-06 — general budget reduction, transform limits, and an RH-path audit

**RH remains unproved.** This pass separates the classical budget theorem from
the still-missing representation of the actual Pólya kernel. The two original
transform declarations and the Lambda comparison retain their original statements.

`BudgetNormalization.exists_positive_normalization` represents every polynomial
in Theorem 26's exact class as a positive scalar times a finite positive-factor
product, counting repeated roots and permitting constants. Its
`exists_budget_reduction_general` transports the existing degree-preserving
reduction to that full class without increasing the logarithmic derivative budget.

`BudgetKernel` establishes cubic exponential decay for the actual polynomial
budget kernel, absolute full-line integrability, the factor of two relating its
full-line transform to the existing half-line transform, entire dependence on z,
and positivity at z=0. These results require no zero-strip assumption.

`BudgetProductLimit` proves product positivity, common exponential domination,
and pointwise/compact-uniform convergence. `BudgetTransformLimit` proves the
weighted envelope integrable, passes the finite transforms to the infinite one
locally uniformly, and proves the limiting transform entire and nonzero.
**`deBruijn_budget_prod_of_poly` completes Theorem 27 conditional on Theorem 26**:
the finite real-zero theorem is an explicit hypothesis, not an invocation of its
`sorry`. The original infinite-product declaration remains in the base file;
moving the downstream proof into it directly would create an import cycle.

`BudgetDifferential` proves the derivative supplied by the general polynomial
factorization and the exact full-line integration-by-parts identity. The latter
still has three explicit integrability hypotheses. `BudgetProfile` proves
necessary normalized profile bounds, for x >= 1:

    exp(-lambda*(x^2-1)) <= normalized_profile(x)
      <= exp(-lambda*(x-1)^2).

**Remaining classical analysis:** the initial strip is uniform over coefficients
at fixed lambda and degree (or a finite degree bound), not over arbitrary degrees.
The source omits its proof; the precise Gamma/Bessel asymptotic target and the
separate approximation-class gap are recorded in `BUDGET-INITIAL-STRIP.md`.
The strip contraction and its integral/operator assembly remain unfinished.

**Test the RH connection before assuming it.** `PhiAsymptoticObstruction` gives
matching upper/lower exponential envelopes for the actual Phi. After multiplication
by exp(4*pi*cosh(u)^2), its growth is between positive multiples of exp(9u/2).
Five positive cosh factors grow too quickly. The final obstruction concerns exact
positive summable product representations at lambda=4*pi only; parameter forcing,
other lambda values, and the broader varying-parameter closure argument are not
claimed Lean-proved. The latter is explicitly marked as an unverified mathematical
derivation in `BUDGET-RH-ATTACK-AUDIT.md`. Spatial/frequency rescalings, mixtures,
signed coefficients, and other factor classes are outside that argument's scope.

**Verification:** selected module builds and the public-declaration axiom audit are
recorded under `RHClose/verification/September06BudgetProgress.*`. The new Gate
entries are wired for a future explicitly requested full Gate run. No full Gate
run was performed in this pass. Research and mathematical review stayed with the
driver; after the user's cost clarification, the proof-fix/check lane uses an
explicit GPT-5.6-Luna subagent rather than inheriting the driver's model.

**Completed check receipt:** all seven selected modules pass. The audit covers
exactly 48 public declarations (45 theorems and 3 definitions), each with only
`propext`, `Classical.choice`, and `Quot.sound`; no `sorryAx`. MCP independently
verified the final Phi obstruction. MCP's check of the conditional transform
theorem was inconclusive (missing axiom output); its direct Lean manifest check
passed. MCP also independently verified `HeckeLOperator.heckeL_photon_zeta` with
the standard trio and no warnings. Wider reuse candidates and their precise gaps
are recorded in `CORPUS-REUSE-2026-09-06.md`.

**A separate spectrum test:** `NonnegativeSpectrumObstruction.lean` proves that
scalar multiples of monic polynomials with nonnegative real roots cannot
converge pointwise to a function nonzero at zero that decays along the negative
real axis. It needs no bounded-spectrum assumption. All three public theorems
pass the selected build and standard-trio audit; receipts are
`verification/September06NonnegativeSpectrum.*`. MCP verification was
inconclusive, with direct Lean as the successful fallback. The specialization to
the actual Hankel tower and Xi is now complete; see
`HANKEL-CONVERGENCE-AUDIT-2026-09-06.md`.

**Xi data for that test:** `XiFourierDecay.lean` proves the exact Fourier identity
`Xi_line(t) = 2 * Fourier(Phi)(-t/(2*pi))`, decay along the negative real axis,
and `Xi_line 0 != 0`. All three pass the selected build and standard-trio audit
in `verification/September06XiFourierDecay.*`; MCP separately verifies the decay
theorem with no warnings. The final Hankel application uses
these checked facts and the generic obstruction.

**Raw Hankel candidate ruled out:**
`HankelConvergenceObstruction.no_hankel_convergence` proves that no complex scalar
sequence can make the raw characteristic polynomials converge locally uniformly
to `Xi_line`. Its only parameter is `c : Nat -> Complex`; positivity, real decay,
and nonvanishing at zero have all been discharged. The selected module build and
both public-declaration axiom checks pass. The driver independently called MCP
`lean_verify` on the main theorem: standard trio, no warnings, `isError: false`.
Receipts: `verification/September06HankelConvergence.*`.

The old conditional theorem `HankelTower.rh_of_hankel_converges` remains valid,
but its raw convergence premise cannot be inhabited. This argument uses the
nonnegative spectrum and works without an eigenvalue bound; the earlier
bounded-spectrum claim remains retracted. Shifted or symmetrized constructions
are not excluded by this stated specialization. RH remains unproved.

The driver independently matched all 56 public declarations in this pass's four
verification manifests to complete standard-trio outputs, with no missing,
unexpected, or nonstandard entries; see `verification/September06CombinedAudit.json`.
The corresponding Gate imports/prints are wired. Only selected builds were run,
not a full Gate build.

## 2026-09-13 — Lean dependency map and the current narrow frontier

**RH remains unproved.**  `DependencyMap.lean` now supplies environment-driven
forward dependency graphs and reverse type-user searches.  The reproducible
queries in `verification/September13RHReverseTypeMap.lean` cover the Lee–Yang,
spectral, StepClosure, Mertens, ground-energy, Newman/de Bruijn, direct golden
lift, Banach/Ricci, and complete golden-horizon doors.  They find no hidden
typed supplier for any terminal interface.

The strongest connected route remains the complete-wave golden-horizon route:

    finite horizon orientation energy
        >= (1/8) * coherent all-tooth trace square
          |                         |
          | missing realization     | missing realization
          v                         v
    full Polya energy           Polya variance
                 \              /
                    SharpGap
                       |
                       v
                       RH

The scalar prime plus compact archimedean limit is already present in
`GoldenHorizonRelativeKernel`; the compensated `Lambda(n)/n` radial quadrature
is present in `GoldenHorizonVarianceQuadrature`; the continuum four-Weyl norm
is one eighth of variance in `GoldenWeylVarianceDensity`; and the coherent
finite cross-tooth trace identity and one-eighth inequality are present in
`CompleteWaveTraceStitch` and `GoldenHorizonTraceClose`.

`GoldenHorizonCovarianceQuadrature` now removes a false extra gap between the
one-dimensional radial PNT and the two-endpoint variance: the finite double
shell sum is exactly the three-moment covariance determinant, and the existing
radial theorem applied to `rho`, `rho*f`, and `rho*f^2` proves its compact
continuum limit.  Its three selected declarations are pure trio.  What remains
is the arithmetic identification of the coherent Hecke trace square with that
explicit double-shell sum, plus exhaustion of the compact cutoff.

The full Anthropic FLT source supplies the general automorphic part that the
original 39-file selection missed: a constructed fixed-level orthonormal
cuspidal basis, its exact cut-trace sum, a spectral `HasSum`, and a two-point
cuspidal projection kernel.  Their eight exact statement/proof modules are now
pinned in `external/anthropic_flt_selected_2026_09_12`.

`AnthropicFLTTraceAdapter` incorporates that architecture at the typed RHClose
frontier.  It composes the FLT packet expansion with the existing Brandt trace
square and compact covariance, proves the resulting coherent-trace limit, and
converts the completed supplier to `GoldenHorizonSecondMomentLimits`.  Its five
selected public declarations pass at 6 GiB with the standard trio only.

`JacquetLanglandsAdelicLift` now upgrades the thesis's older
prime-by-prime eigenvalue axiom to the exact simultaneous proof object needed
here.  One invertible map intertwines every Brandt and adelic Hecke operator
and preserves the reciprocal-Eichler/Petersson pairing.  Lean derives conjugacy
of the complete all-tooth operator, equality of its squared trace, and equality
of complete-wave norms.  The FLT cut-trace constructor then exposes the
one-dimensional photon/Eisenstein term separately: since the Anthropic basis
is cuspidal, that term must vanish before its cut trace can equal the full
centered Brandt covariance.

`PhotonWardCentering` now removes the formerly separate finite photon
cancellation input.  The support already contains `n = 1`, and `T₁ = I` has
Ward eigenvalue one.  Changing only that coefficient by the complete coherent
Ward moment leaves every prime and nontrivial prime-power tooth untouched,
retains the complete cross-prime square, and makes the assembled coherent
operator kill the all-ones photon exactly.  The centered JL constructor uses
this theorem to discharge `photon_cancelled`; its remaining substantive field
is the cuspidal trace/cut-trace identification.  The five centering theorems
and twenty-seven selected JL declarations are pure trio.

The finite metric normalization is no longer an existence gap either.
`canonicalNormalizedHeckeLift` is built directly from the diagonal entries
`1/sqrt(weight i)` and `sqrt(weight i)`; Lean proves both inverse laws, exact
Eichler-to-Euclidean norm preservation, and simultaneous conjugacy.  This is
a coordinate adapter, not yet the arithmetic JL theorem: the remaining input
must identify those conjugated matrices with the actual Anthropic automorphic
convolution operators and hence their cuspidal cut trace.  The exact finite
seam is now named `CanonicalCenteredCutTraceMatch`; it contains no freely
chosen lift and its adapters feed `BrandtCutTraceWeld` and
`BrandtCovarianceWeld` directly.

The finite common eigenpacket decomposition is now a theorem as well.
Detailed balance makes every canonically normalized Hecke matrix symmetric;
the tower's existing all-index commutation law survives both the real cast and
the common normalization.  Mathlib's commuting-symmetric-family theorem then
proves that the joint eigenspaces indexed by complete Hecke characters
`χ : ℕ → ℝ` span the carrier and form an internal orthogonal direct sum.
No independently postulated simultaneous basis is needed.

The newly retained Anthropic Langlands--Tunnell solution also preserves more
than its public theorem states.  The exported conclusion says only that the
cuspidal eigensystem agrees away from a finite set, but the checked proof
chooses a `withLevel` object whose `a` and `b` functions are definitionally
the original functions and witnesses agreement with the empty exceptional
set.  Exact all-place coefficients can therefore be exposed by a stronger
upstream theorem without a new analytic argument.  That interface result still
starts from a supplied `HeckeEigensystem`; it does not package the local
Brandt joint characters, prove cuspidal multiplicity/completeness, or identify
the trace with the selected cut trace.  The exact source audit is
`ANTHROPIC_LANGLANDS_TUNNELL_JL_EXACTNESS_2026-09-13.md`.

There is a shorter retained Anthropic consumer over `ℚ`.  Given an explicit
nonzero continuous adelic function with the automorphic, cuspidal, growth,
spherical, Hecke and central eigenlaws, it constructs a genuinely cuspidal
realization with the exact supplied coefficient functions `a,b`.  Hence the
preferred missing arithmetic theorem is now the classical Jacquet--Langlands
construction of that adelic cusp function from each non-photon Brandt joint
packet; the full converse-theorem functional-equation route is optional.

The general Parseval theorem and the finite simultaneous diagonalization are
therefore no longer things to re-prove.  `CanonicalHeckePacketTrace` now goes
one step further: the canonically normalized complete operator is Hermitian,
and spectral Parseval proves exactly

```text
coherent trace square = sum_i (canonical packet eigenvalue_i)^2.
```

The contributions include multiplicity and every cross-prime term because the
complete operator is assembled before diagonalization.  This construction
canonically inhabits `CuspidalCutTraceExpansion` and `BrandtCutTraceWeld`.
Thus the Anthropic/Jacquet--Langlands route is useful arithmetic provenance,
but it is not required to obtain the finite packet formula used by RH.  The
one substantive trace equality left is now the explicit statement that this
canonical squared-packet sum equals `compactHorizonPairCovariance` at each
golden level.  The already-proved three-moment quadrature then supplies its
compact continuum limit.

The orientation side is also sharper than the former black-box second moment.
The exact finite identity already says

```text
horizon orientation energy
  = (1/8) * coherent trace square + horizon mirror remainder.
```

Consequently `orientationEnergy_tendsto_of_trace_and_remainderResidual` proves
that the orientation-energy limit follows from the trace limit and the single
comparison

```text
horizon mirror remainder - goldenPolyaLevelResidual -> 0.
```

The target residual limit itself was already proved along every cofinal golden
tower.  No RH conclusion is hidden in either new theorem: the packet/covariance
equality and the mirror-remainder comparison remain to be constructed.

### Complex-time refinement: replace the opaque covariance weld by three jets

`CanonicalWickTrace` now lifts the complete finite operator at an arbitrary
level prime `P`--not only the concrete `P = 167` matrix--to the entire spectral
partition function

```text
Z_Hecke(z) = sum_i exp(-z * lambda_i).
```

Lean proves both complex derivatives and the exact Wick-curvature identity

```text
Z_Hecke''(0) = coherentHorizonTraceSquare.
```

Because the complete `Q <= P` Hecke sum is formed before exponentiation and
differentiation, this curvature contains every cross-prime and prime-power
interference term and every spectral multiplicity.  On imaginary time each
packet has unit-modulus phase.  The proof uses only the abstract involuted
Hecke tower, its reciprocal-Eichler metric, and the already-proved canonical
spectral decomposition; `167` is one concrete inhabitant rather than a
hard-coded hypothesis.

`WickCovariance` supplies the matching identity on the horizon side.  For

```text
Z_shell(z) = sum_n w_n * exp(z * f_n),
```

the already-defined finite double-shell covariance is exactly

```text
Z_shell(0) * Z_shell''(0) - Z_shell'(0)^2.
```

Thus the remaining packet/covariance comparison should no longer be treated
as one opaque scalar equality.  Its exact complex-time content is the matching
of three finite jets along the golden cascade:

1. the zeroth shell mass / spectral normalization `Z(0)`;
2. the first Galois--Ward moment `Z'(0)` and its centering; and
3. the second complete trace moment `Z''(0)`.

The old `PhotonWardCentering` controls the balanced eigenline, but this audit
does not silently identify annihilation of that vector with vanishing of the
spectral trace.  The required normalization and first-moment statement must be
proved for the chosen golden packet.  Once those three jet identities and the
existing compact exhaustion are supplied, `WickCovariance` converts them to
the exact finite `compactHorizonPairCovariance` consumed by the trace route.

There is now a stronger canonical evenization on both sides.  Symmetrizing the
Hecke spectral partition under `z -> -z` and correcting only its constant term
gives `canonicalEvenWickTrace`; Lean proves

```text
Z_Hecke,even(0) = 1,
Z_Hecke,even'(0) = 0,
Z_Hecke,even''(0) = coherentHorizonTraceSquare.
```

Pairing every horizon endpoint `(n,m)` with `(m,n)` gives
`finitePairEvenWickPartition`; its `cosh(z*(f_n-f_m))` dependence forces

```text
Z_shell,pair(0) = 1,
Z_shell,pair'(0) = 0,
Z_shell,pair''(0) = compactHorizonPairCovariance.
```

This is the exact flatness supplied by the involution: zeroth and first jets
now match canonically, so the remaining finite arithmetic theorem is a single
second-curvature identification between two even entire functions.  It is not
silently assumed by these modules.  The two modules' selected declarations
pass Lean with only `propext`, `Classical.choice`, and `Quot.sound`; they contain
no `sorryAx`.

This pass also proves two finite adjacencies.  `OctantMatchingEnergy` pulls the
golden jitterbug matching through cube incidence and obtains exactly the
transverse `A2` norm while killing the photon.  `SignedMetricCovariantGolden`
shows that both strict-golden trace signs share one metric frame and that every
affine shell remains self-adjoint, commuting, and intertwined.  Their selected
public axiom prints contain the standard trio and no `sorryAx`.

Those facts rule out the sign branch and the finite spherical/`A2` metric as the
current obstruction.  On the shortest RH-only route, the remaining work is:

1. identify the canonical squared-packet sum with the explicit finite
   double-shell covariance (and exhaust its compact cutoff); and
2. prove that the exact mirror remainder differs from
   `goldenPolyaLevelResidual` by a quantity tending to zero.

These two statements construct the former two second-moment limits, after
which the existing pure-trio consumer proves `SharpGap` and RH.  A classical
Jacquet--Langlands/FLT identification may prove the first statement, but it is
no longer a prerequisite baked into the Lean interface.  The full exact-line
audit is `RH-CONNECTION-AUDIT-2026-09-13.md`.

### Structural correction: the old one-stage trace supplier forces a half-gap

The preceding two-comparison reduction exposed a stronger invariant.  Before
using the golden polynomial at all, the weighted parallelogram identity gives

```text
orientation energy
  = (1/2) * ||forward + reflected||^2
  + (1/2) * ||forward - reflected||^2
  >= (1/2) * coherent trace square.
```

`half_coherentHorizonTraceSquare_le_orientationEnergy` proves this at every
finite level.  Passing the two fields of `GoldenHorizonSecondMomentLimits` to
the limit therefore proves `StrongHalfGap`:

```text
(1/2) * Polya variance <= Polya energy
```

for every window.  This is four times stronger than the desired `1/8` gap.
The old numerical Pólya probe has quotients converging near `0.125`, far below
`0.5`, but it is not interval-certified and is not a Lean counterexample.
Lean now proves the exact conditional no-go statement: one certified window
below the half-gap rules out the complete two-orientation second-moment
supplier.

This rules out only the **one-stage normalization** that identifies the
intermediate coherent trace directly with full Pólya variance.  It does not
rule out the three-color quotient already visible in the octant geometry.

`ThreeColorHalfClose` records the corrected chain:

```text
full moment
  -- first color half --> first color moment
  -- second color half --> coherent trace
  -- third mirror/color half --> orientation energy

(1/2) * (1/2) * (1/2) = 1/8.
```

Lean proves that this product is simultaneously the spherical-octant fraction
and the golden `q=2` orbit phase.  In this corrected supplier the coherent
trace tends to **one quarter** of Pólya variance, not to full variance; the
already-proved parallelogram half then yields the sharp `1/8` gap.  The
conditional theorem `riemannHypothesis_of_threeColorHorizonLimits` composes
this chain to RH.

The substantive remaining finite theorem is now sharply exposed: construct
the pre-color and first-color moments on the actual Hecke carrier and prove
the two operator-equivariant half identities.  The uniform eight-octant
measure is already literally factored as three nested Boolean half-averages
by `octantPairing_eq_three_halfAverages`; its photon-plus-`A2` quotient metric
and the scalar `1/8` agreement are also proved.  Thus the open step is the
Brandt/Hecke transport of those concrete face-space averages, not their
existence.  Deligne/Ramanujan supplies critical-circle control, but
does not by itself prove these two color decompositions.  Until that operator
construction is supplied, the new RH consumer remains conditional and RH is
not proved.  The linear/tooth-resolved route remains available in parallel;
the complete trace route is no longer rejected merely because its final
parallelogram step has coefficient `1/2`.

The first concrete instance of that transport is now closed as well.
`FaceBrandtMetric167` encodes receipt 198's literal golden columns
`delta_4-delta_6` and `delta_7-delta_8`.  Against the actual `B_2(167)` and
reciprocal Eichler weights, Lean proves

```text
B_2(167) * S_g = S_g * M_g,
S_g^T * D^(-1) * S_g = 2 I.
```

Composing `S_g` with the existing triangular `octantToGolden` frame then gives
a concrete `15 x 2` map whose pulled-back reciprocal Eichler metric is exactly
the octant `A2` Gram and which intertwines the metric-covariant golden
generator.  This removes the metric objection at level `167`; the open
statement is the coherent all-golden-level extension of this map and its
moment limits.  Six selected declarations print only the standard axiom trio
and no `sorryAx`.

`GoldenMetricTraceTransport` now proves the general trace step behind this
example.  For a packet embedding `E`, ambient metric `D`, ambient Hecke
operator `B`, and intrinsic golden operator `A`,

```text
E^T D E = G,  B E = E A
  ==> G^(-1) E^T D B E = A.
```

It also proves this identity after the **complete finite Hecke sum is assembled
and squared**.  Therefore the metric transport retains every cross-`q` and
cross-prime-power term; it does not diagonalize away the interference.  Its
tower wrapper is indexed by the existing `GoldenPrimeWaveFamily`: the outer
levels are precisely the selected golden primes `P`, while the moving-wave
specialization contains all and only the Hecke primes `Q <= P`.  The more
general finite-support theorem also permits prime-power teeth.  No packet at a
non-golden level is required.  At `P=167`, Lean additionally computes the
compressed intrinsic `B_2^2` trace as exactly `3`.

Here “golden prime” means the resonance condition
`X^2+X-1 | charpoly(B_2(P))`, not merely `(5/P)=-1`.  This is the
resonance-family specialization requested for the present trace chase.  It
does not delete the broader global option recorded at the top of this file:
an all-prime cofinal tower can use the same multiplicity-aware wrapper with
`Orbit P` empty at non-resonant levels.

The family retains the dependent orbit index `i : Orbit P`; this matters at
golden primes carrying multiple copies of the quadratic factor.  Each copy
has its own shell coefficients and embedding, pairwise reciprocal-Eichler
orthogonality is an explicit field, and the trace identity is summed over all
copies with multiplicity.  Thus the new interface does not collapse a
higher-multiplicity golden level to one two-dimensional plane.

This closes the algebraic trace transport, not the arithmetic family.  The
remaining finite supplier is a compatible metric-corrected packet embedding
at every cofinal golden prime, together with the identification of its two
color traces with the first two Boolean half-averages.  The continuum
obligations are still the corresponding quarter-variance trace limit and the
orientation-energy limit.  Eleven general trace declarations and six level-167
declarations print only the standard axiom trio and no `sorryAx`.

### Corrected current-path dependency rebuild

The declaration-level rebuild in
`verification/September13CurrentGoldenDependency.lean` starts from
`riemannHypothesis_of_threeColorHorizonLimits`, not from the umbrella import
root.  It compiles and all ten selected Galois/Krein/metric/Ward/JL/packet/Wick
declarations print only the standard trio.  The terminal RH declaration has a
depth-seven graph of 122 declarations and 569 edges.

The decisive negative result is architectural: no active declaration
constructs `ThreeColorHorizonLimits`.  `GoldenPrimeWaveFamily` is present in
the terminal type, but has no concrete all-level inhabitant; the signed golden
and metric trace families have only their internal algebraic consumers; and
`BrandtCovarianceWeld` feeds the obsolete full-variance supplier rather than
the corrected two-color quarter-variance route.  The Wick curvatures are exact
but likewise are not terminal dependencies.  Therefore the next connection is
not another Galois, Krein, Parseval, or complex-time lemma: it is the explicit
constructor from the existing cofinal golden metric packet family and two
equivariant color projections to `ThreeColorHorizonLimits`, including the
pre-color and orientation continuum limits.  Exact evidence and source lines
are recorded in `CURRENT_GOLDEN_DEPENDENCY_AUDIT_2026-09-13.md`.

### Complete current declaration graph and corrected stitch

The earlier depth-seven terminal query was not a whole-library dependency
map. A new environment dump now enumerates every elaborated declaration in
the current `RHClose` source frontier and separates proof/body edges from type
edges. The first run also caught that `RHClose.olean` predated the current
umbrella source and omitted 26 frontier imports; the audit now imports those
modules explicitly rather than silently trusting the stale root artifact.

The corrected environment contains 4,044 declarations, 14,014 proof/body
edges, 10,458 type edges, and 59 direct RH-terminal theorems. Only 633
declarations occur on the proof/body closure of any such terminal. The full
graph is preserved in `RHCLOSE_DECLARATION_GRAPH_2026-09-13.json`, `.dot`, and
`_all.svg`; the terminal-cone SVG is only a view of the same data.

This corrects the architectural emphasis above. The three-color terminal has
a 174-declaration proof closure, but none of the octant, metric transport,
Jacquet--Langlands, Wick, Petersson, theta-degeneracy, pressure, or Bessel
declarations occurs on that proof path. No declaration outside
`ThreeColorHalfClose` has `ThreeColorHorizonLimits` in its type. It is a
correctly normalized consumer, not the assembled close.

The most developed correctly normalized finite terminal chain is instead
`GoldenPrimeToothWeight.rh_of_golden_primeToothSpectralFloors` (220
declarations). It already composes tooth separation, Ward positivity, the
`16*kappa/q` one-eighth bound, the exact square-root adapter, and the existing
Pólya/RH equivalence. `ThetaDegeneracyTooth` is type-compatible with its
positive-support input, and `PressureBesselSupplier` proves canonical
prime-power source and finite Bessel bounds. These latter modules are not yet
terminal proof dependencies because bounds do not supply the two required
asymptotic equalities.

The exact global cut is now threefold: no concrete all-level
`GoldenPrimeWaveFamily`; no cofinal coefficient map whose tooth energy and
weighted norm converge respectively to the aligned Pólya energy and variance;
and no all-level operator-equivariant map transporting the two Boolean color
quotients into the complete Hecke trace. The complete evidence, exact source
lines, and route comparison are in
`RHCLOSE_FULL_STITCH_AUDIT_2026-09-13.md`. Creating another interface does not
close any of these cuts.

### Root-orphaned canonical pressure lift

A whole-source sweep after the declaration graph found
`CanonicalPressureLift.lean`, which is not imported by the `RHClose.lean`
umbrella and was therefore absent from the 4,044-declaration environment dump.
It is load-bearing existing work, not a new route. A direct serialized Lean
check under two threads and a 12 GiB cap succeeds; all eighteen selected
declarations print only the standard trio.

This module constructs the normalized actual Hecke tooth Gram, the
Moore--Penrose inverse-square-root lift, the least positive eigenvalue at every
tooth, automatic zero-mode removal, and the complete finite FLT/Bessel form
bound. Consequently the finite spectral floor and finite inverse solve are not
open tasks. The remaining tooth-route obligation is sharper: define the
all-level window source, prove that its required component is not lost in the
tooth kernels, and prove that the resulting energy and weighted pressure norm
have the two existing Pólya limits. This correction supersedes any wording
above that lists construction of `kappa` or of the finite pressure solve as a
remaining step.

### Current source-coupled orientation after recovery

The earlier orientation lock overcommitted to a strict-resonance cofinal
family and promoted `GoldenPrimeWaveResidualMatch` even though that consumer
does not use the stored scalar wave fields.  The controlling global reset in
`RH_PROOF_PATH_2026-09-11.md:12-80` remains authoritative: the outer tower may
range over all prime levels (or a proved cofinal arithmetic subfamily), with
`Orbit P` empty at non-resonant levels and one known nonempty orbit fixing the
coefficient.

There are still four distinct scales, but they are not four competing routes.

```text
inner Hecke index q = 2
  -> the golden window and orbit polynomial force 1/(4q) = 1/8

outer resonance level P = 167
  -> first concrete Brandt/Eichler realization of the golden two-plane
  -> exact octant metric, intertwining, Ward/photon split, and square trace

all outer prime levels P, cofinally P -> infinity
  -> at each P assemble every inner Q (and Q^e where required) with Q^e <= P
  -> retain the Q -> P endpoint involution and every cross-Q interference term

continuum limit
  -> identify the same finite complete-wave energy and norm/covariance with
     Pólya energy and variance
  -> obtain the sharp 1/8 gap
  -> `polyaGap_iff_rh` / `sharpGap_iff_rh`
```

The finite scalar and operator data are now connected by
`GoldenWaveShellBridge`.  Its `scalarWaveShellFamily` reconstructs the unique
affine two-dimensional shell from `waveA` and `waveB`; the compressed ambient
packet trace is exactly `waveA + waveB`, and summing all copies recovers
`goldenWaveTrace`.  Thus the photon/golden/complement decomposition now has a
literal metric-compressed operator form rather than two adjacent
presentations.

At the concrete anchor, the repaired `FrickeOddGoldenTransport167` proves:

```text
Fricke endpoint commutation
  -> preservation of the full two-dimensional odd plane
  -> commutation with B_2(167)
  -> every restricted T_n is affine in the golden generator
  -> metricFaceToBrandt167 intertwines every tooth
  -> a compatible all-index tower constructs GoldenHeckeMetricEmbedding
```

`PentagonalGoldenShell` now supplies the local geometric operator behind this
block: one rational difference plane of the literal five-cycle has Gram `2 I`,
is acted on by `X^2 + X - 1`, maps isometrically to the concrete level-167
golden columns, intertwines `C_5` adjacency with `B_2(167)`, and kills the
uniform pentagon mode.  This turns “pentagonal frustration” into a checked
finite source rather than a matching discriminant.  Extending that selected
five-cycle/packet map through the outer shell family and proving its window
limit remain open.

The conductor-8/mod-3/conductor-5 extension supplies a global arithmetic
organization. `ArithmeticOctantPrimeShells` proves that the `sqrt(2)`
cubic/FCC, Eisenstein/hexagonal, and `sqrt(5)` golden signs give eight
four-residue sectors modulo `120`, each with asymptotic logarithmic prime
density `1/8`.  This matches the
three Boolean halves without requiring an actual golden Hecke factor at every
prime.  Because arithmetic progressions are only asymptotically balanced,
`ThreeColorHalfClose.AsymptoticThreeColorHorizonLimits` replaces the old exact
finite half-fields by two vanishing moment discrepancies and still proves RH.
The remaining theorem is not scalar density: the same character projections
must be shown to halve the complete Hecke trace moment, with the window
coefficients retained, and the orientation energy must converge to the Pólya
energy.

The numerical sequence `60 -> 120 -> 240` has an exact geometric source:
within the Elser--Sloane fold each `120`-root projected shell consists of `60`
antipodal pairs, and the two golden-conjugate shells recover all `240` oriented
`E8` roots.  The arithmetic conductor `120` is therefore compatible with the
double-copy organization, but equality of counts is not yet an intertwiner.
For the RH limit the three signs should act on the inner prime index `Q`; the
octant projector is the product of three binary character projectors.  The
remaining analytic statement becomes vanishing of every nontrivial
character-twisted complete Hecke moment, plus the already-isolated orientation
energy limit.

`CanonicalPressureLift` is a finite solver inside this architecture, not the
main spine and not a replacement for the all-level transport. Likewise,
`ThreeColorHalfClose` is the correctly normalized terminal consumer, not yet
the producer of its two color quotients.

The live source-level distinction that must not be blurred is therefore:

1. `q = 2` fixes the local coefficient `1/8`;
2. `P = 167` proves one exact finite realization;
3. the outer prime-level tower supplies cofinality, with actual golden copies
   retained where present;
4. the continuum comparison supplies the RH-strength statement.

The remaining source object is therefore concrete:

```text
GoldenPrimeWaveFamily G
GoldenPrimeMetricTraceFamily G (scalarWaveShellFamily G)
```

over a cofinal prime-level enumeration, together with a window coefficient map
for which the same complete finite quadratic form converges to the established
Pólya residual.  `GoldenPrimeWaveResidualMatch` remains a conditional consumer,
not the derivation of this statement.  A new Banach, Ricci, pressure,
three-color, FLT, or spectral wrapper is relevant only if it constructs this
source object or proves the finite-to-continuum comparison from it.

### 2026-09-13 — Krein swaps give the two exact color halves (outer commit `2f84d2cc`)

`KreinCharacterCancellation` (one calc step repaired, 3/3 trio) and the new
`KreinColorHalves` (12/12 trio, module build only) are the finite linear
algebra behind the two half-fields of `ThreeColorHorizonLimits`
(`ThreeColorHalfClose.lean:101-109`).  With `P_i = (1 + eps_i J_i)/2`:

```text
KreinSwap A J1 U1                         -> trace(P1 A^2)    = 1/2 trace(A^2)
KreinSwap A J2 U2,  U2 J1 = J1 U2         -> trace(P2 P1 A^2) = 1/2 trace(P1 A^2)
                                          -> trace(P2 P1 A^2) = 1/4 trace(A^2)
```

Two swaps suffice for the two halves (`twoColor_halves_of_two_swaps`); the
product character `J2 J1` inherits `U2`.  All seven swaps are needed only for
an exact `1/8` in every octant separately.  Every twisted power moment
`trace(J A^k)` vanishes, not only the square.

Theorem-grade constraint (`trace_character_eq_zero`, the case `A = 1`): a
character admitting a Krein swap is traceless, so its two sectors have equal
dimension.  Consequences for where the swaps can live:

1. not the fifteen-dimensional `B_2(167)` module graded by Fricke (the Fricke
   permutation fixes eleven coordinates, trace `11`);
2. not the raw inner-prime labels `Q <= P` graded by a character, since
   `sum_{Q<=P} chi(Q)` is not generally zero at a finite cutoff — that route is
   the asymptotic one, `AsymptoticThreeColorHorizonLimits`, and stays live;
3. a balanced carrier: the double copy, or the `E8` fold (two golden-conjugate
   `120`-root shells, `60` antipodal pairs each).

So the exact route and the asymptotic route are two different placements of
the characters, not one statement at two strengths.  Not supplied here: the
swaps on an actual Hecke carrier, the identification of
`coherentHorizonTraceSquare` with `trace(P2 P1 A^2)` on that carrier, and the
two continuum limits.  On a trivially doubled carrier the halves hold for free
and all content moves into those limits; the carrier must be the one whose
full moment converges to Pólya variance.

### 2026-09-13/14 — octant double copy through the proved horizon limits to one per-level realization (uncommitted)

Every declaration below was checked by its own single-module build; each prints
only `propext`, `Classical.choice`, `Quot.sound`.

- `KreinThreeColorClose` (additive section): `octantCopyMoment_oneColor`,
  `octantCopyMoment_twoColors`, `octantCopyMoment_coherent_eq` (`M₀ = 64 ×`
  coherent trace square), `coherentHorizonTraceSquare_eq_twoColorCopy`,
  `octantThreeColorHorizonLimits` (both half-fields produced by the face flips),
  `riemannHypothesis_of_octantDoubleCopy`.
- `OctantPolyaLimits`: `EnergyPackingApprox`, `VarianceCovarianceApprox`;
  `orientationEnergy_tendsto_of_packingApprox` and
  `copyMoment_tendsto_of_covarianceApprox` (ε/4 arguments on
  `compactGoldenPackingTotalEnergy_tendsto_on_goldenFamily` and
  `compactHorizonPairCovariance_tendsto_of_natCofinal`);
  `riemannHypothesis_of_octantHorizonApprox`.
- `OctantVarianceProfile`: `polyaProfile R = taper (2R) · polyaDensity`;
  `polyaProfile_compact`, `compactLebesgueCovariance_polyaProfile_tendsto`,
  `copyMoment_sixteenth_eq_four_packetSum`,
  `varianceCovarianceApprox_of_canonicalMatch`,
  `riemannHypothesis_of_octantCanonicalMatch`.
- `OctantEnergyProfile`: `levyTaper δ R = smoothTransition((u-δ)/δ) · taper (2R)`;
  `weightedJump_contDiff` (`J = 2 (Φ f²) ⋆ Φ − 2 (Φ f) ⋆ (Φ f)`),
  `levyTaper_profile`, `levyTaper_integral_tendsto` (along `δ = 1/R`),
  `energyPackingApprox_of_canonicalMatch`,
  `riemannHypothesis_of_octantCanonicalMatches`.
- `OctantRealization`: `PolyaPairRealization`;
  `canonicalCovarianceMatch_of_realization`,
  `canonicalPackingMatch_of_realization`,
  `riemannHypothesis_of_octantRealization`, `sharpGap_window_of_realization`.
- Repair: `AnthropicFLTTraceAdapter` gained `open RHClose.PolyaProbability`
  (`polyaMeasure` was unresolved, which blocked every module importing
  `JacquetLanglandsAdelicLift`).

**What the octant chain consumes.**  For every window `f`, `PolyaPairRealization`:
at every large level a coefficient whose orientation energy is `polyaWeightedEnergy f`
and whose `M₀/16` (`= 4 ×` coherent trace square `= 4 ×` canonical packet sum)
is `variance f polyaMeasure`.  Both continuum limits and both canonical
profiles are proved; the window coefficient map is the only free object.

**Necessity (theorem-grade).**  `sharpGap_window_of_realization`: realization at
one level forces `(1/8) Var ≤ E` for that window (the parallelogram half).

**Sufficiency (identification-grade; Lean skeleton `OctantRealizationConverse`).**
Write `A = Σ βₙ Tₙ` with `βₙ = (a₊ + a₋)(uₙ) cₙ` and `D = diag tanh(uₙ/4)`; then
coherent `= ‖A‖²` and energy `= ½‖A‖² + ½‖DA‖²`.  The operators `Tₙ`, `n < P`,
commute and are Eichler-self-adjoint, so they span at most `H < P − 1`
dimensions; a `D`-invariant kernel would be spanned by coordinate vectors,
impossible since every `Tₙ ≠ 0`.  Hence a null direction with coherent `0` and
energy `> 0` exists.  A prime tooth `q` just below `P` (`prime_between`) has
energy/(4·coherent) `= 1/(4(1 + sech(log(P/q)/2))) → 1/8`.  Near tooth plus null
direction realize every ratio at or above the near tooth's.  So a strict gap
`E > Var/8` at a window gives realization there, and `Var = 0` windows are
realized along the null direction.  The octant route therefore requires exactly
the sharp Pólya gap (up to strictness), no weaker statement: its remaining input
is `SharpGap`, equivalently RH (`sharpGap_iff_rh`).

**Sufficiency in the kernel (2026-09-14, `OctantRealizationConverse`, 5/5 trio).**
`realization_of_near_and_null` (the coherent form is PSD, so a null direction is
in its radical; the energy along `a + t b` is solved as an explicit quadratic;
a scaling fixes `V`), `realization_of_null`, `exists_polyaPairRealization`, and
`riemannHypothesis_of_octantStrictGap`: RH from the octant close given
`hnull` (eventual coefficients with coherent trace `0` and energy `> 0`),
`hnear` (for every `r > 1/8`, eventual coefficients with energy
`≤ r · 4 ·` coherent) and, at every window, `Var = 0` or `Var/8 < E`.  The
arithmetic arguments for `hnull` (Hecke-span dimension `≤ H < P − 1`) and
`hnear` (`prime_between`) are identification-grade, not yet in Lean.  So the
octant route is equivalent in the kernel to the strict sharp Pólya gap, modulo
those two tower facts.

**`hnear` in the kernel (2026-09-14, `OctantTowerNear`, 6/6 trio).**
`horizonAmplitude_sq_add` (`a₊² + a₋² = 1`), `horizonAmplitude_add_sq`
(`(a₊+a₋)² = 1 + 1/cosh(u/2)`), `coherentHorizonTraceSquare_tooth`,
`horizonOrientationEnergy_tooth`, `waveTraceProduct_prime_pos`
(`tr(T_q²) = tr(T_{q²}) + qH > 0`), `hnear_of_cofinal` (a prime tooth from
`prime_between` with `log(P/q) ≤ min(1, √(16 − 2/r))`).  `prime_between` enters
without `sorryAx`.  Remaining octant tower input: `hnull` only.
`OctantClose.riemannHypothesis_of_octant_null_and_strictGap` (trio): RH from
cofinality, `0 < H` eventually, `hnull`, and a strict Pólya gap at every window.
`OctantTowerNull` (2026-09-14, 8/8 trio) proves `hnull` from `0 < H` and
`H + 1 < p`: the commuting Eichler-self-adjoint `Tₙ` (`n < p`) span at most `H`
dimensions (`exists_nonzero_relation_of_commuting_symmetric`, via
`directSum_isInternal_of_pairwise_commute`, `collectedBasis`, rank–nullity), a
relation with injective weights `tanh(log(p/n)/4)` is not invariant
(`exists_mem_ker_weighted_not_mem`, Lagrange interpolation), and energy
`= ½ tr(A_c²) + ½ tr(A_d²)`.

**Where both routes stand after 2026-09-13/14 (every item below kernel-checked,
trio only).**

- Octant route, `OctantTowerNull.riemannHypothesis_of_octant_strictGap`: RH from a
  cofinal golden family with `0 < H` and `H + 1 < p` eventually, and at every
  window `Var = 0` or `Var/8 < E`.  With `sharpGap_window_of_realization` this
  route is equivalent, up to strictness, to `SharpGap`: it adds no inequality of
  its own.  Its remaining input is the Pólya gap itself, plus a concrete
  `GoldenPrimeWaveFamily`.
- Band route, `BandLegendre299.rh_of_legendrePencil_and_step`: RH from the
  even-Legendre block pencil at `(2.99, 45, 45)` and
  `WidthInduction.StepCondition` at every rung of a geometric ladder.  The pencil
  is a certified-numerics build (closed-form moments and τ-quadrature, scoped
  above); the step (flank positivity plus the cross-term Cauchy–Schwarz on every
  rung) is RH-strength.

RH is not proved.  The inputs that remain are the strict Pólya gap (octant) and
the width step (band), both RH-strength, and a certified pencil and a concrete
golden family, both constructions.

**Band route composed (2026-09-14, `BandLegendre299`, 3/3 trio).**
`stability_band_299_of_legendrePencil`: stability on `(1, 2.99]` from the
even-Legendre pencil alone; `rh_of_legendrePencil_and_step`: RH from that pencil
and `WidthInduction.StepCondition` along a geometric ladder.

**Band route: `hδ` and `hS` at `(2.99, 45, 45)` discharged in the kernel
(2026-09-14, `BandHypotheses299`, 8/8 trio).**  `halfWidth(2.99) < 11/20`
(`exp(11/10)` by seven Taylor terms); `mbar(2.99, 45) ≤ 10⁵`
(`termK n 45 ≤ 32400/(n+1)²`, `Σ 1/(n+1)² = π²/6`); `farFloor(2.99, 45) > 2/25`
(`ArchKernel45`); `tailCos ≤ 3·10⁻¹²` (`(99/4)⁹⁰/90! < 10⁻¹²`, `90!` exact by
`norm_num`); `tailLoss < 10⁻¹⁵`; `crossConst < 10⁻⁵`.  Hence
`stability_band_299_of_hM : hM → ∀ y ∈ (1, 2.99], ∀ window g, 0 ≤ weilForm y g`:
stability on `(1, 2.99]` now rests on the block pencil `hM` alone.  What `hM`
needs: certified values (≈ 11 digits in the even-Legendre basis) of
`∫₀⁴⁵ ĉⱼ(τ)ĉₖ(τ)(archKernel τ − √2·log 2·cos(τ log 2) − farFloor) dτ`, with
`archKernel = archKernel 0 + Σ termK n τ` rational in `τ` and `ĉⱼ` elementary —
certified quadrature with explicit tail bounds.  `LegendreBlock`'s one sorry,
`legEvenCoeff_orthogonality`, is PROVED (2026-09-14; Rodrigues for `(X²−1)ⁿ`,
integration by parts on `∫_{−1}^{1}`, the Wallis reduction
`∫(X²−1)ⁿ = (−1)ⁿ2^{2n+1}(n!)²/(2n+1)!`).  `legEvenCoeff_orthogonality`,
`inner_legLp_diag`, `legLp_linearIndependent`, `polySpace_le_span_legLp`,
`hM_of_legendre`, `stability_band_of_legendre` print only the trio (checked by a
separate `lake env lean` axiom run).  The file is sorry-free: `hM` at `2.99` may
now be discharged from the diagonal-Gram Legendre pencil, which needs ≈ 11 digits
instead of ≈ 105.

**Scope of `hM` in the kernel (2026-09-14, read, nothing built).**  Entries are
`MatrixBlock.blockMat_eq`: `2·M₀ⱼM₀ₖ + farFloor·Gⱼₖ + (1/π)∫₀⁴⁵ ĉⱼĉₖ(m_x − farFloor) dτ`
with `m_x = archKernel − 2·dirichletKernel` (`Collapse.collapsedMultiplier`; at
`x = 2.99` only `n = 2`).  Available: `GramWitness.quadform_nonneg_of_factor_witness`
(PSD from `M = LᵀL`), `RamanujanCertificate.deligne_of_certificate` (rational
`LDLᵀ`), Mathlib `trapezoidal_error_le` (`|err| ≤ |b−a|³ζ/(12N²)`).  Absent from
every corpus (searched `monoCos`, `monoCosh`, `integral_pow_mul_cos`,
`integral_pow_mul_cosh`, `integral_mul_cos`): closed forms for `ĉⱼ(τ) = ∫_{−a}^{a}
w^{2j}cos(τw)` and `M₀ⱼ`.  With `trapezoidal_error_le` alone, `10⁻¹²` on `[0,45]`
needs `N ≈ 10⁸` nodes per entry — not a kernel computation without
`native_decide`.  So `hM` in Lean needs closed-form moments (repeated integration
by parts: polynomial × `sin`/`cos` in `aτ`) and a higher-order or analytic
τ-integration; it is a certified-numerics build, not a single sorry.
The arb certificate that did certify this pencil outside the kernel
(`sage/259_ball_certificate_multi.sage`) uses Clenshaw–Curtis on length-2
pieces with Trefethen's Bernstein-ellipse error bound (`ρ = 3/2`), arb balls for
`ψ` at complex arguments, congruence by float eigenvectors plus Gershgorin,
Rodrigues tails and a 2×2 Schur step.  In Lean: the moment recurrences
(`RHClose/MonoMoments.lean`, 2026-09-14, 5/5 trio: `monoCosh_zero`,
`monoCosh_succ`, `monoCos_at_zero`, `monoCos_zero`, `monoCos_succ`, two
integrations by parts each), Rodrigues (`LegendreBlock`), and the
positivity checkers exist; the Clenshaw–Curtis/Bernstein-ellipse error theorem
and certified complex-digamma bounds on an ellipse exist in no corpus.

### 2026-09-15 — the Brandt lattice window (Tom: "what if we used a quadratic lattice" / "brandt")

The octant close with a FREE window coefficient is equivalent to the strict
Pólya gap (`OctantRealizationConverse`, `OctantTowerNull`): a free coefficient
can be tuned to any targets.  The Brandt lattice fixes it.  By
`HomShellArithmetic167.quaternionShell_card_eq_brandt` the Brandt entries are
reduced-norm shell counts of the quaternion norm-form lattices, so
`tr(T_n²) = waveTraceProduct S n n` is a lattice representation sum.

`LatticeWindow` (4/4 trio): `toothPolyaWeight P f n = fullWeightedPrimeTerm f n +
horizonRelativeRadialTerm P n f` (`≥ 0`), `waveTraceProduct_self_pos`
(`tr(T_n²) > 0` for `n < p`, `H > 0`), `latticeWindow S f n =
√(toothPolyaWeight / tr(T_n²))`, `diagonalEnergy_latticeWindow` (the
tooth-diagonal energy of the lattice window IS the finite Pólya packing
`∑_{n<p} toothPolyaWeight`), and `riemannHypothesis_of_latticeWindow`: RH from
the two limits (copy moment → Var, orientation energy → Pólya energy) for this
FIXED window.  These limits are statements about the Brandt lattice (off-diagonal
interference `tr(T_mT_n)`, `m ≠ n`, and the coherent/variance match), no longer
satisfiable by choice of coefficient.  Their truth is open and untested.

Registered hypothesis (not a verdict): in the mass-term (diagonal) limit,
`4·coherent` tends to a Λ-weighted Φ-jump sum plus a horizon `K`-kernel integral,
while `Var` is a `cosh(w/2)cosh((w+u)/2)`-weighted jump integral.
`PolyaKernelComparisonObstruction.not_folded_pointwise_domination` rules out a
pointwise identification of these kernels (its docstring: not the integrated gap).
The off-diagonal Brandt traces decide the integrated comparison.

Brandt brick PROVED (2026-09-15, `BrandtHeckeMultiplication`, 3/3 trio): `T_mT_n =
∑_{d | (m,n)} d·T_{mn/d²}` and `tr(T_mT_n) = ∑_d d·tr(T_{mn/d²})`, turning both
lattice-window limits into linear forms in single Brandt traces, the objects of
the Eichler trace formula `tr B_p(N) = ∑_{s² ≤ 4N} H_p(4N − s²)`, `H_p(0) = (p−1)/24`
(exact at `p = 167`, `sage/276`).  Note: `ClassicalRH/KestenMcKay.EichlerSelbergHypothesis`
is ζ(s)ζ(s−1) ≠ 0 in the strip (RH-strength), not the trace formula; the trace formula
itself is not yet in Lean.

`BrandtHeckeMultiplication` detail: `realHeckeMatrix_primePow_mul` (two-step induction on the
good-prime recursion), `realHeckeMatrix_mul_eq_sum_divisors` (`Nat.recOnPrimePow` on `m`,
q-adic split of `n`, `Finset.sum_bij'` onto `(gcd m n).divisors`), `waveTraceProduct_eq_sum_divisors`.
Corpus search recorded by the filler: `ClassicalRH/HeckeComposition.lean` has only level-167
`decide` instances; no general law in `ClassicalRH/`, `RiemannHypothesis/`, SpherePacking or Mathlib.
Next Brandt input for the lattice-window limits: the Eichler trace formula for `tr T_N` (class numbers
`H_p(4N − s²)`, mass term `(p−1)/24`), absent from Lean (`ClassicalRH/OnoSaad.hurwitzClassNumber` is a
`sorry` definition; `LevelTraceIdentity167` holds finitely many computed values).

**Registered 2026-09-15 (analysis, NOT a verdict; check before any use): the mass cross excess of
the lattice window.**  Under `EichlerTraceTower` the mass part of `tr(T_mT_n)` is `(p−1)/12 · s(m,n)`
with `s(m,n) = ∑_{d | (m,n), mn/d² square} d`; `s(n,n) = σ₁(n)` and, for one prime,
`s(q^a, q^b) = ∑_{i ≤ min(a,b)} q^i` when `a ≡ b (mod 2)`, else `0`.  With
`latticeWindow = √(w_n / tr(T_n²))` and `tr(T_n²) ≈ (p−1)σ₁(n)/12` at fixed `n`, the orientation
energy of the lattice window tends (heuristically) to `E_f + X_f` with
`X_f = ∑_q ∑_{a≠b, a≡b (2)} √(w_{q^a} w_{q^b}) s(q^a,q^b)/√(σ₁(q^a)σ₁(q^b)) > 0`
(small prime powers; near the horizon two powers of one prime cannot both lie in `(P/(1+ε), P)`).
If this holds, `henergy` of `riemannHypothesis_of_latticeWindow` fails for the window as defined.
Unchecked caveats: near-horizon class-number terms are of mass size (`σ₁(N) ~ P²`), and signs.
Candidate fix, structural: `V_a := T_{q^a} − T_{q^{a−2}}` is orthogonal for the mass inner product
(`⟨V_a, T_{q^b}⟩ = 0` for `b ≤ a − 2`, `⟨V_a, V_a⟩ = q^{a−1} + q^a`) — the Plancherel (Sato–Tate)
basis of the local Hecke algebra.  A window on the `V`-basis has no mass cross excess.
Lean skeleton for the number-theory layer: `RHClose/BrandtMassInner.lean`.  Numerical check of the
original lattice window: `sage/350_octant_limits_golden_tower.sage` (written, not run).

**Eichler trace formula as a tower property (2026-09-15, `BrandtEichlerTrace`, 3/3 trio, own build).**
`hurwitzClassNumber` by reduced positive-definite binary forms (weights `1/2`, `1/3`), equal to
`ClassNumberComb.hurwitzH` for `1 ≤ N ≤ 20` (`hurwitzClassNumber_eq_table`); `levelHurwitz p N`
(`(p−1)/24` at `0`, `H(N)(1 − (−N|p))/2` else); `EichlerTraceTower S` (the formula for every `N`
coprime to `p`, a named arithmetic property — genuine Brandt towers satisfy it by Eichler's theorem,
exact at 167 by `sage/276`); `trace_eq_mass_add_class` (`tr T_N = massTerm + classTerm`, mass
`(p−1)/12` exactly on squares); `waveTraceProduct_eq_mass_add_class` (every Brandt trace product is a
divisor sum of mass and class-number terms).  Mass inner product layer `BrandtMassInner` in fill.

**Mass inner product (2026-09-15, `BrandtMassInner`, 4/4 trio, own build).**
`massInner m n = ∑_{d | gcd, mn/d² square} d`; `massInner_self` (`= σ₁(n)`), `massInner_primePow`
(`∑_{i ≤ min a b} q^i` if `a ≡ b (2)`, else `0`), `massInner_plancherel_orthogonal` (`⟨T_{q^a}, T_{q^b}⟩ =
⟨T_{q^(a−2)}, T_{q^b}⟩` for `b + 2 ≤ a`), `massInner_plancherel_norm` (`⟨V_a,V_a⟩ = q^(a−1) + q^a`).

**The general statement (Tom 2026-09-15: "swing a bit more generalized") — `BrandtSerreTrace` + `BrandtMassLink`, PROVED 2026-09-15 (10/10 trio, own build).**
For any sequence of Brandt towers satisfying `EichlerTraceTower` with levels `p → ∞` and any
finitely supported coefficient (or pointwise-convergent coefficient sequence):
`(12/(p−1))·tr(A_c²) → ∑ c_m c_n massInner m n` (class-number part bounded independently of `p`,
`BrandtMassLink`: `tr(T_mT_n) = (p−1)/12·massInner m n + ∑_d d·classTerm`).  Consequence for the
octant forms on any fixed support: normalized coherent trace square and normalized orientation energy
both tend to the same mass form, so the octant ratio tends to `1` there; the `1/2` gain can come only
from teeth near the horizon.  This is Serre's Plancherel equidistribution for Brandt–Hecke eigenvalues,
read on trace squares.

Proved names: `BrandtMassLink.sum_massTerm_eq_massInner`, `waveTraceProduct_eq_massInner_add_class`;
`BrandtSerreTrace.hurwitzClassNumber_nonneg`, `levelHurwitz_abs_le`, `abs_classTerm_le`,
`normalized_trace_sq_tendsto_mass`, `forwardHorizonAmplitude_tendsto_one`
(`a₊(u) = 1/√(1+e^{−u})`), `reflectedHorizonAmplitude_tendsto_zero` (`a₋ = e^{−u/2} a₊`),
`completeHeckeOperator_ico_tendsto_mass`, `coherent_tendsto_mass`, `orientationEnergy_tendsto_mass`.
What remains for the lattice window is the horizon region: teeth `n` within a bounded ratio of `P`, where
`log(P/n)` stays bounded, the amplitudes do not separate, and the class-number terms at `N ~ P²` are of
mass size (`∑_s H(4N − s²) ~ 2σ₁(N)`).  The fixed-support theorem does not reach them.

**The horizon excess of the lattice window (2026-09-15, `LatticeWindowHorizonExcess`, 13/13 trio, own build, exit 0).**
`LatticeWindow.diagonalEnergy_latticeWindow` gives the tooth diagonal of the ENERGY orientation
(the finite Pólya packing `∑_{n<P} toothPolyaWeight`).  This module computes the tooth diagonal of the
COHERENT orientation and subtracts.  With `a₊² + a₋² = 1` and `(a₊ ± a₋)² = 1 ± 1/cosh(u/2)`
(`horizonAmplitude_mul`, `horizonAmplitude_sub_sq` proved here), the coherent diagonal exceeds, and the
difference diagonal falls short of, the packing by the same
`horizonExcess P f = ∑_{n ∈ Ico 1 P} toothPolyaWeight P f n / cosh (horizonDistance P n / 2)`.
The damping is archimedean, not a tail: `1/cosh(u/2) = 2e^{−u/2}/(1+e^{−u})`, and `e^{−u/2}` is the weight of
`poleMoment`, four times whose `Φ f²` moment IS the variance (`variance_eq_polyaVarianceCorrection`); on the
horizon-relative teeth `toothPolyaWeight` already carries `candidateKernel u = e^{−u/2}/(1−e^{−2u})` against the
same `weightedJump Φ f u`, so the excess is that Φ-jump packing with kernel `candidateKernel u / cosh(u/2)`.
Proved names: `coherentDiagonal`, `offDiagonalTraceSquare`, `coherentOffDiagonal`, `differenceOffDiagonal`,
`coherentHorizonTraceSquare_eq_diagonal_add_off`, `differenceTraceSquare_eq_diagonal_add_off`,
`horizonExcess_nonneg`, `horizonExcess_le_packing` (termwise, `cosh ≥ 1`), `latticeWindow_sq_mul_trace`,
`coherentDiagonal_latticeWindow`, `coherentHorizonTraceSquare_latticeWindow` (= packing + excess + off-diagonal),
`differenceDiagonal_latticeWindow`, and the exact finite identity `sixteenth_copyMoment_sub_four_energy`:
`(1/16)·copyMoment − 4·orientationEnergy = 4·horizonExcess + 2·(coherentOff − differenceOff)`.
Two limit corollaries, each conditional on the window's own (unproved) limits:
`four_polyaWeightedEnergy_le_variance_of_latticeWindowLimits` (`4E ≤ V`, from `horizonExcess ≥ 0`) and
`variance_le_eight_polyaWeightedEnergy_of_latticeWindowLimits` (`V ≤ 8E`, from `horizonExcess ≤ packing`).
The second is RH in Pólya form: the one-eighth is the `cosh ≥ 1` of the diagonal — the same content as the
already-proved finite `½·coherent ≤ energy`, now visible tooth by tooth.
STILL OPEN, unchanged: the two lattice-window limits themselves, and whether the off-diagonal Brandt
interference vanishes.  Nothing here touches the horizon region's class-number question.

**Which teeth interfere in the mass form (2026-09-15, `BrandtSquarefreeWindow`, 6/6 trio, own build, exit 0).**
Every summand of `massInner m n = ∑_{d ∣ gcd(m,n)} [m n/d² square]·d` has `d ∣ m` and `d ∣ n`, so `d² ∣ mn`, the
division is exact, and `mn = d²·(mn/d²)` is a square whenever any summand survives.  Hence
`massInner_eq_zero_of_not_isSquare`: the mass form is supported exactly on pairs with square product.
Corollaries: `massInner_eq_zero_of_primes` (distinct primes are mass-orthogonal, odd `q`-adic valuation) and
`massInner_eq_zero_of_squarefree` (distinct squarefree teeth, by factorization parity with exponents ≤ 1), and
`waveTraceProduct_eq_class_of_squarefree`: on distinct squarefree teeth coprime to the level, `tr(T_m T_n)` has
NO mass term — only the class-number sum, which `BrandtSerreTrace.abs_classTerm_le` bounds independently of `p`.
Consequence for the registered cross excess `X_f`: it is entirely a PRIME-POWER effect (`T_{q^a}` against
`T_{q^b}`, `a ≡ b mod 2`, and `q^a` against `r^b` with both exponents even).  Caveat, not a fix: simply dropping
the prime-power teeth also drops their share of the Pólya prime energy, so the diagonal identity changes; the
ledger's `V_a = T_{q^a} − T_{q^{a−2}}` basis keeps the teeth and orthogonalizes them instead.

**The Plancherel basis is mass-orthogonal everywhere (2026-09-15, `BrandtPlancherelWindow`, 4/4 trio, own build, exit 0).**
`massInner_primePow_distinct`: at distinct primes `gcd(q^a, r^b) = 1`, so the single summand is the square
indicator and `massInner (q^a) (r^b) = 1` exactly when BOTH exponents are even, else `0` — cross-prime
interference is real, not absent.  `massInnerV q s a b` is the four-term pairing of `V_a = T_{q^a} − T_{q^{a−2}}`
with `W_b = T_{s^b} − T_{s^{b−2}}`.  Proved: `massInnerV_eq_zero_of_ne` (same prime, `a ≠ b`: for `|a−b| ≥ 2` by
`massInner_plancherel_orthogonal` through a private `massInner_comm`; for `|a−b| = 1` every term dies on parity),
`massInnerV_eq_zero_of_primes_ne` (distinct primes: the four indicators cancel `1 − 1 − 1 + 1`, or all vanish), and
`massInnerV_self = q^{a−1} + q^a`.  So the `V`-basis diagonalizes the mass form over the whole index set, with
every prime power still present — the registered cross excess `X_f` is removed by the change of basis, not by
discarding teeth.  Sanity checks done by the filler: claim 1 at `a = b = 0` (`massInner 1 1 = 1`, non-vacuous) and
claim 3 at `q=2, a=2, b=3` (all four terms `0`).
STILL OPEN: the class-number remainder of the off-diagonal (the horizon question) and the two lattice-window
limits.  Nothing in this file touches either.

**A `V`-window has a diagonal mass Gram (2026-09-15, `BrandtVWindowGram`, 3/3 trio, own build, exit 0, no repair needed).**
`vWindowMassForm q β s = ∑_{a ∈ s} ∑_{b ∈ s} β a β b · massInnerV q q a b`.  On any finite support of exponents
`≥ 2`: `vWindowMassForm_eq_diagonal` (the double sum collapses to `∑_a β_a² (q^{a−1} + q^a)`, every cross term
killed by `massInnerV_eq_zero_of_ne`), `vWindowMassForm_nonneg`, and `eq_zero_of_vWindowMassForm_eq_zero` (the
Plancherel norms are strictly positive, so the MASS form has no null directions on its support).  Not to be confused with
`OctantTowerNull.exists_null_direction`, which produces a null direction of the FULL finite trace form (mass plus
class, at one level, by dimension count); the two statements are about different forms and neither implies the other.
So on the `V`-basis the registered cross excess `X_f` is removed as linear algebra, with every prime power kept.
Edge cases checked by the filler: empty support and singleton support.
STILL OPEN, unchanged: the class-number remainder of the off-diagonal (the horizon question), and the two
lattice-window limits.  The mass layer is now clean; nothing above bears on the class layer.

**On squarefree teeth the off-diagonal is nothing but class numbers (2026-09-15, `BrandtClassRemainder`, 4/4 trio, own build, exit 0).**
`offDiagonalTraceSquare_eq_sum_erase` (pure algebra, no hypotheses): the off-diagonal remainder of any window is
`∑_m ∑_{n ∈ erase m} c_m c_n · tr(T_m T_n)`.  `offDiagonalTraceSquare_eq_classRemainder`: if the coefficient
vanishes off the squarefree teeth then, by `BrandtSquarefreeWindow.waveTraceProduct_eq_class_of_squarefree`, that
double sum is EXACTLY `classRemainder p c = ∑_m ∑_{n ≠ m} c_m c_n ∑_{d ∣ gcd} d · classTerm p (mn/d²)` — no mass
term anywhere.  Composed with the horizon-excess identity, `sixteenth_copyMoment_sub_four_energy_classRemainder`:
`(1/16)·copyMoment − 4·energy = 4·horizonExcess + 2·(classRemainder(coherent) − classRemainder(difference))`.
`coprime_of_mem_Ico` stands on the existing `InvoluteQToP.eq_level_or_coprime_of_pos_le` rather than re-deriving it.
Wart to fix if this file is revisited: the composed theorem carries an unused `hsupp` hypothesis (the window's own
squarefree support); only the two derived coefficient supports `hsuppc`/`hsuppd` are used, and they should be
DERIVED from `hsupp` instead of assumed.
So for a squarefree-supported window every term of the octant defect is now explicit except the class sums.
STILL OPEN: whether `classRemainder` vanishes along the tower.  The crude termwise bound does not give it — near
the horizon `classBound (m n)` is of mass size.  That is the horizon question, unchanged.

**The class term splits into Eisenstein and cuspidal halves (2026-09-15, `ClassTermSplit`, 4/4 trio, own build, exit 0).**
`classTerm p N = untwistedClassSum N / 2 − twistedClassSum p N / 2`, definitional: `classTerm` filters strictly on
`s² < 4N`, so every argument `4N − s²` is positive and `levelHurwitz`'s `H(M)(1 − (−M|p))/2` branch applies termwise
(the `s² = 4N` boundary lives in `massTerm`).  `untwistedClassSum_nonneg`, `abs_twistedClassSum_le` (`|Legendre| ≤ 1`,
termwise), and `classTerm_nonneg_le_untwisted`: `0 ≤ classTerm p N ≤ untwistedClassSum N`.
The untwisted half is level-free (Eisenstein); the twisted half carries the level's character (cuspidal).
**Kronecker–Hurwitz in OUR convention, checked in Sage (2026-09-15, `sage/351_kronecker_hurwitz_our_convention.sage`,
receipt `_out/351_kronecker_hurwitz.jsonl`, 400/400 exact, zero mismatches):**
`untwistedClassSum N = ∑_{d∣N} max(d, N/d) + (1/6)·[N a square]`.  The `1/6` is forced by two convention shifts from
the classical `∑_{s²≤4N} H(4N−s²) = ∑_{d∣N} max(d,N/d)`: our `hurwitzClassNumber 0 = 0` (empty sum) where the classical
value is `−1/12`, and our strict `s² < 4N` range.  Hand check at `N = 4`: comb `= 61/6`, `maxdiv = 10`.
`RHClose/KroneckerHurwitz.lean` states this as the named property `KroneckerHurwitz` and proves what follows from it
(explicit divisor-sum form of every class term; `0 ≤ classTerm ≤ 2σ₁(N) + 1/6`), standing on the PROVED
`ClassicalRH.Confluence.RamanujanAnnihilator.min_add_max_divisor_sum`.  Shown absence for the general identity:
searched Mathlib whole-tree for "Hurwitz class", "class number", "binary quadratic", "Zagier", "Eichler", "Selberg",
"mock modular", "weight 3/2" — the only near hits are the Selberg SIEVE and a section heading in
`LegendreSymbol/Basic.lean`; SpherePacking has none; our trees carry only the five `kh_*` instances and prose.

**Working backward from the close: the width step with a SIGN instead of Cauchy–Schwarz
(2026-09-15, `FlankCrossSign`, 6/6 trio, own build, exit 0).**
`Main.riemann_hypothesis_of_step_closure` is the sharpest close the tree proves — base discharged
unconditionally by `TheClose.stability_unconditional_band`, residual `StepClosure c` alone.  Backward one
step: `FlankStep.stability_step` consumes its two clauses only through `flank_schur_nonneg`, whose
conclusion is `0 ≤ A + 2B + D`.  The interior term `A = W_{x₂}(g·χ)` is ALREADY nonnegative with no new
hypothesis (`isWindow_mul_cutoff` puts `g·χ` at the narrower level, `weilForm_eq_of_isWindow_le` makes the
form level-independent there).  So with `A, D ≥ 0` in hand, the Schur clause can be replaced by the sign
`0 ≤ B`.  NOTE: `0 ≤ B` and `B² ≤ A·D` are INCOMPARABLE — this is an alternative residual, not a weakening;
what it drops is any magnitude control on `B`.
Proved: `stability_step_of_cross_nonneg`, `StepConditionSign`, `stabilityAt_of_stepSign`,
`stabilityAt_rung_sign`, `stabilityHypothesis_of_base_and_stepSign`, `StepClosureSign`, and
`rh_of_stepClosureSign` — RH from the unconditional base with the signed step as the only residual.
Also extracted: `weilFormBilinear_eq`, the explicit polarized Weil form
`B(g₁,g₂) = 2M₀(g₁)M₀(g₂) + (1/π)∫₀^∞ ĝ₁ĝ₂k − 2Σ_{n≤x} Λ(n)n^{-1/2}·crossCorr(g₁,g₂)(log n)`,
which until now lived only as an internal `have` inside `PairGramExpansion.weilForm_pencil`'s proof.
That formula is the object any proof of the sign has to control: archimedean part against prime part, with
interior and flank supports disjoint except on the collar where `χ` turns over.
STILL OPEN: flank positivity and the cross sign at any rung.  This is a reformulation of the residual, not
a discharge of it.

**NEGATIVE, kernel-checked: the coherent trace square is NOT the double-shell covariance
(2026-09-15, `CoherentShellMatch`, 19/19 trio, own build, exit 0).**
CORRECTION to this ledger's own wording at lines ~788 and ~988 ("what remains is the arithmetic
identification of the coherent Hecke trace square with that explicit double-shell sum"): as objects that
identification CANNOT hold, and the reason is visible in the definitions.
`compactHorizonPairCovariance R P rho f = ½ ∑_n ∑_m w_n w_m (f(u_n) − f(u_m))²` is a PAIR-DIFFERENCE form —
Mathlib names this shape at `Combinatorics/SimpleGraph/LapMatrix.lean:82` (`lapMatrix_toLinearMap₂'`), the
graph-Laplacian quadratic form.  Its `n = m` summand vanishes identically and it annihilates every constant
profile.  `coherentHorizonTraceSquare S c = ∑_m ∑_n c_m c_n · tr(T_m T_n)` is a GRAM form `tr(A²)` whose
tooth diagonal is `packing + horizonExcess > 0` (`coherentDiagonal_latticeWindow`).  Verified by root from
the definitions before recording, not taken on the filler's word.
Proved in the kernel: `compactHorizonPairCovariance_eq_sum_erase` (covariance carried entirely by distinct
pairs), `compactHorizonPairCovariance_const` (kills constants), `constantProfile_match_forces_operator_zero`
(a constant-profile match forces the assembled all-tooth operator to vanish — no sign hypothesis),
`match_forces_diagonal`, `match_forces_packing_le` (a match would force the WHOLE Pólya packing to be
supplied by off-diagonal Brandt interference), `match_forces_classRemainder_eq_moments_sub_diagonal` (the
exact arithmetic a match demands), and a `norm_num` small case: two indices, unit weights, pair form `= 1`
with diagonal `0`, Gram diagonal `= 2`.
Consequence: any route through the covariance must FIRST center or subtract the trace square's diagonal, or
else read the covariance as the OFF-DIAGONAL target only.  The unproved interfaces that assume the match
(`AnthropicFLTTraceAdapter.BrandtCovarianceWeld.packetSum_eq_covariance`,
`JacquetLanglandsAdelicLift.CutTraceMatch`'s `hcovariance`, `OctantVarianceProfile.CanonicalCovarianceMatch`)
are all in that shape; none is unconditionally proved anywhere (shown: zero hits for an unconditional equality).
REGISTERED IDEA (not a verdict): `PhotonWardCentering` already makes the assembled coherent operator kill the
all-ones photon exactly.  A Ward-CENTERED Gram form annihilates constants, which is one of the two invariants
that separate the objects.  Whether centering also removes the diagonal obstruction is untested.
POSITIVE by-product, proved in the same file: `compactRadialPacking_eq_lebesgueSum` and
`compactRadialExcess_eq_lebesgueSum` show both are literal `horizonLebesgueTerm`s, so
`compactHorizonLebesgueSum_tendsto_of_natCofinal` applies verbatim, giving
`compactRadialExcess_tendsto_of_natCofinal` — the continuum limit for the horizon excess that
`LatticeWindowHorizonExcess` left open (compact-shell radial analogue; the prime part `Λ(n)/√n·J(log n)` is
NOT of shell-mass shape and is not covered).

**THE CARRIER IS NOT BUILDABLE TODAY — field-by-field sweep (2026-09-15, read-only audit).**
Every close on the Brandt/octant route is quantified over a `GoldenPrimeWaveFamily`.  Exhaustive inhabitant
sweep over `RHClose ClassicalRH RiemannHypothesis PrimeNumberTheoremAnd SpherePacking`, matching any
`def|noncomputable def|instance|abbrev|example` whose result type is the named structure:
`HeckeTower` 0, `InvolutedHeckeTower` 0, `HeckeEichlerMetric` 0, `GoldenOrbitFamily` 0,
`GoldenPrimeWaveFamily` 0, `BrandtHeckeCompatibility` 0; `BrandtSystem` 1 (`TowerSystem.B167System`, every
field by `decide` — the one genuinely complete Brandt object in the tree).
THE BLOCKER is `HeckeTower.T : ℕ → Matrix (Fin H) (Fin H) ℤ` (`RHClose/HeckeLOperator.lean:66`).  Only 11
literal indices exist (`B167`=T₂ `ClassicalRH/BrandtData.lean:51`; `B3..B15` `ClassicalRH/HeckeComposition.lean:63-189`;
`B11,B13` `RHClose/HeckeLiterals167.lean:32,50`).  The structural fields are proved only at instances:
`multiplicative` 4 (`HeckeComposition:210-220`), `recursion` 2 at `k=0` (`HeckeLOperator:448,452`), `nonneg` 4
(`:456-459`), `ward_prime` 5 primes (`:438-445`), `commute` 1 pair (`HeckeComposition:224`).  `level_photon`
for `W` has NO declaration anywhere though it is `decide`-shaped.  `HeckeEichlerMetric.eichler` is proved only
at `n = 2` (`BrandtData.lean:129`).  `waveA/waveB/waveA_level/cusp_trace_split` need the golden eigenform's
Hecke eigenvalue at every prime `Q ≤ P` and the `U_p` eigenvalue at the level — absent from every corpus.
`RiemannHypothesis/BrandtTowerWitness.brandtLevel167` carries NO Hecke content beyond `m = 2`: its `Tm` is
`scaffold_Tm167.choose`, and `RHClose/ScaffoldTmRetired.lean:53` proves that axiom vacuous.
LEVEL GENERALITY: no Brandt datum exists at ANY level other than 167.  `ClassicalRH/Routes/HeckeOperator.lean`
has `brandtMatrix (p q : ℕ) := sorry` with `axiom jacquet_langlands`, `axiom eichler_selberg_trace`.
Shown absence for general-level machinery — Mathlib terms searched: `Brandt` (1 hit, an author name),
`BrandtModule`, `Eichler`, `quaternion order`, `IsMaximalOrder`, `definite quaternion`, `HeckeOperator`,
`HeckeAlgebra`, `AtkinLehner`, `Shimura`, `modular curve`, `ternary quadratic`, `IdealClass` — all 0;
SpherePacking terms `Hecke`, `Brandt`, `Eichler`, `Quaternion`, `Gamma0`, `genus`, `newform` — all 0.
FRICKE/KREIN OBSTRUCTION, verified: `GoldenCycleWitness.W` has trace 11 (fixed `[0,1,2,3,5,9,10,11,12,13,14]`,
2-cycles `{4,6}`, `{7,8}`), so `KreinColorHalves.trace_character_eq_zero` rules out a `J = W` Krein grading on
the 15-dim module.  It obstructs NEITHER the carrier nor the live color halving: `KreinSwap` has zero instances
anywhere and `colorProjector` zero uses outside its file; the live halvings are index-level
(`KreinHeckeTwistedMoment.twistedTraceMoment`, killed by `σ : ℕ → ℕ`) and octant-copy-level (`ℕ × Octant`,
balanced 4/4 per face sign by construction).  The Fricke grading IS used, as the projector onto the 2-dim
golden plane (`FrickeOddGoldenTransport167:77`, consistent with `13 − 2 = 11`).
So the barrier is MISSING ARITHMETIC, not a no-go.  Registered opening: `RHClose/HomShellArithmetic167.lean:31`
identifies Brandt entries with reduced-norm shells in `QuaternionAlgebra ℚ (-1) 0 (-167)`, tied at norm 2 by
`HomShellFinite167.homShell_card_eq_brandt`.  If that construction generalizes in `n`, `T` stops being a list
of literals and becomes a definition.  Untested.

**The shell construction DOES generalize in `n` — but only two of the six Hecke laws come with it
(2026-09-15, read-only audit; answers the "Untested" opening registered above).**
GENERALIZES: the 225 Hom-lattice Grams are norm-independent (`HomShellData167.lean:140,148,152`:
`hessian`, `scaledInverse` with `H·R = 167•1`, `homBasis`, `latticeNorm`, plus `hessian_symmetric`,
`latticeNorm_pos:203`, `homBasis_det_ne_zero:246`), and `QuadraticShellBound.quadraticShell H target bound`
(`:213`) together with `mem_quadraticShell_iff_of_scaled_inverse` (`:235-245`) is ALREADY target-parametric —
the `4` in today's `homShell` (`September06HomShellFinite167Core.lean:47`) is a literal, not a limitation.
The arithmetic bridge `HomShellArithmetic167.normalizedReducedNorm_eq_quadraticValue_div_two` (`:78-81`) is
generic in the norm; only `mem_homShell_iff_normalizedReducedNorm_eq_two` (`:115`) and
`quaternionShell_card_eq_brandt` (`:146`) are hard-wired at 2.
TO WRITE THE DEFINITION, two missing pieces, neither needing quaternion theory: (a) a coordinate bound as a
FUNCTION of `n` satisfying `R k k · 2n < 167 · (bound k + 1)²` — an integer-sqrt lemma, `bound ≈ √n`; today
only literals at `target = 4` (`September06HomShellData167Cert7Row0.lean:11-14`); (b) the divisibility
`2·eichlerWeights j ∣ shellCard n i j` (the free action of the right order's unit group), or take values in ℚ.
Then `shellCard n i j := (quadraticShell (hessian i j) (2*n) (bound n i j)).card` is a TOTAL `ℕ → Matrix`.
WHAT THE DEFINITION BUYS: `nonneg` free (cardinality); `T_one` cheap (`r_ii(1) = 2w_i`, `r_ij(1) = 0`,
`decide`-shaped).  WHAT IT DOES NOT BUY: `ward_prime` (row sums `= σ₁(n)` — the Eisenstein/mass statement,
finite per `n`, not for all `n` without Eichler's theory), `multiplicative`, `recursion`, `commute` (classically
via ideal multiplication — precisely the absent order/ideal side), and `HeckeEichlerMetric.eichler` at every `n`.
NEAREST OF THE LAWS: the Eichler relation reduces to `r_ij(n) = r_ji(n)`, i.e. a norm-preserving bijection
`L_ij → L_ji` from quaternion conjugation — structural once the corpus exports "conj carries the `(i,j)` basis
to the `(j,i)` lattice".  That export does not exist; today the relation lives only at `n = 2`
(`ClassicalRH/BrandtData.lean:129`, `by decide`).
EXTERNAL CONFIRMATION (Sage, not Lean): `16_riemann_hypothesis/sage/68_brandt_theta_degree_form.sage:52-108`
builds the same objects and checks `B_n(i,j) = r_ij(n)/(2w_j)` in all 225 entries for `n ∈ {2,3,5,7,11,13}`,
with `r_ii(1) = 2w_i`, `r_ij(n) = r_ji(n)` for `n < 14`, row sums `σ₁(n)`, and the Eichler relation — THE SAME
225 HESSIANS FOR EVERY `n`.  `sage/162` repeats the diagonal case across 31 primes; `sage/124` checks `n ≤ 30`.
Shown absence for the order/ideal side: project trees `IsMaximalOrder`, `leftIdeal`, `idealClass`,
`representationNumber`, `maximalOrder`, `brandtShell`, `shellCount`, `normForm` — all 0; `QuaternionAlgebra`
appears only at `HomShellArithmetic167.lean:31,50,101`.  Mathlib: `Eichler`, `maximal order`, `quaternion
order`, `representation number`, `theta series of a lattice` — all 0; `SumFourSquares` proves Lagrange but
counts nothing.  SpherePacking: `Quaternion`, `Brandt`, `Eichler` — 0; its `thetaShell`/`thetaCoeff`
(`Dim24/.../ThetaSeries.lean:34,59`) are the right SHAPE but monomorphized to `ℝ²⁴`, and
`ClassicalRH/Confluence/QuaternaryTheta.lean:54-70` records that it cannot be imported at rank 4.
FEASIBILITY NOTE: as a definition nothing must compute, but any `decide`-checked value at index `n` faces a box
of ~`(2√n+1)^4` points per pair × 225 pairs (the `n = 2` run was 32,591 points), so kernel-checking against the
11 existing literals is plausible to `n ≈ 13` and heavy beyond.

**SECOND NEGATIVE: Ward centering does not rescue the covariance match (2026-09-15,
`WardCenteredMatch`, 15/15 trio, own build, exit 0).**  Tests the idea registered with the first negative.
ROOT CAUSE, and it is an index-set confusion: Ward centering annihilates the all-ones PHOTON vector of the
Brandt CLASS index `Fin H`; the covariance's Laplacian invariant is about constants in the SHELL/TOOTH index
`n`, which is what a profile `g (horizonDistance P n)` runs over.  `centering_kills_photon_but_not_toothConstants`
states both facts of the same centered operator at once.  Two-number illustration in the same file: the `K₂`
Laplacian `!![1,-1;-1,1]` kills the all-ones vector as an OPERATOR (`lapTwo_mulVec_ones`) and still has trace
square `4` (`lapTwo_traceSquare`).
PROVED: `centeredCoherentTraceSquare_eq_zero_iff` (the centered Gram vanishes iff the centered OPERATOR does —
a trace square is a squared norm in reciprocal-Eichler coordinates, so centering cannot change this);
`centeredCoherentTraceSquare_pos_of_toothConstant` (strictly positive on every nonzero tooth-constant profile,
unconditional — `HeckeTower.T_one` puts a `1` and `nonneg` a `≥ 0` on the diagonal, so `∑_{n ∈ Ico 1 p} T_n`
has a diagonal entry `≥ 1` and cannot cancel, `one_le_sum_realHeckeMatrix_diag`);
`no_centered_constantProfile_match_of_toothConstant` (outright `False` on those profiles).
THE DIAGONAL, exactly: `coherentDiagonal S (wardCentered c) = coherentDiagonal S c − μ·(2αc₁ − μ)·tr(T₁T₁)`,
and on the lattice window `= (packing + horizonExcess) − (1 + 1/cosh(u₁/2))·toothPolyaWeight p f 1 +
(α·w₁ − μ)²·tr(T₁T₁)`.  So the diagonal is reduced by EXACTLY ONE TOOTH (`n = 1`) and every tooth `n ≥ 2`
carries over verbatim (`coherentDiagonal_wardCentered_latticeWindow_ge`).  Surviving obstruction stated by
`centered_match_forces_diagonal` and `centered_match_forces_packing_sub_identityTooth_le`: a match would still
force the whole packing plus excess, less one tooth, to be supplied by off-diagonal Brandt interference alone.
SCOPE, stated plainly: `hconst` (tooth-constancy of the centered coherent coefficient) is a NAMED HYPOTHESIS,
not a claim about the lattice window; `tr(T₁T₁)` is left as `waveTraceProduct S 1 1`, positive but not
evaluated.  Nothing in `PhotonWardCentering` or `JacquetLanglandsAdelicLift` is weakened — centering remains
exactly the finite scalar equation those files prove; it is only shown not to be what this route needed.
Shown absence: no existing result anywhere compares a CENTERED Gram with the shell covariance (terms swept
across all five trees: `centered|centred|centering|centring`, `lapMatrix|laplacian`,
`gram|trace_completeHeckeOperator_sq|coherentDiagonal|horizonExcess|coherentOffDiagonal`, `wardCentered`).
Nearest neighbours are `JacquetLanglandsAdelicLift.CenteredHorizonCutTraceMatch` (takes the match as a
hypothesis field) and `HeckeEnergyGram.laplacianGram` (a different, Hecke-Laplacian object).
TOOLING NOTE: `*ᵥ` is SCOPED notation in namespace `Matrix`; without `open Matrix` it silently reparses as a
subscript term and fails with "elaboration function for Mathlib.Tactic.subscriptTerm has not been implemented".

**`T` IS NOW A TOTAL FUNCTION (2026-09-15, `BrandtShellMatrix`, own build exit 0, 8/8 anchor declarations
verified pure trio BY ROOT).**  The eleven literal Brandt matrices are replaced by a definition valid at every
index, from data already in the tree.
`shellBound (n) k = ⌊√(2n·maxDiag k / 167)⌋` with `shellBound_cutoff` proved for ALL `n` (elementary
`Nat.sqrt` arithmetic, no quaternion theory, no appeal to the stored `n = 2` bounds);
`shellCard n i j = (quadraticShell (hessian i j) (2n) (shellBound n)).card` with completeness `mem_shell_iff`
at every index, and `mem_shell_iff_normalizedReducedNorm` tying it to `HomShellArithmetic167`'s norm bridge;
`brandtShellMatrix (n) : Matrix ClassIndex ClassIndex ℚ := shellCard n i j / (2·eichlerWeights j)`.
ANCHORED BOTH ENDS: `brandtShellMatrix_two_eq_B167` (agrees with the existing literal at `n = 2`, via
`shell_two_eq_homShell`, proved by `Finset.ext` from the two completeness lemmas — NO enumeration needed) and
`brandtShellMatrix_one : brandtShellMatrix 1 = 1`.  `brandtShellMatrix_nonneg` is free.
ℚ-VALUED ON PURPOSE: `2·eichlerWeights j ∣ shellCard n i j` is the unit-group fact and is NOT assumed — it is
stated as the named `Prop` `ShellDivisibility`.  Likewise `ShellMultiplicative`, `ShellRecursion`,
`ShellCommute`, `ShellWardPrime` are named Props only, not attempted.
SO THIS DOES NOT INHABIT `HeckeTower`, which needs `Matrix … ℤ` plus multiplicativity, recursion, commutation
and Ward.  `GoldenPrimeWaveFamily` still has no inhabitant.  What changed is the blocker: from "no definition
exists" to "four laws and a divisibility".
Filler notes worth keeping: `Nat.sqrt` does NOT kernel-reduce (well-founded recursion; `decide` gets stuck on
`(...).sqrt.beq 1`), so the `n = 1` counts are kernel-checked on an explicit tight `unitBound` and transported
by completeness; all 225 pairs in ONE `decide` times out (>300s measured), split into 15 row theorems on the
corpus's own `fin_cases` pattern (32,591 stored-box points ≈ 7.3 min vs 8,851 tight points ≈ 2 min).
Independent confirmation of the `n = 1` claim by a separate Python path over the same `hessian` data: diagonal
cards `[4,2,2,2,2,2,2,2,2,2,2,6,2,2,2] = 2·eichlerWeights`, all off-diagonals 0, unchanged when every box is
enlarged by +2.
PROCESS NOTE, recorded because it bears on trust in filler reports: the delivered file contained ZERO
`#print axioms` lines despite the report pasting 28 verbatim prints.  Root appended the print lines and
re-elaborated; the eight anchor declarations then printed `[propext, Classical.choice, Quot.sound]` with no
`sorryAx` and no errors.  The single `sorry` grep hit is prose at line 42.  Receipts in this entry are root's
own, not the filler's.

**THE EICHLER RELATION AT EVERY INDEX (2026-09-15, `ShellEichlerSymmetry`, 11/11 trio, own build exit 0,
receipts re-elaborated BY ROOT).**  The tree had `B167 * D167 = D167 * B167ᵀ` at `n = 2` only
(`ClassicalRH/BrandtData.lean:129`, `by decide`).  Now, for the shell definition, at EVERY `n`:
`shellCard_symm : ∀ n i j, shellCard n i j = shellCard n j i`;
`eichlerWeights_mul_brandtShellMatrix : (w_j : ℚ) * brandtShellMatrix n i j = (w_i : ℚ) * brandtShellMatrix n j i`;
`brandtShellMatrix_mul_weightDiag : brandtShellMatrix n * weightDiag = weightDiag * (brandtShellMatrix n)ᵀ`
— i.e. `T_n D = D T_nᵀ`, the index-`n` form of the stored literal, specializing back to it at `n = 2` over ℚ.
METHOD: `Finset.card_nbij'` with `z ↦ shellConj j i *ᵥ z` and inverse `shellConj i j *ᵥ ·`, membership
transported at both ends by `mem_shell_iff`.  NO SHELL IS EVER ENUMERATED and the proof is uniform in `n` —
`n` enters only as the target `2n`.  `shellBound` never reaches a `decide` (the `Nat.sqrt` trap); the 30
`decide`s are pure 4×4 integer matrix identities, as 15 private row theorems.
STEP-1 NEGATIVE, exhaustive not exploratory: a FIXED conjugator does not exist.  Any fixed `U` must lie in
`Aut(hessian 0 0)`, a group of order 32 (computed twice independently: PARI `qfauto` closure, and a PARI-free
brute force over the certified coordinate box); none of the 32 satisfies the congruence at pair `(0,3)`.  The
natural candidate `(re,i,j,k) ↦ (re,−i,−j,−k)` fails too — an exhaustive sweep of all 384 signed coordinate
permutations leaves 0 valid across the 225 pairs.  Cause is structural: `homBasis i j` is reduced pair by
pair, so a conjugator is pinned only up to `Aut`, and the 225 local choices cannot be aligned.  What works is
the PER-PAIR table `shellConj`, 225/225, all entries in `{−1,0,1}`, all with `det = 27889 = 167²`, with
`shellConj_congr` (`Uᵀ·hessian i j·U = hessian j i`) and `shellConj_mul` (`shellConj i j * shellConj j i = 1`)
kernel-checked.  Provenance: the table came from PARI `qfisom`, but BOTH defining properties are re-proved
in-kernel, so a wrong table could not have compiled.
FRAMING CORRECTION (root's error, caught by the filler): this is NOT one of the five named `Prop`s of
`BrandtShellMatrix` (`ShellDivisibility`, `ShellMultiplicative`, `ShellRecursion`, `ShellCommute`,
`ShellWardPrime` — all five remain untouched and open).  It is a sixth law, and what it discharges is the
content of `HeckeEichlerMetric.eichler` (`RHClose/InvoluteQToP.lean:174-180`), which demands the relation at
every `n` and which the tree previously had only at `n = 2`.
SCOPE, unchanged from `HomShellArithmetic167`: this concerns the 225 SAVED bases; it does not assert they
exhaust the right-ideal classes of a maximal order.
CORROBORATION (receipt 68, numerical, [READ]): `sym_err = 4.44e-16`, and `theta_match_over_225_div_2wj` is
225/225 at degrees 2,3,5,7,11,13 versus 221/219/217/215/209/209 under the `w_i` normalization — which is
exactly why `2·w_j` is the right divisor in `brandtShellMatrix`.

**THE SHELL MATRIX IS ℤ-VALUED, AND MY OWN `Prop` WAS FALSE (2026-09-15, `ShellDivisibility`, 23/23 trio,
own build exit 0, receipts re-elaborated BY ROOT).**
REFUTATION FIRST: `BrandtShellMatrix.ShellDivisibility` as root stated it (`∀ n i j`) is FALSE, and
`not_shellDivisibility` proves it.  `shellBound 0 = 0`, the forms are positive definite, so the index-zero box
is the single zero vector: `shellCard 0 i j = 1` at all 225 pairs and `2·w_j ∤ 1`.  This is the classical
normalisation — the theta series of `L_ij` has constant term `1`, and Brandt's `B(0)` is not a shell count.
A Sage census (PARI `qfminim`, all 225 pairs, `n = 0…8`, cross-checked against the stored `B167` at `n = 2`:
225/225) found EXACTLY 225 divisibility failures, every one at `n = 0`, none at `n ≥ 1`.
PROVED: `shellDivisibility_of_pos : 1 ≤ n → (2·w_j : ℤ) ∣ shellCard n i j`, and hence
`brandtShellMatrixInt (n) : Matrix ClassIndex ClassIndex ℤ` with `brandtShellMatrixInt_cast` (agrees with the
ℚ version for `n ≥ 1`), `brandtShellMatrixInt_one : = 1`, and the anchor
`brandtShellMatrixInt_two = ClassicalRH.BrandtData.B167` — over ℤ, no division left.
METHOD: `card_dvd_of_free_iterate`, a Finset orbit count written from scratch because Mathlib has none usable
here (`MulAction.card_orbit_mul_card_stabilizer_eq_card_group` needs a `Group` acting on a `Fintype`;
`card_modEq_card_fixedPoints` gives only `mod p`, useless for the order-4 column).  Strong induction: peel one
orbit of exactly `m` points, recurse on the complement, invariant because the map is injective on the set.
Freeness WITHOUT determinants (`Matrix.det` is the same kernel-reduction trap as `Nat.sqrt`): a `U^k`-fixed
vector is 2-torsion when some power of `U^k` is `-1`, and 3-torsion when `U⁴+U²+1 = 0` — the order-3 case,
column 11, where no power is `-1`.  Both are pure ℤ-module facts.
COLUMNS: the thirteen classes of weight 1 need no data at all (`z ↦ -z`, free on nonzero vectors); `j = 0`
uses `unitAuto0` with `U² = -1`; `j = 11` uses `unitAuto11` with `V² = V - 1` (primitive sixth root,
`V³ = -1`).  Congruences and identities by `decide`, split per column, never 225 at once.
`n` enters ONLY through `0 ∉ shell`, i.e. only through `1 ≤ n` — the argument is otherwise uniform.
PROVENANCE, verified four ways: PARI `qfauto` on the stored Grams closed to the full group and filtered; then
re-parsed from the script-emitted Lean text; then re-parsed OUT OF the finished Lean file and re-checked on 9
properties, 15/15 each, including `det(U^k − I) ≠ 0` for every proper `k` (an independent confirmation of the
freeness the Lean proof obtains by algebra); then `decide` in the kernel.  The search also reproduced
`|Aut(hessian 0 0)| = 32`, matching `ShellEichlerSymmetry`'s twice-computed value.
CONSEQUENCE for the carrier: `T` is now a ℤ-valued total function with `T₁ = 1`, `T₂ = B167`, the Eichler
relation at every `n`, and nonnegativity.  `HeckeTower` still needs `multiplicative`, `recursion`, `commute`,
`ward_prime` — all four untouched, and `ShellDivisibility`'s corrected form is `ShellDivisibilityPos`.
Scratchpad receipts (not project files): `scratchpad/{aut_search.sage,aut2.sage,aut3.sage,verify_final.sage}`.

**THE MISSING QUATERNION ARITHMETIC EXISTS AND COMPILES HERE (2026-09-15, verified by root, own runs).**
CORRECTION of a false absence claim made earlier today: root reported that quaternion orders, Eichler orders
and ideal-class theory "exist in no tree and not in Mathlib".  That was wrong, and Tom caught it.  The sweeps
covered `RHClose/ ClassicalRH/ RiemannHypothesis/ PrimeNumberTheoremAnd/ SpherePacking/` and Mathlib but NOT
`thesis_final/16_riemann_hypothesis/external/anthropic_flt_selected_2026_09_12`, which is in this repository.
Upstream is `https://github.com/anthropics/fermats-last-theorem` at commit
`aa2d8b34692b16c70f699536de0d8e75b9a3e9ef` (60,475 kernel-checked modules, Apache-2.0; the vendored bundle is
a 57-file reading selection whose own README says it is NOT a buildable package — 23 imported modules are
absent from it and were fetched from the pinned commit).
PORTED AND COMPILED IN THIS PROJECT, under our Mathlib 4.28 with NO source edits (their lakefile's options are
all that is needed: `maxHeartbeats 4000000`, `synthInstance.maxHeartbeats 400000`; the FLT tree itself is built
on Lean 4.33.1 / Mathlib v4.33.0, so the toolchain gap root reported as a blocker is NOT one for this layer):
`Def_QuaternionAlgebra_Order`, `Def_Submodule_FiniteAdeleBox`, `Def_QuaternionAlgebra_Order_FiniteIdele`,
`Def_Submodule_LocalBox`, `Def_QuaternionAlgebra_EichlerOrder`, `Def_QuaternionAlgebra_ReducedNorm`,
`Def_QuaternionAlgebra_ClassSetHecke`, `Def_ModularCurve_ComponentGroup`, `Def_CerednikDrinfeld_Ribbon`,
`Def_CerednikDrinfeld_ClassSetGraph` — ten modules, oleans in `.flttmp/FLTPortProbe/`, sources staged in
`RHClose/../FLTPortProbe/`.  Only failure encountered was a typeclass-synthesis heartbeat timeout, fixed by
their own option values, not by touching the mathematics.
WHAT IS NOW AVAILABLE (root elaborated a probe and read the types):
`QuaternionAlgebra.ClassSet U` — the ideal class set of an order's finite-idele stabilizer;
`classSetVertexHecke N Λ R ℓ : Matrix (ClassSet R.finiteIdeleStabilizer) (ClassSet R.finiteIdeleStabilizer) ℤ`
— an INTEGER matrix indexed by the ideal class set, one per prime: a Brandt matrix in FLT's coordinates;
`classSetEdgeHecke`, `primeHeckeSet`, `levelHeckeSet`, `heckeKernel`, `classSetHeckeMatrix`, `IsEichlerOrder`,
`meetOrder`; and `ClassSetHeckeLaws N q Λ R n`, whose four conjuncts are COMMUTATION of the edge Hecke
matrices, COMMUTATION of the vertex Hecke matrices, degeneracy equivariance, and kernel stability.
The theorem `CerednikDrinfeld.classSetHeckeLaws_of_isEichlerOrder_meetOrder` derives all four from
`IsMaximalOrder Λ`, `IsEichlerOrder R N`, `IsDefiniteRamifiedExactlyAt a b q'`, and `n ∈ primeHeckeSet R q`.
BEARING ON THE CARRIER: `ShellCommute` is one of the four laws `HeckeTower` needs, and commutation of Hecke
matrices on the ideal class set is exactly what this theorem supplies — for a quaternion algebra ramified at a
prime, which is our `B₂(167)` setting (definite, ramified exactly at 167).  NOT YET DONE and not to be assumed:
identifying `ClassSet` for our 15 classes with `ClassIndex`, and `classSetVertexHecke` with
`brandtShellMatrixInt`.  That identification is the next real brick, and until it exists none of these laws
attaches to the shell matrix.

**THE COMMUTATION LAW IS NOW PROVED IN THIS PROJECT, FROM THE FLT SOURCE (2026-09-15, built and
axiom-checked by root).**  `QuaternionAlgebra.IsOrder.commute_classSetHeckeMatrix_of_subset_primeHeckeSet_of_coprime`
compiles here and prints `[propext, Classical.choice, Quot.sound]` — pure trio, NO `sorryAx`.
STATEMENT (root read the elaborated type): for an order `Λ` in `QuaternionAlgebra ℚ a 0 b`, coprime `ℓ`, `ℓ'`,
and Hecke sets `T ⊆ primeHeckeSet Λ ℓ`, `T' ⊆ primeHeckeSet Λ ℓ'` that are two-sided invariant under
`Λ.finiteIdeleStabilizer` and have finite class images,
`Commute (classSetHeckeMatrix Λ.finiteIdeleStabilizer T) (classSetHeckeMatrix Λ.finiteIdeleStabilizer T')`.
That is exactly the content of `BrandtShellMatrix.ShellCommute` at coprime indices, in FLT's coordinates.
HOW IT WAS OBTAINED: the transitive closure of this theorem is only 21 modules (measured, not guessed).  Twenty
built unmodified under our Mathlib 4.28 with the FLT lakefile's own options (`maxHeartbeats 4000000`,
`synthInstance.maxHeartbeats 400000`).  The twenty-first, its `P2M/Sol` proof module, failed on ONE missing
instance — `Decidable (Ideal.span {↑ℓ} = ⊥)`, needed for a `dif` in the DEFINITION `placesOf` — and compiled
after adding a single line, `open scoped Classical`, to our staged copy.  No mathematics was altered.  The two
`declaration uses sorry` warnings seen before that fix were downstream of the failed instance and are gone, as
the pure-trio axiom print confirms.
CAUTION ON SCALE: the closure of the FULL `classSetHeckeLaws_of_isEichlerOrder_meetOrder` theorem is NOT small.
A blind closure fetch from the pinned commit staged 1,823 files (~32 MB, untracked, in `FLTPortProbe/`,
`Theorems/`, `P2M/`) and was still reporting hundreds of missing modules per round — pulling one theorem out of
a 60,475-module repository drags a large fraction of it.  The 21-module narrow closure is what should be kept;
the rest should be pruned on Tom's word.
WHAT THIS DOES NOT YET DO: nothing attaches this to `brandtShellMatrixInt`.  That needs (a) an `IsOrder`
instance for the 167 quaternion order in FLT's terms, (b) an identification of our `ClassIndex` (the 15 Brandt
classes) with `ClassSet Λ.finiteIdeleStabilizer`, and (c) an identification of `brandtShellMatrixInt n` with
`classSetHeckeMatrix` at the matching Hecke set.  Until (a)-(c) exist, the commutation law and the shell matrix
are two unconnected objects in the same project.

**THE FLT LAYER IS NOW PART OF THIS REPOSITORY'S BUILD (2026-09-16, root's own runs).**
`lakefile.toml` gains one additive entry, `[[lean_lib]] name = "FLTPort"` with
`leanOptions = { autoImplicit = false, maxHeartbeats = 4000000 }`; the per-file
`set_option synthInstance.maxHeartbeats 400000` is in the 21 sources because Lake rejects that option
name in `leanOptions` (it demands a `weak.` form and then doubles the prefix — dead end, in-file works).
`FLTPort.lean` is the umbrella importing all 21 modules.  `lake build FLTPort` → **Build completed
successfully (8048 jobs)**.
IMPORTABLE FROM OUR NAMESPACE, not merely co-resident: `RHClose/FLTBridgeProbe.lean` imports the theorem
module and resolves `QuaternionAlgebra.IsOrder.commute_classSetHeckeMatrix_of_subset_primeHeckeSet_of_coprime`,
`CerednikDrinfeld.ClassSetHeckeLaws`, `QuaternionAlgebra.ClassSet`, `QuaternionAlgebra.IsEichlerOrder`;
`lake build RHClose.FLTBridgeProbe` → 8047 jobs, success, commutation theorem `[propext, Classical.choice,
Quot.sound]`.
HOUSEKEEPING: the blind closure fetch's 1,802 surplus files were MOVED (not deleted) to
`/tmp/flt_staged_extra/`; only the 21-module closure remains, consolidated flat under `FLTPort/` with imports
rewritten to the `FLTPort.` prefix.  Provenance of every file is the pinned commit
`aa2d8b34692b16c70f699536de0d8e75b9a3e9ef` of `anthropics/fermats-last-theorem`, Apache-2.0; the only edit to
any FLT source is the added `set_option` line and, in the one `Sol` module, `open scoped Classical`.

**THE LIVE PATHS ARE ONE STATEMENT IN FOUR COORDINATE SYSTEMS (2026-09-16, `LivePathBridge`, 4/4 trio,
re-elaborated by root).**  Composition only — no new mathematics, every step already in the tree, routed
through RH as the hub: `sharpGap_iff_groundEnergy_nonneg` (`SharpGap ↔ ∀ x > 1, 0 ≤ groundEnergy x`),
`sharpGap_iff_gseq_nonneg`, `sharpGap_iff_limit_nonneg` (`SharpGap ↔ 0 ≤ L` for any limit `L` of `gseq`),
`groundEnergy_limit_nonneg_iff_polyaGap`.
WHY IT MATTERS: `groundEnergy x` is the Rayleigh infimum of `weilForm x` over windows, and on the Pólya core
`weilForm x (Φ·f) = polyaWeightedEnergy f − (1/8)·variance f`.  So the SIGN OF `lim gseq` IS the one-eighth
inequality: the ground-energy path's missing exact number and `SharpGap` are the same functional in different
coordinates.  The Brandt/octant work is therefore not a separate path — on that side the one-eighth was shown
to come from `cosh ≥ 1` TERMWISE on the tooth diagonal (`LatticeWindowHorizonExcess.horizonExcess_le_packing`),
an exact structural fact rather than an estimate, which is the shape §4 says must do the closing.
NOT ATTEMPTED, and recorded as a false step if taken: a direct analytic bridge from the Rayleigh quotient to
the Pólya functionals.  `weilForm_polya_mul_nonneg_iff_gap` covers only windows of the form `Φ · f`, not the
whole window class; the composition above goes through the proved `↔ RH` equivalences instead.
RESIDUAL, unchanged and now stated in shared objects: `gseq_antitone` / `groundEnergy_antitone` is the antitone
half of the `SpherePacking/ModularForms/FG/Inequalities.lean` template (antitone ratio + exact boundary value);
THE EXACT LIMIT VALUE is what is missing.  On the Brandt side the same residual reads as the two lattice-window
limits.  Pre-existing tree state noted honestly: `RiemannHypothesis/ExplicitFormula.lean` carries a `sorry`
warning in the dependency cone; the absence of `sorryAx` in all four axiom prints shows none of these four
theorems depends on it.

**NEW REF READ (2026-09-16): Gordon, "A computer-assisted upper bound for the de Bruijn–Newman constant"
(`Refs/_inbox/dbn-upper-bound.pdf`, September 2026).  It does NOT advance our door.**
CLAIM: `Λ ≤ B = 3885632262767861213460393068710302759/24646172707879668706230182733520000000
= 0.15765661909549060676… < 0.158`, by an explicit piecewise-affine barrier for the squared imaginary parts of
the zeros of the heat deformation, with a 12,666-row finite barrier certificate, three-probe source estimate,
density lower bound and log-derivative jet bound; finite-RH input is Platt–Trudgian (height `3·10¹²`).  The
paper states in its own §1: "The theorem is a positive upper bound; it does not prove RH."
WHY IT CANNOT CLOSE ANYTHING HERE: RH needs `Λ ≤ 0` and Rodgers–Tao proved `Λ ≥ 0`, so RH ⟺ `Λ = 0`; every
upper bound above zero is on the wrong side.  `RHClose/DeBruijnStrip.rh_of_lambda_nonpos''` needs `Λ ≤ 0`, not
a smaller positive bound.
NORMALISATION, checked against the ledger's own catch (`Λ_RT = 4·Λ_ours`): Gordon uses the Polymath kernel
(`e^{9u}`, `e^{5u}`, `e^{4u}` inside `Φ`), ours is Pólya's/KKL's (`e^{9u/2}`, `e^{5u/2}`, `e^{2u}`).  So his
`0.1576` is `0.0394` in our units, against our kernel-proved `DeBruijnStrip.lambda_le_eighth` = `0.125` ours
(= `0.5` RT, i.e. de Bruijn's classical bound).  His bound is genuinely sharper; it is still positive.
HIS LEAN COMPANION (`github.com/stefangordon/dbn-upper-bound`, `lean/`): modules `Audit`, `GateChecker`,
`FieldTransfer`, `ProfileChecks`, `Head`, `ZeroCount`, `HermiteRoots`, `HermiteForward`, `Approximation`,
`GammaEstimate`, `ConfineApprox`, `Confinement`, `ZetaBounds`, `VonMangoldtSeries`, `HeatIdentity`; three
interfaces (`lambda_le_bound_of_remaining`, `…_of_polymath_and_profiles`, `…_of_approximation`) and its own
listed unproved assumptions (`EnlargedApproximation`, `FiniteRH`, `BoundaryMainTermBound`, 26 source floors,
density/jet comparisons).  Its README states there is NO Newman monotonicity, NO Laguerre–Pólya class, NO
Hermite–Poulain, NO real-rootedness preservation under heat flow, and NO limits of real-rooted polynomials.
Its `HermiteRoots`/`HermiteForward` serve the backward-evolution multiplicity step, not the classification.
CONSEQUENCE FOR OUR DOOR, unchanged: the remaining citation is `hcl` in
`NewmanMonotone.newmanMonotone_of_approx_of_realRooted` — that every `t ∈ RealRootedTimes` has
`RealRootedApprox (H t)`, i.e. the Hadamard/Laguerre–Pólya direction (a real-rooted entire function of order 1
is the locally uniform limit of its partial products).  Absent from every corpus, and absent from this ref too.

**A GENUINELY IMPROVED UNCONDITIONAL GROUND-ENERGY FLOOR (2026-09-16, `GroundEnergyFloor`, 14/14 trio,
0 sorry, re-elaborated by root).**  §3 recorded that the tree's only lower bounds were `neg_kappa_le_groundEnergy`
and `LevyFloor.groundEnergy_ge_levyFloor` (`4/√x − κ(x)`), both negative and decaying.  New:
`groundEnergy_ge_shiftFloor : ∀ x > 1, ∀ k ≥ 1, 4·exp(−log x/(2k))/k² − GroundState.kappa x ≤ groundEnergy x`.
LIKE FOR LIKE, checked by root: the subtracted term is the SAME `GroundState.kappa x = 2·combMass x − archKernel 0`
as `LevyFloor.lean:116`, and `shiftFloor_one` proves `k = 1` reproduces `4/√x` EXACTLY — so the new bound is
never worse, and `k = 2` first beats it at `x = 256`.  Kernel-proved sample: `groundEnergy_ge_shiftFloor_exp_sixteen`
with `levyFloor_lt_shiftFloor_exp_sixteen` (at `x = e^16`, `3.38e−2` against `1.34e−3`, a factor ≈ 25).
Optimising `k = ⌈log x/4⌉` gives `groundEnergy_ge_logSquareFloor`:
`64·e^{−2}/(log x + 4)² − κ(x) ≤ groundEnergy x` — THE POSITIVE PART'S DECAY IMPROVES FROM `x^{−1/2}` TO
`(log x)^{−2}`.  Caveat recorded: that closed form is weaker than `4/√x` below `x ≈ 10⁴`; the `∀ k` statement
dominates everywhere and is the one to quote.
MECHANISM, new to the tree (searched, 0 hits): telescoping.  With `Δ_u g = g − g(·+u)`, writing
`g − g(·+ku) = ∑_{j<k} (Δ_u g)(·+ju)`, the pointwise `(∑ a_j)² ≤ k·∑ a_j²` plus translation invariance gives
`‖Δ_{ku} g‖² ≤ k²‖Δ_u g‖²`; and when `k·u > log x`, `FlankStep.autocorr_eq_zero_of_lt` makes the left side
EXACTLY `2‖g‖²`.  Hence `mass_sub_autocorr_ge : log x < k·u → mass g / k² ≤ mass g − autocorr g u`.  Both
existing floors use the window's support only on the ray `u > log x`; this reaches down to `u > log x/k`.
No Fourier analysis, no integral Cauchy–Schwarz, no square root.
IT DOES NOT REACH ZERO, so it is NOT RH: `logSquareFloor_neg` proves the bound is strictly negative for every
`x ≥ 2`, under one NAMED undischarged hypothesis `archKernel 0 ≤ −2` (true value `Re ψ(¼) − log π ≈ −5.3722`;
the tree still has no certified digamma evaluation — the same obstruction `BandKernel` records).  `combMass_pos`
is proved outright rather than assumed.  At `x = e^16`: `κ ≈ 1.19e4` against a positive part of `3.4e−2`.
THE BLOCKER, named: the prime comb, still discarded (`LevyFloor.comb_discarding_cap`).  Reaching `0` requires
`∑_{n≤x} Λ(n)n^{−1/2} A_g(log n) < S_x‖g‖²` — control of the autocorrelation at DISCRETE points, which no
telescoped or integrated bound can supply.
ROOT'S OWN SUGGESTION PROVED VOID, not merely abandoned: retaining the discarded `2·poleMoment(g)²` cannot
raise the infimum.  `exists_window_poleMoment_zero` constructs at every level a window (a difference of nested
bumps) with `poleMoment g = 0` and `mass g > 0`, and `groundEnergy_le_poleFree_quotient` bounds the Rayleigh
infimum above by a quotient in which the pole square contributes exactly `0`.  The pole moment is a linear
functional whose kernel meets the window class in a set of nonzero mass — which is WHY both existing floors
discard it.
NON-CIRCULARITY, verified by root rather than asserted: every axiom print is the bare trio.  Had any step
routed through `TheSwing.stability_iff_rh` or `WeilForm`'s cited `weil_criterion_windows`, that axiom would
appear in the prints; it does not.
FORWARD: `KappaNoncollapsing.rh_of_kappaLaw` gives RH from ANY bound of the form `C·e^{−αx} ≤ groundEnergy x`.
The new floor is of the right SHAPE but the wrong SIGN; closing the gap is exactly the comb term above.

**THE COMB WAS NEVER THE OBSTRUCTION — THE CAP IS ARCHIMEDEAN (2026-09-16, `CombTelescope`, 30/30 trio,
0 sorry, re-elaborated by root).**
The pointwise bound `GroundEnergyFloor.mass_sub_autocorr_ge` IS control of `A_g` at discrete points, so it
applies to the prime comb, which evaluates `A_g` at `log n`.  Proved: `autocorr_le_of_gt`, `primeComb_le_split`
(`primeComb x g ≤ ‖g‖²·(S_x − (S_x − S_{x^{1/k}})/k²)`), and `groundEnergy_ge_combTelescopeFloor` — where the
tree previously had only `combEnergy ≥ 0`, there is now a POSITIVE floor `C_x(g) ≥ 2‖g‖²(S_x − S_{x^{1/k}})/k²`.
Also `groundEnergy_ge_halfMassFloor`, which finally consumes `SupportOverlapBound.two_abs_tailPrimeComb_le_mass_mul_tailPrimeWeight`
(proved long ago, never used outside `Gate.lean`'s axiom prints) and is the strongest floor in the file.
MEASURED RECOVERY (sieve over every `n ≤ x`, not asymptotics).  At `x = e^16`, deficit `κ = 11924.05`:
discard-comb `−11924.02`; telescope at its best `k = 2`, `−8997.74` (24.55%); half-mass `−6071.45` (49.10%);
FULL comb recovery `−5.3383`.  At `x = e^18` (`κ = 32411.58`): `−32411.55`, `−24398.64` (24.73%),
`−16385.73` (49.45%), `−5.3457`.  The telescope recovers a quarter of the comb (→ exactly 1/4 as `x → ∞`),
the half-mass bound a half.  Every stage is negative.
THE STRUCTURAL FINDING, verified by root from the statements: write the floor as `A_k + R − κ(x)` with
`κ(x) = 2S_x − k(0)`.  `pointwise_recovery_le` shows ANY recovery from nonnegative pointwise coefficients
satisfies `R ≤ 2S_x`, with full recovery at `c ≡ 0`; and at full recovery the `2S_x` CANCELS IDENTICALLY,
leaving `A_k + k(0)` — a constant with no `x` in it.  `archBudget_lt_four` proves `A_k < 4` for every `k ≥ 1`
and every `x > 1`.  So `fullRecoveryFloor_neg`: even with the entire prime comb recovered the floor is negative,
by `≈ 1.37`, at every width.  **The `−2S_x ≈ −4√x` deficit that `LevyFloor.comb_discarding_cap` blames is NOT
what kills this route.**  The binding constraint is archimedean: at most `4` per unit mass against
`|k(0)| = |Re ψ(¼) − log π| ≈ 5.3722.`  Closing it needs an archimedean floor above `−k(0)`, or genuinely
NEGATIVE `c_n` (true cancellation, not domination) — which no Cauchy–Schwarz-type estimate can supply.
SCOPING CORRECTION made by the filler against root's own overclaim: half-mass dominates the telescope
UNCONDITIONALLY only at `k = 2` (`combTelescopeFloor_le_halfMassFloor`); uniformly in `k ≥ 2` it holds only
under the NAMED hypothesis `2·S_{√x} ≤ S_x` (`..._of_root_small`), which is arithmetic about `Λ(n)n^{−1/2}`
and not a kernel fact here — numerically true with wide margin (213.55 ≤ 5959.34 at `e^16`).
NAMED HYPOTHESES, all UPPER bounds on `k(0)` so they cannot manufacture a positive conclusion:
`combTelescopeFloor_neg` needs `archKernel 0 ≤ -2`; `halfMassFloor_neg` and `fullRecoveryFloor_neg` need
`archKernel 0 ≤ -4`.  The tree still has no certified digamma evaluation.  RH and its equivalents are used
nowhere, transiently or otherwise.

**THE ARCHIMEDEAN FLOOR DECAYS — THIS FAMILY OF ARGUMENTS IS CLOSED FROM BOTH ENDS
(2026-09-16, `ArchFloor`, 30/30 trio, 0 sorry, re-elaborated by root).**
`archFloor x = sInf (levyRayleighSet x)` — the Rayleigh infimum of the ARCHIMEDEAN leg alone.  Proved on both
sides, unconditionally: `archFloor_ge : 64·e^{−2}/(log x + 4)² ≤ archFloor x` and
`exists_archFloor_le : ∃ C ≥ 0, ∀ x > 1, archFloor x ≤ C/(log x)²`.  Hence `archFloor x = Θ((log x)^{−2})`, and
`no_constant_archFloor : ¬∃ c > 0, ∀ x > 1, c ≤ archFloor x`.  It therefore NEVER reaches `|archKernel 0| ≈ 5.3722`,
and `full_recovery_fails_at_true_floor : ∃ X > 1, ∀ x ≥ X, archFloor x − κ(x) < 0`.
WITH `CombTelescope.fullRecoveryFloor_neg` THIS CLOSES THE FAMILY FROM BOTH ENDS: recovering the ENTIRE prime
comb leaves a constant deficit (`A_k + k(0) ≈ −1.37`, no `x` in it), and the archimedean side has no constant
to give.  Every ground-energy floor that discards `2·poleMoment²` is finished — including tonight's own
`GroundEnergyFloor` and `CombTelescope`.
THE COUNTEREXAMPLE FAMILY (this is what does the killing): `stretchAt x w = bump (w / log x)` — one fixed bump
stretched to the whole window.  Two exact scaling laws, `mass_stretchAt` (`‖g‖² = L‖φ‖²`) and `jump_stretchAt`
(`jump g u = L·jump φ (u/L)`), plus one Lipschitz estimate `jump φ s ≤ M s²`, bound EVERY Lévy term by
`M·Γ(3)/(L(2n+½)³)` and so the whole series by `M·Γ(3)·ζ(3,¼)/8 / L` against mass `L‖φ‖²`.  The upper constant
is finite but bump-dependent, so it is reported finite, not as a certified numeral; `Γ(3) = 2` and
`Σ_n (2n+½)^{−3} = 8.08298374…` were checked numerically.
SCOPE, stated by the filler and kept here: `archFloor` measures `levyEnergy` ONLY, which is what every floor in
the tree keeps after discarding `2·poleMoment² ≥ 0`.  Its docstring records as UNPROVED that on the minimising
stretched family the pole square does NOT decay (`M₀` dominated by the left edge `w ≈ −L/2`).  Set beside
`GroundEnergyFloor.exists_window_poleMoment_zero` (a window with `poleMoment g = 0`, `mass g > 0`, so the pole
square cannot carry a floor alone), the two proved facts say the pole term can be neither used alone nor
discarded — any surviving argument must use the pole square and the Lévy energy TOGETHER.  That is a reading of
two theorems, not a third theorem.
DUPLICATION NOTED: `ArchFloor.archKernel_zero_lt_neg_four` is a weaker duplicate of
`ArchKernelZeroBound.archKernel_zero_lt` (`< −5.36`), which landed concurrently from another agent; harmless and
self-contained, but it should cite that file.  Root's own repeated ledger claim that "the tree has no certified
digamma evaluation" was WRONG for `k(0)`: `DigammaQuarter.archKernel_zero_closed` gives
`k(0) = −γ − π/2 − 3log2 − logπ` exactly, fan-in 7, and now `k(0) ∈ (−5.48, −5.36)` is kernel-proved.

### 2026-09-16 — the most direct route, after the floor family was closed

**The recommendation, with its grounds, uncompressed.**

**THE ROUTE: `RiemannHypothesis.KappaNoncollapsing.rh_of_kappaLaw`** (`KappaNoncollapsing.lean:254`).

    def KappaLaw (C α : ℝ) : Prop := ∀ x : ℝ, 1 < x → C * Real.exp (-(α * x)) ≤ groundEnergy x
    theorem rh_of_kappaLaw {C : ℝ} (hC : 0 < C) (α : ℝ) (h : KappaLaw C α) :
        ∀ s : ℂ, IsNontrivialZero s → s.re = 1 / 2

ONE named input.  No tower, no ladder, no limit, no certificate, no numerics.  The bound `C·e^{−αx}` may decay
as fast as one likes — `α` is arbitrary and unconstrained; the only requirement is that it stay STRICTLY
POSITIVE at every width.  Its proof is three lines: `stability_iff_rh.mp` after
`stabilityHypothesis_iff_groundEnergy_nonneg`, then `le_trans` against `mul_pos hC (exp_pos _)`.

An even weaker sufficient input sits beside it (`:231`):

    def KappaNoncollapsing (x₀ c : ℝ) : Prop := ∀ n : ℕ, 0 < groundEnergy (WidthInduction.rung x₀ c n)
    theorem stabilityHypothesis_of_kappa (hx₀ : 1 < x₀) (hc : 1 < c) (h : KappaNoncollapsing x₀ c) :
        StabilityHypothesis
    theorem rh_of_kappa (hx₀ : 1 < x₀) (hc : 1 < c) (h : KappaNoncollapsing x₀ c) : RH

— strict positivity of the ground energy at the rungs of ONE geometric ladder, using `groundEnergy_antitone`
and `exists_rung_ge` to fill in between.  Nothing about rates at all.

**WHY THIS ROUTE AND NOT THE OTHERS** (each stated with its actual residual, not a judgement of difficulty):

* `Main.riemann_hypothesis_of_step_closure` — base discharged unconditionally
  (`TheClose.stability_unconditional_band`), residual `TheClose.StepClosure c`: at every rung a cutoff `χ` with
  flank positivity `0 ≤ W_{x₂}(g·(1−χ))` AND the cross-term Cauchy–Schwarz.  `TheClose.lean:74-92` prices
  clause (ii) in the tree's own words as "exactly as hard, level by level, as Stability restricted to that pair
  of levels".  The 2026-09-16 variant `FlankCrossSign.rh_of_stepClosureSign` replaces the Schur clause by the
  SIGN `0 ≤ B`, which is incomparable, not weaker; and `FlankCrossSign.weilFormBilinear_eq` shows `B` mixes
  `2M₀(g₁)M₀(g₂)`, an `archKernel`-weighted `ĝ₁ĝ₂` integral (negative near `τ = 0`) and a `crossCorr` prime sum,
  none of sign-definite shape.
* `ArchDominance.rh_iff_archDominatesComb` — an `↔`, hence a RESTATEMENT of RH, not a reduction.  Same for
  `GraphCasimir.rh_iff_casimir_*`, `Reflection.rh_iff_reflect_fixed`, `GroundEnergySequence.rh_iff_*`,
  `LivePathBridge`'s four, and `PolyaSpectralGap.sharpGap_iff_rh`.
* de Bruijn–Newman (`DeBruijnStrip.rh_of_lambda_nonpos''`) — needs `NewmanMonotone` and `Λ ≤ 0`.  The
  monotonicity is PROVED on the approximation class (`NewmanMonotone.newmanMonotone_approx`); the classical form
  reduces to ONE named citation, `hcl` in `newmanMonotone_of_approx_of_realRooted`: every `t ∈ RealRootedTimes`
  has `RealRootedApprox (H t)`, i.e. the Hadamard/Laguerre–Pólya direction.  Absent from Mathlib (which has
  Jensen and Nevanlinna's first main theorem but no factorisation), from every corpus here, and — checked
  2026-09-16 — from Gordon's `dbn-upper-bound` companion.  And `Λ ≤ 0` is the wrong side of Rodgers–Tao's `Λ ≥ 0`
  for every published upper bound including Gordon's `0.1576`.
* Brandt/octant — the carrier has no inhabitant: `HeckeTower` 0, `InvolutedHeckeTower` 0, `GoldenPrimeWaveFamily`
  0 across all five trees.  2026-09-15/16 built `brandtShellMatrixInt` (total, ℤ-valued, `T₁ = 1`, `T₂ = B167`,
  Eichler at every `n`, Sage-validated at 24 indices) and imported the FLT commutation theorem, but the join
  still needs `IsOrder` for the 167 order, `Fintype (ClassSet …)` with a bijection to `Fin 15` — the
  class-number theorem — and the matrix identification.

**WHAT TONIGHT PROVED ABOUT WHAT A `KappaLaw` PROOF MUST DO.**  This is the part that makes the route
well-specified rather than merely shortest.  `GroundState.energy x g = 2·poleMoment g² + levyEnergy g +
combEnergy x g`, and `groundEnergy x = inf (energy/mass) − kappa x`.  Two extremal families are now explicit
objects in the kernel, and any candidate lower bound must survive BOTH:

1. **The stretched family** (`ArchFloor.stretchAt x w = bump (w / log x)`).  `mass_stretchAt`,
   `jump_stretchAt` and a Lipschitz estimate give `archFloor x = Θ((log x)^{−2})` — `archFloor_ge` and
   `exists_archFloor_le` — hence `no_constant_archFloor`.  So NO argument that discards `2·poleMoment² ≥ 0`
   can produce a positive floor: the Lévy ratio alone goes to zero.  `ArchFloor`'s docstring records as
   UNPROVED that this family's pole moment does not decay (`M₀` dominated by the left edge `w ≈ −L/2`).
2. **The pole-free window** (`GroundEnergyFloor.exists_window_poleMoment_zero`): at every level there is a
   window with `poleMoment g = 0` and `mass g > 0` (a difference of nested bumps), and
   `groundEnergy_le_poleFree_quotient` bounds the Rayleigh infimum above by a quotient in which the pole square
   contributes exactly `0`.  So NO argument resting on `2·poleMoment²` alone can produce a positive floor
   either.

Therefore a surviving argument must bound `(2·poleMoment g² + levyEnergy g)/mass g` from below JOINTLY — the two
terms cannot be separated, and both test families are available to falsify a candidate cheaply.  (This paragraph
is a reading of the two theorems named, not a third theorem.)

**WHAT IS ALREADY CLOSED OFF, so it is not attempted again.**  Every ground-energy floor that discards the pole
square is finished, proved from both ends and unconditionally (the `archKernel 0` hypotheses discharged by
`ArchKernelZeroBound.archKernel_zero_lt : archKernel 0 < −5.36`):
  * prime side — `CombTelescope.pointwise_recovery_le` caps any recovery from NONNEGATIVE pointwise
    coefficients at `2S_x`; at that ceiling `2S_x` cancels identically against `kappa x = 2S_x − k(0)`, leaving
    `A_k + k(0)`, a constant with no `x` in it; `archBudget_lt_four` gives `A_k < 4` always; hence
    `fullRecoveryFloor_neg` — recovering the ENTIRE comb still lands at `≈ −1.37`.
  * archimedean side — `full_recovery_fails_at_true_floor`: beyond an explicit width,
    `archFloor x − kappa x < 0`.
  So `LevyFloor.comb_discarding_cap`'s diagnosis was wrong about the cause: the `−2S_x ≈ −4√x` deficit is NOT
  what kills these; genuinely negative coefficients (true cancellation, not domination) or a joint pole/Lévy
  bound are the only ways out.

**NEXT BRICK, if this route is taken:** a joint estimate that keeps the prime autocorrelation.  The exact
target is already `ArchDominance.ArchDominatesComb`:
`2·primeComb x g ≤ 2·poleMoment g² + levyEnergy g + archKernel 0·mass g` for every window.
A floor for `(2·poleMoment² + levyEnergy)/mass` alone cannot close the argument: it still has to pay the
discrete prime-comb term and the negative archimedean constant.  Test any proposed joint estimate first
against `ArchFloor.stretchAt` and `GroundEnergyFloor.exists_window_poleMoment_zero`, while retaining the
prime term; passing those tests is necessary, not a proof of positivity.

### 2026-09-19 — orientation photon test of the raw lattice window

`WardOrientationResidual.lean` (selected-file Lean exit 0, eleven axiom prints each the standard trio) proves
an exact finite distinction: in an identity-plus-one-lower-tooth configuration, adjusting the identity
coefficient to cancel the *coherent* sum of forward and reflected photon moments leaves a strictly positive
reflected moment whenever that lower tooth has positive weight and `1 < n < p`.  The reason is the strict
amplitude cross determinant
`a₊(u₁)a₋(uₙ) − a₋(u₁)a₊(uₙ) > 0` when `uₙ < u₁`.  A separate finite-sum theorem carries the
same residual identity for an arbitrary tooth set under its summed cross-determinant condition.  The later
theorems identify that sum with the actual all-tooth Hecke Ward moment and prove positivity for any
nonnegative coefficient family with one positive non-identity tooth; a named positive-tooth hypothesis
specializes it to `latticeWindow` and yields a strictly positive sum of the two scalar orientation
photon squares.  This separates coherent Ward cancellation from the Born
two-orientation energy; it is not a trace-square lower bound, a global limit, or an RH theorem.

The computation-grade check in `verification/September19WardOrientationResidual.md` uses exact Sage Brandt
traces for thirteen primes around `p/2` at `p=167` and uncertified Pólya quadrature for one saved compact
window.  Even the horizon-only subset has separate-orientation photon square about `4.64e-4`; after one
coherent Ward adjustment it is about `2.29e-4`, against measured Pólya energy about `1.44e-4`.  This is a
diagnostic against using `LatticeWindow.riemannHypothesis_of_latticeWindow` with the raw or singly centered
coefficient; it is NOT a certified asymptotic counterexample.  The pre-existing `BrandtPlancherelWindow`
removes a *different* fixed-support mass cross term.  A replacement must handle both the photon in each
orientation and the moving class-number remainder, and prove the complete Pólya energy/variance limits.

**A positive finite-to-analytic dictionary (same day, `PolyaPeterssonEdge.lean`, seven standard-trio
axiom prints, selected-file exit 0).**  Reusing `WeightedJumpIdentity`, `PolyaPrimeEnergyLimit`, the
real `L²` machinery and the pre-existing `GlobalPeterssonLift`, Lean constructs the literal Hilbert
tooth vector `e_n(w) = sqrt(Λ(n)/sqrt(n)) sqrt(Phi(w) Phi(w+log n)) (f(w)-f(w+log n))` and proves
`‖e_n‖² = fullWeightedPrimeTerm f n`.  The finite sum is exactly
`fullWeightedPrimeEnergyTo P f`, and its diagonal Hilbert sum tends to the full prime energy by the
pre-existing cutoff limit.  If a Petersson Gram is `δ + error` on the arithmetic support, its
harmonic synthesis energy is therefore the Pólya prime energy plus the explicit covariance error
`Σ_{m,n≤P} error(m,n)⟪e_m,e_n⟫`.  This fills a genuine typed connection between an existing
scalar Pólya source and an existing vector-valued arithmetic consumer; by itself it does not supply the actual
Petersson trace formula, drive the moving-support error to zero, realize the variance with the SAME
coefficients, or construct the cofinal tower.  Receipt:
`verification/September19PolyaPeterssonEdge.md`.

**The first arithmetic error bound on those same vectors (`ClassBoundPolynomial.lean` and
`BrandtPeterssonEdgeError.lean`, twelve standard-trio axiom prints across the two selected-file
checks, both exit 0).**  Under a supplied `EichlerTraceTower`, the
normalized Brandt trace-product error from `massInner(m,n)` is bounded by
`12/(p−1)·classProductBound(m,n)`, where the bound is independent of the outer level.  The
existing vector-valued Cauchy--Schwarz estimate then bounds its contraction against the exact
Pólya `L²` edge vectors by the corresponding finite weighted double sum.  The finite reduced-form
definition now also gives unconditionally `H(N) ≤ N(2N+1)`, a cubic `classBound(N)` bound and a
degree-five polynomial bound on `classProductBound(m,n)` in `mn`, without Kronecker--Hurwitz.
The separable form `classProductBound(m,n) ≤ 225(mn)^5` gives the finite error budget
`2700/(p−1)·(Σ_{n<p} n^5‖e_n‖)^2`.  Lean proves this class-error contraction tends to zero
along any cofinal supplied Eichler trace towers once `Σ_n n^5‖e_n‖` is summable.  The next file
discharges that analytic hypothesis, giving `edgeError_tendsto_zero_of_eichler_tower` for every
genuine Pólya window.  The cofinal Eichler tower itself remains supplied, not constructed.
Receipt: `verification/September19BrandtPeterssonEdgeError.md`.

**Reuse closes that analytic premise (`PolyaWeightedJumpRapidTail.lean`, twelve standard-trio axiom
prints, selected-file exit 0).**  From the already-proved
`PolyaKernelSchwartz.polya_decay_two_sided`, Lean obtains arbitrary exponential decay of `Phi`.
The literal window support forces one of `Phi(w),Phi(w+u)` into that tail whenever
`f(w)-f(w+u) ≠ 0`; integrating over the explicit interval of length `u+log x` proves
`weightedJump Phi f u ≤ D(u+log x)e^(−A u)` eventually for every chosen `A`.
At `A=20`, `vonMangoldt_le_log` and a p-series give `Σ_n n^12‖e_n‖² < ∞`; the elementary
`2ab ≤ a²+b²` comparison gives `Σ_n n^5‖e_n‖ < ∞`.  This is a genuine unconditional
analytic estimate for each window, not RH: it only kills the class remainder **assuming**
the all-level Eichler trace formula and leaves the mass Gram, horizon, variance, and carrier
construction.  Receipt:
`verification/September19PolyaWeightedJumpRapidTail.md`.

**The full prime-power mass/trace leg is now assembled conditionally (same day;
`BrandtAllPrimePowerV`, `PrimePowerLabelSupport`, `BrandtVEdgeTrace`, twenty selected declarations,
all standard-trio, exit 0).**  The pre-existing Plancherel basis was extended to first powers:
`V_q=T_q`, `V_{q^a}=T_{q^a}-T_{q^{a-2}}` for `a≥2`.  Lean proves orthogonality across all
distinct prime-power labels and norm `q^{a-1}+q^a`; after normalization, its mass Gram on the
actual Pólya `L²` edge vectors is exactly the sum of the selected prime terms.  A canonical
finite label set contains every von-Mangoldt tooth below `p` exactly once and has the literal
Pólya prime-energy limit.  The V trace pairing is proved to be the trace of the actual V-Hecke
matrix product, not an invented scalar pairing.  Its class error is bounded by
`10800/(p−1)·(Σ_{n<p} n^5‖e_n‖)^2`, so the rapid-tail theorem kills it on the full moving support.
Consequently `BrandtVEdgeTrace.normalized_vTraceGram_tendsto_fullPrime` proves the complete
prime-energy limit for every Pólya window along **any supplied** cofinal `InvolutedHeckeTower`
family satisfying `EichlerTraceTower`.  This does not construct that family, identify this
Hilbert-valued trace Gram with the terminal `horizonOrientationEnergy` or
`toothResolvedPrimeEnergy`, or prove the horizon/archimedean and variance limits with the same
coefficients.  It closes a prime-side seam, not RH.  Receipt:
`verification/September19VPrimeEnergyAssembly.md`.

**The V trace leg has an explicit finite packet synthesis (`BrandtVPacketSynthesis.lean`,
same day; three standard-trio axiom prints, selected-file exit 0).**  Given the *same*
supplied tower and a positive Eichler metric, the canonical diagonal normalization turns
each actual V-Hecke matrix into a symmetric packet matrix.  The packet index is a pair
of class-set coordinates; its coefficient for tooth `(q,a)` is the corresponding matrix
entry, and its harmonic weight is `12/(p−1)`.  Lean proves this coefficient Gram is
exactly the normalized V trace-product Gram, with no invented eigenbasis or new trace
formula.  Therefore the complete moving V-window synthesis energy converges to the full
Pólya prime energy under the already stated cofinal Eichler-tower hypotheses.  This is a
concrete finite join of `GlobalPeterssonLift`, the normalized Hecke carrier and
`BrandtVEdgeTrace`.  These coordinate packets are **not** identified with automorphic
newforms; the supplied Eichler metric/tower, arithmetic transfer, and
same-coefficient horizon/archimedean limit remain open.  The variance target
must use the **corrected three-color normalization**: coherent trace tends to
one quarter of full variance after two color halves, not directly to full
variance (the superseded one-stage supplier would force the half-gap).  Receipt:
`verification/September19VPacketSynthesis.md`.

**Photon eigenline of that exact V packet (`BrandtVPhoton.lean`, same day;
three standard-trio axiom prints, selected-file exit 0).**  The all-index Ward
law and the prime-power divisor-sum identity give
`σ₁(q^a)−σ₁(q^(a−2)) = q^(a−1)+q^a` for `a≥2`, with `σ₁(q)=1+q` at `a=1`.
Lean proves the actual V-Hecke operator has this Plancherel mass norm as its
photon eigenvalue for every prime-power tooth below the level, and that the
same common photon line persists under the canonical Eichler normalization.
This identifies the precise coefficient to remove from the matrix-entry
synthesis.  The rank-one split and moving photon estimate are proved in the
next checkpoint.  This eigenline result alone does **not** fix the separately
squared horizon-orientation photon residual.  Receipt:
`verification/September19VPhoton.md`.

**The complete prime-side packet is photon-free in the cofinal limit
(`BrandtVPhotonSplit.lean`, same day; seven standard-trio axiom prints,
selected-file exit 0).**  On every nonempty supplied class-set carrier,
the normalized common photon vector gives a genuine rank-one projector.
Lean proves `trace(V_i V_j)` equals the product of the two V photon
eigenvalues plus the trace of the two projected-complement matrices; each
complement matrix annihilates the photon vector.  This lifts to an exact
Hilbert-valued synthesis split on any finite prime-power support.  For the
canonical moving support, the photon synthesis norm is at most
`Σ_{n<p} n^5‖e_n‖`: the pre-existing rapid-tail theorem makes the global
weighted sum finite, while the harmonic factor `12/(p−1)` tends to zero.
Consequently both the photon energy tends to zero and the **complementary
matrix-entry synthesis converges to the full Pólya prime energy**, provided
the cofinal `InvolutedHeckeTower`, positive Eichler metrics, and
`EichlerTraceTower` are supplied.  This removes the photon from the prime
trace packet, not from the two separately squared horizon orientations, and
does not construct an automorphic newform basis, the two color quotients,
the archimedean/horizon match, or RH.  Receipt:
`verification/September19VPhotonSplit.md`.

**E8 golden fold, then involution (`E8ElserSloaneFold.lean`, 2026-09-19;
seven standard-trio axiom prints, selected-file exit 0).**  The explicit
`4×8` Elser--Sloane matrix from Sage receipt `27_elser_sloane_fold_sieve`
is now checked in Lean for both golden roots.  The two conjugate matrices
have conformal row Grams `(5±√5)I₄` and zero mixed Gram.  A rectangular
`4×8` fold cannot literally be composed with itself; the typed second
operation is the `8×8` reflection `J = 2Pφ−I`, where `Pφ` is the orthogonal
projector onto the first fold plane.  Lean proves `JᵀJ = J² = I`,
`Rφ J = Rφ`, and `Rψ J = −Rψ`.  Thus the conjugate pair is an exact
plus/minus decomposition of an ambient Euclidean involution.  This is
**not** an E8-root permutation: the exact follow-up Sage script `315` checks
all 240 standard roots and finds that `J` preserves none.  It also does not
realize the `120/120` root-shell partition in Lean or intertwine any
Brandt/FLT Hecke operator.  The level-one E8 theta/E₄ branch remains
Eisenstein (weight-4 cusp space zero), so it cannot be identified directly with the photon-free
V packet.  Receipt: `verification/September19E8ElserSloaneFold.md`.

**Color on transfer to a second E8 node (`E8NodeTransfer.lean`, same day;
six standard-trio axiom prints, selected-file exit 0).**  Reusing the
pre-existing certified integral order-five E8 clock `A_E8` and its corpus
Gram identity from `RiemannHypothesis/GoldenTerminiLeech`, Lean constructs
`nodeSwap (b,v) = (!b, A_E8ᵀ·v)` in one direction and uses the fourth power
on return.  The swap squares to the identity, has no fixed tagged node,
reverses the node color, and preserves the E8 quadratic value, hence the
norm-two root-coordinate level.  This is a genuine lattice-coordinate
transfer, unlike the irrational ambient fold reflection.  It is only one
binary color; no map yet identifies the node fiber with the actual
photon-free V-Hecke packet or proves that its coefficients and trace Gram
are invariant under transfer at every Hecke index.  The next checkpoint
constructs the finite `q=2` golden-plane map.  The corrected RH terminal
still requires two color halves and the same-coefficient horizon/variance
limits.  Receipt:
`verification/September19E8NodeTransfer.md`.

**One exact E8→Brandt golden-plane transport (`E8BrandtGolden167.lean`,
same day; sixteen standard-trio axiom prints, selected-file exit 0 under one
6144 MiB compiler lane).**  The corpus's certified E8 golden clock
`theta_E8ᵀ` has an explicit cyclic plane on two actual E8 basis roots
`e₁,e₅`.  Lean proves its action is the *same* symmetric matrix
`[[0,-1],[-1,-1]]` as `B₂(167)` on `brandtGoldenBasis167`, and its
four-times-lattice Gram is `8I₂`.  Scaling the E8 columns by `1/2`
gives `2I₂`, exactly the Brandt reciprocal-Eichler Gram.  The explicit
metric-corrected `15×8` map `e8ToBrandt167` sends the scaled E8 basis
to the Brandt golden basis and intertwines `theta_E8ᵀ` with `B₂(167)`
**on that selected plane**.  The integral E8 order-five clock transports
the selected plane to a different plane; Lean proves the second plane
has the same golden action and `8I₂` Gram.  The exact Sage audit `315`
finds 120/240 E8 roots with an orthogonal golden cyclic mate and rank 4
for the first two clock-orbit planes; those counts/rank are *not* Lean
theorems.  The bridge extends to **every Hecke index at fixed level 167
under a supplied compatible `InvolutedHeckeTower`**: the existing Fricke-odd
restriction theorem makes each `T_n` affine in the `q=2` golden generator;
`e8ShellOfTower` copies those *extracted* coefficients to the E8 plane,
`e8ToBrandt167_intertwines_shell_all` transports its action, and
`e8ClockR_commutes_shell_of_tower` proves that the integral E8 clock
commutes with every such action.  The same statements now extend to the
literal prime-power V operators: `e8VShellOfTower` retains the
`T_{q^a}−T_{q^{a−2}}` subtraction,
`e8ToBrandt167_intertwines_vShell_all` transports it on the plane, and
`e8ClockR_commutes_vShell_of_tower` supplies its node-color equivariance.
This validates all-index algebraic propagation from the seed, but does not
independently construct the E8
Hecke operators, the level-167 tower, a cofinal family at other levels,
or a full trace-Gram/color-moment identity.  At `p=167` the mode ledger is
`15=1+2+12`: the Ward photon is one mode, the proven Fricke-odd golden
plane is two, and twelve modes remain outside this map.  The separate
`RicciClip.flow_clips_to_photon_167` shows convergence to the photon line
for a step size contracting all nonzero modes; it does not supply the
missing color trace or cofinal arithmetic tower.  A cofinal outer prime-level
map would eventually include every fixed prime in `primeWaveSupport`;
the golden **width** ladder alone is not that arithmetic map.  The full
240-root fold, second color, and continuum moments remain open.  Receipt:
`verification/September19E8BrandtGolden167.md`.

**E8 model on every supplied golden orbit (`E8GoldenOrbitModel.lean`, same
day; thirteen standard-trio axiom prints, selected-file exit 0 under one 6144
MiB lane).**  This does not add another tower interface.  Reusing
`SignedGoldenShellFamily` and `GoldenWaveShellBridge.scalarWaveShellFamily`,
Lean realizes either trace-sign branch as affine actions of the same
certified E8 clock on a fixed two-dimensional E8 face plane.  That plane
pulls back the E8 metric to the octant `A₂` Gram, and the clock commutes
with every affine shell and literal V prime-power combination.  For each
`P` and *each actual* `i : Orbit P` in an already supplied
`GoldenPrimeMetricTraceFamily`, an explicit metric-left-inverse composition
maps the E8 face plane into that orbit's Brandt packet and intertwines
all `T_n` and V teeth.  Empty orbit fibers stay empty and multiple copies
remain separately indexed.  The fixed-level `p=167` theorem above is the
concrete checked seed; this level-uniform theorem is conditional on the
arithmetic `GoldenPrimeWaveFamily` and metric packet family.  It does not
construct their inhabitants, identify the golden packets with the entire
photon-free cuspidal space, prove color cancellation on the complementary
modes, or supply the continuum limits.  Receipt:
`verification/September19E8GoldenOrbitModel.md`.

**The measured rungs 23 and 67, without imposing the 167 mode count
(`GoldenLevels23_67.lean`, `E8TwoGoldenPlanes.lean`, and Sage receipt `316`,
same day).**  The existing exact real-algebraic receipt `348` had already
checked metric-covariant golden embeddings and `A₂`-self-adjoint actions
at `P=23,67,107,167` across `13,28,38,52` prime-power teeth (723 checks
total); it was not rerun.
The focused new Sage receipt `316` composes the E8 face plane with those
actual `P=23,67` Brandt operators: the embeddings are metric-isometric,
and all `13` and `28` tooth actions intertwine and commute with the E8
clock.  At `P=67` its
second quadratic factor `X²+3X+1` is the shifted E8 action `theta−I`, is
metric-orthogonal to the strict `X²+X−1` pair, and has the opposite Fricke
endpoint sign.  Lean proves the shifted polynomial and E8 action in
`E8GoldenOrbitModel`; `E8TwoGoldenPlanes` kernel-checks two orthogonal
cyclic E8 root planes with Gram `8I₄` and proves that no nonzero
`T₂`-intertwiner can exchange the unshifted and shifted two-dimensional
factors.  `GoldenLevels23_67` kernel-checks the literal Brandt matrices,
Fricke signs, Eichler symmetry, mode polynomials, metric orthogonality,
and nonzero full-basis determinants: `P=23` is exactly `1+2`, while
`P=67` is `1+2+2+1`.  This is a finite, source-specific confirmation of
varying ranks and modes—not a cofinal arithmetic tower, all-window limit,
or a color swap between unequal `T₂` factors.  Receipts:
`verification/September19E8GoldenOrbitModel.md` and
`verification/September19GoldenLevels23_67.md`.

### 2026-09-19 — moving-prime Brandt mixing is a variance rule, not the RH transfer

For a genuine supersingular Brandt graph at prime level `P` and a good inner
prime `q < P`, let `Pi_P` be the reciprocal-Eichler orthogonal projector onto
the normalized Ward photon.  The classical Ramanujan bound for the non-photon
eigenvalues gives, after the usual Brandt/isogeny-graph identification,

`‖T_q(P)/(q+1) − Pi_P‖_op ≤ 2√q/(q+1)`.

This is **external mathematics, not a theorem about the abstract Lean
`HeckeTower`**: its fields do not include an all-level Ramanujan bound, and
`RamanujanCertificate` supplies only finite certificate data (currently the
level-167 `q=2` instance).  A source for the graph spectral bound is
Codogni--Lido, *Spectral theory of isogeny graphs*, Theorem 1.4,
<https://arxiv.org/html/2308.13913v5>.  For any class-set vector `v`, the
normalized Dirichlet form differs from its class-set variance by at most
`2√q/(q+1)` times that variance.  On a fixed-width moving horizon band
`q ≥ exp(-R) P`, the relative error is at most `2 exp(R/2)/√P`, uniformly in
the outer level.  Fixed small `q` does not acquire this decay; that is the
separate prime-energy scale.

This connects the correct **Laplacian** quadratic type to a variance on the
Brandt class-set carrier.  It does not identify that variance with Pólya's
variance.  `CoherentShellMatch` already rules out a literal identification
of the raw coherent trace square (a Gram form with a nonzero diagonal) with
the finite horizon pair covariance (a graph-Laplacian form annihilating
constants).  `PolyaPeterssonEdge` and `BrandtVPacketSynthesis` conditionally
handle the fixed-tooth prime-energy channel; `GoldenHorizonVarianceQuadrature`
and `OctantVarianceProfile` handle the analytic horizon measure.  The missing
RH-strength rule is a canonical, cofinal window-to-Brandt-class transfer
whose **same arithmetic coefficients** realize those two limits, handle the
complementary cusp and both orientation photons, and retain the correct
color normalization.  No such transfer is constructed here, and the moving
prime bound alone proves no statement about zeros of zeta.

`MovingBrandtVariance.lean` now puts the **finite conditional implication**
on the actual canonical Eichler-normalized first-power V packet: its good-prime
Markov normalization fixes the stored photon vector, and on a photon-orthogonal
vector the normalized Dirichlet form differs from the cusp squared norm by at
most `2√q/(q+1)` times that norm, assuming exactly the corresponding cusp
Ramanujan quadratic bound.  An elementary scalar lemma gives a one-eighth
class-set cusp Poincaré inequality for `q ≥ 3` under that same hypothesis;
this is **not** the one-eighth Pólya gap.  The selected Lean file passed in
one serialized 6144 MiB lane; all four declarations print only the standard
trio of axioms.  This does not provide the all-level bound or the
window-to-class transfer.
Receipt: `verification/September19MovingBrandtVariance.md`.
The pre-existing `ProfileEdgeVariance.scalarCarrierGram` already gives the
finite rank-one covariance matrix and its exact quadratic form, while
`profile_coefficient_growth_collapse` handles an `O(P^{-1/2})` remainder
only when the corresponding coefficient mass is `o(√P)`.  A genuine next
edge must identify that covariance carrier with the *same* actual Brandt
class vector used in `MovingBrandtVariance` and prove its coefficient-growth
premise; no such identification follows from Ramanujan mixing alone.
`BrandtCovarianceProjector.lean` now proves the **within-class-set** identity
that was only implicit in that sentence: if `u` is the canonical packet
photon and `rho_i = u_i² = 1/weight_i`, then
`CovNumerator(rho) = (u·u) diag(u) (I − (u·u)⁻¹ uuᵀ) diag(u)`.  On a profile centered
for `rho`, its covariance quadratic is exactly `(u·u)` times the squared norm
of the same profile in Euclidean Brandt coordinates.  Composing this with
`MovingBrandtVariance` gives a finite `1/8` Brandt covariance/Dirichlet
inequality under the explicit cusp Ramanujan bound.  The selected Lean file
passed at 6144 MiB with five standard-trio axiom prints; receipt:
`verification/September19BrandtCovarianceProjector.md`.  **This is not the
Pólya covariance match:** the class-set index and stationary weights still
must be coupled to the moving horizon-shell profile with the same prime-edge
coefficient data.  No such coupling or RH conclusion is claimed.

`BrandtCuspColumnProfile.lean` adds one exact finite map on the **actual
Brandt class carrier**.  The photon-free V tooth `C = cuspPacketV(q,a)` kills
the unit Eichler photon `u`; every `u_i` is nonzero.  Its column profile
`Y_i(j)=C_{ji}/u_i` has weighted mean `Σ_i u_i²Y_i(j)=0`, and for each `j`
its class covariance numerator is `(u·u)Σ_i C_{ji}²`; summing `j` gives
`(u·u) trace(C²)` for each actual symmetric cusp V tooth.  Thus the
photon-free packet trace Gram has an exact realization as a **Brandt-vertex
column-profile covariance**.  The selected Lean file passes with seven
standard-trio axiom prints; receipt:
`verification/September19BrandtCuspColumnProfile.md`.  This is a canonical
vertex representation of the **prime packet's** cusp matrix, not yet a map
from a Pólya horizon profile.  The existing `PointSampleTransferObstruction`
rules out the old `f(log n)` coefficient at all levels, and unsigned Gross
theta vectors project to zero on the measured Fricke-odd golden packets at
`P=107,167,383` (receipt 345); a signed/all-cusp supplier would be needed.
Do not equate this new class covariance with `compactHorizonPairCovariance`
on the different shell-index space without a genuine transfer theorem.

---

## 2026-09-21 — three routes, five mirrors, and what §5 got stale

Twenty commits, every declaration pure trio (`propext, Classical.choice, Quot.sound`),
no `sorry`, no new axiom. Tag `[KERNEL]` unless marked `[READ]`.

### §5 corrections — found by reading the Lean, not by reasoning [KERNEL]

| §5 says | actual |
|---|---|
| `hδ`, `hS` "already proved and **unassembled**" | **assembled** — `BandHypotheses299.hδ_299`, `hS_299` |
| "One `sorry` remains, `legEvenCoeff_orthogonality`" | **proved 2026-09-14**; `LegendreBlock.lean` is sorry-free |
| "the entries of `M` are still digamma/spherical-Bessel integrals, and **no certified truncation of those exists in any tree**" | **false** — `RHClose/MonoMoments.lean` has closed recurrences for BOTH moments (`monoCosh_zero/succ`, `monoCos_zero/succ/at_zero`), elementary in `sinh, cosh, sin, cos`. It is imported by nothing. |

### Mirrors — verified equivalent to RH, do not spend time here [KERNEL]

`PolyaGap` (`polyaGap_iff_rh`) · `SharpGap` · `GoldenEdge/Orbit/Family/PhaseGap` ·
`PolyaPairRealization` (`sharpGap_window_of_realization` + `exists_polyaPairRealization`) ·
`StepClosure c` (its own file: "exactly as hard… as Stability") ·
`tower_limit_identity_2026` (§5 already dated this 2026-09-04; re-proved as
`September21TowerAxiomEquivalence.towerLimitIdentity_iff_weil_nonneg`) ·
`KappaLaw` (**stronger** than Stability, not weaker).

**`StrongHalfGap` is FALSE** `[READ]` — needs `E/Var ≥ 0.5`; measured `0.125` (receipt 369) and
`λ_min = 0.1242–0.1457` variationally (372–375). So `GoldenHorizonSecondMomentLimits`
has no supplier.

### Why domination always expires [READ, with a formula]

`farFloor x T = archKernel T − 2·combMass x`, `archKernel T ~ log(T/2)`,
`combMass x ~ 2√x`. So a band needs `T ≳ 2e^{4√x}` and `J ~ T·a`: the certificate grows
**doubly exponentially in √x**. The band method cannot reach all `x`. Separately,
`λ_min = 1/8` exactly (deficit `→0` at `O(h)`, extremiser the inadmissible sharp indicator),
so the target is **saturated** — no slack-based argument can reach it.

### The three live routes

**(1) `hML` — fastest to a new theorem, bounded reach.**
`September21Band299Weld.stability_band_299_of_legendre (hML)` gives unconditional Weil
positivity on `(1, 2.99]`; `September21TowerBand299` turns it into `TowerLimitIdentity`
there, confining `Closed.lean`'s axiom to `[2.99, ∞)`. **`2.99 > 2` matters**: `TheSwing`'s
band stops at `min 2 (exp θ)` because below 2 the comb is empty (`Λ(1)=0`). Entries are now
fully explicit (`September21PencilEntries299`): `MonoMoments` recurrences + the single-cosine
prime leg (`September21DirichletKernel299`) + `archKernel`'s proved series with
`termK_45_le`. Margin `5.1e7`.

**(2) Petersson — the only identity-based route.**
`September21PeterssonPrimeWeld`: `harmonicSynthesisEnergy = prime energy + bounded error`,
via `‖primeEdgeLp f n‖² = fullWeightedPrimeTerm f n`; positivity FREE (weighted sum of
squares). `September21PeterssonIsEichler`: the Petersson Gram **is** the Eichler–Selberg
trace formula — `δ` = mass `(p−1)/12`, error = class terms, tabulated at 167 (`hurwitzH60`,
26 `hp167_N` values). `September21JLPeterssonWeld`: JL supplies the joint eigenbasis and the
Eichler↔Petersson isometry, so the weights are forced.
**Open and decisive:** `PeterssonDominance` (`September21PeterssonTarget`) is ≥ RH in
strength — the majorant sits on the wrong side — and `→ PolyaGap` in the `δ`-limit. Settle
this before investing further. `[READ]` receipt 379: positive weights diagonalise the Gram by
a factor 43; 380: the fitted diagonal → 1 across seven golden primes, **not** `φ` (`φ` lives
in the `T₂` spectrum, `±` roots of `x²+x−1`, exactly).

**(3) DBN / log-gas — the PDE route, and it shares this tree's generator.**
`NewmanMonotone` proved (18/18); `DeBruijnLargeTime` proved via `DeBruijnStrip`; remaining
half is a **no-collision statement for the gradient flow of the log-gas energy on the zeros**,
with Calogero–Moser measured to `0.01–0.1%` (`sage/300, 302`). Today supplies its generator:
`September21PolyaSturmDivergence.polya_eq_divergence_tsum` puts `Φ = ½e^{−u/2}(e^uΘ′)′` in
Sturm–Liouville **divergence form**, and `September21SturmDirichletForm.integral_self_sturm_nonpos`
gives the Dirichlet sign — exactly the two inputs a gradient-flow repulsion argument needs.
A collision estimate is **not** a reformulation of Weil positivity, which makes this and (2)
the only two candidates that are not mirrors.

### New this session, pure trio

`polya_eq_theta_operator_tsum` · `polya_eq_divergence_tsum` · `integral_self_sturm(_nonpos)` ·
`tsum_levy_weight` (the archimedean half is a **jump** form, `κ ~ 1/2u`) ·
`variance_eq_half_double_integral` (absent from Mathlib and all four corpora) ·
`two_cosh_le_candidateKernel_iff` (threshold = plastic number `T³=T+1`) ·
`folded_domination_of_slices` (worst case is the **sum**, not the corner) ·
`sharp_eichlerNormSq_le_two_laplacian` (retention `(3+2√2)/8`, not `3/4`; optimal by
Alon–Boppana meeting Codogni–Lido at `d=3`) · `twist_gram_eq_two_squares` (no Schur theorem;
Mathlib has none) · `twist_gram_ge_diag_sub_off` · `exists_gram_ge_diag_sub` (averaging the
twist recovers the diagonal exactly; needs only `log m ≠ log n`) ·
`diagonal_waveTraceProduct_ge` (`Tr(T_mT_m) ≥ m(p−1)/12`) · `abs_pairing_le_sum_normSq`
(Wick: difference-log dominates sum-log) · `phi_sq_add_inv_sq` (`φ²+φ⁻²=3`, generates the
window, `q=2`, `8=4q`, `1/8`) · `golden_gap_ge` (`4−φ`, 19× the `1/8`, on the golden block) ·
`braidRung_*` (`3` and `7` from `φ`, recurrence step = the photon eigenvalue).

## 2026-09-22 — route (3)'s generator is `PolyaCasimir`; the Casimir hinge

`RHClose/verification/September22CasimirHinge.lean`: 12 theorems, every one pure trio, no
`sorry`, no axiom. `lake build --old` compiled that module alone (16 s; the other 8,386 jobs
replayed; log `scripts/_land/September22CasimirHinge.build.out`, zero `sorryAx`). Its import
cone (263 project modules) is committed, except that `DeBruijnBudget` and
`PolyaPrimeEnergyLimit` carry uncommitted appended declarations; nothing in the cone uses them.
Tag `[KERNEL]` unless marked `[READ]`.

### Correction to 2026-09-21, route (3) [KERNEL]

"Today supplies its generator": the generator was proved on 2026-09-05.
`PolyaCasimir.two_polya_eq_casimir_theta` gives `2Φ = −½(−∂²+¼)K` with
`K = 2e^{u/2}ψ(e^{2u}) > 0`. On the transform side,
`ThetaKernelTransform.xi_eq_casimir_symbol_mul_mellinWindow_thetaKernel` gives
`ξ(ρ) = ½ρ(ρ−1)·Λ(ρ)` for `Re ρ > 1`. The 2026-09-21 divergence form is the Liouville gauge of
that operator: `sturmOp_eq_gauge_casimir : g'' + g' = −e^{−u/2}·A†A(e^{u/2} g)`. The 2026-09-21
Dirichlet sign (`integral_self_sturm_nonpos`, `≤ 0`) carries the Casimir floor:
`integral_exp_sq_deriv_eq : ∫e^u g'² = ¼∫e^u g² + ∫e^u (g' + g/2)²`, hence
`integral_self_sturm_le_neg_quarter : ∫ g·e^u(g'' + g') ≤ −¼∫e^u g²`. The 2026-09-21 work did
not sweep the third corpus, which contained `RiemannHypothesis/Oscillator.lean`,
`RHClose/PolyaCasimir.lean` and `RHClose/GraphCasimir.lean`.

### The islands, and the hinge [KERNEL]

Before today no file joined these four groups:
- (a) `Oscillator`, `PolyaCasimir` and `ThetaKernelTransform`: the Hamiltonian `A†A = −∂²+¼`
  at the archimedean place, applied to the theta kernel.
- (b) `GraphCasimir`: the Ihara Casimir of the Brandt eigenvalues.
- (c) `WaveDoor`, `XiStripApprox`, `DeBruijnStrip`, `NewmanMonotone` and `LambdaClass`:
  route 3.
- (d) `PolyaWeightedIdentity`, `PolyaProbability` and the files built on `polyaMeasure`:
  the gap.

Shown search, five trees:
- `creA_annA` is used only by `PolyaCasimir`.
- `GraphCasimir` is imported only by `PolyaKernelComparisonObstruction` and `Gate`.
- No file named both `waveAvg` and `polyaDensity`/`polyaMeasure`.
- No eigenfunction lemma for `cosh (a * ·)` existed.

The hinge is one function, `cosh(a u)`:

| role | theorem |
|---|---|
| eigenfunction of `A†A`, eigenvalue `¼ − a² = casimir(½ + a)` | `creA_annA_cosh`, `casimir_half_add`, `creA_annA_cosh_casimir` |
| route 3's wave-door multiplier (`waveAvg a` on the transform); `N²` steps give heat time `a²/2` | `DeBruijnStrip.waveAvg_Hcosh`, `DeBruijnStrip.deBruijn_strip` (existing) |
| `2√q ×` its value at `u = log q`: the Brandt eigenvalue, Casimir `s(1−s)` | `ihara_eq_casimir_eigenfunction` |
| `a = ½`: the ground state, Casimir `0`; Brandt eigenvalue `q + 1` | `photon_is_ground_state`; `GraphCasimir.photon_eigenvalue` |

The gap's measure (density `4cosh(w/2)Φ`) is the kernel times the ground state.
`cosTransform_polyaDensity : 2∫_{u>0} polyaDensity(u)·cos(zu) du = waveAvg (1/2) Xi_line z`,
i.e. `ξ(s−½) + ξ(s+½)` at `s = ½ + iz`. This goes through `H_zero_eq_quarter_Xi_line`, which
makes the constant `¼` explicit; `DeBruijnNewman.H_zero_eq_XiLine` states only `∃ c ≠ 0`, and
its private `mellinWindow_Phi_eq_two_H` is reproduced verbatim. By
`cosTransform_polyaDensity_zero_im` every zero is real. This is `deBruijn_seven_four`, read as a
statement about the measure that `PolyaGap` is stated against.

### Reading [READ]

For the multiplier `cosh(au)`, route 3's heat time is `t = a²/2 = (¼ − C)/2` with
`C = casimir(½ + a)`: half the Casimir distance below the floor. The photon (`C = 0`) gives
`t = 1/8`, which the kernel has paid (`realRootedApprox_H_eighth`, `deBruijn_seven_four`). RH is
the floor itself: every zero's Casimir is real and `≥ ¼`
(`GraphCasimir.rh_iff_casimir_ge_quarter`), i.e. `t = 0`. At the Brandt Hamiltonian the same
floor is the Ramanujan bound (`BrandtUnitary` frequency gap, computation-grade at 167). This
states route 3's remaining half in the Hamiltonian's own coordinates; it proves none of it. The
gap's `1/8` and de Bruijn's `1/8` are not identified here.

### Further corrections to 2026-09-21, found by reading the Lean

The 2026-09-21 text stands as written; these notes qualify it.

1. **"JL supplies the joint eigenbasis and the Eichler↔Petersson isometry, so the weights are
   forced."** [KERNEL] In `September21JLPeterssonWeld` the hypothesis `hjoint` is unused in both
   theorems. Lean's unused-variable linter flags it at lines 45 and 61, and the warning is
   replayed in today's clean-HEAD build log. `weight` stays a free parameter; the proofs are
   `PeterssonPrimeWeld`'s weld restated. Nothing in the kernel forces the weights.
2. **"The Petersson Gram *is* the Eichler–Selberg trace formula."** [KERNEL] This holds under
   `hdiag : Σ_f χ f m · χ f n = Tr(T_m T_n)`, the orthonormal joint-eigenbasis identity, which is
   carried as a hypothesis. `peterssonGram_eq_waveTraceProduct` is that hypothesis restated.
3. **"The certificate grows doubly exponentially in √x."** [READ] By the section's own formula
   (`T ≳ 2e^{4√x}`, `J ~ T·a`) the growth is exponential in `√x`. The conclusion, that the band
   method does not reach every `x`, is unaffected.
4. **"`StrongHalfGap` is FALSE."** This is a numerical verdict: receipt 369 measures `E/Var` at
   `0.125`, and receipts 372–375 give `λ_min = 0.1242–0.1457` variationally. No window refuting
   it is certified in the kernel. Read it as "measured to fail", tag [READ].
5. **"`RHClose/MonoMoments.lean` … is imported by nothing."** True when written;
   `September21PencilEntries299` imports it.
6. **"Entries are now fully explicit."** No unevaluated special function remains, but `hML` is
   still a `τ`-integral of `archKernel` against cosines. It is arb-certified (receipt 265), not
   kernel-checked.
7. **"Every declaration pure trio."** This held on disk, not at the commit. Until today HEAD's
   `LegendreBlock.lean` still carried its `sorry`, so at HEAD `Band299Weld` and `TowerBand299`
   depended on `sorryAx`. Also, ten committed verification files imported 44 modules that were
   never committed. Two commits fix this:
   - `5cfbac97` commits `LegendreBlock`.
   - `ce54ef85` commits the 44 modules plus the appended declarations in `DeBruijnBudget` and
     `PolyaPrimeEnergyLimit` that seven of them use.

   **Clean-HEAD check, 2026-09-22.** `git archive HEAD` was extracted with the build cache
   cloned in. `lake build --no-build` found 11 modules out of date, the same staleness as in the
   working tree, left by earlier `--old` builds. Each was compiled alone, deps first, one Lean
   worker capped at `-M 12288`: 11/11 built, 0 errors, 0 `sorryAx`. The repeat `--no-build` over
   all 27 committed September 20–22 verification modules then reported
   `All targets up-to-date (8765 jobs)`, and none of the 721 replayed axiom prints in those cones
   contains `sorryAx`. Stale outside those cones and not rebuilt: `RHClose.Main`,
   `CombCeiling`, `ThetaBridge`, `PhotonLine`, and hence `Gate` and the umbrella.

### On the proof path: `RHClose/CasimirHinge.lean`, and the archimedean place as a Casimir function [KERNEL]

The hinge now lives in RHClose proper. The umbrella imports it, and the Gate prints its 18
declarations. The file `verification/September22CasimirHinge.lean` stays as the dated receipt.
`lake build --old RHClose.CasimirHinge` compiled that module alone (17 s, 0 errors, 0 `sorryAx`),
and all 18 print pure trio. §1–§3 are carried unchanged. §4 is new:

- `termK_eq_casimir`: with `C = ¼ + τ² = casimir(½ + iτ)`,
  `termK n τ = (C − ¼) / ((n + ¼)(C + 2n(2n+1)))`.
- `termK_eq_resolvent`: `termK n τ = 1/(n + ¼) − casimir′(ρ)/(C − casimir(ρ))` at the trivial zero
  `ρ = −2n`, with `casimir(ρ) = −2n(2n+1)` and residue `casimir′(ρ) = 1 − 2ρ = 4n + 1`. It is the
  symmetrized pair `1/(s−ρ) + 1/(1−s−ρ)` written in the Casimir.
- `archKernel_eq_archCasimir`: `archKernel τ = archCasimir(C)`. The archimedean multiplier depends
  on the frequency only through the Casimir.
- `archCasimir_mono`, `archCasimir_floor`, `archKernel_zero_le_archCasimir`: `archCasimir` is
  nondecreasing on the tempered range `C ≥ ¼`, and its least value there is
  `archKernel 0 = k(0)`, at the floor.
- `archCasimir_term_zero`: the `n = 0` term is `4 − 1/C`, a simple pole at the photon's Casimir
  `C = 0` with residue `−1`.
- `levy_mass_casimir`: the Lévy masses `2k + ½` of `tsum_levy_weight` satisfy
  `¼ − (2k+½)² = casimir(−2k)`. The lightest, `½`, is the photon.

**Reading [READ].** At the archimedean place, the Weil multiplier is a resolvent sum of the
Hamiltonian `A†A` over the trivial zeros' Casimirs `−2n(2n+1)`. At a finite place it is a
function of the Hecke operator, and the nontrivial zeros enter the explicit formula through the
same resolvent `casimir′(ρ)/(C − casimir(ρ))`. So all three sides of the explicit formula (trivial
zeros, nontrivial zeros, primes) now meet in one coordinate. On `L²` the Casimir is `≥ ¼`, so the
archimedean form's bottom is `k(0) ≈ −5.37`, reached at the floor. This is the archimedean cap
that `CombTelescope` and `ArchFloor` (2026-09-16) measured. The photon pole sits just below that
spectrum, at `C = 0`. None of this proves a positivity statement.

## 2026-09-23 — two more welds on the Casimir [KERNEL]

**The July operator route in Casimir form (`RHClose/CasimirTransport.lean`, 9/9 pure trio; own build 7.6 s).**
`Transport.TransportHypothesis` (proof.md "The finish" → "Heisenberg + Hurwitz") asks for a symmetric `A` with
eigenvalue `i(2z − 1)` at every nontrivial zero. `casimir_eq_bbm_sq`: `((i(2z−1))² + 1)/4 = casimir z`.
So `casimirOf A = (A² + 1)/4`, the Berry–Keating operator squared plus a quarter, which has the same shape as
`A†A = (−i∂)² + ¼` at the archimedean place. Proved:
- `casimirTransport_of_transport`: the July hypothesis implies `CasimirTransportHypothesis`, which asks only for
  a symmetric operator with the zeros' Casimirs among its eigenvalues.
- `re_inner_casimirOf_ge`: `⟪Bv, v⟫ = ¼(‖Av‖² + ‖v‖²) ≥ ¼‖v‖²`. The floor holds by construction, since
  `B − ¼ = ¼A²` is a square. This is the ledger's closing shape (2026-07-02: "`W ≥ 0` becomes `‖Tg‖²`") at the
  operator level.
- `casimir_eigenvalue_ge_quarter`: every eigenvalue is real and at least `¼`.
- `rh_of_casimirTransport`: RH from the Casimir form alone.
[READ] The hypothesis is RH-strength; constructing `V` and `B` is the whole open content, as for the July form.

**One Casimir at every place (`RHClose/CasimirPlaces.lean`, 9/9 pure trio; own build 11 s).**
- `xi_eq_neg_half_casimir_mul`: `ξ(ρ) = −½·casimir(ρ)·Λ(ρ)` on `Re ρ > 1`.
- `ward_prime_eq_ihara_photon`: at a good prime the Ward eigenvalue `σ₁(p) = p + 1` of `HeckeLOperator.ward_all`
  is `iharaEig p 0`, the Ihara value at Casimir `0`.
- `poleMoment_eq_ground_overlap`: for a window, `poleMoment g = ∫ g(w) cosh(w/2) dw`, the overlap with the
  archimedean ground state (`Oscillator.annA_mirror`). The pole term is twice that overlap squared
  (`pole_term_eq_ground_overlap_sq`).
- `ramanujan_iff_casimir_floor`: for `q > 1`, `|λ| ≤ 2√q` iff `λ = iharaEigC q (½ + iθ)` for a real `θ`, and then
  `casimir(½ + iθ) = ¼ + θ² ≥ ¼`.
- `photon_off_circle`: `q + 1 > 2√q` for `q ≠ 1`, and the photon's Casimir is `0`.
[READ] At a finite place the Ramanujan bound is the Casimir floor. At the archimedean place the same floor is RH
(`GraphCasimir.rh_iff_casimir_ge_quarter`). The photon is Casimir `0` at every place: the ground state at ∞, the
Ward eigenvector at `p`, the pole of `Λ`. None of this proves the floor at ∞.

**Tests of the three Casimir modules (2026-09-23).**
- Numbers, `sage/381_casimir_weld_tests.sage` (34/34 rows, dps 40): `archKernel = archCasimir` at four frequencies
  (diff ≤ 7e-41); `H 0 = ¼·Xi_line` at z = 0, 1.3, 5 (≤ 1.4e-42); the Pólya density's transform `= ξ(s−½) + ξ(s+½)`
  at z = 0, 1.3, 5, γ₁ (≤ 1.3e-41); the pole moment equals the ground-state overlap; the Sturm ¼ identity; the
  Casimir equals the Berry–Keating value squared. On the actual `B₂(167)` spectrum, all 14 cusp eigenvalues lie
  within `2√2`, are rebuilt from a tempered Ihara parameter (≤ 9e-41), and have Casimir `≥ ¼`. The photon `3` lies
  off the circle and equals the Ihara value at Casimir `0`.
- Lean, `verification/September23CasimirWeldTests.lean` (the 9 printed tests are pure trio):
  - `HeckeTower` has no inhabitant, so the Ward ↔ Ihara weld is also instantiated on the literal 167 matrices:
    `ward_167_p_is_ihara` for `p = 2, 3, 5, 7, 11, 13`.
  - The floor is sharp: `casimir_floor_attained` gives eigenvalue exactly `¼`, and `casimir_floor_exceeded`
    gives `½`.
  - `photon_not_tempered_two`: no real `θ` puts `λ = 3` on the `q = 2` circle.
  - `creA_annA_const`: `A†A 1 = ¼`.
  - `polyaDensity_normalizations_agree`: the (7.4) route (`cosTransform_polyaDensity` at `z = 0`, `ξ(0) = ξ(1) = ½`,
    and the even split) and `PolyaProbability.integral_polyaDensity` both give total mass `1`.

**Route 3's heat flow in Casimir coordinates (`RHClose/CasimirHeat.lean`, 7/7 pure trio).** A strip of half-width
`Δ` has Casimir level `stripCasimir Δ = casimir(½ + Δ) = ¼ − Δ²`. `deBruijn_strip_casimir` shows that heat time `t`
raises the level by exactly `2t` (de Bruijn's Theorem 13). The trivial strip sits at `0`, the photon
(`stripCasimir_half`). The floor `¼` is width `0` (`stripCasimir_eq_quarter_iff`; testing found and removed an
unused sign hypothesis). From level `C` the floor, with real-rooted approximants, is reached after `(¼ − C)/2`
(`heat_time_to_floor`). `photon_step_to_floor` is `realRootedApprox_H_eighth` with `1/8 = (¼ − 0)/2`. [READ] So
`Λ ≤ (¼ − C)/2` for any strip level `C` that `H 0` admits; the only known level is the photon's.

**The floor in the RH hub (`RHClose/CasimirHub.lean`, 9/9 pure trio).** `CasimirFloor` (every nontrivial zero's
Casimir is real and `≥ ¼`) is proved equivalent to each of: RH, `PolyaGap`, `SharpGap`, `∀ x > 1, 0 ≤ groundEnergy x`,
`Λ' ≤ 0`, `LambdaDN Φ ≤ 0`, and `ArchDominatesComb`. `casimirFloor_of_strip_at_floor` and
`casimirFloor_of_casimirTransport` give it one way each. These are compositions only: the `⅛` Pólya gap, the
ground-energy sign, `Λ ≤ 0` and the `¼` floor are one checked statement.

## 2026-09-23 (later) — de Bruijn's Theorems 26 and 27 reduced to Lemma 3 [KERNEL]

`RHClose/BudgetLeastStrip.lean`: 24 declarations, every one `[propext, Classical.choice, Quot.sound]`, no `sorry`.
`lake build --old RHClose.BudgetLeastStrip` built that module alone (31 s; 8,378 jobs replayed).

de Bruijn's proof (1950, printed pp. 219–220, read from the PDF this session) takes the least strip over the
admissible class and shows a positive minimum shrinks. Here the shrink is iterated, so no infimum is needed:

* `four_z_B` — with `(X − a) g = 2λ X f − f'` (`BudgetNormalization.exists_budget_reduction_general`), the
  `cosh`-shift of `B_g` followed by the `sinh` phase step is exactly `4 z B_f`. The three integrability hypotheses
  of `BudgetDifferential.budgetTransform_reduction_ibp_of_integrable` are discharged here.
* `step_four` / `step` — `PhaseDoor.stripApprox_coshShift` then `stripApprox_sinhShift`: squared strip `D ≥ 3/2`
  becomes `D − 3/2` (the decrement `3/2` predicted in `BUDGET-INITIAL-STRIP.md`).
* `stripApprox_div_z` — new: `StripApprox Δ (z ↦ z F z)`, `F 0 ≠ 0` ⟹ `StripApprox Δ F`. Each approximant is divided
  by the real quadratic through its root nearest `0`; Hurwitz supplies the root, maximum modulus the limit.
* `iterate_strip` — after `k` steps the squared strip is `max (D₀ − 3k/2) 0`.
* `deBruijn_budget_poly_of_initialStrip` — **Theorem 26** from `InitialStripClass λ n`.
* `deBruijn_budget_prod_of_initialStrip` — **Theorem 27**, through `BudgetTransformLimit.deBruijn_budget_prod_of_poly`.

The remaining input on this line is `InitialStripClass λ n` (de Bruijn's Lemma 3 in class form: some uniform strip for
the admissible class of degree `n`), whose proof de Bruijn omits. `DeBruijnBudget.deBruijn_budget_poly` and
`deBruijn_budget_prod` keep their `sorry` until that lemma is proved; they are not on the RH close. The tree's
`sorry` list is unchanged in count (5): two in `WaveClose` (RH itself, and a fixed-width zero-free strip), two in
`DeBruijnBudget` (now each one lemma from closed), one in `LambdaClass` (Newman's `Λ > −∞` branch of an unused lemma).

## 2026-09-23 (later) — general Hadamard, the Laguerre–Pólya bridge, `NewmanMonotone` proved [KERNEL]

Every declaration below prints `[propext, Classical.choice, Quot.sound]`; each module was built alone (`lake build --old`).

* **`RHClose/HadamardGeneral.lean`** (16 s). `RiemannHypothesis/Hadamard.lean`'s proof uses four facts about `ξ`: entire,
  `ξ(0) ≠ 0`, growth `‖ξ s‖ ≤ exp(C‖s‖ log‖s‖)`, and the Jensen count. The file is that proof for any
  `E : GrowthEntire` (structure carrying those hypotheses), transcribed mechanically; `zeroCount` re-proves
  `Xi.xi_zeroCount_of_growth` with `log ‖F 0‖` for `log ½`; the base point `2` moves to `0`.
  `hadamard_factorization : ∃ A B, ∀ s, F s = e^{A+Bs}·∏ E₁(s/u)^{m_u}`, `hadamard_logDeriv`.
* **`RHClose/HadamardStripGeneral.lean`** — the Laguerre–Pólya bridge. `stripApprox_of_zeros_in_strip`: a real
  `GrowthEntire` function whose zeros all lie in `|Im| ≤ Δ` is in `StripApprox Δ`. Each partial Hadamard product is
  `κ_n e^{σ_n s} P_n(s)` with `κ_n, σ_n` real and `P_n` a real polynomial with those zeros; the class is closed under
  limits. `realRootedApprox_of_real_zeros` is the real-rooted case.
* **`RHClose/TransformGrowth.lean`** — `growth_of_doubleExp` (half-line cosine transforms of kernels
  `≤ C e^{cu − a e^{2u}}` have order-one growth, via Fenchel `Lu − a e^{2u} ≤ (L/2)(log(L/2a) − 1)`); `heat_phi_bound`
  (`e^{tu²}Φ(u) ≤ C e^{9u/2 − (π/2)e^{2u}}` for every real `t`); `growthH t : GrowthEntire` for `H t`;
  **`newmanMonotone_holds : NewmanMonotone`** (the classical form, previously a named hypothesis); and
  **`rh_of_Lambda_nonpos : Lambda ≤ 0 → RH`** with no hypothesis.
* **`RHClose/LambdaClass.lean`**: the `sorry` in `lambda_le_lambda'` (Newman's `Λ > −∞` branch) is filled:
  `RealRootedTimes ⊆ ApproxTimes`, so the branch is empty. `lambda_le_lambda'` is now pure trio.
  Dependents of `LambdaClass` (`NewmanGeneral`, the umbrella, `Gate`) were not rebuilt.

`sorry` in `RHClose` (tactic occurrences, comments excluded): **4**, was 5 — `WaveClose` ×2 (RH itself; a fixed-width
zero-free strip) and `DeBruijnBudget` ×2 (de Bruijn's Theorems 26/27, now each only Lemma 3 from closed,
`BudgetLeastStrip`). The Lemma 3 bridge half is now available (`HadamardStripGeneral`, with the budget transforms'
growth from `growth_of_doubleExp`); the analytic half (a uniform zero strip for `B_g`) is open.
Not counted above: `RiemannHypothesis/` carries its own `sorry`s (`ExplicitFormula`, `KnifeConstruction`, `KnifeT34`,
`TowerLimitClosed`, `Certificate`, `Collapse`), seen in this session's build logs, not audited here.

## 2026-09-23 (later still) — Lemma 3, stage (A): the half-step Beta integral, uniform in `Im ν` [KERNEL]

**`RHClose/GammaHalfStep.lean`** (31 theorems, every one `[propext, Classical.choice, Quot.sound]`; built alone). The
analytic half of Lemma 3 runs through Bessel-type integrals `J(ν) = ∫₀^∞ t^{ν−1} e^{−a(t+1/t)} dt` at half-integer
shifts, so it needs the half-step Gamma ratio **uniformly in `Im ν`** (the caveat in `BUDGET-INITIAL-STRIP.md`). With
`B(ν) = B(ν,½)`:

* `Bh_mul`: `B(ν)·B(ν+½)·ν = π` exactly (two Beta–Gamma identities and `Γ(½)² = π`).
* `norm_Bh_sub_le`: `B(ν) − B(ν+½) = ∫₀¹ x^{ν−1}φ`, `φ(x) = √(1−x)/(1+√x)`; one integration by parts gives
  `|B(ν) − B(ν+½)|·|ν| ≤ (√π+1)/(2√Re ν)`.
* `ratio_le`: `|B(ν+½)/B(ν) − 1| ≤ 2/Re ν` for `Re ν ≥ 1`. It follows from `|r−1|² ≤ K²|r|`, which `Bh_mul`
  supplies (`|B|²|r||ν| = π`).
* `re_pos`, `norm_le_two_re`, `norm_sq_le`: for `Re ν ≥ 6`, `Re B(ν) > 0` and `|B(ν)| ≤ 2 Re B(ν)`, the sector. The
  proof is connectedness of the half-plane: `B² = π/z` with `Re z ≥ −|z|/2`, so `Re B` never vanishes, and it is
  positive on the real axis. Also `|B(ν)|² ≤ 3π/(2 Re ν)`.

No `√ν` is taken. The plan for the rest: `ρ := J(ν−½)/J(ν)`, and `R_k := J(ν−k/2)/J(ν) = ρ^k(1+O(1/Re ν))` comes from
`ratio_le` plus stage (B). Stage (B) is `J(ν)a^ν/Γ(ν) = 1 − E(ν)`, `|E| ≤ a²/(Re ν − 1)`, via the `J₀` Laplace
representation. The sector of `ρ` comes from `norm_le_two_re`. Then `|∏(1 + 2b_jρ + ρ²)| ≥ c^n ∏(1 + 2b_j|ρ| + |ρ|²)`
beats the error uniformly in the roots `b_j > 0`. Stages (B)–(D) are not built. `sorry` count unchanged (4).

## 2026-09-23 — Lemma 3, stage (B): `J(ν)` relative to `Γ(ν)`, uniform in `Im ν` [KERNEL]

**`RHClose/BesselGamma.lean`**: 23 theorems, every one `[propext, Classical.choice, Quot.sound]`, built alone.
`J(ν) = ∫₀^∞ t^{ν−1}e^{−a(t+1/t)} dt` (`= 2K_ν(2a)`) is the building block of the budget transforms.

* `abs_G_le`: `G(y) = Σ(−y)^k/(k!(k+1)!)` (`= J₁(2√y)/√y`) satisfies `|G| ≤ 1` on `y ≥ 0`. The proof is the
  representation `∫₀^π cos(2√y sinθ)cos²θ dθ = (π/2)G(y)`, which is Wallis with a `cos²` weight, termwise.
* `laplace_G`: `a∫₀^∞e^{−tu}G(au)du = 1 − e^{−a/t}`.
* `J_eq`: **`J(ν) = a^{−ν}Γ(ν)(1 − a²E(ν))`**, where `E(ν) = ∫₀^∞G(a²v)(1+v)^{−ν}dv`, for `a > 0`, `Re ν > 1`.
  The proof inserts `laplace_G`, uses Fubini on `(0,∞)²`, evaluates the exact Gamma integral in `t`, then
  substitutes `u = av`.
* `norm_E_le`: **`|E(ν)| ≤ 1/(Re ν − 1)`**, with no dependence on `Im ν`. This is the point of the `G` device:
  every `t`-integral becomes an exact `Γ(ν)`, so nothing is divided by `|Γ(ν)|`.

With stage (A) (`GammaHalfStep`: `|B(ν+½)/B(ν) − 1| ≤ 2/Re ν`, the sector `|B| ≤ 2 Re B`), the ratio
`J(ν−k/2)/J(ν) = a^{k/2}∏_{i≤k}(B(ν−i/2)/√π)·(1 − a²E(ν−k/2))/(1 − a²E(ν))` is now controlled uniformly.
Open in Lemma 3: stage (C), the Mellin expansion `B_f(−2is) = ½e^{−λ/2}2^{−m}c Σ_k e_k J(s+(k−m)/2)`
(`t = e^{2u}`, `a = λ/4`), and stage (D), the product lower bound, the strip, and the bridge. `sorry` count unchanged (4).

## 2026-09-23 — Lemma 3, stage (D): the uniform zero-free half-plane for the shifted sums [KERNEL]

* **`RHClose/BudgetQuadratic.lean`** (12 theorems, trio; commit `4a59cb15`). `Q = ∏_{ν<m}(c_ν + 2X + c_νX²)` has
  nonnegative coefficients. For `|ρ| ≤ 2 Re ρ` and `|ρ| ≤ ½`, `|Q(ρ)| ≥ 2^{−m}Q(|ρ|)`, uniformly in the `c_ν > 0`.
  `sum_perturbed_ne_zero`: `Σ_k q_kρ^k(1 + ε_k) ≠ 0` whenever every `|ε_k| < 2^{−m}`.
* **`RHClose/BudgetZeroFree.lean`** (13 theorems, trio). `Gamma_shift` and `J_shift` give
  `J(ν − k/2) = a^{−ν}Γ(ν)∏_{i<k}x_i(1 − a²E(ν − k/2))` with `x_i = (√a/√π)B(ν − (i+1)/2, ½)`. The half-steps are
  telescoped (`inv_ratio_le`, `tele_bound`, `prod_ratio_bound`). **`sum_J_ne_zero`**: for
  `Re ν ≥ A₀(a,m) = m + 9 + 6a + 2^m(64m² + 2a² + 1)`, `Σ_{k≤2m} q_k J(ν − k/2) ≠ 0`, for every choice of `c_ν > 0`.

This is the analytic content of de Bruijn's Lemma 3, at fixed `λ` (`a = λ/4`) and degree `m`, uniform over the negative
roots, by the method he cites (Theorem 25). What is left of the `DeBruijnBudget` `sorry`s is plumbing:

1. stage (C), `B_f(−2is) = (A e^{−λ/2}/2^{m+1}) Σ_k q_k J(s + m/2 − k/2)`
   (`1 + c cosh u = (e^u/2)(c + 2e^{−u} + ce^{−2u})`, `t = e^{2u}`);
2. evenness in `z` gives the strip `|Im z| ≤ 2(A₀ − m/2)`;
3. the bridge: `B_f` as `GrowthEntire` (`growth_of_doubleExp`, `budgetTransform_eq_two_transform`), real on the real
   axis, then `stripApprox_of_zeros_in_strip`.

`sorry` count unchanged (4).

## 2026-09-23 — de Bruijn's Lemma 3 proved; Theorems 26 and 27 proved [KERNEL]

* **`RHClose/BudgetMellin.lean`** (10 theorems, trio; commit `972c3274`), stage (C).
  `B_f(−2is) = (A e^{−λ/2}/2^{m+1}) Σ_{k≤2m} q_k J(λ/4, s + m/2 − k/2)`. The steps are evenness, the expansion
  `1 + c cosh u = (e^u/2)(c + 2e^{−u} + ce^{−2u})`, and `t = e^v`, `v = 2u`.
* **`RHClose/BudgetInitialStrip.lean`** (12 declarations, every one `[propext, Classical.choice, Quot.sound]`;
  built alone).
  * `B_zero_im_le`: every zero of `B_f` has `|Im z| ≤ 2A₀(λ/4, n)`, uniformly over the negative roots.
  * `growthB`: `B_f` is `GrowthEntire` (`growth_of_doubleExp`, kernel `≤ A e^{S²/2λ}e^{−(λ/8)e^{2u}}`).
  * `B_conj`: `B_f` is real on the real axis.
  * **`initialStripClass : InitialStripClass λ n`**, by the Laguerre–Pólya bridge. This is **de Bruijn's Lemma 3**,
    whose proof the 1950 paper omits.
  * **`deBruijn_budget_poly_closed`** (Theorem 26) and **`deBruijn_budget_prod_closed`** (Theorem 27), with the
    hypotheses and conclusions of `DeBruijnBudget.deBruijn_budget_poly` / `deBruijn_budget_prod`, and no `sorry`.

The chain is `GammaHalfStep` → `BesselGamma` → `BudgetMellin` → `BudgetQuadratic` → `BudgetZeroFree` →
`BudgetInitialStrip`: 101 declarations across six modules, all trio.

What this is and is not:
* It closes two classical theorems (de Bruijn 1950, Theorems 26 and 27) and the lemma the paper leaves unproved.
* As recorded above (the `BudgetLeastStrip` entry), these theorems **are not on the RH close**.
* The `sorry` text in `DeBruijnBudget.lean` stays, for two reasons. That file sits upstream of `BudgetLeastStrip`,
  so it cannot import the proof. Editing it would also rebuild its import cone. The proved forms live in
  `BudgetInitialStrip`, and no proof in the tree uses the `sorry`'d statements; only
  `verification/September13RHDependencyMapDeBruijn.lean` prints them.
* RHClose `sorry` occurrences: 4 in text. That is `WaveClose` ×2 (RH itself, a fixed-width zero-free strip) and
  `DeBruijnBudget` ×2, which now have proved counterparts. **RH is not proved.**

## 2026-09-23 — route 3 welds: `Λ = Λ'`, Theorem 13 on actual zeros, `WaveClose`'s targets exactly [KERNEL]

* **`RHClose/LambdaWeld.lean`** (10/10 trio, commit `fa821d0e`).
  * `realRootedTimes_eq_approxTimes` and **`lambda_eq_lambda'`**: the classical de Bruijn–Newman constant is the
    approximation-class constant.
  * **`rh_iff_lambda_nonpos`**: `RH ↔ Λ ≤ 0` for the classical `Λ`, no citation. `casimirFloor_iff_lambda` states it
    in the hub.
  * `lambda_mem_realRootedTimes` and `mem_realRootedTimes_of_le`: the real-rooted times are exactly `[Λ, ∞)`, and
    `H_Λ` is itself real-rooted.
  * **`mem_realRootedTimes_of_zeros_in_strip`** (de Bruijn's Theorem 13 on actual zeros): if the zeros of `H_{t₀}` lie
    in `|Im| ≤ Δ`, then `t₀ + Δ²/2` is a real-rooted time.
  * **`lambda_le_of_zeros_near_line`**: if every nontrivial zero has `|Re ρ − ½| ≤ Δ`, then `Λ ≤ Δ²/2`.
  * `exists_zero_off_line_of_lt_lambda`: if `Δ²/2 < Λ`, some zero has `|Re ρ − ½| > Δ`.
* **`RHClose/StripZeros.lean`** (7/7 trio, commit `c3b240e7`).
  * `abs_im_le_of_stripApprox`: Hurwitz for strips.
  * **`stripApprox_Xi_line_iff`**: the strip class of `Xi_line` is exactly its zero strip.
  * **`target2_iff`**: `WaveClose` Target 2 holds iff some `Δ < ½` gives a zero-free strip. It would give `Λ < ⅛`
    (`lambda_lt_eighth_of_target2`).
  * **`target1_iff_rh`**: Target 1 is RH.
  * The [READ] arguments in `WaveClose.lean`'s comments are now theorems; both `sorry`s stand.

Reading [READ]. `mem_realRootedTimes_of_zeros_in_strip` at `t₀ > 0` is the reduction behind every known unconditional
improvement of the de Bruijn–Newman upper bound:
* Ki–Kim–Lee 2009, `Λ < ⅛` in our normalization.
* Polymath15 2019, `Λ ≤ 0.22` in Rodgers–Tao normalization, which is `Λ_RT = 4Λ_ours`, so about `0.055` here.

Both prove a zero-free strip `|Im| ≤ y₀` for `H_{t₀}` at some `t₀ > 0`. At positive time this is attainable:
* The heat factor shifts the effective abscissa of the Dirichlet series by about `t log(height)`.
* So at large height the `n = 1` term dominates, the same mechanism as the trivial half-plane `Re w > 1`.

This dominant-term argument (a relative asymptotic uniform in the height, a sector, a lower bound) is the one just used
for Lemma 3 (`BesselGamma`, `BudgetZeroFree`). None of it reaches `Λ ≤ 0`, since Rodgers–Tao gives `Λ ≥ 0`.

The new modules of 2026-09-23 are not in the `RHClose` umbrella or `Gate`: `HadamardGeneral`, `HadamardStripGeneral`,
`TransformGrowth`, `GammaHalfStep`, `BesselGamma`, `BudgetQuadratic`, `BudgetZeroFree`, `BudgetMellin`,
`BudgetInitialStrip`, `LambdaWeld`, `StripZeros`, and `BudgetLeastStrip` from earlier. Adding them needs a root build.

## 2026-09-23 — route 3: Ki–Kim–Lee's `Λ < ⅛`, assembled; Jensen's theorem; what the two inputs need [KERNEL]

Source read whole: Ki–Kim–Lee 2009 (`Refs/papers/kikimlee2009.pdf`, §1–§6). de Bruijn 1950 was read for Theorems 3–9a
and §6 Lemma 2 (scan pages 199–203, 212–215). Their `Ξ_λ` is our `H t`, so their `Λ < ½` is our **`Λ < ⅛`**.

* **`RHClose/KKLStrict.lean`** (3/3 trio, `09dfbe4b`).
  * **`lambda_lt_eighth_of_kkl : KKLFiniteNonreal → KKLStrictShrink → Λ < ⅛`**.
    * de Bruijn's strip on actual zeros at `t = 1/32` (`zeros_in_strip_of_le_eighth`).
    * Theorem 2.7 at `t₀ = μ = 1/32`.
    * `LambdaWeld.mem_realRootedTimes_of_zeros_in_strip`.
  * The inputs are named propositions: KKL Theorem 1.3 (finitely many non-real zeros at `t > 0`) and Theorem 2.7 (the
    strict shrink).
* **`RHClose/JensenEntire.lean`** (5 theorems + 1 definition, trio, `640953ac`).
  * **Jensen's theorem** (KKL Theorem 2.5) for real `GrowthEntire` functions (`im_logDeriv_mul_im_nonpos`). It uses
    today's Hadamard factorization, with the conjugate pairs summed through `conjZeroEquiv`.
  * **KKL's Corollary** (`exists_zero_jensen_disk`), the step of the Theorem 2.7 chain.

**What `KKLStrictShrink` still needs** (KKL §2):
* Lemma 2.1 (`e^{−μD²}((z−a)g) = (z−a)h − 2μh'`).
  * In kernel language it is lighter: if `f = ∫K e^{izu}` vanishes at a real `a`, then `f/(z−a)` has kernel
    `i e^{−iau}∫_u^∞ e^{iav}K`, still super-Gaussian, and `e^{−μD²}` is multiplication by `e^{μu²}`.
  * Pairs `±a` keep the kernel even, so `DeBruijnGeneral.deBruijn_thm13` gives KKL Theorem 2.3.
* **KKL Theorem 2.2**: `e^{−μD²}` does not increase the number of non-real zeros, counted with multiplicity.
  * This is de Bruijn's Theorem 9a per cosh step. Its proof is his §6 Lemma 2: for real polynomials `U, V`, if
    `W = U + iV` has `n` roots in one half-plane, then `U` has at most `n` conjugate pairs of non-real roots. It is proved
    by the argument of `W` along `ℝ`.
  * It then passes to the limit by a **multiplicity-aware Hurwitz theorem**, which needs the argument principle.
  * **Shown absent:** `argument principle`, `Rouché`/`Rouche`, `circleIntegral … logDeriv`, zero counts, in Mathlib and
    all five trees. `Analysis/Complex/Hadamard.lean` is the three-lines theorem, not a factorization.
  * `RiemannHypothesis/HurwitzZeros.lean` avoided multiplicity on purpose; that avoidance is what is now in the way.
* The multiplicity bookkeeping of the chain.

**What `KKLFiniteNonreal` needs** (KKL §3–4):
* Proposition 3.1: for every `ε > 0`, finitely many zeros off the `ε`-strip. It is a saddle-point analysis of
  `∫_i^{i∞} x^{−7/4}(log x)^m e^{λ(log x)² + iπt log x}ψ^{(−1)}(x)dx` along complex paths, with the conformal inverse of
  `e^z − 1 − z = u²/2`. No saddle-point method exists in any tree.
* KKL Theorem 2.4 (Ki–Kim 2003, Theorem 2.2). That paper is **not in `Refs`**.

Scale [READ]: the argument principle with multiplicity-aware Hurwitz, then Lemma 2, then Theorem 2.2, then the chain,
is a foundation build of several modules. The saddle point is larger. The payoff is KKL's `Λ < ⅛`, the first kernel
improvement below de Bruijn. It does not approach `Λ ≤ 0`.


## 2026-09-23 (evening) — the FLT carrier, and a swing at `ClippedGlobalClose` on the real Brandt tower

Tom: "okay attempt to close RH". The tip is `ClippedGlobalClose.riemannHypothesis_of_clippedCompleteWaveLimits`
(uncommitted Sep 20 file; documented in `verification/September20TwistedTransfer.md`). Tag `[KERNEL]` for named Lean,
`[C]` for receipts (floating, not certified), `[READ]` for readings.

### The carrier [KERNEL]

* `RHClose/HeckeRecursionNonneg.lean` (`9442aa52`, 10/10 trio): the Hecke recursion `T_{k+2} = A T_{k+1} − ℓ T_k` is
  entrywise nonnegative from `A ≥ 0`, row sums `ℓ + 1` and symmetric support (non-backtracking dart counts).
* `RHClose/HeckeTowerFromPrimes.lean` (`6ef93cf8`, 35/35 trio): a commuting prime family (nonneg, row sums `ℓ+1`,
  symmetric support off the level, photon-fixing involution at the level) gives `toInvolutedHeckeTower` and, with prime
  Eichler weights, `toHeckeEichlerMetric` (the Eichler-symmetric bicommutant is closed under `1, *, −, ℤ•`).
* `lean_flt_base/` (Lean 4.33, FLT @ `aa2d8b34`; uncommitted, closure still building): `FLTBase/SSCarrier.lean` is
  written, not yet compiled. It instantiates the family with the transposed `SSLevelDatum.vertexHecke` at `M = 1`,
  `s = 2`, levels `q ≥ 5`; the level involution from `pow_q_sq_eq_self_of_mem_ssJSet`; widths from
  `placeRamificationJ_charLGeomPlaceOfPoint_eq_one_and_placeWidth_eq_jWidth` (Frobenius fixes `0`, `1728`);
  `ssH_eq` = `⌊q/12⌋ + [q≡2 (3)] + [q≡3 (4)]` from `card_eq_of_ssJSet` (so `H(167) = 15`); `towerSeq`, `metricSeq`
  on `lvl k` = least prime `≥ k+5`. That fills `height, level, tower, metric, carrier_nonempty, cofinal`.
* Not supplied by FLT: `EichlerTraceTower`. Shown search of `flt_e2e` `Theorems/` + `Definitions/` file names:
  `hurwitz|Hurwitz` 0; `classNumber` 3 (idèle class numbers of number fields); trace of `vertexHecke`/`heckeT` 3
  (Galois/Atkin–Lehner traces, not Brandt); `Ramanujan|Hasse|abs_ap_le|sq_le_four` none on Brandt eigenvalues.
* The tip runs on Lean 4.28, the FLT carrier on 4.33; joining them means moving the tip's cone (629 local
  modules, ~140k lines). Not started.

### The swing, and where it breaks

* [KERNEL] `forwardHorizonCoefficient P c n = a₊(u)·c n`, `reflectedHorizonCoefficient P c n = a₋(u)·c n`,
  `a± = e^{±u/4}/√(2cosh(u/2)) > 0` (`GoldenHorizonMirrorBoost`), and `horizonCoefficient_diagonal_conservation`:
  `a₊² + a₋² = 1`. Hence `(a₊ + a₋)² = 1 + sech(u/2) ∈ (1, 2]`. Finite identity: coherent − orientation = `2 tr(F R)`.
* [READ] If the photon-clipped V-label Gram is asymptotically diagonal (class/Kloosterman cross terms → 0) and the
  coefficient map's weight sits on primes (prime powers carry vanishing weight at the horizon), then
  `lim tr(F R) ≥ 0`, so the tip's two targets force `Var/4 ≥ E` on every window. With `SharpGap` the tip would need
  `Var/8 ≤ E ≤ Var/4` for all windows.
* [C] Receipts `04_substrate/sage/228`, `228a`: `E/Var` for `bump(w/log 2)·cos(Kw)` crosses `1/4` between `K = 24`
  and `32`: `0.2703, 0.3044, 0.3264, 0.3670` at `K = 32, 48, 64, 96`. Stable across grid 2001/4001, radius 2/3,
  primes to 128/1024, widths `log 2`/`log 3`, bump and Gaussian·bump envelopes. The archimedean Lévy part dominates
  (log-growth in `K`). Control `K = 0` reproduces receipt 226 exactly.
* [C] Receipt `228b` (receipt 226's exact newform Gram code, Brandt controls asserted; tip's coherent-preserving
  Householder map), `P = 1601`:

  | window | E/Var | coherent/orientation | required | 2tr(FR) | required | off-diagonal (P=1009 → 1601) |
  |---|---|---|---|---|---|---|
  | bump (control) | 0.1251 | 1.954 | 1.999 | +0.00295 | +0.00309 | −0.00046 → −0.00049 |
  | bump·cos 16 | 0.2046 | 1.996 | 1.222 | +0.0456 | +0.0186 | −0.0046 → −0.0038 |
  | bump·cos 32 | 0.2703 | 1.996 | 0.925 | +0.0538 | −0.0083 | −0.0085 → −0.0026 |
  | bump·cos 64 | 0.3265 | 1.996 | 0.766 | +0.0492 | −0.0312 | −0.0054 → +0.0033 |

  Orientation/E on the oscillatory windows is 0.30–0.55 at these levels.
* [READ] On the real Brandt tower with the tip's own map, the two limits need the horizon off-diagonal Hecke Gram to
  converge to a definite negative order-one value on oscillatory windows (about −0.06 to −0.08 here). Measured: at most
  `1e−2`, sign-varying, shrinking from 1009 to 1601. Two levels, not certified. The RH content on this route is
  therefore the negative part of `Var/4 − E`, and it must be carried by the horizon cross-Gram. A smooth-profile map
  cannot carry it if Kloosterman sums over primes near `P` cancel. An arithmetic (signed, Kloosterman-correlated)
  coefficient map would be needed; 2026-09-19's "a signed/all-cusp supplier would be needed" (receipt 345) points the
  same way.
* Not claimed: RH; any Lean theorem about the limits; that no coefficient map works. Prime-power chains
  `q^b, q^{b+2}` can make a single V-label's forward and reflected coefficients opposite in sign (`a₊` rises and `a₋`
  falls in `u`); they carry vanishing weight in the continuum.

## 2026-09-26 — ζ(5) applied to the photon value and archimedean quartic term

Selected entry module: `RHClose.Zeta5Application`. The user explicitly
authorized one temporary `sorry` for importing the externally certified
irrationality of ζ(5). It is confined to
`Zeta5Input.irrational_realZetaFive`; no RH or transfer statement gained a hole.

**Standard-trio identities and estimates, current compiler checked:**

- `Zeta5Photon.photonFive_eq` and `heckeL_five_photon` specialize the
  existing restricted σ₁ / photon L-series at s=5. Normalizing by π⁴
  gives κ_N ζ(5)/90, κ_N=(1−N⁻⁵)(1−N⁻⁴).
- `Zeta5Archimedean.archKernel_quartic_expansion`, `_lower`, `_upper`
  give the actual kernel's cubic/fifth inverse-moment expansion with a
  nonnegative remainder bounded by τ⁶ M₇(1/4)/64, for every real τ.
- `Zeta5QuarterEvaluation.quarter_fifth_eq` proves
  M₅(1/4)=496ζ(5)+(5/3)π⁵ using even/odd decomposition and Mathlib's
  Bernoulli/Fourier theorem. Thus the quartic coefficient is exactly
  −31ζ(5)−5π⁵/48. `archKernel_zetaFive_lower` uses it in the kernel bound.
- `Zeta5Application.photon_archimedean_weight_five_weld` joins the
  normalized photon value to the shifted quartic coefficient exactly.

**Explicitly `sorryAx`-dependent:** the external irrationality input and
five applications, including the normalized photon and shifted quartic
irrationalities at N=167. Complete audit: 33 public declarations, 27
standard-only and 6 depending on that single input hole. See
`ZETA5-APPLICATION-2026-09-26.md` and
`verification/September26Zeta5/axiom_manifest.json`.

This is one special-value / kernel-coefficient connection. It does not
construct either same-window limit of `ClippedCompleteWaveLimits`,
prove `SharpGap`, or establish RH. The five modules and a separate
axiom-audit import were checked directly with cached dependencies;
the umbrella and Gate were not rebuilt.

## 2026-09-26 — golden-depth Ward arithmetic reaches the full prime energy

Following Tom's prime sum/product and φ-energy direction, three selected
modules now connect the full arithmetic family, beyond the s=5 value.
**[KERNEL: composition and coordinate transport, not a new gap estimate.]**

- `GoldenPrimeArithmetic` defines h(n)=log(n)/log(φ) and extracts b=μ*h.
  It proves b(n)=Λ(n)/log(φ), b(p^k)=h(p) for k>0, nonnegativity, and
  uniqueness from b*σ₁=h*id using the existing Dirichlet cancellation.
- `GoldenPhotonProduct.photonSum_eq_primeProduct` connects the whole
  restricted photon sum in golden-depth coordinates to its prime product
  for Re s>2, retaining both bad-level factors. `heckeL_goldenPhoton`
  supplies the actual operator eigenvalue; `photonSum_five` recovers the
  earlier ζ(5) normalization.
- `GoldenPrimeEnergy.reconstructed_energy_eq` identifies the complete
  reconstructed prime energy with `fullWeightedPrimeEnergy`, retaining
  every prime power. Its series is summable on windows; literal cutoffs
  n≤P converge. `weilForm_eq_reconstructed_energy` places that exact
  series into the existing full Weil identity with the Lévy and variance
  terms retained.

All 37 public declarations (including definitions) have complete direct
axiom reports containing only the standard trio. None uses the external
ζ(5) irrationality hole. Receipt:
`verification/September26GoldenPrime/axiom_manifest.json`; explanation:
`GOLDEN-PRIME-CONNECTION-2026-09-26.md`.

This proves the prime arithmetic/coordinate identification, not the
all-window 1/8 lower bound. The prime-sum cutoff limit is not the finite
orientation-trace limit `henergy`, and neither same-map hypothesis of
`ClippedGlobalClose` is discharged. The coordinate transport itself
works for other bases >1; it does not establish φ's physical selection
or assert that arithmetic depths are integers. No umbrella/Gate rebuild.

## 2026-09-26 — direct Lean test of the ζ(5) weight against Weil positivity

**[KERNEL]** `Zeta5LevyKernel` uses the exact positive exponential-series
weight w from the pinned external `Apery/Weight.lean`. It proves, for a>0,
`T(a) = integral_(t>0) 2t^3/(t+a)^5 w(t+a) = 1/(exp(2πa)-1)`.
The Gamma integral cancels the fourth powers in w's coefficients; the
remaining geometric series converges. Every sum/integral interchange has
an explicit summable-integral-norm proof. Consequently the full existing
Lévy kernel is `candidateKernel u = exp(3u/2) T(u/π)` for u>0.

**[KERNEL]** `Zeta5WeilTransfer` reuses the existing window integrability
and Lévy-series summability to prove the all-window energy transfer.
`weilForm_eq_zeta5_weight` retains the complete form:
`W = 2 poleMoment² + weightEnergy + k(0) mass - 2 primeComb`.
The transferred `weightEnergy` is proved nonnegative and equals the
actual Lévy energy. This is a full-kernel identity, not a quartic estimate.

**Closing test: unclosed.** Rewriting `StabilityHypothesis` with that
identity and supplying weight-energy and pole-square positivity did not
close the complete sign with `linarith`. The remaining expression retains
the constant archimedean and prime terms. This failed tactic is not an
impossibility theorem; no RH conclusion or hypothesis was admitted.
The failed source/output are saved separately from the accepted proofs.

The two modules and combined public audit pass: 20 declarations, all
standard-trio only, no dependence on the external irrationality hole.
No numerical experiment or full project build was run. Details and
receipts: `ZETA5-WEIL-TRANSFER-2026-09-26.md` and
`verification/September26Zeta5Weil/axiom_manifest.json`.

**Other-pieces composition checked in Lean.** The subsequent
`verification/September26Zeta5Weil/ExistingPieces.lean` tests more than
the two positivity facts of the first closing attempt. `all_pieces_agree`
joins the ζ(5) Weil expression to the exact mixed/pole cancellation, full
golden prime energy, and integrated four-Weyl-channel norm, for every
window. The existing unconditional small-window stability supplier then
proves the complete sign in its existing range. Three reuse checks and
two existing theorem axiom prints pass with the standard trio; no new
width range or global estimate is claimed. The first failed tactic must
not be described as a failure of this larger assembly. Details and source
hash: `verification/September26Zeta5Weil/existing_pieces_manifest.json`.

## 2026-09-26 (late) — Codex's last files, the tip's cross-sign requirement, receipts 228c, the ζ(5) sources

Tag `[KERNEL]` for named Lean (selected-file compile with `verification/September26Zeta5/check_selected.py`,
`#print axioms` pure trio, no `sorryAx`), `[C]` for receipts, `[READ]` for readings. RH is not proved.

### Codex's last files, compiled [KERNEL]

* `RHClose/CasimirMomentPair.lean` (3/3 trio). `pairGram_det`: for pair moments `2 Re(r^{k+1})`, the 2×2 Hankel
  determinant is `−4(Im r)²(Re r² + Im r²)`. `off_line_zero_pair_det_neg`: an off-critical nontrivial zero gives a
  negative determinant for `r = 1/(casimir s + 20)`. This is one pair, not positivity of the full moment matrix.
* `Zeta5WeilTransfer.cutoffResidual_eq_zeta5_radial` (trio): the finite radial residual with the Lévy kernel in the
  ζ(5)-weight form (`u > 0`), taper zero for `u ≤ 0`. A rewrite; no new sign.
* `verification/September26RadialWeld/`, six files, all trio: `RadialOrientationWeld` (3),
  `RadialEnergyCrossTerm` (5, incl. `orientation_tendsto_iff_cross_of_coherent`), `RadialEnergyMatchCoefficient` (2),
  `MovingPrimeTraceBound` (3), `MovingPrimeTraceEscape` (5), `MovingPrimeTraceWardBudget` (3). The last two failed
  their first compile on tactic leftovers (two `simp` residues; one `pow` shape); fixed, statements unchanged.
* `[C]` `verification/September26CasimirMoment/probe.py` (mpmath, not interval): Hankel determinants of the full
  resolvent moments at `C = −20` are positive at sizes 1–4.

### What the tip demands of its cross trace [KERNEL]

`verification/September26RadialWeld/TipCrossSign.lean` (4/4 trio), for every `L : ClippedCompleteWaveLimits`:
* `tip_cross_tendsto`: on every window, `tr(F R) → (Var/4 − E)/2`.
* `tip_cross_eventually_neg`: on a window with `E > Var/4`, `tr(F R) < 0` at all large levels.
* `clippedCoherentTrace_eq_difference_add_cross`: `coherent = tr((F−R)²) + 4 tr(F R)` (finite).
* `tip_difference_eventually_exceeds_coherent`: on such a window, eventually `tr((F−R)²) > coherent`.

[READ] `F`, `R` are `normalizedCompleteOperator` applied to `a₊d` and `a₋d` with `a± > 0`. On a diagonal Gram
(the Plancherel limit, `BrandtSerreTrace`) `tr(F R) = Σ a₊a₋ d² g ≥ 0`. So on windows with `E > Var/4` the
negative cross must come from the class-number part of the Brandt trace formula on labels near the level.

### Receipts 228c [C]

`04_substrate/sage/228c_tip_oscillatory_brandt_levels.sage` = 228b verbatim with the level from argv; run under
`thesis_final/scripts/run_capped.py` (≤ 2 workers × 6 GB; a job killed at 6 GB reruns alone at 12 GB).
`2tr(FR)` (off-diagonal part) against the tip's required limit `Var/4 − E`:

| P | bump (req +0.0031) | bump·cos 16 (req +0.0186) | bump·cos 32 (req −0.0083) | bump·cos 64 (req −0.0312) |
|---|---|---|---|---|
| 1009 | +0.0027 (−0.0005) | +0.0427 (−0.0046) | +0.0368 (−0.0085) | +0.0401 (−0.0054) |
| 1601 | +0.0029 (−0.0005) | +0.0456 (−0.0038) | +0.0538 (−0.0026) | +0.0492 (+0.0033) |
| 2003 | +0.0034 (+0.0002) | +0.0513 (+0.0012) | +0.0527 (+0.0042) | +0.0533 (+0.0039) |
| 2503 | +0.0029 (−0.0003) | +0.0429 (−0.0062) | +0.0480 (−0.0011) | +0.0504 (+0.0006) |

Peak RSS: 2003 4.33 GB; 2503 8.63 GB (6 GB kill, rerun alone at 12 GB). P = 3001 was not computed: its PARI
eigenbasis passed the 12 GB budget (guard kill at 13.18 GB physical footprint; RSS read only 9.27 GB, because
`ps` RSS omits compressed pages on macOS — the runner now caps on `top`'s footprint). Receipt 229 builds the Gram
from Brandt matrices instead of PARI eigenbases.
[READ] The bump control meets its requirement at every level. On the oscillatory windows the off-diagonal part
changes sign, stays below 0.01, and does not move toward the ≈ −0.06 needed. With the coherent-preserving
Householder map the tip's energy limit fails at these four levels. This says nothing about other coefficient maps;
that is the finite test 229 of the plan below.

### The ζ(5) sources [READ]

Two CI-checked Lean formalizations of A. Fauzan, "ζ(5) is irrational" (preprint, 17 Sep 2026):
* mo271/Zeta5 (M. Firsching), Lean v4.34.0-rc1: `Apery.irrational_five` trio; Comparator against the Formal
  Conjectures statement green at `f19a1960`. `tmp/zeta5_pinned_source` is that commit (253/253 `.lean` blobs
  identical, checked 2026-09-26).
* domino14/zeta5, Lean v4.35.0-rc2: `Irrational (riemannZeta 5).re` trio on CI; four off-path `sorry`s.

The method: `Q(ζ5)` = Hankel determinant of moments of a positive weight `w` (positive by `Matrix.PosDef.det_pos`),
Andréief turns it into a β=2 log-gas integral, an energy bound makes it small. Primes enter through p-adic valuations
and the PNT, never as a sign. `RHClose.Zeta5Input.irrational_realZetaFive` stays a `sorry` in our kernel until a
local check or port.

### Corrections

1. My chat claim "the archimedean part of the Casimir moments comes from the positive weight `w`" is unverified.
   `Zeta5LevyKernel` represents the Weil-side Lévy kernel through `w`; its transfer to the `C`-moments is to be
   measured (plan step 1d), not assumed.
2. The expansion point `C₀ = −20 = casimir(5)` is also `casimir(−4)`, a trivial zero's Casimir. The symmetric
   trivial-zero resolvent form of the archimedean piece (`CasimirHinge.termK_eq_resolvent`) has a pole there; the
   per-branch split at `s = 5` is regular. Control point `C₀ = −21`.
3. Two out-of-memory crashes tonight were mine: three uncapped parallel PARI eigenbasis runs, relaunched once after
   the first crash. Heavy runs now go through `thesis_final/scripts/run_capped.py`.

### Plan approved by Tom (2026-09-26)

0. Land the above and commit. 1. Hankel/Casimir route with the ζ(5) tools: port Andréief (`RHClose/Andreief.lean`
from mo271 `Apery/Andreief.lean`); Casimir moments as a sum over `XiZeros` (`Hadamard.logDeriv_xi_eq_add_tsum`);
the h-point Hankel theorem generalizing `CasimirMomentPair`; arb receipt splitting the moments into pole, Γ and prime
pieces at `C₀ = −20, −21`, Hankel sizes 1–20. 2. Route A's finite test: receipt 229, cusp Gram from Brandt matrices,
minimum of `tr(FR)/coherent` over all coefficient vectors per level. 3. Kernel-certify the band on `(1, 2.99]` with
mo271's rational interval-table pattern. 4. Discharge `Zeta5Input` (local build of mo271 needs Tom's yes for the
download). Search for Andréief/Cauchy–Binet/Hankel, shown: absent from Mathlib and all five trees except
`HankelTower` (Pólya-kernel moments, a different object, already obstructed as a door).

## 2026-09-26 (late) — plan step 1: Andréief, and the Casimir Hankel determinants of the zeros [KERNEL]

* **`RHClose/Andreief.lean`** (2/2 trio, own compile 17 s).
  * `andreief`: `det(∫ fᵢgⱼ dμ) = (1/n!) ∫ det(fᵢ(xⱼ)) det(gᵢ(xⱼ)) dμⁿ` for σ-finite `μ` on any measurable space.
    Port of mo271/Zeta5 `Apery/Andreief.lean` (`f19a1960`, stated there on `ℝ`), under this Mathlib's names
    (`integral_finset_sum`, `integrable_finset_sum`, `Integrable.fintype_prod`).
  * `andreief_finite`: over any commutative ring, with no division,
    `n! · det(∑ₖ c k fᵢ(k) gⱼ(k)) = ∑_{x : Fin n → κ} ∏ᵢ c(xᵢ) · det(fᵢ(xⱼ)) · det(gᵢ(xⱼ))`.
    Complex atoms carry no measure, so the zero sums need this form.
  * Shown search: `Andreief`, `Andréief`, `Cauchy Binet`, `CauchyBinet`, `cauchy_binet`, `binet` absent from Mathlib
    and the five trees.
* **`RHClose/CasimirMoments.lean`** (5/5 trio, own compile 10 s). Atoms `r_ρ = 1/(casimir ρ − C₀)`, moments
  `m_k = ½ ∑_ρ m_ρ r_ρ^{k+1}` over `Hadamard.XiZeros` with `xiDivisor` multiplicities, for any `C₀ < 0`.
  * `re_casimir_sub_ge`: `Re(casimir ρ − C₀) ≥ (Im ρ)² − C₀`; `norm_casimir_sub_ge`: `‖casimir ρ − C₀‖ ≥ min(1, −C₀)‖ρ‖²`.
  * `summable_momentTerm`: every moment converges absolutely (from `xiZeros_summable_divisor_inv_sq`).
  * `factorial_mul_det_finiteHankel`: for a finite set `S` of zeros, `h! · det H_h(S)` is the sum over `h`-tuples of
    zeros of `∏ ½m_ρ r_ρ` times the squared Vandermonde `∏_{i<j}(r_{x j} − r_{x i})²`. A conjugate pair gives
    `(r̄ − r)² = −4(Im r)²`, the mechanism of `CasimirMomentPair`, now at every size.
  * `tendsto_det_finiteHankel`: truncated determinants converge to the full one.
  * **`det_hankel_mem_cone_of_rh`**: RH ⇒ for every `C₀ < 0` and every `h`, `det H_h` is a nonnegative real.
* [READ] What is not done. The converse (all Hankel determinants ≥ 0 ⇒ RH) is the other half of step 1c; with it
  the condition joins `CasimirHub` as one more equivalent form, a mirror and not a close. The identity
  "`m_k` = Taylor coefficients of `ξ′/ξ(s)/(2s−1)` at `C₀`" is not yet in Lean (it needs the `ρ ↔ 1−ρ` pairing
  of `logDeriv_xi_eq_add_tsum`). To be used for closure the determinants need a second, zero-free formula for `m_k`
  (the pole + Γ + prime split of plan step 1d) and a sign on that side; that sign is Weil positivity again.

## 2026-09-26 (late) — plan step 1d: the Casimir moments split, receipt 382 [C]

`16_riemann_hypothesis/sage/382_casimir_hankel_split.sage` (arb power series at 8000 bits; 3.6 s, 0.16 GB under
`thesis_final/scripts/run_capped.py`). `m_k = −(k+1)[t^{k+1}] log ξ(s(C₀+t))`, split as
pole `log(−C)`, Γ `−(s/2)log π + lgamma(s/2)`, prime `log ζ(s)`; Hankel sizes 1–20 at `C₀ = −20, −21`.

Checks: full `m₀ = 0.02240635391182122622183560658326643513437`, `m₁ = 3.205437094519964097584722648972197235213e−5`,
equal to Codex's independent mpmath probe (`verification/September26CasimirMoment/probe.json`) to 40 digits; pole
moments exactly `(1/20)^{k+1}`; `m₀^Γ = (−½log π + ½ψ(5/2))/9 ≈ −0.0245`, `m₀^prime = (ζ′/ζ)(5)/9 ≈ −0.0031`, sum with
`0.05` gives `m₀`.

Certified signs of `det H_h`, `h = 1…20` (identical patterns at `C₀ = −20` and `−21`):

| piece | signs | log₁₀\|det\| at h = 1, 5, 10, 20 (C₀ = −20) |
|---|---|---|
| full | `++++++++++++++++++++` | −1.6, −67.4, −301.0, −1330.0 |
| pole | `+0000000000000000000` (rank one) | −1.3, —, —, — |
| Γ | `--++-++--+--++-++--+` | −1.6, −43.1, −182.0, −746.1 |
| prime | `--++++---+++++--++++` | −2.5, −45.5, −187.2, −752.3 |
| pole + Γ | `++--+--++-++--+--++-` | −1.6, −42.7, −180.6, −742.7 |

The hypothesis written into the plan (pole + Γ a positive moment sequence, prime a dominated perturbation) is
**rejected** at `h ≤ 20`: the Γ piece is indefinite from `h = 1`, and at `h = 20` the full determinant is about
`10⁻⁵⁸⁰` times the pieces'. [READ] Positivity of the full determinants is a cancellation of that size between
the Γ and prime pieces, the explicit formula at work, not a positive weight plus a small correction. The ζ(5)
proof's positivity (Hankel determinant of ONE positive weight) has no counterpart here: the only positive
representing measure of `m_k` is the zeros' own, which is RH (`CasimirMoments.det_hankel_mem_cone_of_rh`).
The route stays a mirror unless an independent mechanism produces that cancellation.

## 2026-09-26 (late) — correction to plan step 2b before running it [READ]

The approved plan said receipt 229 ("min over all coefficient vectors of `tr(FR)/coherent`") would decide whether
any map in `ClippedCompleteWaveLimits` can work. That is wrong as stated. The coefficient map is an arbitrary
`d : ℕ → ℝ` on all Hecke labels `n < P` (`forwardOperator` sums over `Finset.Ico 1 p`). The clipped `T̃ₙ` commute,
so they span at most `H − 1` dimensions, while the window alone has about `P/2` labels. Relations
`Σ (a₊+a₋)(uₙ) eₙ T̃ₙ = 0` therefore exist; adding one leaves `F + R` (the coherent trace) unchanged and moves
`F − R` by `Σ tanh(uₙ/4) eₙ T̃ₙ`, so `tr((F−R)²)`, hence the cross trace, can be tuned to any value above a minimum.
At a finite level the tip's two limits are thus satisfiable; doing it linearly in the window `f` amounts to
factoring the form `E − Var/8` as a Hecke sum of squares, possible exactly when that form is PSD — `SharpGap`, RH.
So:
* receipts 228b/228c rule out the coherent-preserving Householder map only;
* the unrestricted eigenproblem is unbounded (composite labels give kernel directions) and decides nothing;
* restricted to prime-power labels in `(P/2, P)` (about `P/(2 log P) < H − 1` of them for `P > e⁶`) it is a genuine
  diagnostic of horizon-supported maps, not of the tip;
* the route's content is a canonical, arithmetic construction of the map, i.e. a Hecke sum-of-squares certificate
  for `E − Var/8` built without assuming it is PSD.

## 2026-09-26 (late) — plan Phase 3: kernel-certifying `hML`, decomposed; brick 1 [KERNEL]

`hML` (`verification/September21Band299Weld.stability_band_299_of_legendre`) is the 45×45 pencil
`lam·W ≤ crossForm(legLp i, legLp l)` at `(x, T, J) = (2.99, 45, 45)`, `lam = 2.437·10⁻⁸`. The arb run (receipt 265,
`N = 160`, 200 bits) found `λ_min ≈ 2.4869·10⁻⁸` and a Gershgorin margin `4.97·10⁻¹⁰` after a rational congruence, so a
kernel certificate needs every entry to about `10⁻¹²`.

**Brick 1, done.** `RHClose/PSDCertificate.lean` (4/4 trio): `quadForm_nonneg_of_dominant` (symmetric, `∑ⱼ|Bᵢⱼ| ≤ 2Bᵢᵢ`
⇒ form ≥ 0, by `2|xᵢxⱼ| ≤ xᵢ² + xⱼ²`), `dominant_of_perturbation` (dominance of a centre with margin survives
`|C − C₀| ≤ E`), `quadForm_mulVec` (`xᵀAx` at `x = Vy` is `yᵀ(VᵀAV)y`), `quadForm_nonneg_of_congruence`. This is the logical
core of 259's Gershgorin-after-congruence step. Shown search: no dominance-to-PSD lemma in the five trees
(`DelignePSD167Kernel` is an LDLᵀ witness for one 15×15 matrix); Mathlib has only Gershgorin for eigenvalues.

**Remaining bricks.**
2. Instantiate brick 1 to `hML`'s exact shape: `hML ⇐ M ∈ [M₀ ± R] ∧ V surjective ∧ a dominance check on VᵀA₀V`
   with margins `|V|ᵀR|V|` (`W`'s entries `2a/(4i+1)` carry `a = log(2.99)/2`, so they enter as intervals too).
3. A computable checker on scaled integers, run by `decide +kernel`, with a soundness proof to brick 2's check.
   `DelignePSD167Kernel` records that kernel `decide` on `ℚ` does not reduce; integer arithmetic does (GMP).
4. **The bulk:** enclosures of the 1035 entries to `10⁻¹²`: `a`, `k(0) = ψ(¼) − log π` (γ and log π to 13 digits —
   Mathlib's γ bounds are far too coarse), `archKernel` on a τ-grid (the `termK` series plus a tail bound),
   `monoCos a j τ` up to degree 88 (cancellation), the Legendre change of basis, and quadrature on `(0, 45]` with
   derivative-bound remainders — all with soundness proofs.
5. Assembly: `hML` ⇒ `stability_band_299` ⇒ `TowerLimitIdentity` on `(1, 2.99]` with no hypothesis.

A different route to brick 4 avoids quadrature: on polynomial windows the position-space Weil form (pole moment,
Lévy energy through `tsum_levy_weight`, the single `n = 2` tooth) is an explicit quadratic form whose entries are
elementary constants and Hurwitz values `ζ(m, ¼)` (the family of `Zeta5QuarterEvaluation`'s `M₅(¼) = 496ζ(5) + (5/3)π⁵`).
It needs a new reduction theorem in place of the `crossForm`/`T₀` chain. Not started.

## 2026-09-26 (late) — Phase 3: bricks 2 and 3; a correction; kernel-scale probes

* **Brick 2 [KERNEL]** `RHClose/Band299Certificate.lean` (5/5 trio, commit `30f77463`): `pencil` (the `hML` matrix),
  `hML_of_quadForm_nonneg`, `abs_congr_sub_le` (entry radii propagate as `|V|ᵀR|V|`), `hML_of_certificate`,
  **`stability_band_299_of_certificate`**: a centre `M₀`, radii `R`, a matrix `V` with right inverse `U`, and the dominance
  check on `VᵀM₀V` give Weil positivity on `(1, 2.99]`.
* **Correction [READ].** The "position-space route" for brick 4 does not apply to `hML`. Its entries are
  `crossForm` values, whose τ-integrals stop at `T₀ = 45` (the far floor handles `τ > 45`). Closed forms exist for the
  untruncated form only; the tail `∫_{45}^∞ ⟨Pᵢ, cos τ·⟩⟨Pₗ, cos τ·⟩ m(τ) dτ` is of size about `(log 45)/45 · P(a)²` and has
  no closed form. Brick 4 needs verified quadrature, or a new band reduction.
* **Kernel-scale probes [C]** (`verification/September26Band299/`): the full 45×45 `VᵀMV` (60/100-bit integers) as one
  `decide +kernel` fails with "(kernel) excessive memory consumption" at `-M6144` (peak RSS 6.48 GB; the elaborator
  reduces it). One row of `W = MV` (2025 products) passes: 26 s, 0.58 GB, about 24 s of it elaborating the literal.
  Brick 3 therefore runs row by row (about 135 lemmas) with the data in one shared module, plus a proved bridge from the
  list computations to `Matrix`/`Finset` sums.

## 2026-09-26 (late) — Phase 3 brick 3: integer-list PSD certificates, end to end [KERNEL]

* `RHClose/IntMatrixCheck.lean` (6/6 trio): recursive `dot`, `ent`, `Square`; `dot_eq_sum` (list dot = `Fin n` sum),
  `congr_entry` (row-checked `C` = `∑ₖ∑ₗ V_{ki} M_{kl} V_{lj}`), `real_dominance` (integer per-row dominance ⇒ the
  real scaled inequality), `right_inverse_of_check` (`U V = s·I` row-checked ⇒ `V U′ = 1`, via `mul_eq_one_comm`),
  `real_congr_entry`, `real_margin_entry` (`|V|ᵀR|V|` with `|VT|` as data).
* `RHClose/ListPSDCertificate.lean` (2/2 trio): **`quadForm_nonneg_of_lists`** — every real symmetric `A` within the
  radii of the centre has a nonnegative form, given list checks that `decide +kernel` runs row by row.
* `verification/September26Band299/ToyCertificate.lean`: `A = [[2,1,0],[1,2,1],[0,1,2]]` certified PSD (`toy_psd`, trio),
  every list fact by `decide +kernel` (`V = L⁻ᵀ`, `sV = 6`, `U = 6Lᵀ`, `s = 36`, `C = diag(72, 54, 48)`).

With brick 2 (`Band299Certificate.hML_of_certificate`) the chain from integer data to Weil positivity on `(1, 2.99]`
is complete except brick 4, the entrywise enclosure `|pencil − M/sM| ≤ R/sM` of the 45×45 `crossForm` entries.

## 2026-09-26 (late) — Phase 3 brick 4a: certified constants [KERNEL]

* `RHClose/CertifiedLog.lean` (5/5 trio): two-sided artanh enclosures `log_ge_artanh` (partial sum; after mo271) and
  `log_le_artanh` (plus the geometric tail `2x^{2m+1}/((2m+1)(1−x²))`); `log 2` and `log(400/299)` to better than
  `10⁻¹⁵`; `log(2.99) = 2 log 2 − log(400/299)`, so `a = halfWidth(2.99)` is enclosed.
* `RHClose/CertifiedGamma.lean` (3/3 trio): `sUp n = Hₙ − log n − 1/(2n) + 1/(12n²)` decreases and
  `tLow n = sUp n − 1/(120n⁴)` increases for `n ≥ 1` (`sUp_step`, `tLow_step`: artanh bounds on `log((n+1)/n)` turn each
  step into a rational function of `k = n − 1` with positive coefficients, sympy-generated, checked by
  `field_simp; ring`, closed by `positivity`); both tend to `γ` (`tendsto_harmonic_sub_log`); `tLow_le_gamma_le_sUp`.
  Mathlib alone has `Hₙ − log(n+1) < γ < Hₙ − log n`, width `~1/n`.
* `RHClose/CertifiedGammaValue.lean` (2/2 trio): `harmonic_100` (exact 41/40-digit rational), `log_100`,
  **`gamma_bounds : 0.5772156648 ≤ γ ≤ 0.5772156650`** (certified window `8.3·10⁻¹¹`).
* With Mathlib's `pi_gt_d20`/`pi_lt_d20`, every constant of the `hML` pencil (`a`, `log 2`, `π`, `k(0)` via
  `ψ(¼) = −γ − π/2 − 3 log 2` and `log π`) now has a kernel enclosure except `log π` (same artanh route) and the
  `ψ(¼)` identity itself (next). Remaining brick 4: spherical-Bessel enclosures at the quadrature nodes (4b), the
  `archKernel` differences (4c), the quadrature remainder (4d), data and assembly (4e).

## 2026-09-26 (late) — dependency-graph inventory for brick 4 (Tom: "use the dependency graph") [READ]

`verification/September26Band299/EngineInventory.lean` imports the 63 built modules that mention a pencil object and
runs `#rhclose_type_users` / `#rhclose_deps` (`RHClose.DependencyMap`); 6 GB lane, 22 s, footprint 0.8 GB (4 GB was
too little). RHClose users by object: `archKernel` 26, `termK` 6, `monoCos` 3, `monoCosh` 2, `crossForm` 8,
`blockMat` 3, `legLp` 15, `legEvenCoeff` 8, `farFloor` 5, `combMass` 2, `lam` 7.
* **Found:** `RHClose.BandLegendre299.stability_band_299_of_legendrePencil` is the same reduction as
  `verification/September21Band299Weld.stability_band_299_of_legendre` (same `hML`, same conclusion), and
  `rh_of_legendrePencil_and_step` gives RH from `hML` plus `WidthInduction.StepCondition` at every rung (the step is
  the open part). Brick 2 (`Band299Certificate`) composes with the verification weld; its certificate ⇒ `hML` step is
  not in RHClose. Its docstring should name `BandLegendre299` as the equivalent entry.
* **Reuse for brick 4:** `LegendreBlock.inner_legLp` / `inner_legLp_diag` / `legendre_gram_sum` (exact Legendre inner
  products, diagonal `2a/(4i+1)`); `MonoMoments.monoCos_zero/succ/at_zero`, `monoCosh_zero/succ` (the moment
  recurrences); `DigammaQuarter.archKernel_zero_closed` (`k(0) = −γ − π/2 − 3 log 2 − log π`, exact);
  `LevyEnergy.archKernel_series`; `ArchKernel45.log_pi_lt` (one-sided, coarse); `BandHypotheses299.termK_45_le`;
  `Zeta5Archimedean.archKernel_quartic_*` (small-τ expansion with remainder); `CasimirHinge.termK_eq_resolvent`.
* Receipt `sage/_out/299_legendre_block_margin.json` (named in `BandLegendre299`): Legendre Gram condition number 177,
  margin needs about 11 digits — consistent with the `10⁻¹¹` calibration from receipt 259.

## 2026-09-26 (late) — Phase 3 brick 4, μ: the far floor to ten digits [KERNEL]

* `RHClose/CertifiedLogPi.lean` (trio): `1.144729885849400 ≤ log π ≤ 1.144729885849401` (Mathlib's 20-digit `π`,
  `log p = 2 log 2 − log(4/p)`, artanh at `x ≈ 0.12`).
* `RHClose/CertifiedTermK45.lean` (8/8 trio; `headNat_2000` reports `propext` only): `termK n 45 = 32400/d(n)`; head
  `n < 2000` as kernel-summed integer floors (`decide +kernel`, value `73408849716131634962785689` at scale `10²⁵`);
  tail by telescoping against `F(t) = ½ log(1 + (45/2)²/(t+¼)²)` (`upper_step`, `lower_step`, `tail_le`, `le_tail`);
  **`7.340948264668 ≤ ∑ₙ termK n 45 ≤ 7.340948264681`**. Before the Lean work, mpmath `nsum` put the tail *outside* the
  bracket; the digamma closed form `Re ψ(¼ + 22.5i) − ψ(¼) = 7.340948264676305195…` put it inside — `nsum` was wrong
  (off by `3.7·10⁻⁸` on the tail), the bracket right.
* `RHClose/CertifiedFarFloor.lean` (2/2 trio): `√2` to 17 digits; **`0.9885067018 ≤ farFloor(2.99, 45) ≤ 0.9885067021`**
  (window `2.1·10⁻¹⁰`, mostly from `γ`).
* Brick 4 remaining: 4b (Legendre–cosine transforms, i.e. spherical Bessel values, on the quadrature grid), 4c
  (`archKernel` differences and the prime cosine on the grid), 4d (quadrature remainder), 4e (data, assembly).

## 2026-09-26 (late) — Phase 3 brick 4b: the Legendre–cosine and –cosh transforms [KERNEL]

`RHClose/LegendreCosTransform.lean` (4/4 trio). With `sᵢₘ = ∑ⱼ legEvenCoeff i j/(2j+2m+1)` (rational):
`⟪legLp i, monoLp m⟫ = 2a^{2m+1} sᵢₘ` (the powers of `a` cancel), so
* `gᵢ(τ) = ⟪legLp i, cos(τ·)⟫ = 2a ∑_{m<J} (−1)^m (aτ)^{2m}/(2m)! · sᵢₘ` up to `√(2a/(4i+1))·tailCos a T J` for `0 ≤ τ ≤ T`,
* `hᵢ = ⟪legLp i, cosh(·/2)⟫ = 2a ∑_{m<J} (a/2)^{2m}/(2m)! · sᵢₘ` up to `√(2a/(4i+1))·tailCosh a J`,
by Cauchy–Schwarz with `‖legLp i‖² = 2a/(4i+1)` (`inner_legLp_diag`) and `FiniteCertificate.norm_cosLp_sub_taylor_le`,
`norm_coshLp_sub_taylor_le`. At `T = 45`, `J = 80`: `tailCos ≈ √(2a)·2·(24.6)^{160}/160! ≈ 10⁻⁶¹`.

**Plan for 4d (the quadrature), recorded before building.** Replacing `gᵢ` by its Taylor polynomial `Pᵢ` makes each entry
`(1/π)∫₀⁴⁵ PᵢPₗ(m − μ)` plus a certified `E`-part. The integrand's only non-polynomial factor is
`m(τ) − μ = archKernel τ − 2(log 2/√2)cos(τ log 2) − μ`. Rule: composite, rational nodes, exactness on polynomials of
degree `≤ D` checked exactly, error `≤ (|J| + ∑|w|)·sup|F^{(D+1)}|(h/2)^{D+1}/(D+1)!` (Taylor, `taylor_mean_remainder_lagrange`).
Needed: `|archKernel^{(d)}(τ)| ≤ 8·d!·2^d` for `d ≥ 1` (termwise from `termK n τ = 1/α − ½[1/(α−iτ/2) + 1/(α+iτ/2)]`,
`α = n+¼`, summed with `iteratedDeriv_tsum`, Mathlib `Analysis/Calculus/SmoothSeries`), Leibniz for the product, and
`archKernel` at the nodes (head sums in the kernel plus the telescoped tail of `CertifiedTermK45`, per node).
`h = 1/4`, `D = 20` gives the `10⁻¹²` target with about 3700 nodes, matching receipt 259's `nodes_evaluated = 3703`.

## 2026-09-26 (late) — Phase 3 brick 4d, first piece: derivatives of `termK` [KERNEL]

`RHClose/TermKDerivBounds.lean` (3/3 trio). `termK n τ = 1/α − Re((α − iτ/2)⁻¹)`, `α = n + ¼` (`termK_eq_re`). With
`Gₖ(z) = (−1)^k k! c^k (cz + α)^{−1−k}`, `c = −i/2`: `G'ₖ = Gₖ₊₁` (zpow chain rule, `cτ + α ≠ 0` on ℝ), carried to the real
line by `HasDerivAt.real_of_complex`; so `iteratedDeriv k (termK n) = −Re Gₖ` for `k ≥ 1` and
**`|iteratedDeriv k (termK n) τ| ≤ k!/(2^k (n+¼)^{k+1})`** for all real `τ` (`abs_iteratedDeriv_termK_le`). Uniform in `τ`
and summable in `n` for `k ≥ 1` — the input `iteratedFDeriv_tsum` needs for `archKernel = archKernel 0 + ∑ₙ termK n`.
Next: `archKernel`'s derivatives through the derivative series (the `k = 0` bound `1/α` is not summable, so
differentiate once with `hasDerivAt_tsum`, then apply `iteratedFDeriv_tsum` to the derivative series).

## 2026-09-26 (late) — Phase 3 brick 4d: every derivative of `archKernel` [KERNEL]

`RHClose/ArchKernelDerivBounds.lean` (3/3 trio). `deriv_archKernel`: `archKernel' = ∑ₙ −Re G₁ₙ` (Mathlib
`hasDerivAt_tsum`, bound `1/(2αₙ²)` summable); the derivative series is termwise smooth with summable uniform bounds on
every derivative, so `iteratedFDeriv_tsum_apply` gives **`|iteratedDeriv (k+1) archKernel τ| ≤ (k+1)!(4^{k+2} + 2)/2^{k+1}`**
for all `k` and real `τ` (`abs_iteratedDeriv_archKernel_le`), with `∑ₙ (n+¼)^{−(k+2)} ≤ 4^{k+2} + 2` from `ζ(2) = π²/6`
and `π < 3.15` (`tsum_α_pow_le`). Rate `~d! 2^d`: analytic in the strip `|Im τ| < ½`, as expected from the digamma poles.

Next for 4d: derivative bounds of `gᵢ(τ) = ⟪legLp i, cos(τ·)⟫` by differentiation under the integral
(`|gᵢ^{(d)}| ≤ ‖legLp i‖·‖w^d‖ = √(2a/(4i+1))·√(2a^{2d+1}/(2d+1))`, uniform, no cancellation lost), the cosine prime leg
(`(log 2)^d`), Leibniz for `gᵢ gₗ (m − μ)`, and the rule's error theorem.

## 2026-09-26 (late) — Phase 3 brick 4d: every derivative of `gᵢ(τ) = ⟪legLp i, cos(τ·)⟫` [KERNEL]

`RHClose/CosTransformDeriv.lean` (4/4 trio). For any `v ∈ L²(box a)`, `ψₖ(τ) = ∫_box v(w)·w^k cos(τw + kπ/2) dw` has
`ψ'ₖ = ψₖ₊₁` (`hasDerivAt_ψ`, Mathlib `hasDerivAt_integral_of_dominated_loc_of_deriv_le` with `s = univ`, dominated by
`|v|·a^{k+1}`, `v ∈ L¹` on the finite box measure; `cos(x + π/2) = −sin x`), `ψ₀(τ) = ⟪v, cosLp a τ⟫`, hence
`iteratedDeriv k (τ ↦ ⟪v, cosLp a τ⟫) = ψₖ` (`iteratedDeriv_inner_cosLp`). Cauchy–Schwarz against `w^k cos(…) ∈ L²` with
`∫_box w^{2k} = 2a^{2k+1}/(2k+1)` (from `LegendreBlock.inner_monoLp`) gives **`|ψₖ(τ)| ≤ ‖v‖·√(2a^{2k+1}/(2k+1))`**
(`abs_ψ_le`), and for `v = legLp i`: **`|gᵢ^{(k)}(τ)| ≤ √(2a/(4i+1))·√(2a^{2k+1}/(2k+1))`** for all `k`, real `τ`
(`abs_iteratedDeriv_g_le`). Uniform in `τ`, geometric in `k` (rate `a^k`, `a = log 2.99 ≈ 1.095`): the transforms are
entire of exponential type `a`, so in the quadrature error the `gᵢgₗ` factor costs `~(2a)^d` against `archKernel`'s `~d!·2^d`.

Next for 4d: the cosine prime leg `2(log 2/√2)cos(τ log 2)` (`|d^k| ≤ √2 log 2·(log 2)^k`, direct), Leibniz for
`gᵢ gₗ (m − μ)` (Mathlib `iteratedDeriv_mul` / `norm_iteratedFDeriv_mul_le`), then the rule's error theorem.

## 2026-09-27 — Phase 3 brick 4d: kernel throughput, the node-value design, and `gᵢ = a·Gᵢ(aτ)` [KERNEL + PLAN]

**Throughput (measured, `verification/September27Engine/ThroughputProbe{2000,20000}.lean`).** Bottom-up structural
recursion of multiply–add–shift steps on ~100-bit integers under `decide +kernel`: 2 000 steps 0.26 s, 20 000 steps
1.3 s (peak footprint 0.45 GB); the same file with the value off by one is rejected (the elaborator's fallback
overflows the stack, exit ≠ 0). So the kernel runs ≈ 2·10⁴ bigint steps/s; a 10⁷-operation pipeline is minutes,
chunked into files under the 180 s selected-file limit, recursion depth kept ≤ 2·10⁴ per chunk.

**Target (receipt `sage/_out/299_legendre_block_margin.json`).** In the Legendre basis `λ_min(M − λG) = 1.89·10⁻¹⁰`,
isolated (next `3.2·10⁻⁴`); the Gershgorin radius `λ_min/J = 4.2·10⁻¹²` is the entry accuracy to reach.

**Design, recorded before building.** Entry `(i,l)` = `2hᵢhₗ + μ⟪Lᵢ,Lₗ⟫ − λ[i=l]·2a/(4i+1) + (1/π)∫₀⁴⁵ gᵢgₗ(m − μ)`.
(a) `gᵢ(τ) = a·Gᵢ(aτ)` with `Gᵢ` the unit-box transform (this entry), so node values need `Gᵢ` only at the rational
`a₀τₙ`, the error `a·√(2/(4i+1))√(2/3)·τₙ|a − a₀|` paid once (`a` to ~40 digits from `log(2.99) = 2 log 2 − log(400/299)`).
(b) `Gᵢ(u₀) = 2∑_{m<J}(−1)^m u₀^{2m}/(2m)!·sᵢₘ + O(tailCos 1 U J)`, `J = 90`: each term an exact rational (integers
`P^{2m}`, factorials, `2^{2i}cᵢⱼ = ±C(2i,i−j)C(2i+2j,2i)` via factorials — Mathlib's Pascal-recursive `Nat.choose` is not
kernel-evaluable at this size), floored once at scale `2^p`: soundness is one generic lemma (a sum of floors is within
`J` ulps), no error tracking through the recurrence. (c) `archKernel(τₙ)` = certified `archKernel 0` + head
`∑_{n<N} termK n τₙ` (exact rationals, floored) + the tail as the power series `∑ₖ(−1)^{k+1}(τ/2)^{2k} Z_{2k+1}(N)`
in Hurwitz tails `Z_j(N) = ∑_{n≥N}(n+¼)^{−j}`, a handful of constants certified once by telescoping bounds (the
`CertifiedGamma` pattern). (d) `cos(τₙ log 2)` via `log 2` to ~40 digits, Lipschitz, and the pointwise Taylor bound
`FiniteCertificate.abs_cos_sub_cosPartial_le_of_abs_le`. (e) Quadrature: panels of width `≤ ½` (the `archKernel` strip
is `|Im τ| < ½`), rational approximations of Gauss–Legendre nodes/weights on `[−1,1]`, their moment defects
`δₖ = |∫x^k − ∑ωⱼyⱼ^k|` checked exactly for `k < 2n`; error `≤ ∑_{k≤D} Bₖr^{k+1}δₖ/k! + B_{D+1}r^{D+2}/(D+1)!·(2/(D+2) + ∑|ωⱼ||yⱼ|^{D+1})`
from Taylor's theorem, `Bₖ` from Leibniz over `TermK/ArchKernelDerivBounds` and `CosTransformDeriv`. Estimate:
`n ≈ 17–26` nodes per panel, ≈ 2 300 nodes, ≈ 1.2·10⁷ kernel operations. (f) Products at nodes in midpoint–radius
form, `|xyz − x̃ỹz̃| ≤ (|x̃|+eₓ)(|ỹ|+e_y)(|z̃|+e_z) − |x̃ỹz̃|` (one lemma). (g) All node values are *defined* by computable
functions; generic theorems carry them to reals; the kernel only evaluates `computed row = literal row` (literals from
`#eval`, cross-checked in Sage) and the list certificate (`ListPSDCertificate.quadForm_nonneg_of_lists`).
Shown search for an existing verified fixed-point engine: `Interval arith`, `dyadic`, `roundDown/roundUp`,
`IntervalEval`, `fixed-point`, `Int.fdiv`, `Int.ediv_mul_le` over Mathlib, `RHClose`, `ClassicalRH`, `RiemannHypothesis`,
`PrimeNumberTheoremAnd`, `SpherePacking`, `tmp/zeta5_pinned_source` — Mathlib's `Algebra/Order/Interval` is exact
(non-computational); mo271's tables are `norm_num` per lemma. External: `PrimeNumberTheoremAnd/{LogTables,Li2Bounds,
BKLNW_a2_bounds}.lean` import **LeanCert** (github.com/alerad/leancert: dyadic intervals, Taylor models, partition
integration, a kernel-only trust mode, tags v4.28.0/v4.28.0.1/v4.28.1), not vendored here; adopting it is a download
and Tom's decision. The specialised pipeline above needs no generic reifier.

**Landed: `RHClose/LegendreCosScaling.lean` (3/3 trio).** `inner_legLp_cosLp_scale`: `⟪legLp a i, cos(τ·)⟫ = a·⟪legLp 1 i,
cos(aτ·)⟫` for `a > 0`, `τ ≥ 0` — both sides are within `tailCos` of the same series `2a∑ₘ(−1)^m(aτ)^{2m}/(2m)!·sᵢₘ`, and
`tailCos → 0` (`tendsto_tailCos`, from `FloorSemiring.tendsto_pow_div_factorial_atTop`). `abs_G_sub_le`: `|Gᵢ(u) − Gᵢ(v)| ≤
√(2/(4i+1))·√(2/3)·|u − v|` (`Convex.norm_image_sub_le_of_norm_deriv_le` with `CosTransformDeriv.abs_ψ_le` at `a = 1`, `k = 1`).

## 2026-09-27 — Phase 3 brick 4d: the Legendre–cosine series at a rational point, in integers [KERNEL + CHECK]

`RHClose/NodeTransform.lean` (5/5 trio). At `u = P/Q`, scale `2^p` for values and `2^q` for the moment table:
* `abs_legMoment_sub_sTab`: `|sᵢₘ − sTab q i m/2^q| ≤ (i+1)/2^q`, `sTab` = sum of per-`j` floors of
  `2^q·(−1)^{i−j}C(2i,i−j)C(2i+2j,2i)/(2^{2i}(2j+2m+1))`, binomials via factorials (`chooseF`, `chooseF_eq`).
* `tSeq_encl`: the floored recurrence `T_{m+1} = ⌊−TₘP²/(Q²(2m+1)(2m+2))⌋` with error count `E_{m+1} = ⌊EₘP²/D⌋ + 2`
  encloses `tₘ = (−1)^m u^{2m}/(2m)!` (`tStep_encl` for one step).
* `term_encl`: one floored product `⌊2Tₘs/2^q⌋` with its count `⌊2((|T|+E)(i+1) + |s|E)/2^q⌋ + 2`.
* `gVal_encl`, `abs_series_sub_gVal_le`: **`|2∑_{m<J} tₘsᵢₘ − gVal/2^p| ≤ gErr/2^p`** for the recurrence list `tList` and
  any table row checked against `sTab` — the series is `⟪legLp 1 i, taylorCosLp 1 J u⟫` (`inner_legLp_taylorCosLp`, `a = 1`).
Check (`verification/September27Engine/NodeTransformEval.lean` `#eval`, `node_transform_check.sage`, receipts `*.stdout.txt`): at
`u ∈ {49.3, 1.5, 17.25}` (as `P/2^64`), `i ∈ {0, 10, 44}`, `p = 160`, `q = 192`, `J = 90`, `gVal/2^160` agrees with
`2(−1)^i j_{2i}(u)` (mpmath, 60 digits) to `≤ 2·10⁻⁴⁷` except at `u = 49.3`, where the deviations (`2.6·10⁻²⁷`,
`8.3·10⁻²⁸`, `4.3·10⁻³⁷`) sit inside the `J = 90` Taylor tail (`≈ u^{180}/180! ≈ 3·10⁻²⁵`) that the node theorem adds; the
rounding counts are `≤ 6·10⁻³²` [Computation-grade for the numbers; the theorems are kernel-checked].
Next: the node theorem in `τ` (scaling + Lipschitz + truncation), kernel cost of the table and of one node.

## 2026-09-27 — Phase 3 brick 4d: a node value `gᵢ(τ)` enclosed by kernel integers; kernel cost measured [KERNEL]

`RHClose/NodeValue.lean` (2/2 trio). `abs_g_sub_node_le`: for `a > 0`, `τ ≥ 0`, rational `P/Q ∈ [0, U]`,
`U² ≤ (2J+1)(2J+2)/2`, and a table row checked against `sTab`:
**`|gᵢ(τ) − a·gVal/2^p| ≤ a·(gErr/2^p + √(2/(4i+1))·tailCos 1 U J + √(2/(4i+1))√(2/3)·|aτ − P/Q|)`**.
Kernel cost (`verification/September27Engine`, generated by the exact Python mirror `engine_mirror.py`):
the literal table `SRows192.lean` (45 × 90 entries, 169 KB) elaborates in 2.3 s; its heaviest row
(`TableRowProbe`, `sTab 192 44 m`, `m < 90`) is re-derived by `decide +kernel` in 5.5 s wall (imports included);
one full node at the worst point `u ≈ 49.3` (`NodeProbe`, all 45 `(gVal, gErr)`, `J = 90`, `p = 160`, `q = 192`)
in 4.7 s wall — under one second of kernel work — axioms `[propext]` for both. So ~2 300 nodes is ≈ 20 min of
chunked kernel checks, and the mirror matches Lean's definitions bit for bit.

## 2026-09-27 — Phase 3 brick 4d: `log 2` and `a = halfWidth(2.99)` to 24 digits [KERNEL]

`RHClose/CertifiedConstants24.lean` (trio). From `CertifiedLog`'s two-sided artanh bounds (24 terms at `x = 1/3`;
14 terms at `x = 101/699`) and `log(2.99) = 2 log 2 − log(400/299)`: `log 2 ∈ [693147180559945309417231,
693147180559945309417233]/10²⁴`, `log(400/299) ∈ [291020973717295560010206, …207]/10²⁴`, `halfWidth(2.99) ∈
[547636693701297529412127, 547636693701297529412130]/10²⁴`. Double-precision check: `log(2.99)/2 = 0.5476366937012975`,
`log 2 = 0.6931471805599453`. (A first draft carried a `log(400/299)` bound typed from memory, not from the script's
output; `linarith` rejected it and the computed value replaced it.)

## 2026-09-27 — Phase 3 brick 4d: the error of one quadrature panel [KERNEL + BUDGET]

`RHClose/PanelQuadrature.lean` (3/3 trio). `taylor_bound`: `|f(c+t) − T_D(t)| ≤ B|t|^{D+1}/(D+1)!` for `|t| ≤ r`, given
`|f^{(D+1)}| ≤ B` on `[c−r, c+r]` only (Mathlib `taylor_mean_remainder_lagrange_iteratedDeriv` for `t > 0`, reflection
`iteratedDeriv_comp_neg` for `t < 0`). `integral_abs_pow_symm`: `∫_{−r}^{r}|t|^m = 2r^{m+1}/(m+1)`. **`panel_error`**: for
any nodes `|yⱼ| ≤ 1`, weights `ωⱼ` and checked moment defects `|(1 − (−1)^{k+1})/(k+1) − ∑ⱼωⱼyⱼ^k| ≤ δₖ` (`k ≤ D`),
`|∫_{c−r}^{c+r} f − r∑ⱼωⱼf(c+ryⱼ)| ≤ ∑_{k≤D} Bₖr^{k+1}δₖ/k! + B_{D+1}r^{D+2}/(D+1)!·(2/(D+2) + ∑ⱼ|ωⱼ||yⱼ|^{D+1})`, with
`Bₖ` bounding `|f^{(k)}(c)|` at the centre only (so the `k = 0` bound is local — the integrand grows like `log τ`).
Shown search: `trapezoid`, `Simpson`, `Newton.Cotes`, `Gauss.Legendre`, `quadrature` over Mathlib and the five trees —
Mathlib's `IntervalIntegral/TrapezoidalRule.lean` is second order (`~10⁶` nodes at `10⁻¹²`); `RHClose`'s
`GoldenHorizon*Quadrature` are prime-sum limits.

**Budget** (`verification/September27Engine/panel_budget.sage`, receipt `.stdout.txt`): remainder term summed over
`[0, 45]`, divided by `π`, worst entry `(0,0)`, Gauss–Legendre nodes, `B_{D+1}` by Leibniz from
`CosTransformDeriv` (`|gᵢ^{(k)}| ≤ √(2a/(4i+1))√(2a^{2k+1}/(2k+1))`) and `ArchKernelDerivBounds`
(`|A^{(k)}| ≤ k!(4^{k+1}+2)/2^k`) plus the cosine leg: half-width `3/16` (120 panels), `n = 16` → `1.3·10⁻¹³` (1 920
nodes), **`n = 18` → `2.4·10⁻¹⁵` (2 160 nodes)**; half-width `1/4`, `n = 24` → `1.4·10⁻¹⁴` (2 160 nodes); half-width `1/8`,
`n = 12` → `2.7·10⁻¹⁴` (2 160 nodes). Chosen: 120 panels × 18 nodes. [Computation-grade budget; the theorem is kernel-checked.]

## 2026-09-27 — Phase 3 brick 4d: Hurwitz tails `Z_j(N) = ∑_{k≥0}(k+N+¼)^{−j}` bounded [KERNEL + CHECK]

**Design for `m − μ` at the nodes (recorded before building the node values).** `m(τ) − μ = D(τ) + √2 log 2·(1 − cos(τ log 2))`,
`D(τ) = archKernel(τ) − archKernel(45) = ∑ₙ dₙ`, `dₙ = α/(α²+C²) − α/(α²+c²)` (`α = n + ¼`, `c = τ/2`, `C = 45/2`) — so
`γ` and `log π` cancel out of the integrand; `μ` enters only the diagonal term `μ⟪Lᵢ,Lₗ⟫`, i.e. as a shift of `λ`
(normalised margin `4.99·10⁻¹⁰`; `farFloor_bounds` gives width `3·10⁻¹⁰` — to be tightened if the certificate needs it).
Per node: head `n < 500` as exact rationals `16A(P² − 2025Q²)/((A²Q² + 4P²)(A² + 8100))` (`A = 4n+1`, `τ = P/Q`), floored;
tail `∑_{n≥500} dₙ = ∑_{r=1}^{5} (−1)^r (C^{2r} − c^{2r}) Z_{2r+1}(500) + R`, `|R| ≤ 2C^{12} Z₁₃(500) ≈ 1.1·10⁻¹⁷` (from the
exact geometric identity for `α/(α²+c²)`; the `r = 0` terms cancel between `C` and `c`). Required head lengths for
`Z_j(500)` (first order unless noted, target `≤ 3·10⁻¹⁷` per term): `Z₃` to `L = 4·10⁴` with second order, `Z₅` `2.4·10⁴`,
`Z₇` `3.1·10³`, `Z₉` `1.1·10³`, `Z₁₁` `540`.

**Landed: `RHClose/HurwitzTail.lean` (5/5 trio).** `step_upper`/`step_lower` (every `j = m+1 ≥ 2`, from
`b^m − a^m = ∑ᵢbⁱa^{m−1−i}`, Mathlib `geom_sum₂_mul`), `zTail_bounds`: `1/(m(N+¼)^m) ≤ Z_j(N) ≤ 1/(m(N−¾)^m)`;
`zTail_three_bounds`: `1/(2u²) + 1/(2u³) ≤ Z₃(N) ≤ 1/(2(u−½)²)`, `u = N + ¼`; `zTail_split` (finite head + shifted tail);
generic `tsum_le_of_telescope`, `le_tsum_of_telescope`. Check (`verification/September27Engine/hurwitz_check.sage`,
receipt `.stdout.txt`): all twelve first-order windows and both second-order windows contain `ζ(j, N+¼)` (mpmath,
50 digits) at `N ∈ {500, 40000}`; second-order width at `N = 40000`: `1.5·10⁻¹⁹`. Shown search: `hurwitzZeta`,
`Hermite.Hadamard`, `sum_le_integral` — Mathlib's `HurwitzZeta*` gives values at negative integers,
`SumIntegralComparisons` first-order monotone bounds; no Hermite–Hadamard anywhere in the corpora.

## 2026-09-27 — Phase 3 brick 4d: `archKernel(τ) − archKernel(45)` = head + Hurwitz series + remainder [KERNEL + CHECK]

`RHClose/ArchKernelNode.lean` (4/4 trio). `archKernel_sub`: `archKernel(τ) − archKernel(45) = ∑ₙ dₙ(τ/2)`,
`dₙ(c) = α/(α²+C²) − α/(α²+c²)`; `geom_expand`: the exact identity `a/(a²+c²) = ∑_{r<K}(−1)^r c^{2r}/a^{2r+1} +
(−1)^K(c²/a²)^K·a/(a²+c²)`; `dTerm_expand` (the `r = 0` terms cancel); **`archKernel_sub_decomp`**: for `|τ| ≤ 45`,
`N, K ≥ 1`, `|archKernel(τ) − archKernel(45) − (∑_{n<N} dₙ(τ/2) + ∑_{1≤r<K}(−1)^r(C^{2r} − (τ/2)^{2r})Z_{2r+1}(N))| ≤
2C^{2K} Z_{2K+1}(N)` (Mathlib `sum_range_eq_add_Ico`, `Summable.tsum_finsetSum`). Check
(`verification/September27Engine/archkernel_node_check.sage`, receipt `.stdout.txt`): against `Re ψ(¼ + iτ/2) −
Re ψ(¼ + 45i/2)` (mpmath, 50 digits) at `τ ∈ {0, 0.37, 7, 22.5, 44.9}`, `N = 500`, `K = 6`, exact `ζ(j, 500.25)`:
deviation `5.8·10⁻¹⁸` (`1.5·10⁻¹⁹` at 44.9), bound `1.16·10⁻¹⁷`. At `τ = 0` the value `−7.34094826467630…` is
`−∑ termK n 45`, inside `CertifiedTermK45.termK45_tsum_bounds`.

## 2026-09-27 — Phase 3 brick 4d: `Z_j(500)`, `j = 3, 5, …, 13`, certified at scale `2^200` [KERNEL + CHECK]

`RHClose/CertifiedHurwitz500.lean` (6/6 trio; generated by `verification/September27Engine/zconst_gen.py` from
exact Python integers — no hand-typed numbers). Heads `k < L` (`L = 60000, 24000, 2700, 700, 100, 0`) as floors
`⌊2^200·4^j/(4k+2001)^j⌋` summed by `decide +kernel` in blocks of ≤ 1000 (`zHead`, `zHead_eq`), within `L` ulps
(`head_bounds`); tails by `HurwitzTail.zTail_three_bounds` (`j = 3`) / `zTail_bounds`; the tail rationals compared
with the literals by `norm_num` (`zTail_encl`, `Z{j}_bounds`). Widths `2.8·10⁻²⁰, 1.1·10⁻²², 2.9·10⁻²⁵, 1.9·10⁻²⁸,
2.8·10⁻³¹, 8.2·10⁻³⁶`; each contributes `C^{j−1}·width ≤ 3.8·10⁻¹⁷` to a node value of `D`. Every window contains
`ζ(j, 500.25)` (mpmath, 80 digits; receipt `zconst_gen.stdout.txt`, data `zconst.json`). Whole module: 11 s wall,
1.8 GB peak.

## 2026-09-27 — Phase 3 brick 4d: a node value of `D(τ) = archKernel(τ) − archKernel(45)` in integers [KERNEL + CHECK]

`RHClose/DNode.lean` (6/6 trio; literals generated from `zconst_lean.json`). `dTerm_eq`:
`dₙ(τ/2) = 16A(P² − 2025Q²)/((A²+8100)(A²Q²+4P²))` at `τ = P/Q`; `head_encl`: 500 floors at scale `2^200` within
500 ulps; `kappa_eq`, `tail_term_encl`: each Hurwitz term `(−1)^r(C^{2r} − (τ/2)^{2r})Z_{2r+1}(500)` floored against the
window of `CertifiedHurwitz500` and charged `|K_r|·width/(4^rQ^{2r}) + 2` ulps; `rem_le`: `2C^{12}Z₁₃(500) ≤ remErr/2^200`;
**`D_encl`**: `|archKernel(P/Q) − archKernel(45) − Dval/2^200| ≤ Derr/2^200` for `0 ≤ P ≤ 45Q`. Check
(`dnode_check.sage` on the exact mirror `engine_mirror.py`, receipt `.stdout.txt`): at six rational `τ ∈ [0, 45]`
the deviation from `Re ψ(¼+iτ/2) − Re ψ(¼+45i/2)` (mpmath, 60 digits) is `≤ 6.3·10⁻¹⁸`, inside `Derr/2^200 ≈
1.15·10⁻¹⁶` (dominated by the Hurwitz widths). Kernel cost (`DNodeProbe`, `τ = (3·2^68 + 12345)/2^68`): `Dval` and `Derr`
re-derived by `decide +kernel` in 3.6 s wall incl. imports (≈ 0.5 s kernel), axioms `[propext]` — ≈ 18 min for 2 160 nodes.

## 2026-09-27 — Phase 3 brick 4d: node values of `cos(τ log 2)` and of `m − μ` in integers [KERNEL + CHECK]

`RHClose/CosNode.lean` (2/2 trio): `cos_partial_encl` — the `tSeq` list summed into a value and an error count
encloses `cosPartial M (P/Q)` (the cosine terms are `NodeTransform.tReal`); **`cos_node_encl`** — at `τ = P/Q ≤ 45`,
`|cos(τ log 2) − cosV/2^200| ≤ cosE/2^200 + 2·32^{130}/130! + 90/10²⁴` (argument `τℓ₀` with `ℓ₀` the lower end of
`log 2`, `Real.abs_cos_sub_cos_le`; tail `TaylorTails.abs_cos_sub_cosPartial_le_of_abs_le` at `|x| ≤ 32`, `M = 65`).
`RHClose/MNode.lean` (3/3 trio): `mmu_eq` — `m(τ) − μ = (archKernel(τ) − archKernel(45)) + √2 log 2·(1 − cos(τ log 2))`
(`collapsedMultiplier_299`, `two_combMass_299_eq`), so `γ` and `log π` cancel; `C0_bound` (`130!` by `norm_num`);
**`mmu_node_encl`**: `|m(P/Q) − μ − Mval/2^200| ≤ Merr/2^200`, `Mval = Dval + ⌊κ₀(2^200 − cosV)⌋`,
`Merr = Derr + 2cosE + C0 + 1`, `κ₀ = √2₋ℓ₋`. Check (`mnode_check.sage` on the mirror, receipt `.stdout.txt`): six
rational `τ ∈ [0, 45]`, deviation from mpmath `≤ 6.3·10⁻¹⁸`, inside `Merr/2^200 ≤ 1.36·10⁻¹⁶`.
**Node values now exist for every factor of the integrand `gᵢ gₗ (m − μ)`** (`NodeValue.abs_g_sub_node_le`,
`MNode.mmu_node_encl`). Remaining for brick 4: derivative bounds of the integrand (Leibniz over the proven factor
bounds) and its smoothness; the composite rule over 120 panels (`PanelQuadrature.panel_error`, rational near-Gauss nodes
with checked defects); the `hᵢ` enclosures; the assembly of the entry enclosure; then the certificate data and the
chunked kernel runs.

## 2026-09-27 — Phase 3 brick 4d: the integrand `gᵢ gₗ (m − μ)`, smooth with every derivative bounded [KERNEL + BUDGET]

`RHClose/IntegrandBounds.lean` (9/9 trio). `contDiff_g` (iterated derivatives are `CosTransformDeriv.ψ`),
`abs_iteratedDeriv_g_le'`: `|gᵢ^{(k)}| ≤ 2a^{k+1}`; `contDiff_archKernel` (`contDiff_infty_iff_deriv`, derivative series
by `contDiff_tsum` with `ArchKernelDerivBounds`' bounds); `contDiff_mmu`; `abs_iteratedDeriv_mmu_le`:
`|(m−μ)^{(k+1)}| ≤ (k+1)!(4^{k+2}+2)/2^{k+1} + √2 log 2·(log 2)^{k+1}` (Mathlib `iteratedDeriv_const_add`,
`iteratedDeriv_const_sub`, `iteratedDeriv_const_mul`; the cosine leg through `CosTransformDeriv.kern`);
`abs_mmu_le`: `|m − μ| ≤ 15/2` on `[0, 45]` (`0 ≤ termK n τ ≤ termK n 45`, `termK45_tsum_bounds`, `√2 log 2 < 1.04`);
`abs_iteratedDeriv_gg_le`: `|(gᵢgₗ)^{(j)}| ≤ (121/100)(11/10)^j` for `a ≤ 11/20` (Leibniz, Mathlib `iteratedDeriv_mul`,
`Nat.sum_range_choose`); **`abs_iteratedDeriv_F_le`**: `|(gᵢgₗ(m−μ))^{(k)}(τ)| ≤ B_F(k) = ∑_j C(k,j)(121/100)(11/10)^j M_b(k−j)`
on `[0, 45]`, `M_b(0) = 15/2`, `M_b(c) = c!(4^{c+1}+2)/2^c + (26/25)(7/10)^c`. Budget with exactly these bounds
(`verification/September27Engine/panel_budget_lean.sage`, receipt `.stdout.txt`): 120 panels of half-width 3/16,
18 Gauss nodes (`D = 35`): remainder `3.0·10⁻¹⁵` per entry after `/π` (`B_F(36) = 2.1·10⁵³`); the layout stands.

## 2026-09-27 — Phase 3 brick 4d: the quadrature of `∫₀⁴⁵ gᵢgₗ(m − μ)`, certified to `3·10⁻¹⁴` [KERNEL]

`RHClose/QuadComposite.lean` (trio): `composite_error` — `N` panels `[2kr, 2(k+1)r]`, derivative bounds only on
`[0, 2Nr]`, `PanelQuadrature.panel_error` summed via Mathlib `intervalIntegral.sum_integral_adjacent_intervals`.
`RHClose/RuleData18.lean` (3/3 trio; generated from `verification/September27Engine/rule18.json`, `rule_gen.sage`):
18 Gauss–Legendre nodes/weights rounded to `2^{−64}`, exactly symmetric; kernel checks `|Yⱼ| ≤ 2^64`, all moment
defects `k ≤ 35` within `2^{−60}` (actual max `3.5·10⁻²⁰`; odd ones vanish), `∑|ωⱼ||yⱼ|^{36} ≤ 11/200` (actual
`0.054054…`). `RHClose/QuadEntry.lean` (3/3 trio): `Mb_le`, `BF_le`: `B_F(k) ≤ 21·k!·2^k`; **`quad_entry`**: for
`0 < a ≤ 11/20` and all `i, l`, `|∫₀⁴⁵ gᵢgₗ(m−μ) − quadSum a i l| ≤ 3/10¹⁴`, `quadSum = ∑_{p<120}(3/16)∑ⱼωⱼ(gᵢgₗ(m−μ))((2p+1)·3/16 + (3/16)yⱼ)`
(bound `120·21·(3/16)·(2^{−60}·8/5 + (3/8)^{36}(2/37 + 11/200)) ≈ 2.4·10⁻¹⁴`).
**The integral in every pencil entry is now reduced, in the kernel, to a finite sum over 2 160 rational nodes.**
Next: the entry assembly — node enclosures (`NodeValue`, `MNode`) at `τ = 3((2p+1)2^64 + Yⱼ)/2^68` with
`u₀ = a₋τ`, midpoint–radius products, exact integer sums per entry; `hᵢ`; the diagonal `μ` term; then the certificate.

## 2026-09-27 — Phase 3: full-pipeline simulation vs receipt 299, the certificate trial, and `μ` to thirteen digits [CHECK + KERNEL]

**Simulation** (`verification/September27Engine/engine_simulate.py` on the exact mirror — 2 160 nodes, 9.6 s — then
`engine_assemble.sage`, result `engine_assemble.json`, receipt `engine_assemble.stdout.txt`): every node value `ĝᵢ` has error
`≤ 8.5·10⁻²³`, every `m − μ` value `≤ 1.35·10⁻¹⁶`; entry radii (quadrature `3·10⁻¹⁴` + products, `/π`) `≤ 9.7·10⁻¹⁵`.
**The engine's pencil agrees with the independent arb pencil of receipt 299/259 (`build_pencil`, Bessel recurrences,
Clenshaw–Curtis) to `2.5·10⁻¹⁸` over all 2 025 entries**; `λ_min = 1.891846·10⁻¹⁰`, next `3.17·10⁻⁴` (receipt 299:
`1.8918460·10⁻¹⁰`). Dominance certificate with `V` = eigenvectors: **fails with `μ` at `farFloor_bounds`' ten digits**
(radius `1.5·10⁻¹⁰`, worst slack `−1.42·10⁻¹⁰`), **passes with `μ` to `10⁻¹⁵`** (slack `+1.88·10⁻¹⁰`); break-even
radius `≈ 8·10⁻¹¹`. [Computation-grade.]

**Landed: `RHClose/CertifiedMu.lean` (3/3 trio; literals from `mu_gen.py`, receipt `mu_gen.stdout.txt`).**
`harmonic_floor_bounds` (`H_n` between kernel-summed floors at scale `2^100`; `hsum400` by `decide +kernel`),
`gamma_bounds_400`: **`γ ∈ [5772156649015328, 5772156649018584]/10¹⁶`** (`CertifiedGamma` at `n = 400`, `log 400 =
8 log 2 + log(25/16)`); `Dval01`/`Derr01` (`D_encl` at `τ = 0` gives `∑ termK n 45 = −D(0)` to `1.2·10⁻¹⁶` — the
Hurwitz machinery replaces `CertifiedTermK45`'s eleven digits); **`mu_bounds`: `μ ∈ [988506701981765,
988506701982093]/10¹⁵`**, width `3.3·10⁻¹³`, 250× under the break-even; both windows contain the mpmath values.

## 2026-09-27 — Phase 3 brick 4d: the cosh transforms `hᵢ` enclosed by integers [KERNEL + CHECK]

`RHClose/HValue.lean` (2/2 trio). `hᵢ = ∑_{m<J} cₘ(a)sᵢₘ + O(√(2a/(4i+1)) tailCosh a J)`, `cₘ(a) = 2a^{2m+1}/(4^m(2m)!)`
increasing (`cCoef_mono`); `term_bounds`: for `a ∈ [a₋, a₊]` each term between the floored `cₘ(a_sel)σₘ` (endpoint by the
sign of `σₘ = sTab/2^q`) and the moment-table error `cₘ(a₊)(i+1)/2^q`; **`h_bounds`**: `hLo/2^200 − tr ≤ hᵢ ≤ hHi/2^200 + tr`.
Check (`hvalue_check.sage` on the mirror, `q = 192`, `J = 20`, receipt `.stdout.txt`): all 45 windows contain the
exact-moment series (mpmath, 60 digits); max width `6.2·10⁻²⁴` (the `a`-window). Every ingredient of an entry
`2hᵢhₗ + (μ − λ)[i=l]·2a/(4i+1) + (1/π)∫₀⁴⁵gᵢgₗ(m−μ)` now has a certified enclosure; next is the assembly theorem.

## 2026-09-27 — Phase 3 brick 4d: the moment table in the kernel, and node data at the 2 160 rule nodes [KERNEL]

`RHClose/MomentTable192Data.lean` (import-free literals: the 45 × 90 table `sTab 192 i m`), `MomentTable192Check{0,1,2}`
(45 per-row `decide +kernel` re-derivations, 15 per module — all 45 in one file tripped Lean's `-M6144` memory guard,
three single rows and 15 rows pass: `verification/September27Engine/TableBisect*.lean`), `RHClose/MomentTable192.lean`
(`rows_ok`, `getD_rowsT`, trio). `RHClose/NodeData.lean` (3/3 trio): node `(p, j)` at `τ = 3((2p+1)2^64 + Yⱼ)/2^68 =
(2p+1)·3/16 + (3/16)yⱼ ∈ [0, 45]` (`node_tau`, `node_le`); **`g_node`**: `|gᵢ(τ) − a₋·gv/2^160| ≤ ge/2^160` with
`gv = gVal 192 (tList 160 (a₋·nodeP) (10²⁴·2^68) 90) rowᵢ` and `ge = gErr + ⌊3|gv|/10²⁴⌋ + 1 + Kc` (the `a`-window, the
Lipschitz term `τ|a − a₋| ≤ 135/10²⁴` and `tailCos 1 25 90` folded into `Kc`, checked by `norm_num` with `180!`);
**`m_node`**: `|(m − μ)(τ) − mv/2^200| ≤ me/2^200`. Next: `EntrySum` — midpoint–radius products and exact integer
sums per entry, then the pencil entry.

## 2026-09-27 — Phase 3 brick 4d: entry sums as exact integer fractions; per-panel records; how the kernel must be fed [KERNEL + PROBES]

`RHClose/EntrySum.lean` (3/3 trio): `abs_triple_sub_le` (`|xyz − x₀y₀z₀| ≤ (|x₀|+eₓ)(|y₀|+e_y)(|z₀|+e_z) − |x₀||y₀||z₀|`),
`node_encl` (one node, one entry, integer centre/radius over `DEN = 16·2^64·(10²⁴·2^160)²·2^200`), **`quadSum_encl`**:
`|quadSum a i l − Cnum/DEN| ≤ Rnum/DEN`. `RHClose/EntryAssembly.lean` (3/3 trio): node records `(gv list, ge list, mv, me)`,
`cNodeOf/rNodeOf`, **`panel_encl`** (from any 18 records equal to the computed ones: panel sum within `PRr/2^100` of
`PCr/2^100`, rounded from `DEN = RDIV·2^100`) and **`quadSum_encl_panels`** (sum over the 120 panels).
Kernel feeding, measured (`verification/September27Engine/{PanelProbe,NodeDataProbe,NodeDataProbe6,NodeBisect,
NodeBisect6,NodeBisect18}.lean`): evaluating a panel's 1 035 entries directly from `gv`/`mv` runs 74 s and trips Lean's
`-M6144` guard (node values are not shared across entries); 6 or 18 nodes inside **one** declaration trip it too; one
node per theorem passes (1.1 s kernel each), twelve per file pass, **36 per file pass only with
`set_option Elab.async false`** (26 s, 1.1 GB) — concurrent elaboration of many `decide` bodies is what exhausts the guard.
Plan: per panel, 18 record theorems (`nodeRec p j = literal`, synchronous) + one cheap `decide` for the 1 035 rounded
panel sums from the literals; ≈ 30 s × 120 panels.

## 2026-09-27 — Phase 3 complete: Weil positivity on `(1, 2.99]` checked by the kernel, no external numerics [KERNEL + CHECK]

**Panels.** `RHClose/BandPanels/D000–D119` (import-free: per panel the 18 node records `r0…r17`, `recs`, and the 45
rounded row lists `row0…row44`) and `C000–C119` (per panel: 18 `node_j : nodeRec p j = r_j`, `recs_ok`, 45
`rowok_i : (rowPairs i).map (PCr, PRr) = row_i`, each by `decide +kernel`, `Elab.async false`), generated by
`verification/September27Engine/band_panels_gen.py` from the exact mirror; `EntryAssembly` gains `pairs`, `rowPairs`.
240/240 compiled under the 6 GB watchdog (`run_panels.sh`; records `panels_all_runs.jsonl`, log `run_panels.stdout.txt`):
check modules 9 843 s in total, at most 89 s each, peak RSS 1.43 GB; 8.8 MB of data.

**Totals.** `RHClose/BandTotalsCore.lean` (2/2 trio): `sumOver` (entrywise sum of lists), `getD_sumOver`,
**`quadSum_encl_rows`**. `RHClose/BandTotals/{Defs, Recs, Rows0–3, Rows, Sums0–2}.lean` and `RHClose/BandTotals.lean`
(generated by `band_totals_gen.py`; totals receipt `band_totals.json`): the 45 summed rows `totRow_i`, each
`tot_ok_i : sumOver (panelRows · i) 120 (45 − i) = totRow_i` by `decide +kernel` (axioms: `propext` only), the record and
row dispatch over 120 panels, and **`quadSum_encl_tot`** (trio): every entry's quadrature sum lies within one literal pair
at scale `2^100`. As one module this tripped Lean's `-M6144` guard after 32 s at 1.1 GB RSS; split into modules of at most
30 dispatches or 15 kernel sums, every piece compiles in ≤ 15 s at ≤ 1.1 GB.

**Pencil entries.** `RHClose/BandHData.lean` (trio): 90 `decide +kernel` re-derivations of `hLo/hHi 192 i 20`, and `hLo_tr`
(`√(2a/(4i+1))·tailCosh a 20 ≤ 2^{−200}`). `RHClose/BandPencilCore.lean` (3/3 trio): **`pencil_eq`**
(`pencil i l = 2hᵢhₗ + [i=l](μ − λ)·2a/(4i+1) + (1/π)∫₀⁴⁵ gᵢgₗ(m − μ)`), `abs_mul_sub_le`, `fl` (`⌊q⌋` as `num / den`).
`RHClose/BandPencil.lean` (2/2 trio): `h_encl`, `rho_encl` (Mathlib `pi_gt_d20`, `pi_lt_d20`), `diag_encl`
(`CertifiedMu.mu_bounds`, `NodeData.aw_bounds`), **`entry_encl`**: `|pencil(i, i+d) − E0 i d| ≤ Er i d` with `E0`, `Er`
explicit rationals built from the literals.

**Certificate [CHECK].** `band_certificate_gen.sage` (exact `QQ`; eigenvectors by `mpmath.eigsy`, 400 bits; receipt
`band_certificate.json`): `M = ⌊E0·2^100⌋`, `R = ⌊Er·2^100⌋ + 2`, entry radii `9.5·10⁻¹⁵ … 1.89·10⁻¹³`; centre
`λ_min = 1.891226·10⁻¹⁰` (next `3.17·10⁻⁴`); `VT` = eigenvectors × `2^60`, `s = det VT` (2 700 bits, negative),
`U = s·VT^{−T}` (entries up to 795 digits), `U·VTᵀ = s·I` asserted; worst row slack of the dominance check
**`+1.876·10⁻¹⁰`**, 99 % of `λ_min`. The centre carries `μ` at the midpoint of its certified window;
`band_centre_shift_check.sage` (receipt `.json`): exact `μ` − midpoint `= 1.634·10⁻¹³`, first-order shift of `λ_min`
`6.2004·10⁻¹⁴`, and with the exact `μ` the centre's `λ_min` is `1.8918460091·10⁻¹⁰` — receipt 299's `1.8918460·10⁻¹⁰`.

**Certificate in the kernel.** `RHClose/BandCertData.lean` (import-free literals `VT M WT C U R WabsT E s`, 1.1 MB, 107 s);
`RHClose/BandCertRows{W,C,A,E,I,D}.lean` (45 row checks by `decide +kernel` each and the dispatch `all`, 6/6 trio,
≤ 12 s each) for the six list hypotheses of `ListPSDCertificate.quadForm_nonneg_of_lists`;
`RHClose/BandEnclRows{0,1,2}.lean` (15 rows each: `ent M k l = fl(E0·2^100) ∧ ent R k l = fl(Er·2^100) + 2` at the
upper-triangle position, ℚ arithmetic run by the kernel, ≤ 15 s each) and `BandEnclRows.mrow`; `RHClose/BandEncl.lean`
(2/2 trio): `round_encl`, **`hencl`**: `|pencil k l − M_kl/2^100| ≤ R_kl/2^100` for all `k, l` (with `pencil_symm`).
Generator: `band_cert_lean_gen.py`; run records `cert_runs.jsonl`.

**The band.** `RHClose/BandTheorem.lean` (3/3 trio): `pencil_psd` (`quadForm_nonneg_of_lists`, `sV = 2^60`,
`sM = 2^100`); **`stability_band_299 : ∀ y, 1 < y → y ≤ 2.99 → ∀ g, IsWindow y g → 0 ≤ weilForm y g`**
(`Band299Certificate.hML_of_quadForm_nonneg` → `BandLegendre299.stability_band_299_of_legendrePencil`);
**`towerLimitIdentity_band_299`**: `TowerLimitIdentity x` for every `x ∈ (1, 2.99]` (the constant witness of
`verification/September21TowerBand299`, now with no hypothesis). Axioms: `propext`, `Classical.choice`, `Quot.sound`;
no `sorryAx`, no `Lean.ofReduceBool`.

**Tier.** Theorem-grade, kernel-checked: Weil positivity on `(1, 2.99]` and `TowerLimitIdentity` there. The arb
certificate of `hML` (receipt 265; item 6 of the 2026-09-22 entry: "arb-certified, not kernel-checked") is replaced by
integer lists and enclosures proved in Lean. Reach is bounded: the band's size grows exponentially in `√x` (2026-09-22
correction of the 2026-09-21 note), and above 2.99 `TowerLimitIdentity` remains an input. RH is not proved.

## 2026-09-27 — the supersingular tower in this tree (stubbed input) and RH from the sign of its finite residual [KERNEL]

Tom: "why not just put sorries where it comes from". `RHClose/SupersingularTowerInput.lean`: the FLT supersingular
tower of `lean_flt_base/FLTBase/SSCarrier.lean` (4.33, unfinished compile) enters as two labelled external inputs —
`tower q`, `metric q` (`sorry`) and `ss_fixedPair_limit` (fixed-pair V class error → 0; the Eichler trace formula
consequence, supplied by neither FLT nor this tree). Proved (trio): `ssH` (the class-number count), `ssH_pos`, `lvl`,
`lvl_tendsto`, `towerSeq_nonempty`, `towerSeq_normalized_rank_le_eight`. `RHClose/SSCarrierClose.lean` and
`RHClose/SSCarrierFixedPairLimit.lean` are the `lean_flt_base` files with one import line changed.
**`RHClose/SSCarrierSign.rh_of_ss_residual_nonneg`**: on `towerSeq`, if for every window and all large cutoffs `R` the
finite residual `twistedCuspTraceGram + compactLowerHorizonPackingEnergy − (1/8)·compactHorizonPairCovariance` is
eventually `≥ 0`, then RH (via `finiteResidual_tendsto_cutoff_of_ssFixedPairs`, `cutoffResidual_tendsto_weil`,
`weilForm_polya_mul_nonneg_iff_gap`, `polyaGap_iff_rh`). Axioms: trio + `sorryAx` from the two labelled inputs only.
`verification/September27Engine/RHTerminals.lean` (all 1 043 built modules): 118 theorems in the three namespaces
conclude RH; list with residual hypotheses in `rh_terminals_2026-09-27.txt`.
