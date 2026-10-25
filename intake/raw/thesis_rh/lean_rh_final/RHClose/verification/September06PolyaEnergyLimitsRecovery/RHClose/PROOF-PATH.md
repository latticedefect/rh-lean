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
