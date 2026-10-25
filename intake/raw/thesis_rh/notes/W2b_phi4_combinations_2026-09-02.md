# W2b — combinations of W2's candidates on an extended tower, falsifier first (2026-09-02)

## Corpus swept (rebuild rule)

- `notes/W2_phi4_scalar_sector_2026-09-02.md` (read whole) — Candidates A/B/C, the 9-clean-
  prime golden subtower result (Candidate C: corr(p,resid)=0.042 at L=4, 0.454 at L=6, on 9
  primes ≤ 677 with the 4 near-degenerate primes 191/251/1061/1319 excluded).
- `sage/278_phi4_scalar_sector_witness.sage` + receipt `sage/_out/278_phi4_scalar_sector_witness.json`
  (read whole) — the machinery this drive reuses (Q_J, Q_E, window analytics, balance
  weights), and the per-mode z_i decomposition whose basis-dependence under degenerate S2
  eigenvalues is diagnosed and fixed below.
- `sage/254_golden_tower_witness.sage`, `sage/252_born_krein_at_167.sage` (read whole) — the
  original Q_J/Q_E trace machinery (`Q_J = 12(Tr(J Z²)−e²)/(p−1)`).
- `sage/231_born_krein_witness.sage`, `sage/232_tower_average.sage`, `sage/233_entropy_pair_witness.sage`
  (read whole) — the generic-prime lists (231: `[101,211,499,1009,2003]`; 233:
  `PRIMES = [101,131,173,211,223,283,373,487,499,631,821,1009,1069,1381,1801,2003,2341,3001]`,
  = 232's log-spaced list) and 233's `Q5 = (5/12)·Q_J` rescale — the source of the "5/12
  mirror-counting normalization" named in the W2b registration.
- `sage/_out/129_golden_prime_census.json`, `130_golden_census_extended.json`,
  `131_deep_golden_census.json` (read) — the EXISTING golden-prime census
  (`x²+x−1 | charpoly(BrandtModule(p).hecke_matrix(2))`), covering p ≤ 3600: 129 gives
  `[23,67,107,167,191,199,251,383,461,499,677,1061]` (p≤1200), 130 gives
  `[1319,1459,1657,1811,1831,2039,2293]` (1201–2600), 131 gives
  `[2617,2633,2777,2861,3049,3089,3229,3463,3583]` (2601–3600) — reused directly, no
  re-detection, per the rebuild rule (this census already IS the reduction the extended
  tower stands on).
- `proof.md` lines 25835–25980 (H-266, read whole) — the Serre-equidistribution theorem
  used in report item 4 below.
- `proof.md` 26844–26990 (ledger 2026-09-02mm + erratum + amendment, read whole) —
  registration text for this drive.
- `lean_rh_final/RiemannHypothesis/BrandtTowerWitness.lean` (per the mandate; not touched —
  no `.lean` file edited or built this drive, per the two absolute rules).

## The basis-freeness fix (why "no prime excluded" is now possible)

W2 excluded 4 golden primes because the per-mode decomposition `z_i = (Uᵀ Zₛ U)ᵢᵢ` (U =
eigenvectors of S2 from `np.linalg.eigh`) is **basis-dependent inside a degenerate S2
eigenspace** — `eigh` returns an arbitrary orthonormal basis there, and `Σ z_i²` over that
block depends on which basis was returned (confirmed: `offdiag_max` blew up to 0.6–3.9 at
exactly the 4 excluded primes in 278's receipt).

The correct, basis-free object is not `Σ z_i²` but the **projector trace**. Since
`J = Σ_λ sgn(λ)·Πλ` (sum over EIGENSPACES, not individual eigenvectors — this is forced,
sgn(λ) is constant on an eigenspace, so `J` itself never had a basis problem), re-signing the
golden-negative eigenspace(s) changes `Tr(J Z²)` by exactly `2·Tr(Πgn Z²)`. This is computed
here as `G_raw = ‖Ublock.T @ Zs @ Ublock‖_F²` (Ublock = the matching eigenvector columns),
which is invariant under any orthogonal rotation of Ublock's columns — i.e. under any choice
of orthonormal basis for the SAME eigenspace — so it is basis-free **regardless of
degeneracy**, and it reduces to the old `z_i²` exactly in the non-degenerate case (proved:
`[S2,Z]=0` since both are Hecke operators, so a simple eigenvector of S2 is forced to be an
eigenvector of Z too, `Zu=μu`, and `‖Zu‖²=μ²=(uᵀZu)²`).

**Verified two ways this drive:** (a) `comm_resid = max|S2·Zs − Zs·S2|` computed at every one
of the 44×3 = 132 cells is ≤ 8.9e-16 everywhere, including at the 4 previously-excluded
primes (191: 8.9e-16, 251: 4.4e-16, 1061: 4.4e-16, 1319: 6.7e-16) — `[S2,Z]=0` holds to
machine precision uniformly, confirming the theoretical basis of the fix. (b) On the 9
originally-clean primes (23,67,107,167,199,383,461,499,677, none of which needed the fix),
the new `G`-based Candidate C reproduces W2's OLD per-mode numbers exactly: corr(p,resid) =
+0.0421 (W2: 0.042), mean resid = +0.0778 (W2: +0.078) at L=4 — same machinery, verified,
not a reinvention.

## Registration (before running, verbatim from the mandate)

`G(p,L) := 12·G_raw/(p−1)` (so literal Candidate C = `Q_J + 2·G` exactly). Forms:

- F1 "BC" = `Q_J + (3/4)·Q_E + 2·G` — literal β,γ = (3/4, 2)
- F2 "BC_b512" = `Q_J + (3/4)(5/12)·Q_E + 2·G` — β scaled by 5/12
- F3 "BC_g56" = `Q_J + (3/4)·Q_E + 2(5/12)·G` — γ scaled by 5/12
- F4 "BC_fit" = `Q_J + β*·Q_E + 2·G`, β* solved from F4(p=499,L=4) = W(L=4) exactly, held
  fixed everywhere else (γ=2 held fixed; only the Q_E share is the free dial).

P-W2b-a: some combination nonneg on ≥8/9 (≈88.9%) of the tower at BOTH/ALL L.
P-W2b-b: that combination's corr(p, Q−W) < 0.2 at all L.
P-W2b-c: mean|Q−W|/W < 0.5 at all L.
Falsifier (amendment d): if corr(p, Q−W) on the extended range rises above 0.3 at any L for
the best combination, the L=4 flattening (Candidate C's 0.042) was a small-p artifact.

Tower (amendment b/c): golden census (28 primes, 23–3583, from the existing 129/130/131
receipts) ∪ 231's 5 generic primes ∪ 233's remaining 13 generic primes = 45 distinct primes,
processed in ASCENDING p (golden and generic interleaved, not golden-then-generic, so a
budget cutoff still samples both types), L ∈ {4,5,6}, no prime excluded.

## Run

Instrument `sage/278b_phi4_combinations_extended_tower.sage` (single process, no
`@parallel`). Timed 9 individual (BrandtModule + hecke_matrix for m∈{2,3,5,7,11,13,17,19})
cells first (p=499:4.27s, 677:5.37s, 1009:8.28s, 1319:13.91s, 1459:12.21s, 1811:15.14s,
2003:17.09s, 2293:22.20s, 2861:24.45s — roughly linear in dim(p)~p/12, cost(p)~p/110s),
extrapolated total ~544s for all 45 primes, set a live 480s soft budget-check before
starting each new prime (Sage caches `hecke_matrix(m)` per instance — confirmed, second call
0.000s — so L=4,5,6 share cost once L=6's matrices exist for a prime). ETA stated ~8–9 min.

**Actual: 44/45 primes completed, 501.6s wall time** (only p=3583, the single largest, cut by
the budget check — `truncated: {stopped_before_prime: 3583, elapsed_s: 501.6, n_done: 44}`).
Receipts: `sage/_out/278b_phi4_combinations_extended_tower.json` (consolidated, rewritten
after every cell), `.jsonl` (one line per cell, append-only), `.stdout.txt`.

### The tower actually run

44 primes, p = 23 .. 3463 (dims 3 .. 289), 3 L-values each = 132 cells.
`p/e^L` ranges: L=4: 0.42 .. 63.4; L=5: 0.16 .. 23.3; L=6: 0.057 .. 8.58.
35 of the 44 primes have a nonzero golden sector (`n_golden_modes>0`, detected live from S2's
eigenvalues, not from list membership); 9 are purely generic (101,131,173,223,373,487,631,
821,1009 — G≡0 there by construction, since there is no golden eigenspace to re-sign).

## Results

### Per-form summary (nonneg count / corr(p, Q−W) / mean|Q−W|/W), all 44 primes, per L

| Form | β,γ | L=4 nonneg | L=4 corr | L=4 mean\|·\|/W | L=5 nonneg | L=5 corr | L=5 mean\|·\|/W | L=6 nonneg | L=6 corr | L=6 mean\|·\|/W |
|---|---|---|---|---|---|---|---|---|---|---|
| raw Q_J | — | 30/44 | +0.539 | 2.45 | 37/44 | +0.542 | 2.35 | 33/44 | +0.519 | 2.93 |
| pure C (β=0) | 0, 2 | 36/44 | +0.354 | 2.48 | 37/44 | +0.529 | 2.44 | 37/44 | +0.464 | 2.67 |
| F1 "BC" | 3/4, 2 | **44/44** | +0.645 | 16.65 | **44/44** | +0.703 | 14.73 | **44/44** | +0.671 | 16.98 |
| F2 "BC_b512" | 5/16, 2 | 42/44 | +0.521 | 7.70 | 42/44 | +0.657 | 7.11 | 41/44 | +0.605 | 8.08 |
| F3 "BC_g56" | 3/4, 5/6 | 43/44 | +0.671 | 15.95 | **44/44** | +0.687 | 14.38 | **44/44** | +0.688 | 16.24 |
| F4 "BC_fit" | −0.1975, 2 | 4/44 | +0.224 | 3.73 | 12/44 | +0.355 | 2.49 | 4/44 | +0.306 | 4.11 |

(β* fitted at p=499,L=4: `β* = (W − Q_J − 2G)/Q_E = (0.1676 − 0.5787 − 0.2831)/3.5155 =
−0.1975` — negative, i.e. the single-cell fit demands SUBTRACTING Q_E, the opposite sign
from Candidate B's physical reading; a sign a single-point fit is free to produce and a
theorem-grade coefficient cannot be.)

golden-only subset (35/44 primes, pure Candidate C): corr(p,resid) = +0.317 (L4), +0.524
(L5), +0.448 (L6) — same direction, slightly lower magnitude than the mixed-tower number,
confirming the trend is a property of the golden correction itself, not diluted-in from the
9 generic (G≡0) primes.

## Verdicts

**P-W2b-a (nonneg ≥ 8/9 fraction, all L): PASSES for F1, F2, F3.** F1 is nonneg at every
single one of the 132 cells (44/44 at all three L) — the strongest positivity result of any
form tested in this project's W2/W2b line. F3 is 43–44/44, F2 is 41–42/44. All comfortably
clear the 88.9% bar. F4 fails badly (4–12/44).

**P-W2b-b (corr(p,Q−W) < 0.2, all L): FAILS for every form, at every L, with no exception.**
The lowest correlation reached by any form at any L is F4's 0.224 (L=4) — itself already over
the 0.2 bar. F1/F2/F3 (the positivity-passing forms) sit at 0.52–0.70, HIGHER than raw Q_J's
own 0.52–0.54: adding Q_E (Candidate B's ingredient) does not merely fail to cancel the
p-trend, it makes it measurably worse, because Q_E itself carries a strong positive p-trend
(W2 already found corr(p,resid)=0.79–0.84 for Candidate B alone).

**P-W2b-c (mean|Q−W|/W < 0.5, all L): FAILS for every form, at every L**, including raw Q_J
(2.35–2.93 on this wider, unfiltered tower — note this is itself larger than the 9-clean-
prime subtower's numbers, since W2's earlier "mean|Q−W|/W" statistics were computed only on
the small, low-p clean subset). The positivity-buying forms (F1, F3) overshoot W by 14–17×
on average; even the best (F4) overshoots 2.5–4.1×.

**No form satisfies all three registered predictions simultaneously.** F1/F2/F3 buy
positivity by brute overshoot (large positive `β·Q_E`) while making the p-trend worse; F4
(the one form with a corr near — but still above — the 0.2 target) buys that only by
sacrificing positivity almost entirely and by fitting a coefficient with an unphysical sign.
**Tom's original diagnosis stands, sharpened: B and C are not complementary defects that
cancel when added — they are the SAME axis (how much Q_E to add) pulling positivity and
p-trend in opposite directions, with no point on that one-parameter line achieving both.**

## THE FALSIFIER (amendment d) — fires

corr(p, Q−W) on the extended range exceeds 0.3 at every L, for every combination tested,
**including pure Candidate C alone** (β=0, γ=2, i.e. W2's original form, computed here with
the corrected basis-free G and the SAME 9 primes reproducing W2's 0.042 exactly, then
extended to the full 44-prime tower): **+0.354 (L=4), +0.529 (L=5), +0.464 (L=6)** — all
above the 0.3 bar, with L=4 (the value that was 0.042 on 9 small primes) rising more than
8×. Restricted to golden-only primes: +0.317, +0.524, +0.448 — same conclusion.

**Per the amendment, as written, with no adjustment: the L=4 flattening reported in W2 (H-252
scale, ledger 2026-09-02mm) was a small-p artifact of the 9-prime, p≤677 subtower, and is
recorded as such.** Tom's question ("how do you know it doesn't revert") is answered
directly and quantitatively: it reverts, once the golden tower is extended past ~700 without
cherry-picking degenerate primes out — the correlation does not stay flat, it climbs back
toward (and beyond, at L=5/6) raw Q_J's own p-trend as p grows. This closes the "why are you
rejecting it" question too, in the other direction from what the erratum hoped: the
combination WAS tried (this drive, properly, with no exclusion), and it does not fix the
p-trend at any point on the one-parameter (β) family tested; it only ever trades one defect
for a worse version of the other.

## What would make a surviving form a theorem (item 4, moot but answered)

No form here survives the falsifier, so this is reported for completeness, not as a live
candidate. None of F1–F4 (nor pure Candidate C) is manifestly nonnegative as a sum of squares
with nonnegative weights: `Q_J` is signed by construction (it is `Q_E` with a sign flip on
the negative-eigenvalue sector, and that sign flip is exactly what makes it interesting/
useful — a positivity proof would have to control the SIGNED part, not route around it via
`G`, which is itself signed-sector content applied with a positive weight, i.e. still resting
on the same non-manifestly-positive machinery). F1's 44/44 empirical positivity on this tower
is a numerical fact, not a proof — `Q_E`'s manifest positivity (it IS a sum of squares) at
weight 3/4 empirically swamps `Q_J`'s negative excursions on the primes tested, but nothing
here bounds how negative `Q_J` could get at an untested prime.

**Classification against H-266 (theorem, Serre 1997 equidistribution + Hecke recursion,
`proof.md` 25835–25980):** `G` is built ENTIRELY from the level-p Hecke/Brandt spectral data —
a projector onto an eigenspace of `S2` (itself `Hecke(2)`, symmetrized) traced against `Z²`
(built from `Hecke(m)`, m ≤ e^{L/2}). It carries no archimedean input and no pole term by
construction. So `G`, and every `F1`–`F4` (linear combinations of `Q_J`, `Q_E`, `G`, all three
purely Hecke-spectral), sit **INSIDE** the class H-266 constrains, not outside it. By H-266,
their `p → ∞` tower limits therefore have no pole term and no archimedean term, and so
**cannot equal `W`'s tower limit either** — this is consistent with, and arguably explains,
what was measured here: the finite-tower values are trending toward SOME nonzero limit that
is not `W` (H-266 measured `Q_J^∞(L=4)=0.55`, `Q_E^∞(L=4)=3.98` against `W(L=4)=0.168`), so the
residual `Q−W` trends toward `(Q^∞ − W) ≠ 0` as `p` grows — a positive correlation with `p` is
exactly what that predicts, and is exactly what is observed for every form here, not just the
ones already known (`Q_J`, `Q_E`) but the new ones built from `G` too. The one candidate named
in W2/H-266 as structurally OUTSIDE this ceiling — the E₈ 240-root/dim-0-scalar sector as an
object genuinely external to the level-p Brandt module — remains untried; this drive adds one
more theorem-shaped reason (rather than just an empirical one) why nothing built purely from
`Q_J`/`Q_E`/golden-eigenspace projectors, at any coefficients, can close the gap.

## Tiers

- **The basis-freeness fix (projector trace replacing per-mode `Σz_i²`): Theorem-grade** —
  exact linear algebra (`J = Σ sgn(λ)Πλ`, Frobenius-norm invariance under orthogonal
  rotation of an eigenspace's basis), verified computationally (`comm_resid` ≤ 8.9e-16
  everywhere, exact reproduction of W2's 9-clean-prime numbers).
- **The extended-tower measurements (corr, nonneg counts, mean|resid|/W for all forms, all
  44 primes, 3 L): Computation-grade** — Sage-verified, receipts saved, single run,
  reproducible.
- **"The L=4 flattening was a small-p artifact": Computation-grade**, per the pre-registered
  falsifier fired as written, no adjustment.
- **"B and C are the same axis, not complementary defects": Identification-grade** — a
  defensible structural reading of the F1–F4/pure-C data (all six β,γ points tested move
  positivity and p-trend in the same direction along the one free parameter that matters,
  the Q_E weight), not a proven statement about the general (β,γ) plane.
- **H-266 classification of G/F1–F4 as inside the no-pole/no-arch class: Theorem-grade**
  (H-266 itself is theorem-grade; G's construction from purely Hecke-spectral data is
  immediate from its definition) applied to a **Computation-grade** empirical observation
  (the measured positive p-trend) — the connection between the two is Identification-grade,
  offered as a plausible unifying reading, not a new theorem.
- **Candidate (i) of the mandate (E₈ 240-root/dim-0-scalar sector, structurally outside
  H-266's ceiling): NOT attempted**, as in W2 — still the one candidate with a structural
  chance, named again here, not built.
