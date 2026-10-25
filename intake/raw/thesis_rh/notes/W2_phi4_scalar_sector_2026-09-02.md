# W2 — the φ⁴ dim-0 scalar sector in the Born–Krein witness (2026-09-02)

## Corpus swept (rebuild rule)

- `sage/252_born_krein_at_167.sage` (read whole) — the Q_J/Q_E machinery at 167, golden-pair
  mode table.
- `sage/253_phi4_field_bridge.sage` (read whole) — BTV anomaly system, nullspace ray, CPT
  mirror on the golden pair.
- `sage/254_golden_tower_witness.sage` (read whole) — the golden-prime tower loop, Q_J/Q_E/W
  per (p, L).
- `proof.md` 24526–25028 (H-252/253/254/255/256 whole) and 25835–25980 (H-266 whole): H-266 is
  a THEOREM (Serre 1997 equidistribution + Hecke recursion) that the tower limit of *any*
  polynomial-in-Hecke-eigenvalue functional (Q_E, Q_J, or any fixed linear combination) is a
  Plancherel functional with **no pole term and no archimedean term** — it cannot equal
  W_x(g) for windows supported inside (−log 2, log 2), where such functionals vanish
  identically. This bounds what an additive "scalar sector" built purely from the 15-node
  Brandt/Hecke module can do.
- `lean_rh_final/RiemannHypothesis/BrandtTowerWitness.lean` lines 100–239 (Q5, `BrandtLevel`,
  the domain-reduction addendum's own admission that the signed cuspidal sum is "generically
  indefinite; no algebraic dominance argument closes it") and `FiniteBornPositivity.lean`
  lines 1–210 (`bornWitness` — the OTHER live route, a Satake-angle sum of squares that
  SIDESTEPS the signed object entirely rather than repairing it).
- `../04_substrate/sage/45_turok_krein_anomaly_tests.sage` (BTV content/anomaly numbers,
  cross-checked against 253's `anomalies()` — same coefficients 62, 11/2, −28 / 12, 3, −8).
- `../notes/turok_send/writeup.md` lines 175–210 (κ = sgn(S), the (8,7) Pontryagin space, the
  golden pair as the L-function root-number −1 sector), 320–392 (BTV's (12,48,36,0) fixed
  point on our graph; 36 = the total CPT asymmetry Σ(N₊−N₋) = 11+5+13+7 over four LEVELS, not
  a single-p quantity; the Atkin–Lehner W is a DIFFERENT operator from κ, golden pair = W=−1
  at 167), 541–546 (Turok's own question: is (κ,W) the structure needed, "if not, what's
  missing").
- Sage API check (this session): `BrandtModule(167).atkin_lehner_operator` EXISTS on the
  abstract Hecke-module interface but calling it raises
  `AttributeError: ... no attribute '_compute_atkin_lehner_matrix'` — NOT IMPLEMENTED for
  `BrandtModule` in this Sage build. Exhaustive: `dir(BrandtModule(167))` grepped for
  'atkin','lehner','involution' — only the one (unimplemented) method found. Candidate (iii)
  read literally as "use Sage's own Atkin–Lehner operator" is therefore closed off — the
  corpus does not supply it; building it from scratch (ideal-class main involution) is a
  multi-day project, out of scope for a ≤10 min instrument. Candidate (iii) is instead read as
  Turok's own operational content: the golden pair is the CPT/root-number-odd sector — tested
  via the golden pair's OWN Krein sign, not a rebuilt Atkin–Lehner matrix.

## Derivation

`Q_J` (Ward-cancelled) is PURELY a functional of the cuspidal Hecke spectrum at prime powers
`m ≤ √x` — the Ward step removes the photon (Eisenstein) term exactly (`ward_cancel_gate` ~
1e-14 in 252/254), so there is no residual pole content in `Q_J` at all, and (by H-266,
theorem) no archimedean content either. `W_x(g) = 2M₀(g)² + (1/π)∫ĝ²k dτ − 2Σ_{n≤x}Λ(n)n^{−1/2}
A_g(log n)`, i.e. pole + archimedean − comb. So the "missing φ⁴ scalar" is diagnosed, in this
witness's own coordinates, as a missing ARCHIMEDEAN-TYPE (level/site-independent, "dim-0")
contribution to the trace — matching the physical reading (dim-0 scalars: n_s0 = 36 = n_c·Z_A,
BTV's unique anomaly canceller, H-253).

Three candidate constructions, each with a coefficient FIXED from the field content
(n_A, n_F, n_s1, n_s0) = (12, 48, 0, 36) BEFORE any run — no post-hoc fitting:

**Candidate A — literal archimedean-scalar addition.**
`Q_A(p,L) := Q_J(p,L) + κ_A · arch(L)`, `κ_A = n_s0/(n_A+n_F+n_s0) = 36/96 = 3/8`,
`arch(L) = (1/π)∫₀^∞ ĝ(τ)²k(τ)dτ` (the p-independent digamma-kernel integral already computed
in every one of 252/253/254's `win[L]` blocks — the archimedean term of W itself). This is the
most literal reading of "the archimedean place supplies the missing dim-0 scalar."

**Candidate B — field-weighted boson/fermion mix (mandate's candidate ii).**
`Q_B(p,L) := Q_J(p,L) + κ_B · Q_E(p,L)`, `κ_B = n_s0/n_F = 36/48 = 3/4` — read Q_E (the
sum-of-squares "boson" sector, all cuspidal modes counted with + sign regardless of Krein
sign) as carrying, per unit, the same weight as a fermion; the scalar sector supplies `n_s0`
of the `n_F` fermionic "slots"' worth of unsigned (boson-like) content back into the signed
trace.

**Candidate C — CPT-symmetrized golden sector (mandate's candidate iii, operational reading).**
`Q_C(p,L) := Q_J(p,L) + 2·Σ_{golden modes i, sgn(λᵢ)<0} z_i²(p,L)` — the golden pair (the
unique orbit-a modes with `a_f(2) = ±φ^{±1}`, identified by Turok as the tower's root-number
−1 / Atkin–Lehner W=−1 sector, i.e. genuinely CPT-odd, not merely "most negative") is
re-signed to `+1` wherever its Krein sign is currently `−1`, on the reading that the missing
scalar sector's home is exactly this distinguished pair, not a generic reweighting of all 14
cuspidal modes.

## Predictions (registered before running `sage/278_phi4_scalar_sector_witness.sage`)

Derived by hand from the ALREADY-COMPUTED 252 receipt (`sage/_out/252_born_krein_at_167.json`)
and a short diagnostic (`win[L]` block only, no BrandtModule call) giving
`arch(4) = −18.7071`, `arch(6) = −46.2408` (both NEGATIVE — noted before the main run, this
already falsifies Candidate A's sign):

| p=167 | Q_J (raw) | Q_A | Q_B | Q_C | W |
|---|---|---|---|---|---|
| L=4 | −0.178 | −7.19 | +2.26 | **+0.49** | 0.168 |
| L=6 | −9.04 | −26.4 | −0.60 | −3.38 | 0.540 |

- **P-W2a** (nonneg at 167, both L): candidate A fails at both L (predicted, `arch<0` makes it
  worse, not better — a clean sign obstruction). Candidates B, C: NEITHER is predicted to reach
  `Q_full ≥ 0` at BOTH L simultaneously. Candidate C is predicted to pass at L=4 only
  (`+0.49 ≥ 0`); candidate B is predicted to remain negative at L=6 (`−0.60`) but far less
  negative than raw Q_J (`−9.04`).
- **P-W2b** (|Q_full − W| at 167): candidate A predicted WORSE than raw at both L (gap grows
  from 0.35→7.36 at L=4, 9.58→26.9 at L=6). Candidate C predicted slightly BETTER than raw at
  L=4 (gap 0.35→0.32) but WORSE at L=6 (9.58→3.92 — better in absolute terms than raw but still
  large). Candidate B predicted WORSE at L=4 (gap 0.35→2.10) but substantially BETTER at L=6
  (gap 9.58→1.14).
- **P-W2c** (golden tower, p-trend of the residual): predicted that candidates B and C REDUCE
  the spread (std or |max−min|) of `Q_full − W` across the golden tower relative to raw
  `Q_J − W`, but do NOT eliminate the p-trend (correlation of residual with p keeps the same
  sign as raw Q_J's) — because neither correction is constructed to cancel the trend, only to
  add a p-dependent but not trend-matched term. Falsifier: a candidate whose residual has near-
  zero correlation with p (|corr| < 0.2) over the 13-prime tower — a genuine surprise if it
  occurs, to be read plainly, not explained away.

No candidate is predicted to satisfy the mandate's clean target (Q_full ≥ 0 at every tested
cell, tracking W) — registered as an anticipated NEGATIVE-to-MIXED result, per "no prebaked
conclusions," to be read from the actual receipt once the instrument runs.

## RUN (receipt `sage/_out/278_phi4_scalar_sector_witness.json`, stdout
`sage/_out/278_phi4_scalar_sector_witness.stdout.txt`; ETA ~3-6 min stated, actual ~4 min
single process)

Code fidelity: `Q_J` from this script matches `254`'s own receipt EXACTLY on all 26 cells
(max |ΔQ_J| = 0.0) — same machinery, verified, not a reinvention.

**167 (hand-predicted vs measured — exact match, as expected, same formulas/data):**
Q_A(167,L4)=−7.19, Q_A(167,L6)=−26.38; Q_B(167,L4)=+2.26, Q_B(167,L6)=−0.60;
Q_C(167,L4)=+0.49, Q_C(167,L6)=−3.38 — all as predicted by hand.

**Corpus find during this drive** (Ch4 `04_substrate/sage/45_turok_krein_anomaly_tests.sage`
§6, lines 236–280, read after the run was launched): the REAL Atkin–Lehner involution on the
Brandt module is `U_p := BrandtModule(p).hecke_matrix(p)` (the level Hecke operator itself,
Turok's own remark "at the level prime itself T_p is the Atkin–Lehner involution") — NOT the
unimplemented `atkin_lehner_operator` method. At 167: `U_167² = I`, `(N₊,N₋) = (13,2)`, and the
golden T²+T−1 eigenspace is entirely `U₁₆₇ = −1` (both golden modes, uniformly — a STRONGER
statement than "one of the two golden modes has Krein-sign −1"). Since at 167 the Krein sign
happens to split the golden pair exactly (−φ: sign −1, 1/φ: sign +1), Candidate C's construction
(flip whichever golden mode has Krein-sign −1) is numerically IDENTICAL, at 167, to "un-sign the
whole golden pair" (both physics readings agree there). Whether `U_p`'s golden eigenspace stays
uniformly −1 across the rest of the golden tower was NOT tested this session (§6 only ran at
167) — an honest gap, not claimed.

**A DATA-QUALITY FINDING, load-bearing for reading Candidate C:** at 4 of the 13 golden primes
(191, 251, 1061, 1319) the golden T_2-eigenspace has MULTIPLICITY > 1 (3 or 6 modes matching the
`|λ|≈φ or 1/φ` tolerance 0.01, not 2) — genuine near-degenerate eigenvalues of S₂ (e.g. at 251,
two S₂ eigenvalues agree to 13 decimal digits: −1.6180339887498960 / …40). This breaks the
`np.linalg.eigh` eigenvector-basis uniqueness the whole `Ztilde` diagonal-decomposition step
relies on: `offdiag_max` jumps from ~1e-13/1e-15 (the other 9 primes) to 0.60 (251,L4), 0.41
(251,L6), 1.52 (1319,L4), 3.92 (1319,L6), and `ward_gate` (should be ~1e-14) blows up to 0.032,
0.0071, 0.0134, 0.256 at those same cells. Per-mode `z_f` decompositions (hence Candidate C) are
UNRELIABLE at these 4 primes; `Q_J`/`Q_E`/`Q_A`/`Q_B` (trace-based, basis-independent) are
unaffected. Two statistics are reported below: FULL (all 13 primes) and CLEAN (the 9 primes with
`ngold=2`, `ward_gate<1e-10`: 23,67,107,167,199,383,461,499,677).

### Table (clean 9-prime golden subtower, both L)

| | L=4 mean(Q−W) | L=4 std | L=4 corr(p,resid) | L=4 n_nonneg/9 | L=6 mean(Q−W) | L=6 std | L=6 corr(p,resid) | L=6 n_nonneg/9 |
|---|---|---|---|---|---|---|---|---|
| raw Q_J | −0.728 | 0.855 | 0.562 | 1 | −2.503 | 3.779 | 0.580 | 3 |
| Cand A | −7.743 | 0.855 | 0.562 | 0 | −19.843 | 3.779 | 0.580 | 0 |
| Cand B | +1.612 | 1.179 | 0.789 | 8 | +4.873 | 5.070 | 0.838 | 7 |
| Cand C | **+0.078** | 0.846 | **0.042** | 5 | −1.369 | 3.079 | 0.454 | 4 |

(Full 13-prime tower, including the 4 degenerate cells: raw corr=0.647/0.554, Cand C
corr=0.230/0.389 — same DIRECTION of improvement, smaller magnitude once the corrupted cells
are mixed in.)

### Verdicts

- **P-W2a (nonneg at 167, both L): FAILS for all three candidates**, exactly as predicted.
  Candidate C reaches `Q_full(167,L4) = +0.49 ≥ 0` (passes at L=4 only); none reaches nonneg at
  L=6. Across the clean 9-prime tower Candidate C is nonneg at 5/9 (L4) and 4/9 (L6) cells —
  better than raw (1/9, 3/9) but not uniform.
- **P-W2b (|Q_full−W| at 167): as predicted.** Candidate A strictly worse both L (confirmed).
  Candidate C slightly better at L4 (0.32 vs 0.35 raw), worse at L6 (3.92 vs 9.58 raw, though
  still a large reduction in absolute magnitude). Candidate B worse at L4 (2.10 vs 0.35), better
  in raw-gap terms at L6 (1.14 vs 9.58) but this is because it OVERSHOOTS past W, not because it
  approaches it.
- **P-W2c (golden-tower p-trend): MIXED, with one genuine surprise.** The registered falsifier
  (|corr(p,residual)| < 0.2) does NOT fire on the raw 13-prime tower for Candidate C (0.230,
  just above threshold) but DOES fire cleanly on the 9 primes with a well-defined eigenbasis,
  **at L=4 only**: corr = 0.042, essentially flat, against raw Q_J's 0.562 — a genuine ~13×
  reduction in the residual's p-trend, with the mean residual landing at +0.078, close to zero.
  At L=6 the same candidate's correlation (0.454) is reduced from raw (0.580) but not flattened.
  Candidate B's trend is WORSE than raw at both L (0.789/0.838 vs 0.562/0.580) — it does not
  cancel the p-dependence, it amplifies it (a genuine overshoot that grows with dimension/p, not
  a converging correction). Read plainly, per the registered falsifier clause: Candidate C's
  L=4 flatness is real, unpredicted in its exact size, and not explained by anything derived
  here — it is reported as a fact, not promoted to a mechanism.

### Obstructions (formula + number)

1. **Theorem-grade ceiling (H-266, not this drive's own result, but it bounds every candidate
   tested here):** any functional built as a polynomial in Hecke eigenvalues `a_f(m)`,
   `m ≤ √x`, over the level-`p` Brandt module — which is what `Q_J`, `Q_E`, and every fixed
   affine combination of them (Candidates A, B, C all included) are — has, by Serre 1997
   equidistribution + the Hecke recursion, a `p → ∞` limit that is a Plancherel functional with
   NO pole term and NO archimedean term (measured: `Q_E^∞(L=4)=3.98`, `Q_J^∞(L=4)=0.55` against
   `W(L=4)=0.168`; `Q_E^∞(L=6)=14.61`, `Q_J^∞(L=6)=1.94` against `W(L=6)=0.540` — ledger
   2026-09-02j). Since `W_x(g)` is nonzero on windows supported inside `(−log 2, log 2)` where
   every such functional vanishes identically, NO scalar-sector addition built purely from this
   15-node module's Hecke data — regardless of the coefficient chosen — can make the tower limit
   equal `W`. This is the reason the mandate's candidate (i) (E₈-root/240-mode content) was
   flagged in the corpus itself as living OUTSIDE the 15-node module: it is the only one of the
   three named candidates with a chance of side-stepping this ceiling, and it was not
   attempted here (see below).
2. **Sign obstruction, this drive (Candidate A, computation-grade, exact number):** the
   archimedean digamma-kernel integral that is missing from `Q_J` — `arch(L) =
   (1/π)∫₀^∞ ĝ(τ)²·k(τ)dτ`, the SAME quantity inside `W`'s own `P = 2M₀²+arch` — is **negative**:
   `arch(4) = −18.7071`, `arch(6) = −46.2408` (computed from the identical `win[L]` block in
   252/253/254/278). The correction needed at 167 is positive (`W−Q_J = +0.346` at L=4,
   `+9.58` at L=6). Any positive-coefficient reading of "the archimedean place supplies the
   missing dim-0 scalar" therefore moves AWAY from `W`, confirmed on all 13 golden-tower primes,
   both `L` (0/13 nonneg at both `L` for Candidate A, mean residual 6–10× worse than raw).

## What is left, tier-marked

- **Candidate C (golden-pair CPT re-sign): Computation-grade** on the finite data (9 clean
  golden-tower primes, `L∈{4,6}`) — a real, falsifiable, verified numerical fact: re-signing the
  Atkin–Lehner/root-number-odd golden pair to `+` removes most of the `p`-trend in the residual
  at `L=4` (not `L=6`) and roughly halves it at 167 itself only at L=4. It is NOT a proof of
  nonnegativity (still a signed sum over the other 12 cuspidal modes, no sum-of-squares
  structure) and does NOT touch the L=6 case or the tower-limit ceiling above. Promoting it
  requires: (a) confirming `U_p`'s golden eigenspace stays uniformly `W=−1` across the rest of
  the tower (only checked at 167 in the corpus), (b) an actual derivation (not a labeled
  re-sign) of why the CPT-odd pair should be UNSIGNED rather than signed in a positivity-correct
  witness, (c) resolving why L=4 and L=6 behave so differently.
- **Candidate B (field-weighted E/J mix): rejected as a witness fix** — it buys near-uniform
  nonnegativity (8/9, 7/9 clean cells) at the cost of a WORSE, growing `p`-trend (correlation
  0.79/0.84, up from raw's 0.56/0.58) — it does not converge to `W`, it overshoots increasingly.
  Identification-grade at best on the `κ_B = n_s0/n_F` coefficient itself (no first-principles
  derivation connects the BTV anomaly ratio to this specific linear weight on `Q_E`).
- **Candidate A (archimedean-scalar addition): retracted** — falsified by sign, both `L`, all
  13 tower primes.
- **Candidate (i) of the mandate (intra-node E₈/240-root bosonic sector): NOT attempted.** It is
  the one candidate genuinely outside the Hecke-only functional class H-266 constrains, hence
  the one with a structural chance of closing the archimedean gap — but building a Brandt-module
  ↔ E₈-root-system bridge object is a multi-day construction, out of scope for a ≤10 min
  instrument. Named here as the next brick, not attempted or faked.

