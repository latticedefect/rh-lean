# icosian_167 -- 2026-10-30

## Proposal
- QUESTION: LIVE_PROOF §7.2 bit 11, first step (Tom, 2026-10-29, "plan and register bit 11's first step ... Launch at the reset"): build the level-(167) Eichler order O = 𝕀 ∩ π𝕀π⁻¹ in (−1,−1)_{ℚ(√5)} (𝕀 the icosian ring, nrd π = 167), enumerate its right ideal classes by 2-neighbours (mass check, ≥ 465 classes), compute Brandt matrices B(𝔭) at (2), (3) and the split primes of norm 11, 19, 29, 31, and test P1 (photon = ζ_{ℚ(√5)}(s)ζ_{ℚ(√5)}(s−1): eigenvalue N𝔭+1), P2 (cusp eigenvalues −a − 3 at (2), receipt 136), P3 (Ramanujan |λ| ≤ 2√N𝔭), P4 (Jacquet–Langlands: LMFDB or internal consistency).
- HYPOTHESIS: registered in proposal.md (2026-10-29, commit 7a1f608) before any computation; P1–P4 with POS/NEG thresholds as written there.
- REFUTES: P1 a row sum ≠ N𝔭+1; P2 y² + 5y + 5 absent from the cusp charpoly of B((2)); P3 a cusp |λ| > 2√N𝔭 (a construction error); P4 non-commuting B(𝔭) or inconsistent cusp charpolys.
- NODES: none (no Lean statement is analysed).

Files: proposal.md (+ dated Run notes), RESULTS.md (VERDICT line first), data/ (below).

## Environment
`sage -python` (Sage 10.9: QuaternionAlgebra over QuadraticField(5) for the structure constants, integer HNF (FLINT), PARI
`qfminim` for short vectors, ModularSymbols over ℚ for the base-change predictions, RealIntervalField for root isolation).
macOS, 15 cores. Scripts `compute/sage/icosian_167/`:
- `ic_core.py` — icosians (copied from `main:compute/sage/icosian_e8/icosian_e8.sage`), 8-coordinate ℚ-model of B, lattices,
  colon lattices (J:I)_l, exact equivalence test, left-order unit count, class invariant, 𝔭-neighbours via a rank-one
  idempotent e ≡ e² mod 𝔭O (the N𝔭+1 simple right submodules v·O of I/𝔭I, v ∈ (I/𝔭I)·e).
- `ic_build.py` — step 1 (𝕀, π, O, index, discriminant). `ic_classes.py` — step 2 (`classes`) and step 3 (`brandt`).
- `run_brandt.sh` — the nine extra primes in parallel. `ic_analyse.py` — checks and P1, P3, P4 (and P2's multiplicity).
- `ic_golden.py` — P2 follow-up: B(𝔭) on ker(B(2)² + 5B(2) + 5) against 167a. `probe_t1.py` — the pre-run probe (timing
  and the choice of the invariant bound T = 40 on O's five neighbours); not part of the pipeline.

## Commands (from the repository root)
    D=compute/receipts/2026-10-30_icosian_167/data
    sage -python compute/sage/icosian_167/ic_build.py $D                         # build.json
    sage -python compute/sage/icosian_167/ic_classes.py classes $D > $D/classes.log   # classes.json, classes_summary.json, B_2.json
    sh compute/sage/icosian_167/run_brandt.sh $D                                 # B_{3,11a,11b,19a,19b,29a,29b,31a,31b}.json + .log
    sage -python compute/sage/icosian_167/ic_analyse.py $D > $D/analysis.log      # analysis.json
    sage -python compute/sage/icosian_167/ic_golden.py $D > $D/golden.log         # golden.json

Wall clock: 21:55 – 22:32 EDT (cap 2 h). Build 4 s; classes 19 s; nine Brandt matrices 2 min 11 s (parallel; 50–127 s each);
analysis 8 min 53 s (charpolys and factorisations of ten 466×466 matrices, interval root isolation, modular symbols at
167 and 835); golden 4 s. Nothing shrunk: all registered primes were computed, and both primes above each split norm.

## Data (`data/`, 2.0 MB in all; no file over 1 MB)
- `build.json` — bases of 𝕀 and O (rows, 8 coordinates (a_t, b_t), q_t = a_t + b_tφ over e = 1, i, j, k), π, the 24 π
  candidates, index, discriminants.
- `classes.json` (805 kB) — the 466 class representatives (integer basis × den, ν = nrd generator as (x, y) = x + yφ, all
  powers of 2), Eichler weights e, invariants. `classes_summary.json` — h, weights, mass vs formula, bucket sizes, timing.
- `B_<P>.json` — Brandt matrices as sparse rows ([j, B_ij]), with π_𝔭 = x + yφ and N𝔭: B_2 (24 kB), B_3, B_11a/b, B_19a/b,
  B_29a/b, B_31a/b (≤ 141 kB each). Convention: B_ij = number of 𝔭-neighbours of I_i in class j (row sums N𝔭+1).
- `analysis.json` (333 kB) — per prime: checks, cusp charpoly factorisation over ℚ, Ramanujan, base-change divisibility;
  the sorted B(2) cusp eigenvalues. `golden.json` — P2 eigenspace test and the B(2) spectrum summary. `*.log` — run logs.

## Commits on exp/icosian-167 (in order)
7a1f608 proposal · 1bc2236 step 1 · e9b5a93 step 2 · 5c34456 step 3 · 27509f8 step 4 · then RESULTS / RUN / Run notes, INDEX.
