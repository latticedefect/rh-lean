# parity_gap — 2026-11-01

## Proposal
- QUESTION: Tom ("attack it"): on the windows [−a, a], a = ½ log x, x = 1.05 … 10, is the ground state of ζ's Weil form even and simple with the parities interlacing (even₀ < odd₀ < even₁ < odd₁), and is the pole-free part A₀'s ground state even, simple and one-signed (Perron–Frobenius)?
- HYPOTHESIS: registered in `proposal.md` (commit 0935a954, 08:30 EST) before any high-precision run; an exploratory double-precision run done before the proposal is disclosed there and kept as `data/exploratory_double.{py,json}`.
- NODES: (none) — no statement edited; context: the Weil-positivity / HSP door.

## Environment
`sage -python` (SageMath 10.9, mpmath 1.4.1, gmpy backend), Darwin 25.5.0 (MacBook Pro, 15 cores; 14 worker processes).
Script `compute/sage/parity_gap/parity_gap.py` (sha256 `3649cac0…cf13a`), unchanged between the runs below and this commit.

## Method (as registered; one stated deviation from the brief)
Archimedean term in w-space via `ψ(z) = −γ + ∫₀^∞ (e^{−t} − e^{−zt})/(1 − e^{−t}) dt` on the exact autocorrelation
polynomials (no t-tail; see the proposal). Gauss–Legendre N = 200 on [0, 2] in v = y/a; centred (s = v − 1) monomials.
The brief's t-space spherical-Bessel route was not used; the w-space form was checked against the exploratory t-space run
(`data/validation_lowprec.jsonl`, J = 10, 14, dps 30/40): agreement to relative 1e−7 … 5e−5 for x ≤ 3.5, which is the
exploratory run's own truncation level; at x = 4.5 the exploratory run is wrong in even₀ by 28 % (below double precision).

## Commands (from the repository root)
    sage -python compute/sage/parity_gap/parity_gap.py polys 14 <scratch>/cache14.json          # validation only
    sage -python compute/sage/parity_gap/parity_gap.py run <scratch>/cache14.json <scratch>/val.jsonl 10,14 30 80 1.05,1.5,2.01,2.99,3.5,4.5
    sage -python compute/sage/parity_gap/parity_gap.py run <scratch>/cache14.json <scratch>/val.jsonl 10,14 40 80 1.05,1.5,2.01,2.99,3.5,4.5
    sage -python compute/sage/parity_gap/parity_gap.py polys 40 <scratch>/cache40.json          # data/polys40.log, 38 s
    sage -python compute/sage/parity_gap/parity_gap.py run <scratch>/cache40.json compute/receipts/2026-11-01_parity_gap/data/parity_gap.jsonl 20,30,40 100,150 200
    sage -python compute/sage/parity_gap/parity_gap.py run <scratch>/cache40.json compute/receipts/2026-11-01_parity_gap/data/quadcheck_N300.jsonl 40 150 300 1.05,3,5,8,10
    sage -python compute/sage/parity_gap/parity_gap.py report compute/receipts/2026-11-01_parity_gap/data/parity_gap.jsonl compute/receipts/2026-11-01_parity_gap/data/tables.md

Before the main run, a probe at dps 100, J = 20/30/40, x = 3.5, 4.5, 6, 8, 10 (scratch only; same numbers as the main run).

## Files
- `data/parity_gap.jsonl` — 186 rows: 31 x × J ∈ {20, 30, 40} × dps ∈ {100, 150}; per row the first 4 eigenvalues of A and
  A₀ per sector (30 digits), 2⟨M|G⁻¹|M⟩, 2⟨S|G⁻¹|S⟩, sign tests of the even ground states of A₀ and A.
- `data/quadcheck_N300.jsonl` — N = 300 at J = 40, dps 150, 5 x: identical to N = 200 in all 30 stored digits.
- `data/tables.md` — the report stage's output (tables + the registered verdict rule's result).
- `data/exploratory_double.{py,json}` — the pre-proposal run, verbatim. `data/validation_lowprec.jsonl` — code check.
- Not in git (11.8 MB, regenerable by the `polys` stage in 38 s): `cache40.json` sha256
  `c57605fdfeb644c2ffdebe105505b30732d046f0cf12dd7c0d0bc74dfdf2793c`; `cache14.json` sha256 `defa6f66…f89075`.

Wall clock: proposal 08:30; main run 08:32:06 – 08:33:38 EST (92 s); quadrature check 08:34:21 – 08:34:31. Cap 2 h.
Nothing was shrunk. Log: `log.txt`.

## Addenda P4 / P5 (same day)
Registered: P4 in commit 6cb9223d (08:38), P5 in commit c7e75967 (08:40; its text says "~08:45", the commit time is 08:40).
Script changes after the main run, computation path for the main quantities untouched: a `basis` switch (edge2 |
legendre, carried in the cache file), the `extras` stage (`p4()`), and the `p4report` stage. The extras stage recomputes
the main eigenvalues; they equal `parity_gap.jsonl` / `parity_gap_legendre.jsonl` digit for digit in all 372 rows.
Script sha256 at the addendum runs `96b63812…2ded09`; at this commit `92efb83c…e232faa` (only `p4report` added after).

    sage -python compute/sage/parity_gap/parity_gap.py polys 40 <scratch>/cacheL40.json legendre                    # 32 s
    sage -python compute/sage/parity_gap/parity_gap.py extras <scratch>/cache40.json  compute/receipts/2026-11-01_parity_gap/data/p4_edge2.jsonl 20,30,40 100,150 200
    sage -python compute/sage/parity_gap/parity_gap.py run    <scratch>/cacheL40.json compute/receipts/2026-11-01_parity_gap/data/parity_gap_legendre.jsonl 20,30,40 100,150 200
    sage -python compute/sage/parity_gap/parity_gap.py extras <scratch>/cacheL40.json compute/receipts/2026-11-01_parity_gap/data/p4_legendre.jsonl 20,30,40 100,150 200
    sage -python compute/sage/parity_gap/parity_gap.py run    <scratch>/cacheL40.json compute/receipts/2026-11-01_parity_gap/data/quadcheck_legendre_N300.jsonl 40 150 300 1.05,3,5,8,10
    sage -python compute/sage/parity_gap/parity_gap.py report   .../data/parity_gap_legendre.jsonl .../data/tables_legendre.md
    sage -python compute/sage/parity_gap/parity_gap.py p4report .../data/p4_edge2.jsonl .../data/parity_gap.jsonl .../data/tables_p4_edge2.md
    sage -python compute/sage/parity_gap/parity_gap.py p4report .../data/p4_legendre.jsonl .../data/parity_gap_legendre.jsonl .../data/tables_p4_legendre.md

Wall clock 08:40:53 – 08:45:36 EST (all five, appended to `log.txt`). Before P5, the P4 code was smoke-tested at J = 10,
dps 40, x = 1.5, 4.5 (scratch, disclosed in the addendum). N = 300 equals N = 200 on the plain basis too (5 x, 30 digits).
Not in git: `cacheL40.json` (9.6 MB) sha256 `dc5cccce1fe8f8fcdc0bc731bfe682743d5f42d7bf5946ed490d0f509e232faa`.
