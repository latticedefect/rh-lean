# brandt_rows: the Brandt row-family probe test (2026-10-24)

The test of LIVE_PROOF.md §7.5 "What to do first", step 1: the row family P_{η'} (characters of Pic(O_6),
D = −108) at Brandt levels p ≡ 2 mod 3, the Fricke/AFE split per row, the Möbius-inverted row data and
the sieve ratios. Results and tables: `RESULTS.md`. Builds on the level scripts in
`../../side_sessions/local_5eddc4d7-5776-4215-a456-ec01877936b0/prolate_gate127/` (afe_test.sage,
tighten.sage), which are not modified.

## Rerun

```
cd /Users/tomblackburn/Developer/new-physics && . research_tools/env.sh
cd openai-math/research/sage_2026-10-24/brandt_rows
for p in 5003 20021 50021; do
  sage rows_data.sage $p 12          # Brandt module, CM cells, units, CM-pair theta series, check columns -> data_<p>.json
  sage rows_identities.sage $p       # steps 1-2: exact identities, photon/cusp split, Deligne ratios -> rows_<p>.npz
  sage rows_afe.sage $p 12           # step 3a: Fricke/AFE split per row (mpmath, dps 30)       -> afe_<p>.json
  sage -python rows_inverse.py $p    # steps 3b, 4, 5: inverse sums, row sums, sieve ratios     -> inverse_<p>.json
done
sage -python rows_post.py 5003 20021 50021     # off-window Deligne ratios, sieve-constant fits (post.log)
python3 rows_tables.py 5003 20021 50021 > tables.md   # the markdown tables used in RESULTS.md
```

Logs: `data_<p>.log`, `identities_<p>.log`, `afe_<p>.log`, `inverse_<p>.log`, `post.log`.
Wall times on the M5 Pro (12 workers): data 10 s / 35 s / 3.5 min; identities < 30 s; AFE 1 min / 5 min / 12 min;
inverse < 10 s; post < 1 min (p = 5003 / 20021 / 50021).

## Parameters
* N = p // 108 (window); NMAX = max(160 N + 200, N² + 50): 7560, 34275, 214419.
* Rows: χ_r(x_k) = ω^{rk} on the sorted CM cells x_0 < x_1 < x_2 (r = 0 trivial, 1 = η, 2 = η̄).
* Kernel K(y) = y^{5/6} e^{−(log y)²/4}/(2√π); T ∈ {0, 3, 6.5, 10}; x grid 30 log-spaced points on [2, N] (3b),
  12 points on [6, N] with A = √p/x (3a).
* Sieve: K ∈ {N/4, N/2, N}; 12 μ-vectors per row type (x ∈ {K/4, K/2, K} × 4 values of T), 64 random complex
  Gaussian unit vectors (seed 20261024).

## Files
* Caches (regenerable, large: `data_50021.json` 12 MB, `rows_50021.npz` 8.8 MB): `data_<p>.json`, `rows_<p>.npz`.
  The parent session may prefer not to commit them.
* `*.sage.py` files are Sage's preparse output and are deleted; Sage regenerates them on each run.
