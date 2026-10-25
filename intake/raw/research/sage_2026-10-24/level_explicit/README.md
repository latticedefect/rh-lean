# level_explicit: the η level's own explicit formula (2026-10-24 night)

Reads only cached data: `../brandt_rows/rows_<p>.npz` (S, D), `../forward_zeros/zeros_<p>.json` (η and trivial-row zeros,
0 < Im ≤ 40.3, grid box [−0.993, 2.987]), `../joint_weil/lfun_zeros.json` (zeros of L(η)), and `fz_common.QR` (the split
Mellin evaluation of Λ_S). No Brandt module, no zero search in the strip, nothing outside this folder written.
Results: `RESULTS.md`.

## Rerun
```
cd /Users/tomblackburn/Developer/new-physics && . research_tools/env.sh
cd openai-math/research/sage_2026-10-24/level_explicit
for p in 5003 20021 50021; do OPENBLAS_NUM_THREADS=3 python3 le_dual.py $p 640 120 > dual_$p.log 2>&1; done   # B: 25 s / 90 s / ~10 min
for p in 5003 20021 50021; do OPENBLAS_NUM_THREADS=4 python3 le_gauss.py $p > gauss_$p.log 2>&1; done        # A, C: 2-4 s each
```
`le_scan.py p XMAX T` was the first quick scan (Dirichlet series from Re w = 3, truncation 17 % there: superseded).
`le_dual.py ... qr` adds the region Re w ∈ [2.95, 5] by QR; that evaluation is **not accurate** for Re s < −1
(A-independence fails at O(1)); the run kept for the record is `dual_5003_with_unreliable_qr_region.*`; do not use it.

## Files
* `le_common.py`: von Mangoldt coefficients of a Dirichlet series (recursion), a_η from η(6z)η(18z), zero lists.
* `le_dual.py` → `dual_<p>.json/log`: N₀, the first D(n)/D(N₀) and c̃_D, Σ|R|, zeros of P_D with Re w ≥ 5, Im ≤ 120.
* `le_gauss.py` → `gauss_<p>.json/log`: part A (counts, C_eff) and part C (Gaussian explicit formula, centres ½ and 1).
