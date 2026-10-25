# gram_dual: Gram candidate with the dual Hecke orbit at frequency log(m/N₀) (2026-10-24)

Test of the corrected Gram candidate v_g = Σ_{n<N} A_g(log n) n^{−1/2} B(n)P + σ Σ_{m≥N₀} A_g(log(m/N₀)) (m/N₀)^{−1/2} B(m)WP
against the pole-free window forms Q_η, Q_Z₀ at p = 5003, 20021. Results: `RESULTS.md`; every variant: `tables.md`.
Cached data only (no Brandt module built, no zeros computed); the Gram entries beyond n < N come from
`../brandt_rows/rows_<p>.npz` through the Hecke relations, checked against `../pontryagin_index/pencil_level_<p>.npz`.

## Rerun

```
cd /Users/tomblackburn/Developer/new-physics && . research_tools/env.sh
cd openai-math/research/sage_2026-10-24/gram_dual
python3 gram_dual.py > gram_dual.log      # 31 s -> gram_dual.json
python3 gd_tables.py > tables.md          # < 1 s
python3 gram_dual_logderiv.py > gram_dual_logderiv.log   # 36 s, RESULTS section F
python3 gd_tables_logderiv.py > tables_logderiv.md
```

## Files
* `gram_dual.py`: W check, Hecke checks, all candidates (bil / lit; Eichler, Pen₂, Pen₃; dual variants and controls) -> `gram_dual.json`, `gram_dual.log`.
* `gd_tables.py`: `tables.md` (all rows) and `compact()` (the tables in `RESULTS.md`).
* `gram_dual_logderiv.py`, `gd_tables_logderiv.py`: section F (log-derivative weights) -> `gram_dual_logderiv.json/.log`, `tables_logderiv.md`.
* Reads (read-only): `../pontryagin_index/{pontryagin_windows.py, pencil_compare.py, pencil_level_<p>.npz}`, `../joint_weil/joint_weil.py`,
  `../brandt_rows/{rows_<p>.npz, data_<p>.json}`.
