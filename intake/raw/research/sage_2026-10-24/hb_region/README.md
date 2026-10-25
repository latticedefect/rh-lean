# hb_region: the domination region of the η row's Fricke pair (2026-10-24 night)

Follow-up to `../forward_zeros/` (LIVE_PROOF.md §7.5 "Step 2 measured", §7.9 "THE OPEN INPUT"). Measures
r(s) = ‖Λ_D(s)‖/‖Λ_S(s)‖ for the η row (D = −108) at p = 5003, 20021, 50021, the abscissa σ_HB(p; T) right of which
r < 1, the r = 1 contour and its relation to the zeros of Λ_S, the trend in p inside the front, and the trivial row
(photon removed) as a control. Results: `RESULTS.md`; tables: `tables.md`.

Inputs (read only): `../brandt_rows/rows_<p>.npz` (regenerate per `../brandt_rows/README.md`), `../forward_zeros/fz_common.py`
(imported, not copied), `../forward_zeros/zeros_<p>.json` (zeros of Λ_S; regenerate per `../forward_zeros/README.md`).
Nothing outside this folder is written.

## Rerun

```
cd /Users/tomblackburn/Developer/new-physics && . research_tools/env.sh
cd openai-math/research/sage_2026-10-24/hb_region
for p in 5003 20021 50021; do
  OPENBLAS_NUM_THREADS=1 sage hb_grid.sage $p 12 > hbgrid_$p.log 2>&1      # Λ_S, Λ_D grids + gates   (15 / 28 / 44 s)
done
sage hb_leta.sage 12 > leta.log 2>&1                                     # L(η) on the front grid    (5 s)
OPENBLAS_NUM_THREADS=1 sage -python hb_analyze.py 12 > hb.log 2>&1       # everything else           (15 s)
sage -python hb_tables.py > tables.md                                    # tables
echo 'L=lfundiv(lfuncreate(x^3-2),lfuncreate(1)); print(lfun(L,1+0.001*I,1)/lfun(L,1+0.001*I))' | gp -q   # L'/L(η, 1+0.001i), RESULTS §1
rm -f *.sage.py
```

## Files
* `hb_grid.sage`: Λ_S (row as stored, split radius A = 1) on σ ∈ [−1, 3] step 0.01 and Λ_D (row with S ↔ D swapped,
  A = 1.3: an independent quadrature) on σ ∈ [0.5, 3] step 0.01, t = 0.05k, k = 1..800, by `fz_common.QR` (the
  rotated split Mellin integral, bands of height 5, α = π/2 − min(π/2, 8/t_top)); Λ_S and Λ_S' on σ = 1, t = 0.001k
  (k ≤ 40000). Gates: Λ_S(s) = Λ_D(2 − s) on the whole overlap (via conjugation, real coefficients) and at 8 points
  without conjugation against `fz_common.lam_mp` (mpmath, real-A incomplete-Γ split) on the swapped row; α-independence
  on the band-boundary rows. Output `hbgrid_<p>.npz` (18 MB each, git-ignored), `hbgrid_<p>.json`, `hbgrid_<p>.log`.
* `hb_leta.sage`: L(η, s) = ζ_{ℚ(∛2)}/ζ (PARI `lfundiv`, as `fz_front.sage`) on σ ∈ [0.50, 1.20] step 0.01 × the same t;
  `leta_grid.npz` (0.9 MB), `leta.log`.
* `hb_analyze.py`: per level and row: front mask, per-σ maxima/minima of r (all t ≤ 40, inside / above the front,
  t ≤ 10, 20), σ_HB(p; T) on the grid, the line criterion Re(Λ_S'/Λ_S)(1 + it) and a direct evaluation at σ = 1 ± 10⁻³,
  the r = 1 contour (sign changes of log r), r near the zeros of Λ_S and of Λ_D, the shifted pairs R_c, the trend of
  r(σ₀ + it) in p with the front model. Output `hb.json`, `hb.log`.
* `hb_tables.py`: `tables.md` from `hb.json` (and the trivial-row control from `hbgrid_<p>.npz`).

## Parameters
* r threshold: "r < 1" means r < 1 − 10⁻⁹ (r is 1 to ≤ 1.6e−12 on Re s = 1 for η, so this does not decide anything).
* Front: |F_p − L(η)| < ε with F_p = Λ_S/(Γ(s)(√p/2π)^s)/6, ε = 1e−6 (main) and 1e−3; t_f(σ) = first failing grid t;
  "front height" = last in-front t at σ = ½ (3.10, 9.70 at 20021, 50021; empty at 5003 for 1e−6; 2.05, 8.85, 16.25 for 1e−3).
* Shifted pairs: R_c(s) = |Λ_S(2c − s̄)|/|Λ_S(s)| for c < Re s ≤ min(3, 2c + 1), c = 0.50..1.20 step 0.01.
