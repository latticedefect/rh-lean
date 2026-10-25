# joint_weil: the joint Weil window form over the Brandt row family (2026-10-24)

Inputs: `../brandt_rows/rows_<p>.npz` (G[r,r,n], r = 0 trivial, 1 = η, 2 = η̄; windows N = 46, 185, 463);
thesis receipt 162 (`thesis_final/16_riemann_hypothesis/sage/_out/162_confluence_carrier_bench.json`) for the ζ gate.
All outputs stay in this folder. Results: `RESULTS.md`; full tables: `tables.md`.

```
cd /Users/tomblackburn/Developer/new-physics && . research_tools/env.sh
cd openai-math/research/sage_2026-10-24/joint_weil
for p in 5003 20021 50021; do sage lambda_rows.sage $p > lambda_$p.log; done   # step 1, exact (~5 s each)
sage lfun_zeros.sage 40 > lfun_zeros.log 2>&1        # step 2 inputs: newform / FE checks, zeros to height 40 (~2 min; prec 192 bits)
python3 joint_weil.py > joint_weil.log               # gate vs 162, explicit-formula check, Gram matrices (~3 s)
python3 joint_tables.py > tables.md                  # markdown tables from joint_weil.json
python3 joint_weil.py gate                           # the ζ gate alone
```

Files:
* `lambda_rows.sage` → `lambda_<p>.json/.log`: Λ_r(n) for the three rows and the cell trace, exact (ℚ-combinations of log q),
  n ≤ 3N; checks against Λ of L(η) = ζ_{ℚ(∛2)}/ζ and of ζ_K·(1+2·4^{−s})(1−3^{−s}+3·9^{−s}).
* `lfun_zeros.sage` → `lfun_zeros.json/.log`: weight-1 newform of level 108 (Sage `CuspForms(χ₋₃, 1)`, eta product
  η(6z)η(18z)), Dokchitser functional-equation residuals for several conductors, zeros of L(η), L(χ₋₃), ζ to height 40
  (the high-precision run; a 53-bit run gives spurious sign changes above t ≈ 10, do not lower `PREC`).
* `joint_weil.py` → `joint_weil.json/.log`: the Weil forms, band splits, eigenvalues, pole tests (conventions in its docstring).
* `joint_tables.py` → `tables.md`.
