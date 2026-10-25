# weight_aspect: K3, the archimedean place in the weight aspect (2026-10-24)

Results: `RESULTS.md`. Inputs (read-only): `../joint_weil` (Window, arch108, lambda_<p>.json; imported),
`../pentagonal_rows/pentagonal_weil.py` (arch_general; imported), `../brandt_rows/{data,rows}_<p>.*` (CM cells, S(n) = G_η(n)).

```
cd /Users/tomblackburn/Developer/new-physics && . research_tools/env.sh
cd openai-math/research/sage_2026-10-24/weight_aspect
sage es_identity.sage > es_identity.log 2>&1            # (1) symbolic identity + ES vs CuspForms; the (167,8) cell is very slow
sage es_check_k8_167.sage > es_check_k8_167.log 2>&1    # (1) the (167,8) cell via modular symbols (5 s)
sage brandt_decomp.sage 5003 6 full > brandt_decomp_5003.log 2>&1   # (2) eigenbasis, all T_q, q < 46 (3 min)
sage brandt_decomp.sage 20021 8 > brandt_decomp_20021.log 2>&1      # (2) eigenbasis, T_2,3,5 + theta columns (1 min)
python3 row_weil.py > row_weil.log 2>&1                 # (2),(4) W_row/6 vs W_eta at 5003, 20021, 50021 (2 s)
sage weight_tower.sage > weight_tower.log 2>&1          # (3) traces k = 2..12 at p = 23, 167 (25 s)
python3 weight_tower.py > weight_tower_weil.log 2>&1    # (3) arch_k, unweighted / Petersson combs, fits (8 s)
python3 k1_extrapolation.py > k1_extrapolation.log 2>&1 # (3) k = 1 identity and extrapolation (3 s)
sage golden_tower.sage 12 > golden_tower.log 2>&1       # (3'),(2') golden levels and controls: golden test, traces, CM cells (8 s)
sage golden_a2_all.sage > golden_a2_all.log 2>&1        # golden test by a_2 over all orbits
sage sqrt5_251.sage > sqrt5_251.log 2>&1                # the p = 251 orbit structure
python3 golden_tower.py > golden_tower_weil.log 2>&1    # (3'),(2') fits per level, small-level row comparison (14 s)
rm -f *.sage.py
```

Files: `es_lib.sage` (Cohen's Eichler–Selberg formula, loaded by the trace scripts). Caches: `brandt_decomp_<p>.npz`
(w_f, a_f(q) for primes q < N; 50 KB / 555 KB). All JSON < 0.2 MB.
