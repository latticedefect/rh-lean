# ricci_sign — proposal (written before any computation of this experiment; 2026-10-31)

Tom, 2026-10-31: "167 is where I think light moves like alpha", "and the ones that don't well... there is your mass gap
trapped", "run". Registered as H93 (hints register) in the same commit as this file. Out-of-sample test of the split seen
in `ricci_levels` (receipt `compute/receipts/2026-10-31_ricci_levels/`): the golden pair on the post-surgery core at the
ε = −1 golden levels 107, 167, 191, 251 and not at the ε = +1 levels 23, 67, 199. Those seven levels are the SOURCE and
are rerun only as a reproduction check; they do not count.

## Levels and signs (fixed now, from the thesis's receipt 154, read-only:
`intake/raw/thesis_rh/sage/_out/154_golden_sign_sequence.json`, 28 strict golden primes ≤ 3600, sign = Brandt B(p) on the
golden pair = ε)
- Test levels (21): ε = −1: 383, 461, 499, 677, 1459, 1657, 1811, 1831, 2633, 2777, 3049, 3229 (12);
  ε = +1: 1061, 1319, 2039, 2293, 2617, 2861, 3089, 3463, 3583 (9).
- Source levels (reproduction check only): 23, 67, 107, 167, 191, 199, 251.
- Golden pair: V = ker(B₂² + B₂ − I) over ℚ (the factor x² + x − 1 of the T₂ charpoly, as in 154 / 334 / 364).

## Method
The `ricci_levels` flow, unchanged in every choice (236h/236i): Ollivier curvature with μ_i(k) = W[i,k]/deg_i (self-loop
included), distances on the fixed simple graph of B₂(p), normalised flow dw/dt = −κw with factor max(1e−6, 1 − dt·κ),
edge total over i < j kept by rescaling all of W, dt = 0.05, κ recomputed every 50 steps (only on edges with w > 1e−15),
2000 steps, dead edge w < 1e−4 × (edge total / edges), core = largest component.
Two implementation changes for speed at dim ≈ 300, both exact: (1) the W₁ LP is solved on supp μ_i × supp μ_j only (mass
outside the supports is zero, so every other transport variable is zero in any feasible plan; HiGHS via scipy instead of
GLPK); (2) the weight updates are vectorised in numpy. The source levels must reproduce `ricci_levels`
(data/levels.json): same dead edges, same component sizes, golden core mass within 1e−6. If they do not, the run stops
and is reported as a failed reproduction, no verdict.

## Prediction (H93)
At a test level with surgery: ε = −1 ⇒ golden core mass ≥ 0.99 ("on the core"); ε = +1 ⇒ golden core mass < 0.99
("trapped": the trapped mass is 1 − core mass, the gap).
- Score: the number of test levels with surgery where (on the core) ⟺ (ε = −1). Fisher exact test on the 2×2 table
  (ε sign × on/trapped), one-sided in the predicted direction.
- POSITIVE: Fisher p < 0.01 and at most 2 mismatches. NEGATIVE: Fisher p ≥ 0.2, or the mismatches are at least the
  matches. MIXED otherwise. Levels without surgery are listed and excluded from the table.
- Recorded at every level, no verdict: trapped mass, the shed vertices holding it (CM weight, pendant or not), the
  Eisenstein (constant right eigenvector) core mass = |core|/n, component sizes, dead edges, steps.

## Budget
Sage 10.9 (`sage -python` for scipy/numpy), 15 cores, parallel over levels. Cap 90 min wall; a level past 30 min is
dropped and named in RUN.md (counts as missing, not as a mismatch).
