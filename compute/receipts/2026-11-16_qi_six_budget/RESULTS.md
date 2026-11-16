# qi_six_budget — results

**VERDICT: POSITIVE** (H true; controls pass; H_lean false). Level-6 dual certificates for the `ℚ(i)` form exist once the
unweighted far-cosine budget is raised.

Controls: `Pi_quad 1.7e−31`, `Pi_closed6 7.9e−31`, `k0_closed 0`, `kernel_identity 3.9e−31`, `comb_spectral 5.6e−14`,
`parallel_vs_serial 8.3e−16`, `A_g(log 6) = 0`; **C_rep**: `(E, T) = (0.25, 60)`, `J = 160`, `δ = 0.05` gives `m = −0.081632`
(the earlier run: `−0.0816`). PASS.

LP margins `m` (normalised; fine-grid minimum agrees to `≤ 2·10⁻³`; every tail bound positive, `0.20 … 1.07`):

| `E`, `T` | `J = 160, δ = .05` | `160, .1` | `320, .05` | `320, .1` |
|---|---|---|---|---|
| 0.25, 60 | −0.0816 (C_rep) | | | |
| 0.5, 60 | −0.0597 | −0.0746 | −0.0243 | −0.0623 |
| 1.5, 120 | −0.0025 | −0.0284 | **+0.0296** | −0.0164 |
| 2.5, 200 | **+0.0230** | **+0.0098** | **+0.0531** | **+0.0210** |
| 4, 400 | **+0.0497** | **+0.0374** | **+0.0780** | **+0.0484** |

The cap was the binding constraint: at fixed `J`, `δ` the margin rises with `E` at every step. Best: `m = 0.0780`
(`J = 320`, `δ = 0.05`, `E = 4`, `T = 400`, `c = 2.428`, `Σ|d| = 278,394`, tail `1.04`).

Sparse passes (minimise `Σ|d| + Σ|e|` at `f m`): all 20 positive; smallest `Σ|d| = 14,219` (`J = 160`, `δ = 0.05`, `E = 4`,
`f = ½`, fine minimum `0.0248`, tail `1.05`, `c = 1.116`) and `14,330` (`J = 320`, `f = ½`, fine minimum `0.0390`). H_lean
(`Σ|d| ≤ 2000` with fine minimum `≥ 0.02`) is not met: level 5's certificate had `Σ|d| = 677`. Whether a certificate of this size
passes the exact rational checker on pieces at a workable step is not decided here (the checker of `qi_level_five` bounds each
piece through the cosine sum; the needed step scales with `Σ|d|` against the margin).

Reading: `PFLevelK 6` has dual certificates of the `MagicKW5` shape extended by unweighted far cosines (admissible: against `ĝ²`
they pair to `0`, since the autocorrelation of a level-6 window stops at `log 6`). The certificate is numerical; the theorem
needs the Lean door with both cosine families, the exact checker, and the kernel-checked pieces.
