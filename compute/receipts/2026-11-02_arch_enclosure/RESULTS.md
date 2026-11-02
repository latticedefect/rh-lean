# arch_enclosure — RESULTS

VERDICT: POSITIVE — the enclosure holds against the reference at every sampled point, its width is `2.23×10⁻¹³` at the
worst point (`τ = 0`, `N = 1000`), inside the `2.5×10⁻¹³` that `ArchEnclosure.archKernel_enclosure` proves, and the
reference lies inside `[lowerK, upperK]` at all 46 nodes. These numbers are a sanity check; the proof is the sealed
Lean theorem (axioms: the three standard ones), and the table is verified in the kernel by `Exact.table_check`.

## Numbers
| script | result |
|---|---|
| `tail_check.py`, width over the sample `τ ∈ {0, .5, 3, 10, 22.5, 40, 45}` and enclosure of the reference (to `1e−13` reference noise) | `N=100`: `1.679×10⁻⁶`; `300`: `4.245×10⁻¹⁰`; `600`: `5.102×10⁻¹²`; **`1000`: `2.228×10⁻¹³`**; `2000`: `3.379×10⁻¹⁵`; enclosure holds for every `N` |
| `rho_poly.py`, shifted numerators (`A = 5 + s`), negative coefficients | none, for all eight: `r3a` (deg 1), `r3b` (3), `r5a` (3), `r5b` (3), `r7a` (5), `r7b` (5), `r9` (7), `r3c` (1) |
| `node_table.py` (46 nodes, `N = 1000`, exact rational `lowerK`, `upperK`) | width `2.23×10⁻¹³` at `τ = 0`, decreasing to `3.35×10⁻¹⁴` at `τ = 44`; the reference `k(τ) − k(45)` is inside at all 46 nodes (smallest margins `6.0×10⁻¹⁵` below, `8.0×10⁻¹⁵` above, i.e. about the reference's own rounding) |
| `gen_table.py` | 46-entry `loTab` (floor, `10⁻¹²`) and `hiTab` (ceil): from `−7.340948264677` / `−7.340948264676` at `τ = 0` to `−1×10⁻¹²` / `+1×10⁻¹²` at `τ = 45` |
| `piece_budget.py`, pieces for a Taylor minorant (degree `p−1`) of `m − μ` | tolerance `3.2×10⁻¹¹`: degree 5 → 202, 9 → 47, 13 → 27, 17 → 20, 23 → 16, 29 → 14; tolerance `5.0×10⁻¹⁰`: 130, 37, 23, 18, 15, 13 |

## Reading
* The width `2.23×10⁻¹³` is a factor `≥ 128` below the stricter `band_hM` target `3.2×10⁻¹¹` (and `2000` below `5.0×10⁻¹⁰`).
* The step table is coarse: the unit mesh gives a step function with jumps up to `k(i+1) − k(i)` (`≈ 3.3` near `0`), the
  evaluation certificate, not the minorant to use. The piece budget (`≈ 14` pieces of degree `29` at `3.2×10⁻¹¹`) is the
  cost of the piecewise-polynomial minorant that `hM` still needs; it is an estimate and nothing here constructs it.
* The reference value is a double-precision Stirling evaluation (error `< 1e−20` in the series, `~1e−14` in the arithmetic);
  agreement with the exact rational enclosure to the rounding of the reference is the check.
