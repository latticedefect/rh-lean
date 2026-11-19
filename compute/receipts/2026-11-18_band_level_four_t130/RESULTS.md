# band_level_four_t130 — results

VERDICT: positive

| run | x₁ | T | J | N | teeth | μ = k(T) − 2S | block | λ_cert | C | δ | C² vs λ(μ − δ) | hJ | hJh | hlam | hδ | hS | all | time |
|---|---|---:|---:|---:|---|---:|---|---:|---:|---:|---|---|---|---|---|---|---|---:|
| a | 4 | 130 | 150 | 320 | 2, 3, 4 | 0.087681 | CERTIFIED | 3.293805989311407e−13 | 8.490e−26 | 1.495e−53 | 7.21e−51 ≤ 2.89e−14 | ✓ | ✓ | ✓ | ✓ | ✓ | **✓** | 138.7 s |
| b | 15/4 | 70 | 76 | 160 | 2, 3 | 0.16178 | CERTIFIED | 2.8849619023512105e−12 | 4.538e−12 | 8.985e−26 | 2.06e−23 ≤ 4.67e−13 | ✓ | ✓ | ✓ | ✓ | ✓ | **✓** | 20.4 s |

`λ_cert` at `x₁ = 4` equals the disclosed quick test to every printed digit.

## Reading (written after the run; the verdict above is the registered rule's)
- With the thesis's reduction `stability_band_of_finite` (in the DAG: `RiemannHypothesis.FiniteCertificate`, through
  `Vendor.Nov08.Lvl3Scalars`), the five hypotheses at run a give `0 ≤ W_y(g)` on every window at every level `1 < y ≤ 4`, hence
  `PFLevel 4`, `SheetExcess 4` and `widen_core` at `n = 3`.
- In Lean (intake `plans_2026-11-18/band_level_four/BandFour.lean`, `RH.LevelFour.Band`) four of the five are proved at these
  parameters (`hJ`, `hJh`, `hδ`, `hS` with `λ = 10⁻⁴⁰`); the fifth, the block `Block4` (`10⁻⁴⁰ ‖p‖² ≤ Q(p)` on the 150-dimensional
  `polySpace (log 2) 150` at `T = 130`), is the one input left. Run a says it holds with room: `λ_cert = 3.29e−13 ≫ 10⁻⁴⁰`.
- Not kernel-checked: `λ_cert` rests on arb and the script. A kernel certificate for `Block4` (as `hK_kernel` at 7/2) is what
  remains to be generated.
- Run b closes 15/4 too (`J = 76` instead of 70), but 15/4 gives no integer level; it only shows the margin is continuous past 7/2.
