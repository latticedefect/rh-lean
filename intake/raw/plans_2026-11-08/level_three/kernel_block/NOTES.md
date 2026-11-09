# kernel_block — checking the 70 × 70 block in the kernel (status first)

**Status.** Being built (Tom: "Start the build"). Modules in `KernelBlock/` (build: `sh kernel_block/build.sh Poly Series Defs
Glue FarFloor Expand HalfWidth XExpand Ball ListCheck`; all standard axioms):
- `Glue.hK_of_block`: `hK` from a minorant `ℓ ≤ m − μ` on `(0, 70]`, `μ_lo ≤ farFloor`, and `0 ≤ dᵀBd` for every `d` in the even
  Legendre coordinates (`Defs.blockB`).
- `FarFloor.farFloor_seventy_ge`: `0.161783327270 ≤ farFloor(7/2, 70)` (γ by Euler–Maclaurin to `n⁻⁴`, `k(70)` by the sealed series
  and `tail_enclosure` at 2000 terms).
- `HalfWidth.halfWidth_mem`: `a ∈ [aLo, aHi]`, width `6·10⁻⁶⁷`. `Series`, `Expand`, `XExpand`: the transforms and the block's τ-part
  as finite sums of moments with remainders. `Ball.psd_of_cert`: positivity from a rounded `LDLᵀ` with a diagonally dominant remainder.
- Not yet: the minorant `ℓ` (`Minorant`), its exact moments (`Moments`), the kernel checks over the data tables (`Cert`).
Receipt `compute/receipts/2026-11-08_kernel_block_entries` (positive): the design closes numerically. The generator
`compute/sage/kernel_block/certificate.py` mirrors every kernel check exactly (integers and Fractions); on a stand-in minorant it
closes with entry radii `≤ 4.3·10⁻²¹` and `λ_min(Ã − ρ) = 8.6·10⁻¹¹` (N = 160 Taylor terms, 319 moments).

## What is being checked
`hK` of `band_port/Scalars.lean` (`pfLevel_three_of_block`): `lam‖p‖² ≤ quadForm (7/2) 70 a p` on `polySpace a 70`, `a = log(7/2)/2`.
By `MatrixBlock.block_of_matrix` (port) it is the pencil `∀ c, lam·cᵀGc ≤ cᵀMc`, with
`G_jk = ∫_{[-a,a]} w^{2j+2k}`, `M_jk = 2 M₀_j M₀_k + μ G_jk + (1/π) ∫_{(0,70]} ĉ_j ĉ_k (m − μ)`, `M₀_j = ∫ w^{2j} cosh(w/2)`,
`ĉ_j(τ) = ∫ w^{2j} cos(τw)`, `μ = k(70) − 2S`, `m − μ = −(k(70) − k(τ)) + 2 Σ_{p=2,3} (log p/√p)(1 − cos(τ log p))`.

## Measured
- `gen_ldl_test.py` (seeded): an `n × n` identity `A = L D Lᵀ` with 128-bit integer `L`, `D`, checked by a `List Int` fold under
  `decide +kernel`. `n = 20`: 2.1 s (`LdlTest20.lean`). `n = 70`: 41 s, data elaboration included (`python3 gen_ldl_test.py 70 128
  LdlTest70.lean`, then `lake env lean` on it; one `def` per row, otherwise the list literal alone times out the elaborator).
- `hS` leaves room: with the proved `crossConst ≤ 10⁻⁷`, `hS` holds for every `lam ≥ 6.3·10⁻¹⁴`; at `lam = 10⁻¹²` the gap to the
  block's float `λ_min = 8.83·10⁻¹¹` (receipt `2026-11-08_thesis_band_rerun`) is `8.7·10⁻¹¹`, against `6.5·10⁻¹²` at `lam = 8·10⁻¹¹`.

## Why the arb certificate does not port
Script 259 encloses the τ-integral by Clenshaw–Curtis on 35 pieces (161 nodes each) with Trefethen's Bernstein-ellipse bound (|m̃| on
complex ellipses), spherical Bessel values at 5,635 nodes at ~330 bits, ~1.4·10⁷ ball operations. Mathlib has no Clenshaw–Curtis error
theory and no Bessel functions; the kernel at the measured rate does ~3·10⁴ big-integer multiply-adds per second.

## The design that fits (exact moments; everything rational but `a`, `π`, `log 2`, `log 3`, `γ`)
1. **Minorant** `ℓ ≤ m − μ` on `(0, 70]`, polynomial pieces with rational coefficients, `sup(m − μ − ℓ) ≲ 10⁻¹¹` (costs `≤ sup·‖p‖²` by
   Plancherel, `Cutoff.plancherel_piece`): the head `Σ_{n<50}` of `k(70) − k(τ) = Σ eTerm` by exact geometric expansions per piece
   (remainder `|h|^M/(|z₀|^M |z₀+h|)`); `50 ≤ n < 1000` as one polynomial in `τ²`; `n ≥ 1000` by the sealed `tail_enclosure` (general `u`,
   so `u = 35²` is allowed); the prime part by one Taylor polynomial in `τ` of degree ~250 with `log p` in a rational interval.
   Exists: `tail_enclosure`, `eterm_le/ge`, the `eTerm` series (`ArchEnclosure`, sealed, at `u = (45/2)²` for the head statements).
2. **`k(70)` to ~10⁻¹¹** (μ multiplies `‖p‖²`): `Re ψ(¼ + 35i) = −γ + Σ[1/(n+1) − b/(b² + 35²)]` (port `ArchKernel.digamma_eq_neg_gamma_add_tail_series`),
   the tail by telescoping bounds, `γ` by Euler–Maclaurin to order `n⁻⁶` at `n ≈ 100` (not in Mathlib), `log π` from `Real.pi_gt_d20`.
   The sealed sharp bounds (`abs_archKernel_sub_log_le`: `17/τ`) are too coarse by eight orders.
3. **Entries.** `ĉ_j`, `M₀_j` by finite Taylor with Lagrange remainder; in the Legendre basis `ΛĈ` the τ-part is `(ΛK)·H·(ΛK)ᵀ` with
   `H_nm = a^{2(n+m)} μ_{n+m}`, `μ_s = ∫₀^70 τ^{2s} ℓ` exact rationals, `s ≤ 280`; ~3·10⁶ fixed-point interval operations (~200 bits),
   `a` to `10⁻⁶⁰` (`log(7/2)` series). No `blockMat`-to-integral lemma is in the port yet (thesis `MatrixBlock.blockMat_eq`).
4. **Positivity.** Rounded `L̃`, `D̃` and a check that `B − L̃D̃L̃ᵀ` is diagonally dominant with nonnegative diagonal (`ldl_psd`, sealed, plus
   Gershgorin), `Λ` invertible by an exact inverse checked by `decide`. Measured feasible (above).
5. **Glue.** minorant monotonicity for piecewise-continuous `ℓ` (the sealed `sum_blockF_mono` asks `ContinuousOn`), the change of basis,
   `hS` at the new `lam`, the final `hK`.

Order of risk: 2 and 1 (new analysis), then 3 (bookkeeping, large), then 5, 4.
