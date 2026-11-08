# kernel_block_entries — results

VERDICT: positive

| check | registered threshold | result |
|---|---|---|
| (1) minorant defect `(m − μ) − ℓ` on 4000 grid points + breakpoints | in `[0, 10⁻¹¹]` | min `1.10·10⁻¹⁵` (at τ = 70), max `2.41·10⁻¹⁵` (at τ = 0.315) |
| (2) `λ_min(B̂) + lam + (μ − μ_lo)` against the receipt's `8.825797621736294e−11` | within `[−(defect_max + 10⁻¹³), +10⁻¹³]` | `8.825607429863205e−11`, difference `−1.90·10⁻¹⁵` |
| (3) rounded `LDLᵀ` (200-bit) + Gershgorin, entry radius `10⁻²⁰` | `D̃ ≥ 0`, every row slack `≥ 0` | closes: `min D̃ = 2.44·10⁻³`, min slack `4.30·10⁻¹¹`, `max |L| = 18.2` |
| `G' = Λ H⁰ Λᵀ = diag(2/(4i+1))` (coefficient gate) | exact | true |

`λ_min(B̂) = 8.600384750014009e−11`; the next eigenvalues `6.80·10⁻⁶, 4.77·10⁻², 0.1618`; `λ_max = 2.897`. Ten pieces, breakpoints
`0, 5/16, 3/4, 95/64, 179/64, 167/32, 621/64, 1153/64, 2141/64, 497/8, 70`, max `w/|z₀| = 0.29999`, max piece remainder `1.19·10⁻¹⁵`.

## Reading (written after the run; the verdict above is the registered rule's)
- The moment route computes the receipt's block: the rebuilt `λ_min`, with `lam` and `μ − μ_lo` added back, agrees with the thesis's
  quadrature to `2·10⁻¹⁵`, and the minorant costs `≤ 2.4·10⁻¹⁵`.
- The certificate's Gershgorin slack `4.3·10⁻¹¹` over 70 entries per row allows an enclosure radius of about `6·10⁻¹³` per normalised
  entry for the kernel's intervals.
- Not proved: floating arithmetic, sampled defect. The Lean pieces are listed in `intake/raw/plans_2026-11-08/level_three/kernel_block/NOTES.md`.
