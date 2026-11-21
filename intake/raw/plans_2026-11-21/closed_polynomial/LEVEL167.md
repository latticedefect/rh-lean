# Level 167 in exponents (2026-11-21)

Tom: "the photon 167 prime brandt is 15 supersingular curves", "if you move it to the exponents it should resolve",
"prime 167 the brandt. matrix has 15 super sinulalar curves". Quick test `scratch/level167.gp`, `.out` (PARI; not a
receipt). Kept apart from `NOTES.md`, which an agent is editing.

## The level
- 15 supersingular curves (the frozen certificate `c167 : BrandtCert 15`; PARI: `1 + dim S₂(Γ₀(167)) = 15`).
- `T₂` on the 15: the photon (eigenvalue 3), the golden pair (`x² + x − 1`: `φ⁻¹`, `−φ`) and a factor of degree 12:
  `15 = 1 + 2 + 12`. Largest eigenvalue off the photon over `2√2`: 0.9331.
- All three first-rung coins are tails at 167 (`χ₋₄ = χ₋₈ = χ₋₇ = −1`), so all four roots of `Φ₂(X,X)` are supersingular,
  `tr B₂ = 4` (the largest value it takes), and `X₀(167)` has only its two cusps over `𝔽₂`.

## The mismatch at the third rung, and what the exponents do to it
Said earlier: the photon's eigenvalue under `T₂, T₄, T₈` is `σ = 3, 7, 15`, while the ladder `φ^{2n} + φ^{−2n}` is
`3, 7, 18`. The number 15 is also the number of curves of this level, and at this level `tr B₈ = 18` (photon 15, the rest
3). The value 18 occurs at other levels too (17), so that coincidence is not used below.

In exponents (the sealed `RH.KerrModeMap.hecke_eq_cos`): every eigenvalue of `T₂` is `λ = 2^ρ + 2^{1−ρ}`; the photon is
`ρ = 1`; the other 14 have `Re ρ = ½`, `ρ = ½ + iθ/log 2`. A rung multiplies the exponent: the rung-`k` quantity is
`2^{kρ} + 2^{k(1−ρ)}`. Divided by `2^{k/2}` it is `2cos(kθ)` (for the photon `2^{k/2} + 2^{−k/2}`), and it obeys the
ladder's doubling `t ↦ t² − 2` at every rung, exactly. The Hecke operators `T_{2^k}` are a different combination
(`sin((k+1)θ)/sin θ`), which is why they leave the ladder at the third rung. So the ladder's law is a law of the exponents,
and in exponents there is no mismatch.

The sum of the exponent-form quantities over the 15 curves is a point count:
`Σ = 2(2^k + 1) − #X₀(167)(𝔽_{2^k})`.

| k | photon `2^k + 1` | the other 14 | `#X₀(167)(𝔽_{2^k})` | Hecke `tr B_{2^k}` |
|---|---|---|---|---|
| 1 | 3 | 1 | 2 | 4 |
| 2 | 5 | −15 | 20 | 20 |
| 3 | 9 | 1 | 8 | 18 |
| 4 | 17 | −19 | 36 | 38 |
| 5 | 33 | −9 | 42 | 60 |
| 6 | 65 | 3 | 62 | 144 |
| 7 | 129 | 15 | 114 | 264 |
| 8 | 257 | −99 | 356 | 446 |

On the golden pair the second rung (`λ² − 2`) exchanges the two eigenvalues: `φ⁻¹ ↦ −φ`, `−φ ↦ φ⁻¹`.

Not established: anything about the sum over levels; this is one level over a growing field.
