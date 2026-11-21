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

In exponents (the record's `RH.KerrModeMap.hecke_eq_cos`): every eigenvalue of `T₂` is `λ = 2^ρ + 2^{1−ρ}`; the photon is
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

## In Lean: `ExponentLadder.lean` (namespace `RH.ExponentLadder`)

Written in this session after Tom's "yes exactly"; built with
`sh intake/raw/plans_2026-11-21/closed_polynomial/build_exponent.sh` (6 s, after `build.sh` has compiled `HeckeTwoTrace`):
no error, no `sorry`; `ExponentLadder.out`: 15 printed theorems on `[propext, Classical.choice, Quot.sound]` or fewer.

| statement | what it says |
|---|---|
| `pw`, `hk` | for a pair `a, b` (`a + b` an eigenvalue of `T₂`, `ab = 2`): the power sum `a^k + b^k` (the rung in exponents) and the Hecke combination `Σ_{i≤k} a^i b^{k−i}` (the eigenvalue of `T_{2^k}`) |
| `pw_double`, `pw_double_norm` | `pw (2k) = (pw k)² − 2(ab)^k`; with `r² = ab`: `pw (2k)/r^{2k} = (pw k / r^k)² − 2`, the ladder's doubling at every rung |
| `pw_two`, `pw_three`, `hk_two`, `hk_three`, `hk_sub_pw_two`, `hk_sub_pw_three` | in exponents `λ² − 2ab`, `λ³ − 3abλ`; under Hecke `λ² − ab`, `λ³ − 2abλ`; they differ by `ab` and by `ab·λ` |
| `pw_photon`, `hk_photon`, `photon_three` | the photon (`a = 2`, `b = 1`): `2^k + 1` in exponents, `2^{k+1} − 1` under Hecke; at the third rung 9 and 15 |
| `traces_167`, `hecke_traces_167`, `power_sums_167`, `point_counts_167` | on the frozen certificate `c167`, by the kernel: `tr B₂, B₂², B₂³ = 4, 50, 34`; `tr B₂, B₄, B₈ = 4, 20, 18`; the power sums over the 15 curves `4, −10, 10`; the points of `X₀(167)` over `𝔽₂, 𝔽₄, 𝔽₈`: `2, 20, 8` |

The kernel's numbers at 167 are the PARI numbers of the table above for `k = 1, 2, 3`.

## Every certified level: `ExponentLevels.lean` (namespace `RH.ExponentLevels`, generated)

Tom: "exactly for all primes". The law itself (`RH.ExponentLadder.pw_double_norm`) is stated for any pair `a, b`, so it
holds for every Hecke prime and every level. The counts, which were at 167 only, are here in closed form for all 58
certified prime levels (`11 ≤ q ≤ 293`), from the frozen trace identities, with no new kernel check
(`scratch/gen_exponent_levels.py`; compiled with `lake env lean` against the scratch `HeckeTwoTrace`, 6 s; no error, no
warning, no `sorry`; `ExponentLevels.out`: standard axioms):

| statement | what it says |
|---|---|
| `pointsF2_eq` | for any certificate with the trace identity `2 tr B₂ = traceTwoZ q`: `2·#X₀(q)(𝔽₂) = 8 + χ₋₈(q) + 2χ₋₇(q) + χ₋₄(q)` |
| `pointsF4_eq` | for any certificate with `12 tr B₂² = traceSqZ q n`: `12·#X₀(q)(𝔽₄) = 120 + 24n − (q − 1) − 9(1 − χ₋₄) − 24(1 − χ₋₁₅) − 16(1 − χ₋₃) − 12(1 − χ₋₇)` |
| `pointsF2_q`, `pointsF4_q` | both at each of the 58 certified levels |

For every prime level the two general lemmas reduce the count to the level's trace identity; that identity for every
prime is Eichler's formula, in the record as certificates (58 levels) and as quick tests (LMFDB, 1,224 levels; PARI, 667
levels), not as a theorem.
