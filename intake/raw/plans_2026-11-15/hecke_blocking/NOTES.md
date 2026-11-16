# The Hecke operator as a blocking step, on the Hurwitz lattice (2026-11-15)

Tom 2026-11-15, on a reading pasted from another session ("`T_q` … sends a four-dimensional lattice to its `q + 1`
coarser quaternionic sublattices, each a rotation plus a dilation by `√q`. That is a blocking step."): "Yes, write it".

## What is proved

`HeckeBlocking.lean` (namespace `RH.FourD`; imports the intake module `FourD`, so it is compiled against
`.lake/intake_build`; `HeckeBlocking.out`: no errors, no warnings, 6 axiom lines `[propext, Classical.choice, Quot.sound]`).
The lattice is the Hurwitz order `ℌ` of the sealed `RH.DLadder.Four` (the one-class order, level 2), with its norm `nrm`.

| statement | what it says |
|---|---|
| `block g` | the sublattice `ℌ · g` |
| `nrm_mul_block` | `nrm (y * g) = nrm y * nrm g`: right multiplication by `g` multiplies every squared length by `nrm g` |
| `mem_some_block_iff` | for a prime `ℓ`: `x` lies in the block of some `g` of norm `ℓ` if and only if `ℓ ∣ nrm x` |
| `block_eq_iff` | for `nrm g = nrm g' = ℓ`: `block g' = block g` if and only if `g' = c * g` with `nrm c = 1` |
| **`card_blocks_of_pos`** | for every `n ≥ 1`, odd or even, the blocks `ℌ · g` with `nrm g = n` number `Fo n`, the sum of the odd divisors of `n` |
| **`card_blocks`**, `ncard_blocks` | for an odd prime `ℓ` there are exactly `ℓ + 1` blocks `ℌ · g` with `nrm g = ℓ` |
| **`card_blocks_two`** | at the even prime there is exactly one block (`Fo 2 = 1`) |
| **`exists_isometry_mulRight`** | for a real quaternion `g` with `normSq g = ℓ > 0`: `x * g = √ℓ • ρ x` for a linear isometry `ρ` of `ℍ[ℝ]` |

## How it goes

The count is the record's shell count divided by the units: the sealed `RH.DLadder.Four.card_S_eq` gives `24 · Fo n`
Hurwitz quaternions of norm `n` (`24 (ℓ + 1)` at an odd prime, `RH.FourD.hurwitz_shell_prime`; `24` at 2); the 24 units act freely on the left (no zero divisors, from `nrm_mul` and `nrm_eq_zero`), and two
generators give the same block exactly when they are in one orbit (`block_eq_iff`). The covering statement is the sealed
module's `cover`. The isometry is `‖x g‖ = ‖x‖ ‖g‖` in `ℍ[ℝ]`.

## Before this, in the record

`intake/raw/plans_2026-11-11/e8_4d/FourD.lean`: `hurwitz_shell_odd`, `hurwitz_shell_prime` ("the `ℓ + 1` Hecke neighbours,
each with its 24 units" was its docstring; the neighbours were not objects there). Sealed `RH.DLadder.Four`
(`Vendor/Nov02/DLadderFour.lean`): `nrm_mul`, `cover`, `assoc_or_coprime`, `card_S_one`. Sealed
`RH.PencilGaps.cusp_hecke_contraction` ("Deligne as a contraction", from the input field `ramanujan` of `RH.BrandtTower`).
`dag/YM_MAP.md` §2 (the four levels `p`, `q`, `x`, `a`). Not searched for this idea: `compute/INDEX.md`, `LIVE_PROOF.md` §8.

## What it is not

- **One class only.** At level 2 every block is the lattice itself under a similarity, and the Hecke operator is the
  number `ℓ + 1` (the photon). At a level with several classes the blocks of a lattice are other lattices of the family
  after the dilation; nothing here is at such a level, and there is no cusp space and no gap at level 2.
- The index `ℓ²` of a block (the `(√ℓ)⁴` of a four-dimensional blocking) is not proved.
- The two forms of the similarity (`nrm_mul_block` on `ℌ ⊂ ℍ[ℚ]`, `exists_isometry_mulRight` on `ℍ[ℝ]`) are not joined by
  the cast of `ℌ` into `ℍ[ℝ]`; the isometry is not shown to be orientation preserving.
- **Odd and even (Tom: "so we know odd and then even").** The count is known at every norm: the power of 2 in `n` does
  not change it. At 2, the prime of the level, there is one block, not `2 + 1`: the Hecke operator at the level's prime
  is not a blocking into `ℓ + 1` lattices (in `RH.BrandtTower` it is the involution `T_level_sq`).
- No statement here says the level plays the role of a cutoff, or relates blocking scales to forces.

Not frozen; filed in `dag/backlog.tsv`.
