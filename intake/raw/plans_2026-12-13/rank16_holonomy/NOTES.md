# The rank-16 global holonomy, reduced to Deligne's `ρ_Δ` and the Chenevier–Lannes spectrum (2026-12-13)

Tom: "close the rank 16 global holonomy", then "Yes, build it" for the reduction.

The open field is `GlobalHolonomy (rank16 nbrOdd)` of the record's glued genus. The genus is `RH.GluedGenus`, in
`../../plans_2026-12-12/glued_genus/GluedGenus.lean`, another session's folder: imported here as its compiled module, never
edited. The field asks that every Hecke eigen-system of the rank-16 genus (`E8 ⊕ E8`, `D16⁺`) be the Frobenius traces of a
continuous 16-dimensional `ℓ`-adic representation of `Gal(ℚ̄/ℚ)`. Over a function field that is the piece a shtuka
supplies.

## The representations (Chenevier–Lannes' parameters)

With `ε` the cyclotomic character and `ρ_Δ` Deligne's representation of `Δ`:
- **The constants:** `⊕_{j=0}^{14} εʲ ⊕ ε⁷`, with trace `N16 p = 1 + p + ⋯ + p¹⁴ + p⁷`.
- **`(405, −286)`:** `ρ_Δ ⊗ (1 ⊕ ε ⊕ ε² ⊕ ε³) ⊕ ⊕_{j=4}^{10} εʲ ⊕ ε⁷`, with trace
  `mu16 p = τ(p)(1 + p + p² + p³) + p⁴ + ⋯ + p¹⁰ + p⁷`.

Kernel-checked in `Rank16Defs`:
- `τ` is defined from the q-product `Δ = q ∏(1 − qᵏ)²⁴` (`tau`), with `τ(1) = 1`, `τ(2) = −24`, `τ(3) = 252`;
- `N16 2 = 32895` and `mu16 2 = 1800`, the record's measured `T₂` eigenvalues (`hecke_rank16_two_const`,
  `hecke_rank16_two_cusp`);
- `N16 p − mu16 p = (1 + p + p² + p³)(1 + p¹¹ − τ(p))`, the difference the glued-genus notes recall, Ramanujan's 691.

## Files

Compiled by `build.sh` into `.lake/von_koch_scratch/` against `GluedGenus` in `.lake/glued_genus_scratch/`.

| file | Lean | status |
|---|---|---|
| `Rank16Defs` | `tau`, `N16`, `mu16`, the nodes `CLSpectrum`, `DeligneDelta`, and `CyclotomicAt` | definitions and checks, written here |
| `Cyclotomic16` | `cyclotomicAt`: the `ℓ`-adic cyclotomic character, continuous (Mathlib's `cyclotomicCharacter.continuous`), `p` at Frobenius (two roots of unity congruent modulo a prime over `p ≠ ℓ` are equal) | **proved**, Opus agent on the skeleton |
| `Rank16Reduction` | `eigen_cases` (the two eigen-systems, separated at `p = 2`); `globalHolonomy_rank16` (the two 16-dimensional representations: `diagRep`, `twistRep` = `ρ_Δ ⊗ (1 ⊕ ε ⊕ ε² ⊕ ε³)` as the block diagonal of `εᵏ ρ_Δ`, `sumRep`, and their traces) | **proved**, Opus agent on the skeleton |
| `Rank16Holonomy` | `globalHolonomy_rank16_of_nodes`: `CLSpectrum nbrOdd` and `DeligneDelta ℓ` give `GlobalHolonomy (rank16 nbrOdd)` | **proved**, written here |

`Axioms.out`: every theorem is on `[propext, Classical.choice, Quot.sound]`; `tau_two` and `tau_three` are on
`[propext]`. No `sorry` anywhere: the two nodes are hypotheses (`Prop`s), not theorems.

**Dependency.** `GluedGenus` is the other session's file, uncommitted at the time of this build. It was imported as
compiled, from source with SHA-256 prefix `16b4c6e4be02a16f`. If that file changes, rebuild with `build.sh`.

## The mass gap (`Rank16MassGap`; Tom: "anything in my YMgap", "Yes, build it")

The YM dictionary's finite mass gap (`RH.YMDictionary.finite_massGap`, on Brandt levels) read on the rank-16 genus. The
Hamiltonian is `H_p = N16 p − T_p` (`ham16`). The fill of the first eight theorems was by an Opus agent on the skeleton;
the lattice part was written here. All on standard axioms (`Axioms.out`).

With `CLSpectrum`:
- **Vacuum and spectrum.** The constants are the unique vacuum, and the spectrum is `{0, gap16 p}`, with
  `gap16 p = (1+p+p²+p³)(1 + p¹¹ − τ(p))` (`massGap_rank16`).
- **691.** `691 ∣ gap16 p` from the integrality of the counts alone: `691 b = 405·gap`, `691 c = 286·gap`, and
  `137·405 − 194·286 = 1` (`dvd691_gap16`). At `p = 2`, `gap16 2 = 31095 = 45·691` (`gap16_two`). The other session's
  `RH.GluedGenus.cuspEigen_rank16` gets the same fact from row sums and reciprocity.
- **No Deligne needed.**
  - `gap16 p = b + c`, the two off-diagonal neighbour counts (`gap16_eq_offdiag`). So `gap16 p ≥ 0` unconditionally
    (`gap16_nonneg`, Perron–Frobenius).
  - `gap16 p > 0` exactly when `E8 ⊕ E8` has a `p`-neighbour in the class of `D16⁺` (`gap16_pos_iff`, Kneser's
    connectivity).
  - Hence `τ(p) ≤ 1 + p¹¹` from the lattice (`tau_le_of_spectrum`), and the full gap with no Deligne input
    (`massGap_rank16_lattice`).
  - Deligne's bound (`DeligneBound`, a node) also gives `gap16 p > 0` (`gap16_pos`), but is not needed.

## What stays open

- **`DeligneDelta ℓ`:** Deligne's 1969 `ℓ`-adic representation of `Δ`, from the étale cohomology of Kuga–Sato varieties.
  It is not in Mathlib, the record or the FLT tree as searched.
- **`CLSpectrum nbrOdd`:** at odd `p` the gluing acts by `N16 p` and `mu16 p`. For the true Kneser neighbour counts this is
  Chenevier–Lannes' theorem. The glued genus carries the counts as numbers, not lattices, so the node is a statement about
  `nbrOdd`.

The other session's route to the same field goes through the transfer from `SO₁₆` to a unitary group and Alpöge's
attached representations (`../../plans_2026-12-12/glued_genus/UnitaryTransfer.lean`, `IndexTwo.lean`, `Intertwiner.lean`).
This file is a second route: it is direct, through the explicit parameter.
