# iwasawa_node (2026-11-21): the Iwasawa-tower count in place of the Brandt towers, through the icosian field

Tom: "we shoud really change the brandt towers to Iwasawa towers", "via the iconsin", "Build the Iwasawa node".

`IwasawaNode.lean` (namespace `RH.IwasawaNode`), built by `build.sh` (compiles the alpo skeleton's `Core.lean` to
`.lake/alpo_skeleton_scratch/Core.olean` first, 6 s, then this file, 4 s). `IwasawaNode.out`: no error, no warning, no `sorry`;
every printed theorem on `[propext, Classical.choice, Quot.sound]`.

## Why the change
The record's tower doors, `RH.BrandtLatch.riemannHypothesis_of_pencil_limit` and `riemannHypothesis_of_intertwining_limit`
(sealed, `Vendor.Whole.Nov19.BrandtLatch`), run along Brandt modules at growing prime levels: positivity at each level is free,
the open input is that the levels' forms tend to `ζ`'s Weil form, and they tend to Serre's average law instead (the Born-floor
and `2026-11-12_born_exact` negatives). Each level is a new spectrum. An Iwasawa tower is one structure governed at every page by
finitely many invariants. The outside tree (alpo.ge, read as text) enters its chain this way: its top input `VWin` bounds the
Galois-cohomology lengths of the Tate twists over the pages of the 2-power cyclotomic tower (`alpo_links/NOTES.md`).

## What is in the file
- Transliterated from the outside tree (`Development/AutomorphicArithmetic/CharacterBoxes/ExistsPageN.lean`), Mathlib objects
  and our `PChar`: `IsChiField` (the pages: fixed fields in `ℚ(ζ_N)`, `2^{e+2} ∣ N`, of `a ≡ ±1 (mod 2^{e+2})`, `ψ(a) = 1`,
  `(a/q) = (a/d) = 1`), `WinPair`, `PageN` (`x^{2+8ε} ≤ 2^e ≤ 2x^{2+8ε}`), `VVle` (finite lengths of the twists `1 ≤ e < t` and
  `Σ_l log l Σ_e len ≤ B` over every finite set of primes), `VAt`, `VWinAt`, `VWin` (constant `401`). Re-proved here:
  `VVle.mono`.
- The lengths are an input, `ShaInput.len E l e` (the `ℤ_l`-length of `Ш¹(E, ℚ_l/ℤ_l(e))`): the outside tree defines it from its
  own continuous Galois cohomology (`Formalism/GaloisCohomology/Statement.lean:75–78`, `ReciprocityTheory/Hypotheses/GalCoh*`),
  which is not in this repository; its choice of algebraic closure and place data is absorbed into the input.
- Through the icosian field: `IsIcosianChiField` (`√5 ∈ E`, the icosians' field `ℚ(√5) ⊂ ℚ(ζ₅)`), `VAtIcosian`,
  `VWinAtIcosian`, `VWinIcosian`, `vWinIcosian_of_vWin`. A page contains `√5` exactly when `χ₅` is in the cyclic group of `ψ`
  (the golden level; the record's open `RH.Golden.goldenRH` is `ζ · L(χ₅) ≠ 0` right of ½).
- The nodes, named statements: `IwasawaCount S` (`VWin S`); `UnitLink S` (the count gives `UnitBoundOnWindows ψ` at every
  cyclic level: the outside tree's `each_unit_bound_statement` with `ChainTied`'s existence); `HostSupply`
  (`∀ ψ, HostOnWindows ψ`: the tree's `HostConditions.c`, a pointwise or mean-square bound over the family of host characters).
- The doors (proved): `windowBound_of_iwasawa` (through `RH.AlpoSkeleton.Core.windowBound_of_nodes`), `everyCharacter_of_iwasawa`
  (through the proved windowed Landau step; `EveryCharacter` is the GRH root's statement), `riemannHypothesis_of_iwasawa`.
- `iwasawaCount_zero`: for the zero lengths `VWin` holds (`J = 2`, `Y = √X`). So with the lengths abstract the count is free,
  and the split carries content only for the true lengths; for any other input `UnitLink` alone is the whole node, of N4's
  strength (`RH.AlpoSkeleton.Core.unitBoundAt_of_le`: the per-unit inequality at one host is the bound itself).

## What it needs
1. The lengths themselves in Lean (Bloch–Kato/Tate–Shafarevich groups of Tate twists over number fields): not in Mathlib, built
   in the outside tree; porting them is porting its Galois-cohomology layer.
2. `UnitLink` for the true lengths: how bounded Ш lengths over the pages give the per-unit inequality on the inert-prime count
   (the tree's `ChainTied`, `TopG`, the 16,991-module side; not read).
3. `HostSupply`: who proves the tree's `HostConditions.c` (`supplyChi`, `QH.pairEx`; not read).
Not done: an Iwasawa growth law (`μ`, `λ`, `ν` along the pages) as a statement and its link to `VVle`; the Brandt latch doors
rewritten on Hida's tower of icosian levels `𝔭^n`.
