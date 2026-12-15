# gluing_audit: what the collections glue, and which gluings are missing (2026-12-15)

Tom: "okay can you look at our collections to see what we are missing glueings ?"

This is a reading of the record, not new Lean. Every claim below names the Lean or receipt it comes from.

**Read for this audit:**
- `Definitions/Def_U64_GluedGenus.lean`: `GluedGenus`, `heckeAt`, `BalancedAt`, `IsFrobeniusAt`, `HasGaloisRep`,
  `GlobalHolonomy`, `rank8`, `rank16`.
- `Definitions/Def_U64_BrandtGenus.lean`, `Definitions/Def_QuaternionAlgebra_ClassSetHecke.lean` (`heckeKernel`,
  `HeckeIncidence`) and `Vendor/FLT/Definitions/Def_CerednikDrinfeld_ClassSetGraph.lean`.
- From `Vendor/Dec12/`: `BrandtGenus`, `ShtukaJoin`, `SSGenus`, `HeckeJoin`, `HeckeCosets`, `E8Holonomy`, `UnitaryTransfer`
  (statements only).
- `Vendor/Whole/Nov19/FltRamanujan/FLTCascadeLevels.lean` (`ssHeckeMatrixC_col_sum`) and `Vendor/Nov07/HeckeMatch.lean`
  (`natCard_addSubgroup_eq_prime`).
- `Vendor/Whole/Dec14/AbsoluteShtuka/AbsoluteShtuka.lean` (`LegModuli`, `ofGenus`, `ofShtuka`, `e8Shtuka`, `KneserData`)
  and `Vendor/Whole/Dec14/CdBalance/` (all of it).
- `intake/raw/plans_2026-12-12/glued_genus/NOTES.md` (head and the (G)/(L4) lines), and the shared hand-over note
  `glued_genus_handover.md`.
- lattice_collab's gluing statements: `IdentityPrimitiveLattice.lean` (`s_primitive_plane_gluing_iff`), `TLattice.lean`,
  `TArithmetic.lean`, `TGluedMesh.lean`, and the V140 `REPORT.md`.
- A grep of the tree for every `GluedGenus` value, every `GlobalHolonomy` theorem, and every `KneserData` instance.

**Not read:** `Vendor/Whole/Dec14/LeechLattice/` beyond its file list (another session's), `ShtukaThree.lean` beyond the
`rank24` definition and `globalHolonomy_iff`, `CodeLadder`/`CodeDescent` beyond `cA`, `Rank24Ladder`, `ShtukaFamily.lean`
beyond its holonomy theorems, `SSGenus`'s FLT hypotheses in detail, and the rest of lattice_collab's evidence tree.

## Two senses of "gluing" in the record

1. **Genus gluing** (Kneser neighbours, Hecke operators): `RH.GluedGenus`.
   - It has classes `ι`, `rank`, `aut`, neighbour counts `nbr p i j` and theta counts.
   - The gluing operator at `p` is `heckeAt G p`.
   - The one open field is `GlobalHolonomy G`: every Hecke eigensystem is the Frobenius-trace system of a continuous
     `ℓ`-adic representation of `Gal(ℚ̄/ℚ)`.
   - **`HasGaloisRep` allows a finite exceptional set `S` of primes.**
2. **Glue vectors** (a lattice is a sublattice plus glue):
   - Construction A: E8 = `cA` in `RH.AbsoluteShtuka.e8`.
   - Kneser's neighbour `L' = M + ℤ·(v/p)` (`kneserL'`).
   - lattice_collab's parity gluing of primitive planes in the octonion lattice: `t_primitive_plane_gluing_iff` and
     `t_plane_glued_grid_iff` say which half-integer combinations of two primitive directions lie in the lattice.

The two senses meet in `kneserL'`. The neighbour is `M` plus one glue vector, and the genus counts those neighbours. No
theorem in the record states that link. The shtuka does not need it.

## What the collections have

| genus (`GluedGenus` value) | classes | neighbour counts | actual lattices behind the classes | `GlobalHolonomy` | shtuka |
|---|---|---|---|---|---|
| `rank8` | one (E8) | `e8Neighbours p`, all `p` | yes: `e8 = cA`, Kneser step `e8Kneser p` at every prime | **proved** (`globalHolonomy_rank8`, `diagCyc` with exponents 0..6, 3) | `e8Shtuka` (`AbsShtuka`), `e8ShtukaInf` (`AbsShtukaInf`), no hypothesis |
| `rank16 nbrOdd` | two (E8⊕E8, D16⁺) | at `2` measured (receipt `2026-12-12_glued_genus_neighbours`); odd `p` a parameter | **no** lattice in Lean | from `CountCL` + `DeligneDelta` (`globalHolonomy_rank16_of_count`) | none |
| `rank24 nbrOdd` (`ShtukaThree`) | 24 (Niemeier) | parameter | Leech is in the tree (`LeechLattice`, another session's), **not tied** to a class | `globalHolonomy_iff` (a reduction) | none |
| `Shtuka k` (`ShtukaFamily`) | the genus at rank `8k` | from the member | only at `k = 1` (E8) | from `QuadraticDescent` or `Twist5040` (hypotheses) | `ofShtuka` (class map and holonomy as hypotheses) |
| `brandtGenus R` | FLT's `ClassSet (finiteIdeleStabilizer R)` | `classSetHeckeMatrix (primeHeckeSet R p)` | **yes**: `theta i n` counts vectors of `conjByFiniteIdele R (out i)`. Of all the genera, only this one has a lattice behind every class | open | none attached |
| `ssGenus` | supersingular places of level `N` | `ssHeckeMatrixC` (Frobenius at `p` by definition) | via Deuring `e`, not in this genus | balance and Ramanujan under FLT hypotheses | none |
| `octGenus` | one (G2 over ℤ; Octavians = E8) | degree `p + … + p⁶` | Octavians (`Octavians.lean`, read-only compile) | holonomy `ε⁰…ε⁶` | none |

The joins between genera:
- `frob_eq_heckeAt_brandtGenus` (`ShtukaJoin`): on the record's Čerednik–Drinfeld data, Frobenius on the supersingular
  places is `heckeAt (brandtGenus R) q'`.
- `hecke_eq_heckeAt_brandtGenus` (`HeckeJoin`): at `ℓ ≠ q'`, `brandtGenus` matches `ssHeckeMatrixC`, given (G).

## Missing gluings

1. **The Čerednik–Drinfeld shtuka has no moduli attached.** Wired after this audit, on the supersingular genus rather
   than `brandtGenus`: `RH.CdBalance.cd_ss_shtuka` and `cd_ss_shtuka_ramanujan` (`CdSSGenus.lean`). They use the
   Čerednik–Drinfeld data as hypotheses and the Frobenius equation in point form. The original finding:
   - `cd_inf_two` … `cd_inf_thirteen` are balanced modifications (`CdShtuka.lean`), but not `AbsShtukaInf`s.
   - The moduli they call for is `ofGenus (brandtGenus O)`. Its Frobenius equation is `GlobalHolonomy (brandtGenus O)`.
2. **Class number one, in FLT's sense** (`ClassSet (finiteIdeleStabilizer O)` has one element).
   - **Proved at `2` and `3`** after this audit: `RH.CdBalance.classNumberOne_two` and `classNumberOne_three`
     (`CdClassOne.lean`, Euclidean division).
   - **Open at `5`, `7`, `13`** (`Lam0 1`, `Lam1 1`, `O13`).
   - Nearest piece found by the audit: lattice_collab's `hurwitz_right_ideal_principal`, that every right ideal of the
     Hurwitz order is principal. It uses lattice_collab's own notion of right ideal, and nothing joined it to
     `ClassSet`; `CdClassOne` does that join for `2` through `exists_hurwitz_near`.
3. **The Brandt count `ℓ + 1`.**
   - With one class, `nbr ℓ` is the number of `U`-cosets met by `primeHeckeSet O ℓ` (`heckeKernel`, `HeckeIncidence`).
   - The record has half of `= ℓ + 1`: (L4), `exists_primeHeckeSet_injective_cosets` (`HeckeCosets`). It gives `ℓ + 1`
     elements of `primeHeckeSet R ℓ` in distinct cosets, for `ℓ ≠ q'` and `ℓ ∤ N`, under `IsDefiniteRamifiedExactlyAt`.
   - Missing: that there are no other cosets (the local double coset is exactly `ℓ + 1` cosets), and that the coset set is
     finite (`Nat.card` is `0` on an infinite set).
   - Other route: (G) together with `ssHeckeMatrixC_col_sum` (column sums `ℓ + 1` of the supersingular Hecke matrix, on
     FLT's toric, Kronecker and integrality inputs).
4. **`GlobalHolonomy (brandtGenus O)` at class number one is not written, though it needs no new Galois input.**
   - With one class, the eigenvalue at `p` is `nbr p`.
   - `diagCyc ℓ ![0, 1]` (`E8Holonomy`'s construction, exponents `0, 1`) has Frobenius trace `1 + p` at every `p ≠ ℓ`
     (`trace_diagCyc_frob`).
   - So with `S = {q', ℓ}`, items 2 and 3 give the Frobenius equation.
   - In general (more classes), it is Eichler–Shimura or Jacquet–Langlands, which is open.
5. **The count at the leg `q'`** (`counted`): with one class, this needs `primeHeckeSet O q'` nonempty.
   - `diag_mem_primeHeckeSet_iff_nrd` (`CdGlobal`) puts `diag γ` there, but only through `hTset` (`primeHeckeSet = πU`).
     That comes from FLT under `IsDefiniteRamifiedExactlyAt`.
   - The record proves no instance of `IsDefiniteRamifiedExactlyAt`. A direct membership proof of `diag γ ∈
     primeHeckeSet O q'` would avoid it. Not looked for here.
6. **The lattice-to-class map for the quaternion shtuka** (`cls`). Needed for class number above one; at one class it
   is constant, as for E8.
   - FLT goes the other way: class `x ↦` lattice `ofFiniteIdele Λ x` (`conjByFiniteIdele`).
   - `ofFiniteIdele_diagonal` (`CdGlobal`) identifies `γR` with the lattice of `diag γ`.
   - Missing: the real lattices of `cdInfMod` (spans of `realEmb ∘ v`) tied to `ofFiniteIdele`. That `realEmb` maps the
     `ℚ`-lattice onto the real one is also not stated (`CdCovolume` notes).
7. **(G)**: the Brandt and supersingular Hecke matrices match at `ℓ ≠ q'` (`HeckeMatch.GeomFibreCount`). Open.
8. **Rank 16 at the lattice level.** E8⊕E8 and D16⁺ and their Kneser `2`-neighbours are not in Lean. The counts are
   measured, and `nbrOdd` is a parameter.
9. **Rank 24.** The Niemeier classes of `rank24` are not tied to lattices. Leech is in the tree, unattached.
10. **The two senses of gluing are not joined.** No theorem reads a Kneser neighbour as a glue-vector construction.
    E8 is built by Construction A (`cA`), its neighbours by Kneser.

## What would close the Čerednik–Drinfeld shtuka at the class-number-one primes

In order:
- item 2 (one class);
- item 3 (`nbr ℓ = ℓ + 1` for `ℓ ≠ q'`);
- then item 4 follows from `diagCyc` with no new Galois input;
- with item 5 (`counted` at `q'`) and a constant `cls`, each `cd_inf_q` would be an `AbsShtukaInf`.

That would be a second instance family with no hypothesis, and the only one where the `∞` leg is needed. Items 2 and 3
are the real content. Item 5 depends on `IsDefiniteRamifiedExactlyAt` or a direct membership proof.
