# global_shtuka: one shtuka over `Spec ℤ ∪ {∞}`, every rank of the family, every prime (2026-12-15)

Goal from the owner: "a single global shtuka over all of Spec ℤ ∪ {∞}". The brief:
- make the object exact in Lean;
- prove the theorem that builds it from exactly the open nodes, so that the remaining gap is a list of named hypotheses.

Module `Vendor/Whole/Dec15/GlobalShtuka/GlobalShtuka.lean`, namespace `RH.GlobalShtuka`.
- 65 theorems and 27 definitions, 5 structures and inductives.
- Standard axioms only. `Axioms.lean` prints all 92 theorems and definitions into `axioms.out`: every one is
  `[propext, Classical.choice, Quot.sound]` or less.
- No `sorry`, `axiom` or `native_decide`; `scripts/forbidden-scan.sh` is clean.
- Built with `lake build Vendor.Whole.Dec15.GlobalShtuka.GlobalShtuka`.

**Read:**
- `Vendor/Whole/Dec14/AbsoluteShtuka/AbsoluteShtuka.lean`:
  - `KneserData` l.255, `halfDot` l.503, `e8` l.527, `e8Kneser` l.630;
  - `LegModuli` l.650, `ofGenus` l.688, `frobeniusEquation_ofGenus` l.694;
  - `ofShtuka` l.726, `e8Neighbours_pos` l.738.
- `Vendor/Whole/Dec14/CdBalance/CdShtuka.lean`:
  - `InfModification` l.98, `BalancedInf` l.154, `AbsShtukaInf` l.174;
  - `mapLeg`, `realLat`, `discreteTopology_of_int`, `span_top_of_smul_single`;
  - `e8InfMod` l.626, `e8ShtukaInf` l.655.
- `CdSSGenus.lean`: `AbsShtukaInfPt`, header only.
- `Vendor/Whole/Dec13/ShtukaRungs/ShtukaFamily.lean`:
  - `Shtuka` l.181, `shtukaOne` l.188, `shtukaTwo` l.200;
  - `isHeckeEigen_photon` l.231, `hasGaloisRep_photon` l.258, `photon_woven` l.264;
  - `photon_compress_character` l.289, `photonCount_compress` l.299;
  - `UnitaryHolonomy5040` l.511, `Twist5040` l.518, `globalHolonomy_of_5040` l.526.
- `Vendor/Whole/Dec14/GaussianShtuka/GaussianShtuka.lean`: `gaussModuli` l.539, `gaussShtukaInf` l.823,
  `no_shtuka_inert` l.902.
- `Vendor/Whole/Dec15/FamilyNodes/FamilyNodes.lean` (merged in PR #121 during this work): `ReducibleDescent` l.37,
  `globalHolonomy_of_family_nodes` l.69, `reducibleDescent_of_quadraticDescent` l.102. Also its notes, the
  `UnitaryTransfer` normalization paragraph.
- `Vendor/Whole/Dec14/CodeDescent/CodeDescent.lean`: header, `shtuka_from_one_hole`.
- `Vendor/Whole/Dec14/CodeLadder/CodeLadder.lean`: `constrA_hamPow_iff` l.501, `hamPow_even_unimodular` l.537,
  `rung_on_family`.
- `Definitions/Def_U64_GluedGenus.lean` (`GluedGenus`, `HasGaloisRep`, `GlobalHolonomy`, `rank8`, `rank16`) and
  `Def_U64_{Rank16Defs, Rank16Count, Congruence691, UnitaryTransfer}.lean`.
- The statements of `globalHolonomy_rank16_of_count`, `clSpectrum_of_count`, `mass_rank8`, `mass_rank16`,
  `balanced_rank8`, `siegelMass_sixteen`, `HasGaloisRep.congr`.
- `Vendor/Whole/Dec14/ShtukaMassLaw/ShtukaMassLaw.lean`, header only.
- Notes: `plans_2026-12-15/gluing_audit/NOTES.md`, `plans_2026-12-13/shtuka_rungs/NOTES.md`,
  `plans_2026-12-15/family_nodes/NOTES.md` (l.185–230), `plans_2026-12-15/cd_data/NOTES.md` (head).

**Not read:** `QuadDescent.lean` and `TwistStitch.lean` beyond their headers; `ShtukaThree` (rank 24); the CD files beyond
`CdShtuka`/`CdSSGenus` headers.

## The definition

`GlobalShtuka` is a candidate definition; nothing published defines a global shtuka over a number field. At every rung
`k ≥ 0` (rank `n = 8(k + 1)`) there are three parts.

**The bundle (fixed, not a field).** `e8Rung k = E8^{k+1} ⊂ ℚⁿ` with `½ x · y`.
- At `k = 0` it is the tree's `e8 = cA`.
- `E8^{k+2} = E8^{k+1} ⊕ E8` by orthogonal sum (`glue`).
- It is integral and even (`e8Rung_integral`, `e8Rung_even`).

**The leg at every prime `p` (fixed, not a field).** `rungStep k p` is Kneser's step of `E8^{k+1}`: `e8Kneser p` in the
first block, glued with `k` unmodified copies of `E8` (`kneserGlue`).
- `rungInf k p` reads it in `ℝⁿ`: one finite leg `p`, `[L : M] = [L' : M] = p`.
- It is balanced with `∞` as a leg at scale `1`, that is `covol L = covol L'`.

**The moduli (`Layer k`).** At `k = 0` this is `e8Layer`, proved. For `k ≥ 1` it is the field `upper`. Its fields:
- `genus : Shtuka (k + 1)`: a glued genus of rank `n` with Kneser's count `photonCount n p` at every class and prime;
- `reciprocal`: `nbr p i j · |Aut j| = nbr p j i · |Aut i|` at every prime;
- `mass`: Siegel's mass formula, `Σ 1/|Aut i| = siegelMass n`;
- `holonomy`: `GlobalHolonomy genus.G`, which is the Frobenius equation of the moduli;
- `cls`: one map from real lattices of `ℝⁿ` to the classes, shared by every prime;
- `cls_isometric`: `cls` is constant on isometry classes;
- `counted`: at every prime `p`, `nbr p (cls L) (cls L'_p) > 0` for the leg `rungInf k p`.

The structure itself has one field:
- `GlobalShtuka.upper : ∀ k, Layer (k + 1)`.

**Members:**
- `G.member k p : AbsShtukaInf (Fin n)` puts the leg, the moduli `ofGenus genus.G`, `cls`, `counted` and `holonomy`
  together.
- `G.member 0 p = e8ShtukaInf p` holds by `rfl`, for every `G` (`GlobalShtuka.member_zero`).
- `G.gaussMember p = gaussShtukaInf p` at the primes `p ≡ 1 mod 4`.

**Between ranks:**
- the leg on rung `k + 1` is the leg on rung `k` glued with `E8`: `L`, `M` and `L'` all are (`rungStep_succ`);
- the photon compresses (`photon_every_rank`).

## The reduction and its hypotheses

`globalShtuka_of_nodes : Nodes → GlobalShtuka`. Here `Nodes.rung : ∀ k, RungNodes (k + 1)`, so there is one entry per
rank 16, 24, 32, …. Each entry holds exactly:

| node | what it is | status |
|---|---|---|
| `genus : Shtuka (k + 1)` | the genus of rank `n` with Kneser's counts | open for `n ≥ 24`; at 16 it is `shtukaTwo` |
| `reciprocal` | Kneser/Eichler reciprocity at every prime | open for `n ≥ 24`; at 16 inside `WardBalanced16` |
| `mass` | Siegel's mass formula | open for `n ≥ 24` (cited); at 16 it is `mass_rank16` |
| `holonomy : HolonomyNode genus` | the Frobenius equation, three ways in | open |
| `cls`, `cls_isometric`, `counted` | an isometry-invariant class map, the leg counted at every prime | open |

`HolonomyNode S` is an inductive with three constructors.
- `.family`: the route of `RH.FamilyNodes.globalHolonomy_of_family_nodes`.
  - At one prime `ℓ`, over every `ℚ(√-D)`, a `UnitaryGenus` with `UnitaryTransfer` and `UnitaryHolonomy5040`.
  - Also `Twist5040 ℓ S.G` and `ReducibleDescent ℓ S`.
  - **Unchecked normalization.** `UnitaryTransfer` asks `b p = a p` with rational values. The family-nodes notes flag, on
    paper, that the real hermitian genus has constant eigenvalue `1 + ⋯ + p^{n−1}` against the orthogonal photon
    `1 + ⋯ + p^{n−2} + p^{n/2−1}`.
  - So this route may be unsatisfiable by the real genera. It is not checked here.
- `.count16`: the genus is `rank16 nbrOdd` with `WardBalanced16`, `CountCL` and `DeligneDelta ℓ`
  (`globalHolonomy_rank16_of_count`).
- `.direct`: `GlobalHolonomy S.G` itself.

`holonomyNode_iff`: the node is equivalent to `GlobalHolonomy`. So the reduction is never vacuous because of the transfer
route, which is the reason for `.direct`. The old route `globalHolonomy_of_5040` is not offered: its `QuadraticDescent`
implies `ReducibleDescent` (`reducibleDescent_of_quadraticDescent`), so the family route covers it.

At rank 16, `RungNodes.ofCount16` builds the entry from `nbrOdd`, `WardBalanced16`, `CountCL`, `DeligneDelta ℓ` and the
class map, and from nothing else:
- the genus is `shtukaTwo` through `clSpectrum_of_count`;
- reciprocity is the second half of `WardBalanced16`;
- the mass is `mass_rank16`.

`globalShtuka_of_nodes_spec`: for every `N`,
- the rank-8 member is `e8ShtukaInf`;
- the layer at rung `k + 1` has `N`'s genus and satisfies `GlobalHolonomy`;
- every member is a one-leg modification of `E8^{k+1}` at `p`, balanced with `∞` as a leg.

## What is unconditional

`unconditional`, `photon_every_rank`, `member_spec` hold with no hypothesis:
- **Rank 8.** `e8Layer`: `shtukaOne`, `balanced_rank8`, `mass_rank8`, `globalHolonomy_rank8`, the constant class map.
  Its member is `e8ShtukaInf` (`e8Layer_member`, `rfl`), for every global shtuka.
- **Rank 2.** `gaussShtukaInf` at every `p ≡ 1 mod 4`. `gauss_no_inert_leg`: no `AbsShtukaInf` with moduli
  `gaussModuli` has a leg `≡ 3 mod 4`.
- **The leg at every rung and every prime.**
  - Legs `{p}`, `down = up = p`, `BalancedInf`, `degChangeInf = 0`.
  - `L = E8^{k+1}`, `L ⊓ L' = M`.
  - At rung 0 it is `e8InfMod` (`rungInf_zero`, `rfl`).
- **The gluing.** `e8Rung (k+1) = glue (e8Rung k) e8`, and the leg's `L`, `M`, `L'` glue (`rungStep_succ`,
  `kneserGlue_M`, `kneserGlue_L'`).
- **The photon part of the Frobenius equation at every rank.** For every `S : Shtuka (k + 1)`, which covers every layer of
  every global shtuka:
  - the constant function is an eigensystem of `ofGenus S.G` with eigenvalue `photonCount (8(k+1)) p`;
  - `R_{8(k+1)}` carries it (`HasGaloisRep`);
  - `photonCount` and the trace of `R` compress from `8(k+1)` to `8(k+2)` at every `σ`.

## Theorem table (main ones)

| theorem | statement |
|---|---|
| `kneserGlue_M`, `kneserGlue_L'` | gluing a Kneser step with an unmodified integral even `B` gives `M ⊕ B`, `L' ⊕ B` |
| `rungStep_L`, `rungStep_p` | the leg on rung `k` is a Kneser step of `E8^{k+1}` at `p` |
| `rungStep_succ` | `L`, `M`, `L'` on rung `k + 1` are those on rung `k` glued with `E8` |
| `infModOf_balancedInf`, `rungInf_balancedInf` | the leg in `ℝⁿ` is balanced with `∞` as a leg (scale 1) |
| `rungInf_zero` | at rung 0 the leg is `e8InfMod p` (`rfl`) |
| `e8Layer_member`, `GlobalShtuka.member_zero` | the rank-8 member is `e8ShtukaInf p` (`rfl`) |
| `GlobalShtuka.member_spec` | every member: leg `p`, `down = up = p`, balanced at `∞`, `E8^{k+1}`, moduli the layer's genus, `GlobalHolonomy` |
| `gauss_no_inert_leg` | no Gaussian `∞`-shtuka has a leg `≡ 3 mod 4` |
| `HolonomyNode.globalHolonomy`, `holonomyNode_iff` | each way in gives `GlobalHolonomy`; the node is equivalent to it |
| `ofCount16_genus` | the rank-16 entry from the count route has genus `rank16 nbrOdd` and `GlobalHolonomy` |
| `globalShtuka_of_nodes_spec` | what the reduction gives |
| `photonGenus_fields` | the one-class photon genus meets every field of a layer except `mass`, with no hypothesis |
| `photonGenus_not_mass16` | no one-class photon genus has Siegel's mass at rank 16 (`691 ∤` the denominator) |
| `photon_every_rank` | the photon part of the Frobenius equation and its compression, every rank |
| `unconditional` | the capstone list above |

## Where the definition is weaker than "a single global shtuka"

1. **The moduli is not tied to the lattices.**
   - `GluedGenus` is data. `nbr` is not shown to count actual neighbours, `aut` is not shown to be an automorphism
     order, and `theta` is unconstrained.
   - `IsGenusOfLattices` states the tie:
     - `cls` is onto the classes and separates exactly the isometry classes of even unimodular lattices of `ℝⁿ`;
     - `aut`, `theta` and `nbr p` are the lattices' own counts.
   - `GlobalShtuka.IsStrict` asks it at every rung. Both are **statable but not proved at any rank, rank 8 included**: it
     needs `E8`'s class number one, `|W(E8)|`, `Θ_{E8} = E₄` and Kneser's neighbour count. None is in the tree; only
     the root count 240 is (`units_tower`).
   - Requiring it would make rank 8 conditional, so it is not a field.
2. **What the tightening does and does not exclude.**
   - Without `mass`, the one-class photon genus would meet every field at every rank (`photonGenus_fields`). Its
     Frobenius equation is free from `hasGaloisRep_photon`. So `reciprocal` and `mass` are fields, and `cls` must be
     isometry-invariant.
   - `mass` excludes the one-class genus at rank 16, proved. At rank `8(k+1)` in general it excludes it whenever
     `siegelMass` is not `1/a`. That is not proved for every `k`.
   - It does not exclude every multi-class datum whose matter eigenvalues happen to have Galois representations. Only
     `IsStrict` would.
3. **The class map, as `ofShtuka` takes it, is trivially satisfiable.**
   - `ofShtuka`'s `cls : AddSubgroup V → S.G.ι` is any function. For any genus with positive row sums one exists: send
     `L` to a class `i`, and each `L'_p` to a `j` with `nbr p i j > 0`.
   - Here `cls` is one map per rank, shared by every prime, and isometry-invariant. A constant map is still allowed.
     With it, `counted` says `nbr p i₀ i₀ > 0` at every `p`.
   - For the true genus that holds at `i₀ = [E8^{k+1}]`, since the one-block neighbour is again `≅ E8^{k+1}`. That
     isometry is not proved (it needs `N_p(E8) ≅ E8`).
4. **The legs stay in one class.** Every leg moves one `E8` block, so it never reaches another class of the genus (for
   example `D16⁺` at rank 16). A leg into another class needs a vector across two blocks; none is built.
5. **One-leg modifications at each prime, not one modification.**
   - The legs at different primes are separate modifications of one bundle `E8^{k+1}`.
   - There is no Frobenius twist `τE`, no multi-leg modification, and no base `Spec ℤ` geometry.
   - The `∞` leg is covolume balance at scale `1`, which holds because both indices are `p`.
   - The Frobenius equation is `GlobalHolonomy`: a representation per eigensystem, with a finite exceptional set. It is
     not a compatibility at each leg.
6. **Between ranks only the lattices and the photon are compatible.**
   - The class maps of consecutive layers are not required to commute with `⊕ E8`. Stating that needs `cls` on
     `L ⊕ E8` for every even unimodular `L`, and at 8 → 16 it would encode `E8`'s class number one.
   - The genera of different ranks are unrelated beyond Kneser's counts, whose compression is `photonCount_compress`.
7. **Rank 2 is only at the split primes.**
   - Its moduli is `gaussModuli`, not a `Shtuka k`.
   - It has no leg at `p ≡ 3 mod 4` (`gauss_no_inert_leg`). The tree builds none at 2, where the Gaussian rotation by
     `π/π̄ = i` is trivial.
   - No compression links it to rank 8.
8. **Coordinates.** `e8Rung k` is `E8^{k+1}` by construction (orthogonal sums of `cA`). It is not identified with
   CodeLadder's `constrA (hamPow (k+1))`, whose coordinates are laid out differently. Its unimodularity for `k ≥ 1` is not
   proved here; the Kneser step needs only integral and even.

## Proved, cited, identification

**Proved** (standard axioms): everything in the tables, as implications from their stated hypotheses.

**Hypotheses that remain**, by name, are the fields of `RungNodes` at every rank `≥ 16`. At rank 16 by the count route
they are `WardBalanced16`, `CountCL`, `DeligneDelta` and the class map.

**Cited, not proved:**
- Siegel's mass formula at ranks `≥ 24`, which is a node;
- that the real genera satisfy reciprocity;
- that `UnitaryTransfer` is correctly normalized: on paper it is not (family-nodes notes); unchecked here.

**Identifications, not theorems:**
- "the global shtuka over `Spec ℤ ∪ {∞}`" for this structure;
- "bundle" for `E8^{k+1}`;
- "leg at `∞`" for covolume balance.

**Technical note.** The grh-compact port makes `Classical.decEq` an instance at priority 101
(`Ports/GrhCompact/Lib/General/LinearAlgebra/Base.lean` l.69), and it arrives through `RH.FamilyNodes`. The module gives
`instDecidableEqFin` a high local priority, so that `Fin n` carries the instance `e8ShtukaInf` was built with, and the
rank-8 member is equal by `rfl`.
