# NODES — the skeleton `UnitaryTransfer.lean` (orthogonal genus over ℚ → definite unitary over ℚ(√-D) → Gal(ℚ̄/ℚ))

Tom, 2026-12-12: "Write the skeleton", "Fill the E8 node", then "take the important one as a hypothesis". The node
`quadraticDescent` became the hypothesis `QuadraticDescent n ℓ`; `UnitaryTransfer.out` has no `sorry`, and all 7
theorems are on the standard axioms. `GlobalHolonomy rank8` is proved without the descent
(`E8Holonomy.globalHolonomy_rank8`).

| node | what it states | where it comes from outside | what of ours fills or reduces it |
|---|---|---|---|
| `QuadraticDescent n ℓ` (hypothesis) | representations of every `Gal(ℚ̄/ℚ(√-D))` (`D` squarefree), all at one `ℓ`, with traces `a p` at the Frobenius elements in them for `p ∤ 2Dℓ`, give one of `Gal(ℚ̄/ℚ)` with traces `a p` away from a finite set | the descent from CM fields to ℚ: Sorensen's patching lemma as used by Harris–Taylor and Barnet-Lamb–Gee–Geraghty–Taylor (hypotheses recalled, not checked); grh-compact descends along quadratic steps instead (`AvatarCompatibility.lean` header, not read further) | **Chebotarev now in hand**: grh-compact's `chebotarev` ported (`grh_port/`, 80 files, builds), bridged to our Frobenius (`FrobBridge.isFrobeniusAt_of_isFrob`, `chebotarev_frob`), and the trace-agreement half proved for `Gal(ℚ̄/ℚ)` (`trace_eq_of_frob`). The index-2 extension is proved (`IndexTwo.exists_extension_galE`, given the intertwiner `B`). `B` is produced for irreducible
representations (`Intertwiner.exists_extension_of_irreducible`, Brauer–Nesbitt and Schur), and the trace invariance it
needed is proved from Chebotarev (`Invariance.exists_extension_of_frob`: an irreducible `ρ` with Frobenius traces extends).
The sign at the inert primes is fixed against one second field `ℚ(√-D')` (`SignChoice.sign_choice_two_fields`, given
index 2 of `H ∩ H'` in `H'`, `ρ̃` irreducible on `H ∩ H'`, `ρ'` semisimple there). Two second fields `D'`, `D''` give
the same sign when `ρ̃` is irreducible on `H ∩ H' ∩ H''` and some element lies in `(H' ∩ H'') \ H`
(`SignChoice.sign_eq_of_span_three`, through the three-field step `trace_eq_zero_of_sign_ne`). A fourth field
`ℚ(√-D''')`, with `DD'D'' = s²D'''`, removes the triple intersection: `SignChoice.sign_choice_pair` gives one sign for `D'`
and `D''` from the inputs of `sign_choice_two_fields` for the three fields, through `mem_galE_of_mul`
(`χ_{D'''} = χ_D χ_{D'} χ_{D''}`) and `sign_eq_four_fields`. The element of `(H' ∩ H'') \ H` it needs is built from
`DD'`, `DD''` not squares (`exists_mem_galE_not_mem`; distinct squarefree `D`s suffice). Still missing:
- the index-2 hypotheses;
- the assembly of the twisted `ρ̃` with traces `a p` at every inert `p`;
- the reducible case;
- the decidable-equality transport between `Intertwiner`/`Invariance` and `HasGaloisRep`. Before the port, nothing in the record had Chebotarev, pseudocharacters, Brauer–Nesbitt or patching (grep). grh-compact's descent (`IsWeakBaseChange.exists_attached_descent`, `Main/AttachedDeterminant.lean:202`) is CM to CM and does not reach `Gal(ℚ̄/ℚ)`. The pieces of theirs that would serve are `ClassField/Chebotarev/FrobeniusFilter.lean` and `GaloisRep/Pseudocharacter/` (`exists_conj_of_trace_eq`); `grh-compact/src` is 794 files, 7.4 MB, not fetched |
| ~~`transfer_rank8 ℓ D`~~ filled | over each `ℚ(√-D)` there is a unitary genus datum to which the gluing of `E8` transfers, and whose eigen-systems have representations of `Gal(ℚ̄/ℚ(√-D))` | Arthur's transfer `SO₈ → GL₈`, base change and descent to `U₈` (Labesse), then grh-compact's `SphericalCompat` | **proved** (standard axioms). The representation is `ε⁰ ⊕ ⋯ ⊕ ε⁶ ⊕ ε³` (`E8Holonomy.diagCyc_e8`, from Mathlib's `cyclotomicCharacter.continuous` and `AlgHom.IsArithFrobAt.apply_of_pow_eq_one`), restricted to `galE D`. The witness `U` is `unitaryE8`, one class with E8's counts. It is not the genus of `E8 ⊗ 𝒪_E`, which the data-level structure cannot tell apart; the Galois content is genuine |

The record's shtuka on a genus (Tom: "Join the shtuka"): `BrandtGenus.brandtGenus R` is the class set of a quaternion order
as a `GluedGenus` (Brandt matrices as gluing operators), and `ShtukaJoin.frob_eq_heckeAt_brandtGenus` applies the FLT tree's
Čerednik–Drinfeld theorem to it: at the ramified prime `q'`, the gluing operator is Frobenius on the supersingular places.
At every prime `ℓ ∤ q'N`, `HeckeJoin.hecke_eq_heckeAt_brandtGenus_of_geom` gives the gluing operator as the supersingular
`ℓ`-correspondence. It needs (G), the moduli reading of the degeneracy cover's places, which is open. The other input,
(L4), is proved (`HeckeCosets.exists_primeHeckeSet_injective_cosets`). `GlobalHolonomy (brandtGenus R)` is not proved.
The general object is `SSGenus.ssGenus`: the supersingular places as a `GluedGenus`, with the FLT correspondences as
gluing. Its gluing at `p` is Frobenius by definition (`heckeAt_ssGenus_self`). At level one it is balanced and Ramanujan
at every `ℓ ≠ p` (`balancedAt_ssGenus`, `ramanujan_ssGenus`, from `flt_ramanujan` with the FLT statements as hypotheses).
It needs no Brandt dictionary and no (G).

The octonion genus (`OctGenus.octGenus`, `G₂` over `ℤ`): one class of weight `|G₂(𝔽₂)| = 12096`, with Gross's mass
`|ζ(−1)ζ(−5)|/4` proved (`mass_octGenus`). Its holonomy is 7-dimensional (`ε⁰ ⊕ ⋯ ⊕ ε⁶`), with trace equal to the Hecke
eigenvalue plus one (`holonomy_octGenus`; the zero weight of the quasi-minuscule coroot, receipt
`2026-12-13_glued_genus_g2_hecke`). Cited, not checked here: class number one, and `Aut` of the octavians = `G₂(𝔽₂)`.

Rank 16 (`Rank16Count.globalHolonomy_rank16_of_count`): `GlobalHolonomy (rank16 nbrOdd)` from Ward and reciprocity,
the `D16⁺`-neighbour count of `E8 ⊕ E8` at odd `p` (`CountCL`, measured at 2), and Deligne's `ρ_Δ` (`DeligneDelta`,
cited). It goes through `plans_2026-12-13/rank16_holonomy`'s `globalHolonomy_rank16_of_nodes`. `ρ_Δ` has no source on the
standard axioms here. Alpöge's `Row0b` is not in this checkout, grh-compact needs a `GL₂`-to-unitary transfer, and
OpenAI's weight-`k` attachment assumes weight 2 (`DelTwo`).

Open inputs of the rank-16 door `globalHolonomy_rank16_of_unitary`: the transfer and grh-compact's theorem over every
imaginary quadratic field (hypothesis `h`), and the descent node.

Two points to check before relying on the nodes:
- `QuadraticDescent` as stated (all imaginary quadratic fields, one `ℓ`, exceptional primes those dividing `2Dℓ`) is
  believed true. Every odd `p ≠ ℓ` splits in some `ℚ(√-D)` with `p ∤ D` (take `D` the squarefree part of `p − 1`). The
  traces glue across the fields by Chebotarev. For `n = 1` the extension from `Gal(ℚ̄/ℚ(i))` is pinned by the other
  fields (checked on paper). The published patching lemma's exact hypotheses were not read. An earlier draft allowed a
  separate finite exceptional set for each field, and that form is false (adversarial exceptional sets can hide an
  infinite set of primes), which is why the exceptional primes are fixed as those dividing `2Dℓ`.
- `UnitaryGenus` is data, like `GluedGenus`: `UnitaryTransfer` and `UnitaryHolonomyAt` do not check that `U` is the genus
  of `L ⊗ 𝒪_E`. That is why `transfer_rank8` could be proved with the one-class `unitaryE8`. The content of the chain for
  other genera sits in the hypotheses about a real `U`, which the record cannot state until lattices carry Gram matrices.
