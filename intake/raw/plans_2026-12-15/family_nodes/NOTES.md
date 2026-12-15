# family_nodes: the nodes of the shtuka family's Frobenius equation, wired and proved where they can be (2026-12-15)

Tom: "yeah we have it so wire it together and prove" (the nodes behind `RH.ShtukaFamily.globalHolonomy_of_5040`), and the
standing rule "put it all in the tree". The coordinator's corrections during the work: stitch in the 13–14 December twist
work (rho_delta, shell_door, mass_congruence) first; the Dec 12 extension lemmas cover one quadratic step only; existence
through the `ζ₅₀₄₀` layer and the unitary transfer stay named hypotheses unless genuinely proved.

The Lean is in the tree, not here: `Vendor/Whole/Dec15/FamilyNodes/`, namespace `RH.FamilyNodes`, three modules, each
built with `lake build`:
- `QuadDescent.lean` (`Vendor.Whole.Dec15.FamilyNodes.QuadDescent`): the quadratic descent;
- `TwistStitch.lean` (`…TwistStitch`): the twist mod 5040, uniqueness;
- `FamilyNodes.lean` (`…FamilyNodes`): the wired theorem.

Pin: rh-lean's (Lean v4.33.1, Mathlib `0df444a`). `Axioms.lean` here prints the axioms of all 39 theorems into
`axioms.out`: every one is `[propext, Classical.choice, Quot.sound]`. No `sorry`, `axiom` or `native_decide`;
`scripts/forbidden-scan.sh` is clean. Not added to `Vendor.lean`, `dag/*`, `scripts/*` (shared files, for the parent).

Import note: `TwistStitch` imports both ports' cones (grh-compact's `Lib` through the Dec 12 files, OpenAI's through
`ShellDoor`); they compile together. In files that import the port, `Fin n` gets `Classical.decEq` (the port's `Base.lean`
makes it an instance at priority 101), while `HasGaloisRep` and the ShellDoor/Fabric files use `instDecidableEqFin`.
`exists_glTransport` moves a representation between the two `GL`s; `TwistStitch`'s door section sets
`instDecidableEqFin` locally so that its statements are in ShellDoor's `GL`.

## Sources (file and line)

| what | where |
|---|---|
| `QuadraticDescent`, `HasGaloisRepOverAt`, `UnitaryGenus`, `UnitaryTransfer`, `UnitaryHolonomyAt`, `galE`, `sqrtNeg` | `Definitions/Def_U64_UnitaryTransfer.lean` |
| `HasGaloisRep`, `GlobalHolonomy`, `IsFrobeniusAt`, `IsHeckeEigen` | `Definitions/Def_U64_GluedGenus.lean` |
| `Shtuka`, `photonCount`, `photon_woven`, `rank8_only_photon`, `galE5040`, `zeta5040`, `HasGaloisRepOn5040`, `UnitaryHolonomy5040`, `Twist5040`, `globalHolonomy_of_5040` | `Vendor/Whole/Dec13/ShtukaRungs/ShtukaFamily.lean:181, 155, 264, 410, 498, 495, 503, 511, 518, 526` |
| `exists_extension_of_frob` (Brauer–Nesbitt, Schur, Chebotarev) | `Vendor/Dec12/Invariance.lean` (canonical: `Theorems/Thm_RH_GluedGenus_exists_extension_of_frob.lean`) |
| `sign_choice_two_fields`, `trace_eq_two_fields`, `sign_eq_four_fields`, `exists_mem_galE_not_mem_of_squarefree`, `eq_of_isSquare_mul`, `eq_of_frob_open`, `isTraceNondeg_of_span_top'` | `Vendor/Dec12/SignChoice.lean:189, 238, 400, 629, 484, 170, 47` |
| `index_galE`, `isOpen_galE` | `Vendor/Dec12/IndexTwo.lean` |
| `isFrobeniusAt_iff`, `algebraMap_restrictToZbar` | `Vendor/Dec12/GluedGenus.lean:76, 68` |
| `IsTraceNondeg.exists_conj_of_trace_eq` (Brauer–Nesbitt), `twistByChar` | `Ports/GrhCompact/Lib/GaloisRep/Pseudocharacter/SemisimpleReps.lean:144`, `…/FibreSum.lean:22` |
| `signChar`, `continuous_signChar`, `twist`, `scalarGL` | `Vendor/Whole/Dec13/RhoDelta/AdmissibleFields.lean:112, 127, 161, 146` |
| `WovenAt`, `WovenAt5040`, `Mend`, `deligneDelta_iff_mend` | `Vendor/Whole/Dec13/RhoDelta/Fabric.lean:211, 241, 246, 314` |
| `cyc`, `cyc_spec`, `galChar`, `UnramifiedAt`, `ShellInertia`, `twist_eq_of_shells` | `Vendor/Whole/Dec14/ShellDoor/ShellDoor.lean:144, 148, 159, 174, 181, 313` |
| `cyc_frob`, `prime_not_dvd_5040`, `twist_rigid_galois` | `Vendor/Whole/Dec14/MassCongruence/MassCongruence.lean:558, 544, 584` |
| `DeligneDelta` | `Definitions/Def_U64_Rank16Defs.lean:158` |
| grh-compact's attaching theorem `sphericalCompat_std`, `SphericalCompat`, `Attached`, `WeilData`, `StablyUnram`, `mostFrobenii` | `Ports/GrhCompact/Lib/GaloisRep/Main/SphericalAllRanks.lean:16`, `…/AttachedDefs.lean:16, 25`, `Lib/General/NumberTheory/UpsilonValues.lean:30`, `Lib/Adelic/Adeles/CoprimeValuation.lean:231`, `Lib/ClassField/Chebotarev/FrobeniusFilter.lean:51` |
| Mathlib: `Normal.minpoly_eq_iff_mem_orbit`, `Polynomial.cyclotomic_eq_minpoly_rat`, `Nat.sq_mul_squarefree_of_pos`, `MonoidHom.liftOfRightInverse`, `MulChar.ofUnitHom` | `FieldTheory/Normal/Basic.lean:238`, `RingTheory/Polynomial/Cyclotomic/Roots.lean:178`, … |

## Node by node

| node | status now |
|---|---|
| `QuadraticDescent n ℓ` | **proved** for `n = 0, 1` (`quadraticDescent_zero`, `quadraticDescent_one`); **proved for every strongly irreducible system** (`hasGaloisRep_of_stronglyIrreducible`); **open** for the reducible systems (`ReducibleDescent`) |
| `UnitaryHolonomy5040 ℓ U` (grh-compact's theorem) | **open**; not connected. See "grh-compact" below |
| `Twist5040 ℓ G` | **uniqueness half proved** (`twist5040_unique`; at the level of `Gal(ℚ̄/ℚ)`: `twists_of_agree5040` with the shells and the mass congruence); **existence open**, a named hypothesis |
| `UnitaryTransfer G U` | **open**, not attempted (as briefed); what a real statement needs is below |
| `GlobalHolonomy S.G` for every member | **wired** (`globalHolonomy_of_family_nodes`): from the transfer + grh-compact's form, `Twist5040`, and `ReducibleDescent` only |
| `DeligneDelta ℓ` | **not produced.** Reduced to one extension unramified at the shells being mended (`deligneDeltaShells_iff_mend`); see the rank-16 section |

## Theorems

### `QuadDescent.lean` (17 theorems, 2 definitions)

| theorem | statement |
|---|---|
| `exists_glTransport` | a representation into `GL` for one decidable equality on `ι` is one into `GL` for any other, same matrices |
| `exists_rep_of_overAt` | `HasGaloisRepOverAt` gives the representation in this file's `GL` |
| `eq_zero_of_trace_mul_eq_zero` | if `r` spans all matrices and `tr(y · r(g)) = 0` for all `g`, then `y = 0` |
| `trace_linearCombination_mul` | `tr((Σ c_g r(g)) · r(h)) = Σ c_g tr r(gh)` |
| `span_eq_top_of_trace_eq` | a representation with the traces of an irreducible one is irreducible (kernel inclusion of the two linear combination maps, then dimension) |
| `index_subgroupOf_galE` | an element of `Gal(ℚ̄/ℚ(√-D'))` outside `Gal(ℚ̄/ℚ(√-D))` makes the intersection of index 2 in `Gal(ℚ̄/ℚ(√-D'))` |
| `frob_fix_of_sq` | a Frobenius element at an odd prime `p` fixes every `y` with `y² = 1 − p` |
| `frob_mem_galE` | if `s²D = p − 1`, a Frobenius element at the odd prime `p` lies in `Gal(ℚ̄/ℚ(√-D))` |
| `exists_galE_of_frob` | every Frobenius element at `p ∤ 2ℓ` lies in some `Gal(ℚ̄/ℚ(√-D))`, `D` squarefree, `p ∤ 2Dℓ` (`D` = squarefree part of `p − 1`) |
| `quadraticDescent_iff` | `QuadraticDescent n ℓ ↔ ∀ a, DescendsAt n ℓ a` |
| `span_ext_eq` | the irreducibility on `Gal(ℚ̄/ℚ(√-D₀, √-D))`, read on an extension of `ρ₀` (any group) |
| `exists_glue` | from a strongly irreducible `ρ₀` over `ℚ(√-D₀)` and `ρ_D` over every `ℚ(√-D)`: one continuous `ρ̂` of `Gal(ℚ̄/ℚ)` with the trace of `ρ_D` on every `Gal(ℚ̄/ℚ(√-D))` |
| `hasGaloisRep_of_stronglyIrreducible` | **the descent for a strongly irreducible system**: `StronglyIrreducibleAt ℓ n a → DescendsAt n ℓ a`, exceptional primes `{2, ℓ}` |
| `stronglyIrreducible_of_le_one` | in rank ≤ 1 every representation over `ℚ(i)` is strongly irreducible |
| `quadraticDescent_one`, `quadraticDescent_zero` | **`QuadraticDescent 1 ℓ`, `QuadraticDescent 0 ℓ`**, no hypothesis |
| `quadraticDescent_of_reducible` | `QuadraticDescent n ℓ` follows from the descent for the systems that are not strongly irreducible |

Definitions: `DescendsAt n ℓ a` (the descent for one `a`); `StronglyIrreducibleAt ℓ n a` (some squarefree `D₀` and a
continuous `ρ₀` of `Gal(ℚ̄/ℚ(√-D₀))` at `ℓ` with Frobenius traces `a p` at `p ∤ 2D₀ℓ`, whose image spans all matrices on
every `Gal(ℚ̄/ℚ(√-D₀, √-D))`, `D` squarefree).

How `exists_glue` goes: `exists_extension_of_frob` extends `ρ₀` to `ρ̃`; against a second field `D₁` (`2` or `1`),
`sign_choice_two_fields` gives a sign `c`, with its index-2 hypothesis from `index_subgroupOf_galE` and its semisimplicity
hypothesis from `span_eq_top_of_trace_eq` (so neither is an input any more); for every other `D`,
`sign_eq_four_fields` with the fourth field `D₃ = sqfree(D₀D₁D)` (`Nat.sq_mul_squarefree_of_pos`; `D₃ ≠ D₀` by
`eq_of_isSquare_mul`) makes its sign `c` too; `ρ̂ = ρ̃` or `ρ̃ ⊗ χ_{D₀}` (`twistByChar` with `signChar`). Then
`exists_galE_of_frob` puts every Frobenius element at `p ∉ {2, ℓ}` in a field where its trace is `a p`. This closes the
four items `glued_genus/NODES.md` listed for the irreducible case: the index-2 hypotheses, the assembly of the twisted
`ρ̃` at every inert prime, and the decidable-equality transport. The reducible case is the one item left.

### `TwistStitch.lean` (17 theorems, 1 definition)

| theorem | statement |
|---|---|
| `exists_twist_conj_of_normal` | **Schur for a normal subgroup** (any group `G`, `K` normal, `k` algebraically closed of characteristic 0): `r₁`, `r₂` with equal traces on `K`, `r₁` irreducible there, are conjugate up to a character trivial on `K`: `r₂(σ) = P (c(σ) r₁(σ)) P⁻¹`. The semisimplicity of `r₂` is not an input |
| `cyc_surjective` | `RH.ShellDoor.cyc : Gal(ℚ̄/ℚ) → (ℤ/5040)ˣ` is onto |
| `exists_galChar` | a character of `Gal(ℚ̄/ℚ)` trivial on `Gal(ℚ̄/ℚ(ζ₅₀₄₀))` is `galChar χ` for a Dirichlet character `χ` mod 5040 |
| `cyc_eq_of_apply`, `mem_ker_cyc_iff`, `isOpen_ker_cyc`, `cyc_eq_one_iff_fix` | `cyc σ` is read on `ζ`; its kernel is the stabilizer of `ζ` (of any primitive 5040th root), and is open |
| `trace_conj_GL` | `tr(P⁻¹XP) = tr X` |
| `trace_eq_on_ker_of_woven5040` | two continuous representations with the same Frobenius traces at the primes `p ≡ 1 (mod 5040)` agree in trace on all of `Gal(ℚ̄/ℚ(ζ₅₀₄₀))` |
| `twists_of_agree5040` | **the door the shell-door notes asked for**: continuous `ρ`, `ρ'` agreeing in trace over `ℚ(ζ₅₀₄₀)`, `ρ` irreducible there, have `ρ' = P (ρ ⊗ galChar χ) P⁻¹` for a Dirichlet `χ` mod 5040 |
| `conj_of_agree5040_shells` | and if both are unramified at 2, 3, 5, 7 (with `ShellInertia` at each), `ρ' = PρP⁻¹` (through `twist_eq_of_shells`) |
| `conj_of_agree5040_mass` | and if both are woven to integer traces obeying `ℓ' ∣ 1 + pᵐ − ·` at `p ≡ 1 (mod ℓ')`, `ρ' = PρP⁻¹` (through `twist_rigid_galois`; `ℓ' = 691, m = 11` at rank 16, the mass primes at rank 24) |
| `deligneDelta_of_shells` | `DeligneDeltaShells ℓ → DeligneDelta ℓ` |
| `deligneDeltaShells_iff_mend` | given one continuous `ρ`, `WovenAt5040 ρ S`, irreducible over `ℚ(ζ₅₀₄₀)`, unramified at 2, 3, 5, 7, and `ShellInertia` at the four: `DeligneDeltaShells ℓ ↔ ∃ S', Mend ρ S'` |
| `galE5040_normal`, `isOpen_galE5040` | `Gal(ℚ̄/ℚ(√-D, ζ₅₀₄₀))` is normal in `Gal(ℚ̄/ℚ(√-D))` and open |
| `twist5040_unique` | **the uniqueness half of `Twist5040`**: two continuous representations of `Gal(ℚ̄/ℚ(√-D))` with the same Frobenius traces on `Gal(ℚ̄/ℚ(√-D, ζ₅₀₄₀))`, the first irreducible there, are conjugate up to a character of `Gal(ℚ̄/ℚ(√-D))` trivial on that subgroup |

Definition: `DeligneDeltaShells ℓ` (`DeligneDelta` with the witness also unramified at 2, 3, 5, 7; true of Deligne's
representation for `ℓ ∉ {2, 3, 5, 7}`, cited).

### `FamilyNodes.lean` (6 theorems, 1 definition)

| theorem | statement |
|---|---|
| `descendsAt_of_member` | every eigen-system of a member (`k ≥ 1`) descends, given `ReducibleDescent`: the photon by `photon_woven`, a strongly irreducible one by `hasGaloisRep_of_stronglyIrreducible` |
| `reducibleDescent_one` | `ReducibleDescent ℓ shtukaOne`: rank 8 has only the photon |
| **`globalHolonomy_of_family_nodes`** | `GlobalHolonomy S.G` from `htr` (transfer + `UnitaryHolonomy5040` over every `ℚ(√-D)`), `htw : Twist5040 ℓ S.G`, `hred : ReducibleDescent ℓ S` |
| `globalHolonomy_of_unitary_nodes` | the same through `UnitaryHolonomyAt` (no `ζ₅₀₄₀` layer): `htr` and `hred` |
| `reducibleDescent_of_quadraticDescent` | `QuadraticDescent (8k) ℓ → ReducibleDescent ℓ S`, so the wired theorem is at least as strong as `globalHolonomy_of_5040` |

Definition: `ReducibleDescent ℓ S` (every matter eigen-system of `S`, i.e. one differing from the photon count at some
prime, that is not strongly irreducible over any `ℚ(√-D₀)`, descends).

## The wired theorem and its remaining hypotheses, exactly

`RH.FamilyNodes.globalHolonomy_of_family_nodes (S : Shtuka k) (hk : 1 ≤ k) (ℓ) [Fact ℓ.Prime] htr htw hred :
GlobalHolonomy S.G`. Its three hypotheses are the open part of the family's Frobenius equation:
1. `htr`: for every squarefree `D > 0`, some `U : UnitaryGenus D` with `UnitaryTransfer S.G U` and
   `UnitaryHolonomy5040 ℓ U`.
2. `htw : Twist5040 ℓ S.G`: the existence through the `ζ₅₀₄₀` layer. Its uniqueness is `twist5040_unique`.
3. `hred : ReducibleDescent ℓ S`: the reducible case of the quadratic descent.

`QuadraticDescent (8k) ℓ`, a node of `globalHolonomy_of_5040`, is gone; `hred` is what is left of it.

## Rank 16: what the stitch gives for `DeligneDelta`

`DeligneDelta ℓ` asks for `τ(p)` at every prime. grh-compact's fields all contain `ζ₅₀₄₀`, so its Frobenius elements see
only `p ≡ 1 (mod 5040)` (`frob_of_fixes_root5040`). The record's two pins (shells, mass congruence) are uniqueness
statements. Joined by `twists_of_agree5040`, they say: **at most one** continuous `ρ` agreeing with grh-compact's over
`ℚ(ζ₅₀₄₀)` (irreducible there) is unramified at the shells, and at most one obeys the mass congruence. They do not say
one exists, and nothing in grh-compact, the shells or the mass congruence carries `τ(p)` at `p ≢ 1 (mod 5040)`.

`deligneDeltaShells_iff_mend` is the exact form: given the shell extension `ρ` (woven to `τ` over `ℚ(ζ₅₀₄₀)`,
irreducible there, unramified at 2, 3, 5, 7), Deligne's representation (unramified at the shells) exists exactly when
`ρ` is mended. What remains for `DeligneDelta` on this route, as named hypotheses:
- **(E1) the extension**: a continuous `ρ` of `Gal(ℚ̄/ℚ)` woven to `τ` over `ℚ(ζ₅₀₄₀)`. It needs (i) a transfer of `Δ` to
  a definite unitary group over a CM field `E ⊇ μ₅₀₄₀` with `WeilData E` (open: `UnitaryTransfer` / a `GL₂ → U(2)`
  transfer is not in the record or in grh-compact); (ii) grh-compact's `Attached` (approximate characteristic
  polynomials at "most Frobenii") turned into exact traces; (iii) the extension from `Gal(ℚ̄/E)` through the layer
  `Gal(E/ℚ(√-D))` ⊂ `(ℤ/5040)ˣ`, which is abelian and not cyclic. `IndexTwo`/`Intertwiner`/`Invariance` do one index-2 step;
  a cyclic step of order 3 or 4, and the obstruction in `H²` of a non-cyclic quotient, are not in the record.
- **(E2) unramified at 2, 3, 5, 7** and `ShellInertia` at the four (open; another agent works on
  `Vendor/Whole/Dec15/ShellInertia/`).
- **(E3) `Mend ρ`**, the traces at `p ≢ 1 (mod 5040)`. With (E1)–(E2) it is equivalent to Deligne's representation
  (unramified at the shells) existing; it is not produced by uniqueness.

On the mass-congruence side, `mend_of_single_character` (Dec 14) still needs its (a) a `ρ` woven to the genus's matter
trace `t` at every prime and (b) `t = χ τ` for one character. `twists_of_agree5040` would give a relation of type (b)
between two representations agreeing over `ℚ(ζ₅₀₄₀)`, but `t = χ τ` at `p ≢ 1 (mod 5040)` needs a representation with
traces `τ` there, which is `DeligneDelta` again.

## grh-compact: which representations it proves, over which fields

Read: `Lib/GaloisRep/Main/SphericalAllRanks.lean`, `AttachedDefs.lean`, `Lib/General/NumberTheory/UpsilonValues.lean`,
`Lib/Adelic/Adeles/CoprimeValuation.lean:215–245`, `Lib/ClassField/Chebotarev/FrobeniusFilter.lean:20–70`,
`Lib/Weil/Unramified/SphericalHecke.lean:120–150`, `Lib/Adelic/Unitary/SpaceDefs.lean:310`; and the 14 December reading
(`plans_2026-12-14/proof_stitch/NOTES.md` §6), which this agrees with.
- `sphericalCompat_std` (axioms standard, `plans_2026-12-13/rho_delta/axioms_port.out`): for a CM field `E` (an abstract
  `[Field E] [EmbeddedNumberField E] [CMType E]`) with `WeilData E` (which extends `StablyUnram E`: `E` contains a primitive
  5040th root of unity; plus `ȷ`, a self-dual idele `α` and a splitting character `υ`), every eigenform `f` on the
  standard definite hermitian space `stdSpace E n` (`U(n)` relative to `E/E⁺`, forms on `G_f`, a Hecke polynomial `P_w` at
  almost every split place `w` of prime norm, `IsEigenform`) has an `Attached` `r : Gal(Ω/E) →* GL_n(ℚ̄_ℓ)`: continuous,
  semisimple (`IsTraceNondeg`), and for each `η > 0`, at "most Frobenii" (`mostFrobenii`: Frobenius data at almost all
  places of prime norm, i.e. degree one over `ℚ`), the characteristic polynomial of `r` at geometric Frobenius is within
  `η` of `ι(P_w)`; at a spherical place, `P_w` kills geometric Frobenius.
- Fields: only CM fields containing `μ₅₀₄₀`. Instances of `WeilData` in the port: `New.Data.WeilDataOfE`
  (`Parameters.instWeilDataE`, the GRH proof's tower field) and `nonempty_weilData_of_unramified` (extensions of a
  `WeilData` field). None for `ℚ(√-D, ζ₅₀₄₀)` is constructed.
- So `UnitaryHolonomy5040 ℓ U` (`U : UnitaryGenus D`, over `ℚ(√-D)/ℚ`) is **not** grh-compact's theorem in the form it is
  proved, despite its docstring: it needs (a) base change from `U(n)` over `ℚ(√-D)/ℚ` to `U(n)` over `E/E⁺`, which
  grh-compact does not have from `ℚ(√-D)`; (b) the class set and neighbour counts of `stdSpace E n` built as a
  `UnitaryGenus`, with `IsUnitaryEigen` (one operator per `p`) upgraded to `IsEigenform` (all `T_{w,j}`); (c) exact traces
  at every Frobenius element over `p ∤ 2Dℓ·5040`, where `Attached` gives approximate characteristic polynomials at most
  Frobenii. **Stopped on this node** for those reasons; no theorem connecting it was written.

## `UnitaryTransfer`: what a real statement needs (not proved, as briefed)

`UnitaryTransfer G U := U.rank = G.rank ∧ ∀ f a, IsHeckeEigen G f a → ∃ g b, IsUnitaryEigen U g b ∧ ∀ p split, b p = a p`.
`UnitaryGenus` and `GluedGenus` are data, so a degenerate `U` can satisfy it: `transfer_rank8` uses the one-class
`unitaryE8` whose neighbour counts are copied from `E8`. Nothing here discharges a node that way. A real statement needs:
1. **Lattices.** `U` must be the genus of the hermitian lattice `L ⊗ 𝒪_E` (`E = ℚ(√-D)`) for an actual even unimodular `L`
   of the orthogonal genus: classes of that hermitian genus, `aut` their automorphism orders, and `nbr p` the hermitian
   `𝔭`-neighbour counts at a split `p = 𝔭𝔭̄`. The record has lattices only for `E8` (`RH.AbsoluteShtuka.e8 = cA`); no
   `GluedGenus` or `UnitaryGenus` value carries Gram matrices.
2. **The normalization.** On paper (not checked in Lean): at a split `p`, `U(n)(ℚ_p) ≅ GL_n(ℚ_p)`, and the `𝔭`-neighbours of a
   lattice are its index-`p` sublattices on one side, `(pⁿ − 1)/(p − 1) = 1 + p + ⋯ + p^{n−1}` of them. So the constant
   function of the hermitian genus has eigenvalue `1 + ⋯ + p^{n−1}`, while the orthogonal photon is
   `1 + ⋯ + p^{n−2} + p^{n/2−1}`. The transfer cannot send photon to photon with `b p = a p`. In Satake terms the
   orthogonal `T_p` eigenvalue is `p^{n/2−1} tr ψ(Frob_p)` and the unitary `T_𝔭` eigenvalue `p^{(n−1)/2} tr ψ_U(Frob_𝔭)`,
   so matching parameters differ by `√p` and a twist by an algebraic Hecke character of `E` (the conjugate-symplectic
   character of even rank). A real `UnitaryTransfer` must carry that normalization; `b p = a p` with rational `a`, `b`
   is, on this reading, not satisfiable by the real genera. This should be checked against the literature (Mok,
   Kaletha–Mínguez–Shin–White for the unitary side; Chenevier–Lannes for the orthogonal one) before the node is used.
3. **The transfer itself**: Arthur's transfer `SO_{8k} → GL_{8k}` and descent to `U_{8k}` (Mok/KMSW), with the
   identification of eigen-systems at every split `p`. Not in the record or in either port.

## Proved, cited, identified

**Proved** (standard axioms): everything in the theorem tables, as implications from their stated hypotheses.
`quadraticDescent_zero`, `quadraticDescent_one`, `span_eq_top_of_trace_eq`, `frob_mem_galE`, `exists_galE_of_frob`,
`cyc_surjective`, `exists_galChar`, `exists_twist_conj_of_normal`, `twists_of_agree5040`, `galE5040_normal`,
`reducibleDescent_one` have no hypotheses beyond their data.

**Hypotheses that remain** (named, open): `UnitaryTransfer` with `UnitaryHolonomy5040` or `UnitaryHolonomyAt`;
`Twist5040` (existence); `ReducibleDescent`; on the rank-16 route, the shell extension (E1)–(E2), `ShellInertia`, and
`Mend` (E3).

**Cited**: that Deligne's representation is unramified at 2, 3, 5, 7 for `ℓ ∉ {2, 3, 5, 7}` (only in the docstring of
`DeligneDeltaShells`; no theorem uses it as a fact).

**On paper only, not Lean:**
- the normalization mismatch of `UnitaryTransfer` (above);
- `Twist5040 ℓ G` is not true for every data genus: its premise `HasGaloisRepOn5040` only sees `a` at `p ≡ 1 (mod 5040)`
  (all Frobenius elements in `Gal(ℚ̄/ℚ(√-D, ζ₅₀₄₀))` lie there), while a two-class data member of `Shtuka 2` can have any
  second eigenvalue `2a_p − N_p` at the other primes. So `Twist5040` is a statement about the genus's eigenvalues at
  `p ≢ 1 (mod 5040)`, not a consequence of the premise;
- `StronglyIrreducibleAt` fails for the rank-16 matter `Δ ⊗ (1 ⊕ ε ⊕ ε² ⊕ ε³) ⊕ ε⁴ ⊕ ⋯ ⊕ ε¹⁰ ⊕ ε⁷` (a sum of pieces) and for
  the rank-24 matter parameters; so at the ranks the record knows, `ReducibleDescent` is the case that carries the
  content. It holds for the tempered stable parameters expected at large rank (open image).

## Where I stopped and why

- **The reducible case of `QuadraticDescent`** (`n ≥ 2`, no strongly irreducible reference field): it needs Clifford
  theory for a semisimple `ρ₀` over `ℚ(√-D₀)` (each constituent self-conjugate, extended with its own sign, or paired
  with its conjugate and induced), with the signs fixed constituent by constituent against the other fields, including
  constituents that are themselves induced from a biquadratic field. The port has a pseudocharacter-to-representation
  theorem (`exists_rep_of_pseudo`, `FibreSum.lean:140`), but the glued trace is determined only on the union of the
  `Gal(ℚ̄/ℚ(√-D))`, which misses the complex-conjugation coset; building it there is the reducible case again.
- **grh-compact**: stopped early (above): base change, the genus as grh-compact's class set, and exact traces are each
  missing.
- **`Twist5040` existence and `DeligneDelta`**: only uniqueness is reachable from the record's pieces; the coordinator's
  correction agrees.
