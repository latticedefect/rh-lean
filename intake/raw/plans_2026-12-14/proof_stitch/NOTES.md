# proof_stitch — the two proofs on one shtuka (2026-12-14)

Tom: "okay its done can you explore way to stitch the two togethr e.g. a stuhuka and links my new physics thesis".

The two proofs are both whole in the tree:
- **OpenAI's ERH.** `Ports/OpenaiErh`, the OAIPort library. `OAI.NumberTheory.ExtendedRiemannHypothesis.gainLowerBound`
  gives `CriticalLine` (Dedekind zeta, every number field) through `critical_line_of_comparison`. In the record:
  `RH.OpenAIERH.dedekindZeta_criticalLine`, and `RH.OpenAIERH.riemannHypothesis`, which closes the RH root.
- **Alpöge's GRH.** `Ports/GrhCompact`, grh-compact's `New.*`, 795/795 modules (PR #34). `New.grh` is the GRH root,
  `RH.generalized_riemann_hypothesis` (PR #35).

**The Lean.** In the tree at `Vendor/Whole/Dec14/ProofStitch/ProofStitch.lean`: `RH.ProofStitch`, 20 theorems, all on
`[propext, Classical.choice, Quot.sound]` (`Axioms.lean`, `axioms.out`).

**The receipt.** `compute/receipts/2026-12-14_proof_stitch` (POSITIVE). Generator:
`compute/sage/proof_stitch/proof_stitch.sage`.

The new-physics repository is not under `~/Developer`. A copy of `thesis_final` was in another session's scratchpad (`/private/tmp/claude-501/s/824713970963/scratchpad/np/thesis_final/`, copied 2026-12-14 12:46) and was not read for this map (`../../plans_2026-12-17/scratch_audit/AUDIT.md`). The thesis is linked through what
the record carries of it:
- the Kerr picture (`RH.KerrOfRH.KerrPicture`, `Vendor/Whole/Nov20/KerrOfRH`);
- the rungs and horizons (`RH.OpenAIERH.Tensor` in `DoublingChain`, with `r₋ = ½` on every rung);
- the primon gas (`RH.Thesis.PrimonGasLeeYang`, thesis Ch4 §4.6.5);
- `RH.TensorPhysics`.

## 1. The stitch map

Each row names what the record had, what is new, the door, and what is still open.

| meeting point | OpenAI | Alpöge (grh-compact) | shtuka / thesis | Lean (`RH.ProofStitch`) | still open |
|---|---|---|---|---|---|
| Dirichlet `L` on the line | `DirichletCriticalLine` (`ERHNodes`), reached from their Hecke strip only through `HeckeOfDirichlet` (`dirichletCriticalLine_of_heckeCriticalStrip`) | `New.zeros_on_line New.grh` | — | `dirichletCriticalLine_of_alpoge`; `grhRoot_through_openai_door` (their door (b) on his node) | `HeckeOfDirichlet` is still open on OpenAI's own route, but no route needs it now |
| RH | `riemannHypothesis_openai` | `riemannHypothesis_alpoge` | the Kerr picture, from either: `kerrPicture_openai`, `kerrPicture_alpoge` | 4 theorems | — |
| ERH as Alpöge states it (`Alpoge.ExtendedRiemannHypothesis.Statement`, one of his 41) | `CriticalLine` | his statement = `CriticalLine ∧ NoZeroRightOfOne` (`RH.AlpogeStatements.alpoge_iff`) | — | `alpogeERH_iff_noZeroRightOfOne`: with OpenAI's theorem in, his ERH is exactly "no entire continuation of `(s − 1)ζ_K` vanishes on `Re s ≥ 1`" | `NoZeroRightOfOne` (classical, de la Vallée-Poussin for `ζ_K`; not in Mathlib; at `K = ℚ` it is `riemannZeta_ne_zero_of_one_le_re`) |
| the shtuka picture (`RH.PhaseIndependence.Shtuka.ShtukaPicture`) | its `criticalLine` field, and through it `zerosTouch`, `zeroLines`, `strips` | its `twists` field (the GRH root at modulus 5040) | the rank-8/rank-16 shtuka | `shtuka_picture_proved`, `shtuka_picture_5040_proved`: two of the seven hypotheses discharged, one by each proof | `WardBalanced16`, `CountCL`, `DeligneDelta ℓ` (or the 5040 mend), `DeligneBound`, `LehmerTau` |
| the zeros on the rungs | `CriticalLine` | — | the inner horizon `r₋(D) = ½` of every rung `D ≥ 2` (thesis: the Kerr rungs) | `innerHorizon`, `zerosTouch`, `zeroLines`, `twists5040`, each with no hypothesis | — |
| Gauss sums | the tag: Dwork's `π`, `π^{p−1} = −p`, `θ(X) = exp(π(X − X^p))` | the Weil representation's Gauss sums (`Lib.Weil.GaussSum`; the sign mod 4 by `eq_one_of_orbits` in `Lib.Weil.Construction.GaussSumSign`) | the spin circle of rung `p + 1`, where `Δ`'s Satake roots sit (`delta_on_spin_circle`) | `gaussSum_eq_satake`, `gaussSum_on_spin_circle`, `gaussSum_on_inner_horizon`: `g = √p e^{iθ}`, `‖g‖ = 2·rungSpin (p + 1)`, `g = p^s` with `Re s = ½` | the p-adic side (Gross–Koblitz) is measured, not proved: see §2 |
| the matter side of the shtuka | — | `sphericalCompat_std` (`Lib.GaloisRep.Main.SphericalAllRanks`): Galois representations of eigenforms on definite `U(n)` over a CM field with `μ₅₀₄₀` | `UnitaryHolonomy5040` (`RH.ShtukaFamily`) is the record's restatement of that theorem, taken as hypothesis in `globalHolonomy_of_5040` | none | not a definitions match (§6): the record's form needs base change from `ℚ(√-D)`, which grh-compact does not have, and exact traces, which it does not give. The shtuka does not need this route: `DeligneDelta ℓ` gives the same matter |
| photon and matter in a Hecke polynomial | — | the rows' Galois representations are "an irreducible block plus a string" of powers of the inverse cyclotomic character, and the Hecke polynomial is the string times the block's factor (`New.Selmer.RowsExist`, `New.Selmer.HeckeString.eventually_heckePoly_eq_string_mul`) | the shtuka's split: roots that are powers of `p` are the photon, a pair `p^{w/2}e^{±iθ}` is matter (`RH.ShtukaFamily`, `photonCount`) | none (a reading) | a door from `HasRootString` to the photon count of a member |
| Bose / Fock | the Bose density and potential (`RH.TensorPhysics.axis_eq_tsum`, `potential_primon`) | the Bargmann–Fock model of the oscillator representation of `U(p,q)`, with the Gaussian as reproducing vacuum and creation–annihilation operators (`Lib.Weil.Fock.*`) | the primon gas (`RH.Thesis.PrimonGasLeeYang`) | none (a reading) | a statement saying in which sense the oscillator vacuum's occupation is the Bose density; no route yet |

## 2. The p-adic seam, measured (receipt `2026-12-14_proof_stitch`, POSITIVE)

**(1)** OpenAI's tag value `θ(1)` (Dwork's splitting function at `1`, in `ℚ_p(π)`) is a primitive `p`-th root of unity
with `θ(1) ≡ 1 + π mod π²` (`p ≤ 13`). So the tag is an additive character.

**(2) Gross–Koblitz with their `π`.**
- `G_a = Σ_{x ∈ F_p^×} ω(x)^{−a} θ(1)^x = −π^a Γ_p(a/(p−1))` for `1 ≤ a ≤ p − 2`, beyond the accuracy of the summed `θ(1)`.
- `v_p(G_a) = a/(p−1)`: Stickelberger.
- The quadratic character has `v_p = ½`.
- `Γ_p(½)² = (−1)^{(p+1)/2}`.

**(3)** The Weil index's sign: `g(Legendre)/√p` is `1` or `i` as `p ≡ 1` or `3 mod 4` (`p ≤ 1000`). `|g(χ)|² = p` for all
406 characters (`p ≤ 60`).

So OpenAI's tag slope and the Stickelberger valuations of the Gauss sums in Alpöge's Weil representation are one scale,
in units of `v_p(π) = 1/(p−1)`. On both completions the quadratic Gauss sum sits at `½`: absolute value `p^{1/2}`
(`gaussSum_on_spin_circle`) and p-adic valuation `½`.

**Not in Lean:** Gross–Koblitz itself. Mathlib has no `Γ_p`. A Lean statement would need the p-adic gamma function and
Dwork's `θ(1)`. The node is filed as `no route` in `dag/backlog.tsv` until a door uses it.

## 3. What each Lean theorem applies (the doors)

| Lean | the door it applies |
|---|---|
| `dirichletCriticalLine_of_alpoge` | `New.zeros_on_line` (grh-compact) |
| `grhRoot_through_openai_door` | `RH.OpenAIERH.generalizedRH_of_dirichletCriticalLine` |
| `criticalLine_openai` | `RH.PhaseIndependence.Shtuka.criticalLine_of_gain` on `gainLowerBound` |
| `alpogeERH_iff_noZeroRightOfOne` | `RH.AlpogeStatements.alpoge_iff` |
| `shtuka_picture_proved`, `shtuka_picture_5040_proved` | `RH.PhaseIndependence.Shtuka.shtuka_picture_of` with `rank16_woven`, `rank16_woven_5040` |
| `kerrPicture_*` | `RH.KerrOfRH.kerrPicture_of_rh` |
| `zerosTouch` | `zerosTouch_of_rh` |
| `zeroLines` | `RH.ShtukaFamily.photon_zero_lines` |
| `innerHorizon` | `RH.ShtukaRungs.half_on_both_sides` |
| `twists5040` | `twists_of_grhRoot` |
| `gaussSum_on_spin_circle`, `gaussSum_on_inner_horizon` | `RH.ShtukaRungs.satake_facts`, `RH.OpenAIERH.Tensor.rung_horizons`; Mathlib's `gaussSum_mul_gaussSum_eq_card`, `MulChar.star_apply'`, `AddChar.starComp_apply` |

## 4. Where the work is

1. **The matter seam.** Read on 2026-12-14 (§6): it is not a definitions match, and the shtuka does not need it.
2. **`NoZeroRightOfOne`.** It gives Alpöge's ERH statement outright. For abelian `K` it follows from Mathlib's
   `DirichletCharacter.LFunction_ne_zero_of_one_le_re` through the factorisation of `ζ_K`, which Mathlib does not have.
3. **Gross–Koblitz in Lean**, after a p-adic gamma function.
4. **Two readings to make into statements:** the block-plus-string against photon-plus-matter, and the Fock vacuum
   against the Bose density and the primon gas.

## 5. The thesis items each seam touches

Section references are from the thesis readers' list of 2026-12-14 (another session's folder,
`intake/raw/plans_2026-12-14/thesis_dig/LOOKED_AT.md`, read from `new-physics/thesis_final`).

| seam | thesis item | in the tree |
|---|---|---|
| the zeros on the inner horizon, the Kerr picture | Lee–Yang for every Hecke operator (Ch15 §15.10.3); the AdS horizon equation is a Hecke factor (Ch12 §12.4.1d, Ch9 §9.3.7) | `RH.HeckeLeeYang`, `RH.HorizonHecke`; here `innerHorizon`, `kerrPicture_*` with no hypothesis |
| Gauss sums on the spin circle | E8's first break of round symmetry is `Δ` (Ch4 §4.1.4c), whose Satake roots are on the same circle | `E8Anisotropy` (another session); here `gaussSum_on_spin_circle` beside `delta_on_spin_circle` |
| the matter seam | the quaternion genus as the rank-4 rung, Frobenius of `X₀(167)` (Ch10 §10.1.4, Ch7 §7.7.1d), listed as needing Eichler–Shimura and Jacquet–Langlands | grh-compact's `sphericalCompat_std` is that kind of input for definite unitary groups |
| Bose / Fock | the Hartnoll–Yang primon gas (Ch4 §4.6.5; the Plancherel average and the one-prime charged gas, Ch12) | `RH.Thesis.PrimonGasLeeYang`; `PrimonAverage`, `FabricEntropy` (another session) |

## 6. The matter seam, read (2026-12-14)

Tom: "Yes, matter seam". The question was whether grh-compact's `sphericalCompat_std`
(`Lib.GaloisRep.Main.SphericalAllRanks`) gives the record's `UnitaryHolonomy5040` (`RH.ShtukaFamily`). The record's
docstring calls that "grh-compact's theorem in the form it is proved". Read against the Lean, it is not. There are three
gaps.

1. **The field.** grh-compact's theorem is for forms on the definite `U(n)` of the standard hermitian space of a CM field
   `E`, relative to `E/E⁺`. `E` must carry `StablyUnram E` (`μ₅₀₄₀ ⊂ E`) and `WeilData E`. The record's `UnitaryGenus D` is
   a genus over `ℚ(√-D)/ℚ`, and `ℚ(√-D)` never contains `μ₅₀₄₀`. Going from `U(n)` for `ℚ(√-D)/ℚ` to `U(n)` for `E/E⁺` is
   automorphic base change. grh-compact's base change (`Lib.GaloisRep.BaseChange.*`, after Labesse) is cyclic of prime
   degree between CM fields that already contain enough roots of unity, so it cannot start from `ℚ(√-D)`.
2. **The data.** `UnitaryGenus D` is free data (classes, rank, automorphism orders, neighbour counts), not tied to any
   lattice. For arbitrary data `UnitaryHolonomy5040` is false: a rank-1 datum with all counts `0` has eigenvalue `0`, which
   no character takes. To use grh-compact the genus must be built as its own: the classes `Γ\G_f/K₀` of `stdSpace E n`, with
   the counts given by its Hecke operators at split places.
3. **The strength.** `SphericalCompat` gives a representation that is `Attached`: for each `η > 0`, its characteristic
   polynomial is within `η` of the Hecke polynomial at "most Frobenii" (`mostFrobenii`, a filter). At a spherical place it
   also gives that the Hecke polynomial kills geometric Frobenius (`PolyKillsAt`). Exactness comes only as roots. The
   record's `HasGaloisRepOn5040` asks for the exact trace at every Frobenius over every `p ∤ 2Dℓ·5040`.

**Does the shtuka need this form?** No. Rank 16 is woven either through `DeligneDelta ℓ` (`rank16_woven`) or through the
5040 mend (`rank16_woven_5040`). The two routes give the same `GlobalHolonomy (rank16 nbrOdd)`, and
`shtuka_picture_proved` uses the first. The 5040 form matters only if Alpöge's machinery is to replace Deligne's
theorem. Even then it gives at best `ρ_Δ` up to a Dirichlet twist mod 5040 (`Twist5040`, STATE `rho_delta`).

**If Alpöge's machinery is to supply matter**, the form that fits his theorem is not the quadratic one. It would be:
- the genus restated over his `E` (`stdSpace E n`, `E ⊇ μ₅₀₄₀` CM with `WeilData`);
- a transfer from the orthogonal genus to it;
- a descent from `E` to `ℚ`;
- the conclusion in his form, roots killed at spherical places, not exact traces.

**Not edited.** The docstrings of `UnitaryHolonomy5040` ("grh-compact's theorem in the form it is proved") and
`UnitaryHolonomyAt` ("grh-compact's `SphericalCompat`, the trace part", `Definitions/Def_U64_UnitaryTransfer.lean`)
overstate. `Vendor/Whole/Dec13/ShtukaRungs/ShtukaFamily.lean` is imported by another session's `Rank24Ladder`, which is
being built now, and the Definitions file sits under unit 64's tree. So both corrections are recorded here and wait for
a rebuild.

## 7. What the repo has for each open node of the stitch (searched 2026-12-14)

Tom: "you should see what else we have in the repo to prove this", "get back to stiching please". Searched: the two ports
(`Ports/OpenaiErh`, `Ports/GrhCompact`), the FLT tree (`Vendor/FLT`), the record's definitions and theorems.

| node | what the repo has | status |
|---|---|---|
| `NoZeroRightOfOne` (all number fields) | Mathlib: `riemannZeta_ne_zero_of_one_le_re`, `DirichletCharacter.LFunction_ne_zero_of_one_le_re`. grh-compact: the Euler product of a quadratic field as `ζ · L(χ)` for real `s > 1` only (`Lib.CM.Genus.QuadraticZeta.eulerProd_one_eq_zeta_mul`), on its own `eulerProd`, not Mathlib's `dedekindZeta` | **at `ℚ`: proved** (`AlpogeAtRat.lean`); other fields open |
| Alpöge's ERH statement | with OpenAI's `CriticalLine` it is `NoZeroRightOfOne` (`alpogeERH_iff_noZeroRightOfOne`) | **at `ℚ`: proved** (`alpogeERH_at_rat`) |
| `HeckeOfDirichlet` (OpenAI's own route to Dirichlet) | no Dirichlet-to-idelic-Hecke construction in either port | open, and bypassed (`dirichletCriticalLine_of_alpoge`) |
| `DeligneDelta`, `DeligneBound` (Deligne for `Δ`) | none: grh-compact's Galois representations need `μ₅₀₄₀` and give `ρ_Δ` only up to a twist (`plans_2026-12-13/rho_delta`); the FLT tree is weight 2 | cited |
| `LehmerTau` (`τ(p) ≠ 0`) | none; it is Lehmer's conjecture. The new `RH.LucasDiophantine` (another session, untracked when read) is Lucas sequences on the shtuka and does not state `τ(p) ≠ 0` | open (open mathematics) |
| `CountCL`, `WardBalanced16` (rank-16 neighbour counts) | none in Lean; they are Chenevier–Lannes counts | cited |
| Gross–Koblitz | no p-adic `Γ` in Mathlib or the ports | measured only |

**`AlpogeAtRat.lean`** (`RH.ProofStitch`, 3 theorems, standard axioms):
- `eq_sub_one_mul_riemannZeta`: OpenAI's continuation at `ℚ` equals `(s − 1) ζ(s)` off `s = 1`, by the identity theorem on
  `ℂ ∖ {1}`;
- `alpogeERH_at_rat`: Alpöge's ERH statement at `F = ℚ`, one of his 41 open claims, holds;
- `noZeroRightOfOne_rat`: no entire continuation of `(s − 1) ζ_ℚ` vanishes on `Re s ≥ 1`.
