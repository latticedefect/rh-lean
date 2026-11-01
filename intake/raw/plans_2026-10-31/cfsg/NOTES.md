# CFSG cherry-pick (intake, not built)

Source: AxiomMath/CFSG (Apache-2.0, Lean v4.35.0-rc3), commit `69cb972f587a3ecc035e092253167ff2e303c962` (2026-10-27).
Target pin: Lean v4.33.1 / Mathlib `0df444a3`. Tom: "just cherry pick some stuff". Each file has a header with the source
paths, blob prefixes, the changes for the older Mathlib, and the `#print axioms` lines as comments. Fetched sources were
read end to end, never run; hashes of the local copies were checked against the GitHub blob shas.

Provenance caveat: the `CFSG/ThirdParty/QiuzhenCFSG/` files are themselves copied by AxiomMath/CFSG from
Qiuzhen-CFSG/CFSG (Tianjiao Nie and contributors, Apache-2.0, upstream commit `96b2a020...`). Credit both.

## Taken (all four compile with `lake env lean` and via lean-lsp diagnostics; every theorem: `[propext, Classical.choice, Quot.sound]`)

| File | Source (blob) | Statements |
|---|---|---|
| `A5.lean` | `ThirdParty/QiuzhenCFSG/Glauberman/DicksonClassification.lean` (bd8aa4af), `StronglyEmbedded/Catalog.lean` (006492ae), `ThirdParty/QiuzhenCFSG/GorensteinWalter/PSL2Cardinality.lean` (da61608a), `Quasithin/Background/DicksonPerfectSL2.lean` (d3980bbe), `.../DicksonPerfectPSL2.lean` (2d47a880) | `nonempty_psl2_five_equiv_alt : Nonempty (PSL(2, ZMod 5) ≃* alternatingGroup (Fin 5))`; `nonempty_mulEquiv_alternatingGroup_five` (finite simple, order 60); II.4.7 / II.8.25 degree-six lemmas; `sl2_card_formula`, `psl2_card_formula` (|PSL(2,K)| = q(q²-1)/2 for odd prime power q); `card_psl2_five = 60` |
| `S3.lean` | `GH74/M12/HypGroup.lean` (84ee9e60), `Quasithin/Vol2/Ch12Sec2H3.lean` (c254bf16) | `nonempty_gl2_mulEquiv_perm3 : Nonempty (GL (Fin 2) (ZMod 2) ≃* Equiv.Perm (Fin 3))`; `nonempty_mulEquiv_perm_three_of_card_six`; `card_GL2 = 6` |
| `A4S4.lean` | `ThirdParty/QiuzhenCFSG/Glauberman/DicksonSmallAlternating.lean` (49b98beb) | Huppert II.8.17(b): order 12 + four Sylow-3 ⟹ ≃* A₄; II.8.17(c): order 24 + four Sylow-3 + trivial centre ⟹ ≃* S₄ |
| `PSL2Line.lean` | `GH74/KGroups/PSL2.lean` (73297f73), Mathlib-only part | `ptEquiv : Fin (q+1) ≃ ℙ(F, F²)` from a bijection `Fin q → F`; `permHom_injective` (faithful action of PSL(2,F) on the q+1 points); `psl2_equiv_closure` (a generated permutation group of the right order is ≃* PSL(2,F)) |

Only one proof needed editing for the older Mathlib: `S3.lean` (`Nat.card_perm` is absent at our pin; replaced by
`Fintype.card_perm`, marked `PORT:`). Extra imports needed at our pin: `Mathlib.Tactic.NormNum.Prime`,
`Mathlib.Algebra.Field.ZMod` (the `Field (ZMod p)` instance). No statement was weakened.

## Not found in CFSG (searched by name and by type), so not ported
- PSL(2,3) ≅ A₄ and PGL(2,3) ≅ S₄ for Mathlib's `ProjectiveSpecialLinearGroup (Fin 2) (ZMod 3)` / `ProjGenLinGroup`.
  `A4S4.lean` ports the recognition lemmas that would give them; the remaining inputs (|PSL(2,3)| = 12 with four Sylow-3;
  |PGL(2,3)| = 24, four Sylow-3, trivial centre) are not in CFSG and would have to be proved here.
- PGL(2,5) ≅ S₅: not found.
- PSL(2,4) ≅ A₅ exists upstream (`LocalAnalysis/ComponentInitial/SmallLinearIsomorphisms.lean`, via CFSG's `LieModel` /
  `StatedClassicalModel` layer) but is wrapped in that infrastructure; not ported.

## Skipped, and why
- Dickson's classification, `huppert_II_8_27_dickson_psl2_subgroup_classification` in
  `ThirdParty/QiuzhenCFSG/Glauberman/DicksonClassification.lean` (7134 lines, 29 imports, plus about 20 sibling `Dickson*.lean`
  and Bender–Suzuki / Huppert files). It lists the subgroups H of PSL(2,F) (|F| = p^f) as: elementary abelian p-group,
  cyclic, dihedral, A₄, S₄, A₅ (with the congruence side conditions), p-semidirect-cyclic, PSL(2,p^m), PGL(2,p^m). That is
  the Platonic ladder, but it drags in large CFSG infrastructure. Too big for a cherry-pick; a separate decision.
  Its corollaries `dickson_prime_cases` / `perfect_subgroup_psl2_prime` (`Quasithin/Background/DicksonPerfectPSL2.lean`)
  and `perfect_subgroup_sl2_prime` (`DicksonPerfectSL2.lean`) depend on it and are skipped too.
- `Adapters/ProjectiveSpecialLinear.lean`, `StatedPSLTwo*.lean`: only translate between CFSG's `StatedClassicalModel`
  and Mathlib's PSL; no content for us (and `StatedPSLTwoSeven/Nine` pull in the certificate machinery).
- `Adapters/QiuzhenLegacy/Compat/G3/DicksonCounting.lean`: an elementary action-counting lemma
  (`|A|` divides `|E| - 1` for a fixed-point-free action), not a Dickson statement, behind a pile of unrelated Mathlib
  imports. `G1/DicksonSylowElementary.lean`: needs CFSG's `PSL2MatrixGroup` and the Huppert Sylow chain.
  `GorensteinWalter/PGL2TorusCentralizer.lean`: only the trivial lemma "odd |K| gives 2 != 0 in K" (no PGL(2) content).
  `G7/PSL2ProjectiveLine.lean`: a thin wrapper over the `ThirdParty` unipotent subgroup (`Multiplicative K ≃* ...`).
  `GroupTheory/PSL27Recognition.lean`, `GH74/Uniqueness/Bender/Psl2Subgroups.lean`: PSL(2,7)/Bender-type
  CFSG infrastructure (nine-plus CFSG-internal imports each).
- Note: the saved `cfsg_tree.txt` is truncated (no `ThirdParty/`, no `LocalAnalysis/ComponentInitial/`); the
  `ThirdParty` files were located through the GitHub contents API and code search instead.

## Dickson (added: `Dickson.lean`, one file, 16,324 lines)
Tom: "pull dickson with copy and paste and see what needs fixing". Source: same CFSG commit `69cb972f`. The whole CFSG-internal
import closure of `Glauberman/DicksonClassification.lean` (19 files, 15,933 lines, listed in the file header) plus the
`DicksonPerfectBasic` / `DicksonPerfectPSL2` corollary files (163 lines) and `PSL2Cardinality` (199) are concatenated in dependency
order, each as a `section` block; wrappers (`module`, `public`, `@[expose]`) and CFSG imports dropped. Compiles clean with
`lake env lean` (about 2.5 min) and with lean-lsp; `#print axioms` of `huppert_II_8_27_dickson_psl2_subgroup_classification`,
`..._with_subfield`, `dickson_prime_cases`, `perfect_subgroup_psl2_prime`, `overgroup_alternating_five_psl2_prime`:
`[propext, Classical.choice, Quot.sound]`. Statements verbatim. The stated theorem is over `PSL2MatrixGroup F` (an abbrev for
Mathlib's `Matrix.ProjectiveSpecialLinearGroup (Fin 2) F`), for a finite field `F` with `Nat.card F = p ^ f`.
Cost: 13 `-- PORT:` sites, all small. Imports 2 (one nonexistent Mathlib file dropped, `Alternating.Simple` added); changed
Mathlib signatures 4 (`isMulCommutative_closure` x2, `Subgroup.card_dvd_of_surjective` x2) plus 1 elaboration fix
(`IsSimpleGroup.comm_iff_isSolvable`); renames 2 (`isSolvable_of_subgroup_quotient` -> `isSolvable_iff_subgroup_quotient`);
backfills 2 (commutative implies solvable instance; `Perm (Fin 4)` solvable by a derived-series chain checked with
`decide +kernel`, replacing `alternatingGroup.isSolvable` / `Perm.isSolvable`) and their 2 use sites; 1 shim (`PSL2`,
`IsOddPrimePower`, to avoid `GorensteinWalter.Classification`'s 59-file closure). The 19-file Dickson core itself needed 4 edits (the Mathlib signature changes); everything else is in the corollary blocks.
Upstream raises `maxHeartbeats` in seven places and sets `backward.isDefEq.respectTransparency false` in nine; kept verbatim
(intake is not scanned; a Solution could not keep them).

Not ported: `perfect_subgroup_sl2_prime` (`Quasithin/Background/DicksonPerfectSL2.lean`). It needs `exists_lift`
(`LieType/CentralExt/SL2Lift.lean`), which needs `ker_eq_bot_of_mulEquiv_specialLinearGroup`, which needs
`CharacterTheory/Semidihedral/OddFieldSL2.lean` (Sylow 2-subgroups of SL(2,q) are generalized quaternion): 95 CFSG-internal
files, about 21,600 lines. Not a copy-and-paste job; a separate decision. (The easy support lemmas it also uses are available:
`sl2_isPerfect` follows from Mathlib's `Matrix.SL2.commutator_eq_top` with a = 2.)
