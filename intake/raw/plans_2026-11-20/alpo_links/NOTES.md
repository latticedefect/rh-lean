# alpo_links — the alpo.ge Lean tree's proof path against ours (2026-11-20, read only)

Tom: "look at our proof paths and route and compare the missing link". Source: `https://alpo.ge/remark.pdf` (4 pages, a claim
of RH and GRH formalized in Lean "without assumptions") and its Lean tree `lean.tar.gz.part01..14` (downloaded by Tom into
`.lake/alpo/`, gitignored; extracted to `.lake/alpo/x/lean/`; never built or run here). Tom: "it compiles but I don't want to
run it" — not verified here.

## Audit (static)
175,187 files, 751,497 theorems; toolchain `v4.33.1`, Mathlib `0df444a` (ours exactly); lakefile TOML. No `axiom`, `sorry`,
`sorryAx`, `native_decide`, `unsafe`, `extern`, `implemented_by`, `#eval`, `skipKernelTC`; nothing redefines
`RiemannHypothesis`. Build-time code: five `run_cmd` (tactic-suggestion deny list), `cpt_copy_thms` (re-adds renamed copies
through `addDecl`, kernel-checked), three tactic `elab`s, 22 tactic macros; no file, process or network access ("`IO.`" is a
namespace of theirs).

## Their path (top layers, read)
- `Main.riemannHypothesis : RiemannHypothesis := rhOfAll` ← `Formalism.VW.rh_of_every` ← `UpperTheory.EveryCharacter`
  (GRH for every Dirichlet `L` on `Re s > ½`) ← `everyCharacter_of_row galoisLocalGlobalStrong_recParameter`.
- `every_character_of_literature_of_vWin (O : OpenLiteratureStatements) (hV : VWin)`; `O` is filled with proved terms.
- `VWin = ∀ ψ : PChar, VWinAt ψ 401`; `VWinAt`: for each window `x ∈ [Y, Y²]` and page `e` with `2^e ≈ x^{2+8ε}`, auxiliary
  primes `q ≡ 3 (8)`, `d ≡ 7 (16)` (`WinPair`, every small odd prime divides `d + 1`), and every number field `E` cut out of a
  cyclotomic field with `2^{e+2} | N` (`IsChiField`): `VVle E ⌊x^Ct⌋ √(exp(x^ε))` — the Galois-cohomology (Ш) lengths of the
  Tate twists `1 ≤ e < t` are finite and `Σ_{l∈S} log l · Σ_e shaLen ≤ √(exp(x^ε))`. The tower in `e` is the 2-power cyclotomic
  (Iwasawa) tower; the file imports `ExplicitFormulaErrorOfHostConditions`: an explicit formula whose error is bounded by
  these lengths.
- `galoisLocalGlobalStrong_recParameter = galoisRepresentations_of_thetaLift tLiftK`; `TLiftK`: theta lifts over a CM field
  `E` with base its maximal real subfield, Hermitian dimension `n` to skew-Hermitian dimension `d` (unitary dual pairs).
- Remark's timeline item 2: `D^p ≡ 0` on a CM curve for `p` inert in `K` (the Stepanov multiplicity at a supersingular
  reduction); item 8: iterated theta lifts `U(X₀) → … → U(X_m)` win multiplicity `m ~ √X`.

## Against ours
| ours | theirs | link |
|---|---|---|
| live path: `weilForm` at every level (`widen_core_ge_three`) | no level-by-level positivity; zero-free right of ½ per character | both from the explicit formula |
| Brandt tower: definite quaternion algebra over ℚ at level `p`; `sector_split` used `p ≡ 2 (3)`, CM disc −108 | CM curve with `p` inert in `K` (`D^p ≡ 0`) | `p` inert in `ℚ(√−3)` is our `p ≡ 2 (3)`; the supersingular reductions of a CM curve at `p` are the Brandt module at `p` (Deuring) |
| icosians: definite quaternion algebra over `ℚ(√5)` | `TLiftK`: unitary groups over CM `E` / real `F` | `ℚ(√5)` is the real subfield of `ℚ(ζ₅)`; a definite quaternion algebra containing `E` is `U(2)` of `E/F` (up to isogeny): our objects are the rank-2 case of their tower |
| Brandt latch: spectra of one tower at growing level; fails by equidistribution (`born_floor_sage`, spread 279) | multiplicity raised along a chain of lifts of growing rank | they grow the rank (`m ~ √X`), not the level |
| Stepanov chase (`plans_2026-11-03/stepanov_chase`): over ℚ "not a count" (`LIVE_PROOF.md`) | the count is the Ш lengths of Tate twists over the 2-power cyclotomic tower, finite and bounded | the missing count |

## The missing link, in one line
Our routes reach the explicit formula and the definite quaternion side (Brandt at `p ≡ 2 (3)`, icosians over `ℚ(√5)`), but
never build a Stepanov auxiliary with multiplicity, and have no nonnegative count over ℚ. Theirs supplies both: multiplicity
from the CM curve's `D^p ≡ 0` at inert `p` (our Brandt primes) lifted along definite unitary theta lifts of growing rank, and
the count from Galois-cohomology lengths over the 2-power cyclotomic tower (absent from our record: "Iwasawa" 0 hits,
"theta lift" 1 hit).

## Not read
Below these layers: the Ш bounds' proofs, `TLiftK`'s proof, `PublishedInputs` (475
files), the Stepanov determinant itself. Nothing here is built or run.

## Read 2026-11-21: where the tree's cancellation enters (Tom: "we shoud really change the brandt towers to Iwasawa towers", "via the iconsin")
Text only, `.lake/alpo/x/lean/src`. `Formalism/SharpRestriction/RamificationFrobenius/TotientGaloisClasses/ExplicitFormulaErrorOfHostConditions.lean`
(168 lines): `EAtH` (`:144`) has the field `bdG : H.BoundedCharsPointwise Λ.KEPT x eps`, the host characters' sums
`‖GP ψ x‖ ≤ x^{1/2+ε}` (GRH strength for the host; our `RH.AlpoSkeleton.Core.host_on_windows`), and
`EAtH.explicit_formula_error_of_host_conditions` (`:155`) only repackages `HostConditions`, taking `bdG` from its field `c1`.
`HostConditions` (`TotientGaloisClasses/Analytic.lean`; also `QuadraticCharacters/A0InfStabilizerTrivial.lean`) has
`c : Q.BoundedCharsPointwise ∨ Q.BoundedCharsMeanSquare`, where `BoundedCharsMeanSquare` (`QuadraticCharacters/ExceptionalCharacterCondition.lean:41`
ff.) is `Σ_{ψ ∈ bounded} ∫_{X^{1/J}}^{X} ‖GP ψ y‖² y^{−1−2ε} dy/y ≤ 1`: a mean square over the family of host characters, the
large-sieve type of cancellation across a family. Reading: the tree's cross-family cancellation is that mean square (a good host
at each `x`), and the level's bound then rests on the per-unit inequality, which `VWin` (Ш lengths over the 2-power cyclotomic
tower) is meant to supply. Not read: who proves `c` (the `supplyChi` chain, `QH.pairEx`, `MeanSquareBounds/pairEx.lean:112`) and the
Ш-length proofs.

## Read 2026-11-21: the UnitLink side and the top of the tree (Tom: "Read their UnitLink"; text only)
- The top (`Development/AutomorphicArithmetic/CharacterBoxes/MainConclusion.lean`, 14 lines): `everyCharacter_of_row h :=
  every_character_of_literature_of_vWin ⟨h, recTExists, h⟩ (vwin_of_row h)`, with `h = galoisLocalGlobalStrong_recParameter`.
- `OpenLiteratureStatements` (`ThetaCorrespondence/ThetaPairLifts/ThirdPlaceSeries/EveryCharacterOfLiteratureOfVWin.lean:215`) has
  three fields only (`caraianiLocalGlobalDual : Row`, `localLanglandsExists : RecTExists`, `galoisRepOfPolarizedPairLit : Row`);
  the eighty "published" statements (Bloch–Kato local, Bhatt–Scholze, Caraiani, local Langlands, Deligne–Ribet, …,
  `:219–295`) are theorems derived from it, and `every_character_of_literature_of_vWin` (`:810`) feeds `VWin` into
  `every_character_of_theta_integrals_local_matching`. So the literature layer and `VWin` both rest on one statement.
- That statement, `Row0b` (`Foundations/GaloisRepresentations/TypeConditions/WeightsConjBis.lean:69`): for every CM field `E`,
  prime `l`, `a ≥ 1`, every regular algebraic polarized cuspidal `π` of `GL_a` over `E` has a continuous `l`-adic Galois
  representation with the properties `PropsB` (semisimple, local–global compatible away from `l`, weights, crystalline with
  Hodge–Tate weights). In the literature this is Harris–Taylor, Shin, Chenevier–Harris, Caraiani, proved through Shimura varieties.
  Here: `galoisRepresentations_of_thetaLift (up : TLiftK) := galoisLocalGlobalStrong_of_geometry_lift geoOne_holds up`
  (`…/IntegralStructures/GaloisRepresentationsOfThetaLift.lean:6`), with `TLiftK` (`…/ThetaParseval/HalfIndexLattices/TLiftK.lean:12`:
  theta lifts of automorphic representations of unitary groups from rank `n` to every large `d`) proved as `tLift_holds_k`.
- The objects are not empty by definition: `CuspSub` (`AbelianVarietyTheory/Definitions/GlobalTwisting/DifferentiableAtChart.lean:382`)
  is a nonzero irreducible stable subspace of cusp forms; `IsRegAlg` (`:687`), `PolarizedPair` (`GaloisGeometry/DualIsConjByOne.lean:53`)
  are the standard conditions. Whether `Row0b` holds rests on `tLift_holds_k` and `geoOne_holds`, not read.
- Reading: the whole claim funnels through the construction of Galois representations from automorphic forms over CM fields,
  obtained here from theta lifts and one geometric input; that is the place an audit (or a build with `#print axioms` on
  `Row0b`, `TLiftK`, `geoOne_holds`) has to look first.
