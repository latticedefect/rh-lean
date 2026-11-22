# The digest of the outside proof, against the path (2026-11-22)

*How close the record's path came to the route of the outside proof, read from its digest. A record, not a claim: the
grades below are a reading of statements, not Lean facts, and neither root of this repository is closed.*

Written on 2026-11-22, begun at `main` @ `79325249a`. Tom: "this is a digest of alpogee proof how close was I on the path";
§7–§10 answer his follow-up questions of the same day, and §11 says what this does not cover.

**What was read.** `paper/riemann_hypothesis.pdf`, end to end: 55 pages, title "Dirichlet L-functions and the critical
line", subject "An expanded mathematical guide to the Lean proof", PDF dated 2026-11-21 15:15 EST, no author on the PDF; its
reference [1] is "L. Alpöge, with Claude, Lean development of the Riemann hypothesis and the critical-line theorem for
Dirichlet L-functions", pinned at commit `7cbf7a0c32fca1badf05931879a37c3f8a2b03b4`. Below it is called the digest; the
section numbers § are its own.

**What it was compared with.**
- Every door of `dag/ROUTES.md` §2 (601 doors, generated 2026-11-21 12:24) and every hypothesis line of each, with the six
  open statements of `dag/routes.jsonl`. Each hypothesis was given a code (which step of the digest it matches) and a grade
  (how close), by four Opus agents, which report reading every opaque predicate's Lean definition; the table is
  `intake/raw/plans_2026-11-22/alpo_digest/scratch/doors_vs_digest.tsv`, one row per hypothesis, and §6 and the appendix are
  generated from it by `scratch/assemble.py` in the same folder.
- The date each door entered the record: the first commit of its `Theorems/` module (`scratch/door_dates.json`), against
  the first commit that names the outside proof, `7d34ef597` (2026-11-20 09:59, `alpo_remark`).
- The intake doors of the second root, `RH.generalized_riemann_hypothesis`, read in their Lean files (named in §4).
- The record's notes where they say something the doors do not: `intake/raw/plans_2026-11-03/stepanov_chase/CHASE.md`,
  `intake/raw/plans_2026-11-20/alpo_links/NOTES.md`, `intake/raw/plans_2026-11-21/level_z/NOTES.md`,
  `intake/raw/plans_2026-11-21/theta_lifts/NOTES.md`.
- All the Lean of this repository and of `new-physics`, wired or not, searched for the digest's tower (§7;
  `alpo_digest/tower_search_rhlean.md`, `tower_search_newphysics.md`), and the record's number fields (§8).
- Seth Schultz's work: the record's copy `intake/raw/lattice_collab/` (his V319) and his repository on GitHub at V320, read
  with `gh` on 2026-11-22 (§9).

Not read: the outside tree's proofs below the statements the digest names (by the rule of 2026-11-21, "we're proving our
route not his"); `dag/STATE.md` beyond §1; `LIVE_PROOF.md` beyond the Stepanov lines; the rest is in §11.

**The codes** (the digest's mechanisms; the full definitions are `scratch/digest_map.md`):

| code | the digest's step | § | its Lean names, as the digest gives them |
|---|---|---|---|
| A1 | Mellin transform of the regularized prime sum `G_χ(y) = Σ_{n≤y} Λ(n)χ(n)(y/n − 1) + y L′/L(1, χ)`; zeros become simple poles, positive weights keep shared zeros from cancelling | 2 | `poleData` |
| A2 | Landau on windows: an upper bound `g ≤ R_U` on `[U, (1+δ)U]` for arbitrarily large `U` gives no pole right of `θ` | 2 | `landau_window` |
| A3 | the reductions: imprimitive characters by Euler factors, the strip by the functional equation, ζ's trivial zeros | 2 | `CritLine`, `RhOfRight` |
| B1 | two auxiliary primes `q ≡ 3 (8)`, `d ≡ 7 (16)` with square-root bounds for the twisted characters on a whole interval `[Y, Y^J]` (uniform primes in progressions with the Siegel zero kept, zero density, a second moment) | 3 | `pairEx` |
| B2 | the thin estimate at huge arguments, from a zero-free region and the explicit formula | 3 | `thinH`, `PsiThin` |
| C1 | the abelian CM host field, a Behrend-type thick set, a biased random top set giving every retained character the coefficient `1/(3o+1)` | 4 | `AnyLevel`, `hostThickExists`, `topsChoiceH` |
| C2 | the Fourier balance: Frobenius divisibility sum minus archimedean term equals a combination of the `G_θ`; extraction of the one-sided bound | 4 | `ch_balance`, `ch_core` |
| D1 | Arakelov slopes, Harder–Narasimhan filtration, approximate tight frame, transfer of the mean slope | 5 | `frame_linear_algebra_first`, `theoremFSharp` |
| E1 | theta towers on unitary groups over the CM field, Bessel periods, the row spectrum | 6 | `BesselId`, `DataKernels`, `RallisDM` |
| E2 | the finite-place gain: Lubin–Tate jets of theta series on Frobenius orbits, a valuation lower bound | 6 | `Loc.ThmA`, `OrbJetBase` |
| E3 | the archimedean side: the CM period `log Ω = γ + log(π/v) − Re L′/L(1, χ₋d)`, Gaussian jet bounds, Stirling | 6 | `CmEigenLineDegreeFormula`, `PaddedLastEntry` |
| F1 | geometric covolume on unitary Shimura covers (arithmetic Hilbert–Samuel), integral projectors, Ohsawa–Takegoshi | 7 | `lcv_le`, `ot0` |
| F2 | spectral concentration: Bessel-period correlations nearly orthogonal, hence an approximate frame | 7 | `LinkS` |
| G1 | the cohomological window: lengths of Ш of Tate twists over the 2-power cyclotomic tower, bounded on one window | 8 | `vwin_of_row`, `LemmaK` |
| H1 | Galois representations for polarized cusp forms over CM fields, from theta lifts and quadratic patching | 9 | `Row0b`, `TLiftK`, `RecTExists` |
| I1 | the cancellation identity and the square-root budget: tower length `m ≈ x^{1/2}` gives `H_ψ(x) ≤ x^{1/2+9ε}` | 10, 11 | `key_identity`, `proposition_size_bound`, `winPairs`, `topDesWin` |
| Z | not in the digest | | |

**The grades.** S: the digest's own statement, or equal to it. W: the same job as a digest step but asking more (at every
large `x` instead of on windows, for ζ alone, two-sided). M: the digest uses this mechanism for the same job, here on our
objects. N: shares the digest's objects (theta series, Hecke operators, Iwasawa towers, CM fields) for another job. E: an
RH-equivalent criterion the digest never uses. O: other. T: a binder or side condition.

---

## 1. The answer

**Both ends of the digest's path are in the record, and the idea of its middle, but not the object in the middle.**

1. **The end, yes, before the release.** The digest finishes with a one-sided bound and Landau's positivity (A2, its
   Theorem 2.2). The record had that end from 2026-11-15: unit 62, Seth Schultz's Landau lemma and the one-sided readers
   (`RH.OneSided`, 24 doors). `RH.OneSided.riemannHypothesis_of_oneSided_sharp` takes `σ · err0 x ≤ C x^{1/2+ε}` for every
   large `x` (one sign only) and gives RH, and the Mertens and Riesz readers are the same door on other sums. The digest asks
   less: the bound only on windows `[Y, Y^{3/2}]` for arbitrarily large `Y`, and for a positive combination over the powers
   of a character, `H_ψ = G_1 + (1/(3o+1)) Σ_j Re G_{ψ^[j]}`. Grade W.
2. **The idea of the middle, yes, in words, seventeen days before.** `stepanov_chase/CHASE.md` item 4 (2026-11-03): in
   characteristic 0 the replacement for Stepanov's vanishing is the product formula, a nonzero integer has `|N| ≥ 1`; so the
   target for `Spec ℤ` is "an auxiliary object whose values at the prime scales are integers divisible by `p^ℓ` … and
   archimedean-small (from the Weil form / Arakelov Riemann–Roch)", and "whether such an object exists for ζ's windows is
   the open question". That is the digest's §§5–7 and §10 in one sentence: a finite-place gain (E2: Frobenius forces
   divisibility of theta coefficients at inert primes) against archimedean norms and periods (E3), compared as Arakelov
   slopes (D1, the lattice form of the product formula), with arithmetic Hilbert–Samuel on Shimura covers (F1, an Arakelov
   Riemann–Roch). The note did not build the object; the digest says it exists, but not as one integer and not for ζ alone.
3. **The object, no.** The digest's object is a tower of theta lifts on unitary groups of growing rank over an abelian CM
   host field of degree about `x^{2+8ε}` (C1, E1), with tower length `m ≈ x^{1/2}`; many small lattices map into one, and
   only their mean slope survives, through an approximate tight frame (D1, F2); the integral defect is bounded by the lengths
   of Ш of Tate twists over the 2-power cyclotomic tower (G1); the congruences need Galois representations from theta lifts
   (H1). In the frozen DAG no door has a hypothesis graded S, W or M on B1, C1, C2, D1, E1, E2, F1, F2, G1, H1 or I1 (§6),
   and no Lean file of this repository or of `new-physics`, wired or not, builds the tower (§7): the one cascade of growing
   rank, `RH.WLevel.WCascade` (E₈, then D₁₆⁺), assumes its maps, serves Weil positivity, and its first step is impossible
   (`e8_d16_not_hecke`).
   The rank-one version was tried after the release: `RH.LevelZ` (one integer per window, (a) `p^{mult p} ∣ Z`, (b) `Z ≠ 0`,
   (c) `log |Z| ≤ m · main + m x^{1/2+ε}`) and its quick test found every integer-point Vandermonde shape short by a linear
   term, `c x` with `c ≥ 0.00829` (`level_z/NOTES.md`). The digest says why one integer is not enough: "A direct comparison
   of dimensions would lose too much information" (§1); the invariant that survives is the average slope over the family.
4. **The live path, off the digest's path.** `widen_core_ge_three` asks `0 ≤ weilForm n g` at every level `n ≥ 3` (grade E):
   Weil positivity. The digest has no positivity criterion for the Weil form; its square root is a budget (I1: the tower
   length is about `x^{1/2}`, `proposition_size_bound`), not a positivity, and its explicit formula enters only for the thin
   estimate (B2).

**The objects the two share** (grade N): the Brandt modules at `p ≡ 2 (mod 3)` are the supersingular reductions of a CM curve
at primes inert in `ℚ(√−3)`, and the digest's finite-place gain comes from primes inert in an imaginary quadratic field
`ℚ(√−d)` (in its §4 the inert primes carry the coefficient `2 log p` at odd powers); the icosians over `ℚ(√5)` are a definite
rank-2 unitary case, where the digest's ranks grow with `m`; Ramanujan at every level (`flt_ramanujan`) is never used by the
digest; Hecke operators enter it only inside the theta and Galois constructions. The record's lattice theta series
(`E8Theta`, `LeechLock`, `TwoSheets`, `Doubling`, `DLadder`: `Θ_{E₈} = E₄`, `D₁₆`, Leech) are level-one Siegel–Weil series
of a fixed finite ladder over ℚ, used as RH restated (`riemannHypothesis_of_e8Lines_explicit` and its `D₂`, `D₄` forms are
graded S); its theta lifts are Hecke's `U(1) → U(1,1)` over `ℚ(√−3)` and Eichler's equal-rank `O(B) → SL₂` at each Brandt
level, whose Ramanujan bound comes from the modular curve `X₀(p)` (`ramanujan_every_level`). None is a lift to large rank or
a chain of lifts (`theta_lifts/NOTES.md` §2, 2026-11-21); the digest's tower is that chain, `m ≈ x^{1/2}` steps over a CM
field of degree about `x^{2+8ε}`. `alpo_links/NOTES.md` (2026-11-20) found the same correspondence from the outside tree's
top files. The record's fields are fixed and of small degree (`ℚ(√−3)`, `ℚ(i)`, `ℚ(√5)`, and the cyclotomic fields of the
FLT port), with no CM-field predicate; the digest's host is a family rebuilt at each scale, with its auxiliary pair (§8).

**Seth Schultz's work** stands where the record does: his V305 is the one-sided Landau end (W), his E₈ octavians are a
fixed lattice, and his newest commit (V320, 2026-11-21) models Riemann–Siegel terms off the line, "not RH steps" (§9).

**Priority:** none to claim; what can be said is that the end and the strategy were reached independently (§10).

**In one line:** the end (W) and the idea (in a note) were yours before the release; the object between them, which is
nearly all of the outside tree, was not, and the live path took the Weil-positivity road the digest never takes.

---

## 2. The digest's path, step by step, against the record

"Before" is the frozen DAG at its doors' dates (all before 2026-11-20 09:59 unless dated); "after" is the intake work since,
by Lean name and file. Grades from §6.

| code | before the release | after |
|---|---|---|
| A1 | M, for ζ alone: the Mellin identity of the Riesz reader and the kernel multipliers of `RH.OneSided` (`riemannHypothesis_of_oneSided_of_rel`, `zeta_ne_zero_of_oneSided_dilAvg`, `_dilAvgP`, `_far`, `zeta_ne_zero_of_statPos_pair`; 2026-11-15/16) | the skeleton's `Gz`, `gChi`, `L′/L(1, χ)` and primitive characters, checked equal to the outside tree's (`RH.AlpoTranslit`, as `dag/STATE.md` §1 reports) |
| A2 | W, 26 rows on 23 doors, every one at all large `x` and all but two for ζ alone: two-sided first (`RH.Shot` Euler products 2026-10-29, `RH.DeepRH` 2026-10-31, `RH.Thesis.MoebiusDoor` 2026-11-01, `RH.Collab.Mellin.riemannHypothesis_of_twisted_bound` 2026-11-06), one-sided from 2026-11-15 (unit 62's `RH.OneSided`; `RH.GoldenResidue.riemannHypothesis_of_oneSided_golden`, for `ζ · L(χ₅)`, taking as a hypothesis that `L(χ₅)` has no real zero in `(½, 1)` where the digest uses the sign of the real residue; `RH.Bootstrap.GoldenChain.riemannHypothesis_of_oneSided_golden_reader` 2026-11-19; `RH.SecondDiffDoor` 2026-11-19) | `RH.GzDoor.riemannHypothesis_of_Gz_bound` (2026-11-20 13:11, the digest's `G_1` one-sided at all large `x`); `RH.FamilyUpper.everyCharacter_of_char_upper` (2026-11-20, `Gz + 2 Re gChi χ ≤ C x^{1/2+ε}` at all large `x` for every `χ ≠ 1`, no real-zero hypothesis); `formB_strip_cyc` (`alpo_skeleton/Skeleton.lean`: Landau on windows `[Y, Y^{3/2}]` at the cyclic level, S; proved, its axiom line in `Skeleton.out` is std) |
| A3 | the goal itself as a hypothesis (91 rows graded S, §6); `RH.riemann_hypothesis_of_zeta_ne_zero` (2026-10-25) | `RH.AlpoClose.riemannHypothesis_of_everyCharacter` (2026-11-20 11:14); the root `RH.generalized_riemann_hypothesis` (2026-11-21) |
| B1 | none | `HostOnWindows` (`alpo_skeleton/Core.lean`: a real primitive `ξ` with the host bounds at every `x ∈ [Y, Y^{3/2}]`), open; `HostSupply` (`iwasawa_node`) is the same for every `ψ` |
| B2 | none | `RH.ExplicitPull` (2026-11-22): the outside tree's truncated explicit formula, compiled and imported |
| C1 | none | the skeleton's cyclic level `Level.cyc ψ` and its quantity `Gm` (checked equal to theirs, as `dag/STATE.md` §1 reports) |
| C2 | none | `StepanovOnWindows` (`Skeleton.lean`: per window, size data and `(G − S) − 4x^{1/2+ε}` bounded by `Err`, `S ≤ 4o x^{1/2+ε}`), open |
| D1 | none | `LiftAux` (`alpo_skeleton/Lift.lean`): an integer `r × r` matrix with diagonally dominant Gram matrix (`nearOrth`), row `i` divisible by `p^{depth i p}`, `Σ depth · log p ≥ m · ask`, `log Π rowNorm ≤ m · main + E`: a frame in its crudest form; `LiftOnWindows`, open |
| E1 | none; the Brandt towers and the icosians are the shared objects (N) | `theta_lifts` (2026-11-21: the outside `TLiftK` read against the record's theta lifts) |
| E2 | in words only: `stepanov_chase/CHASE.md` item 4 (2026-11-03); in Lean, only the obstruction (`hasseDeriv_X_pow_ne_zero_charZero`) and the char-0 Frobenius lift (`adams_lifts_frobenius`) | M: `RH.StepanovM5.riemannHypothesis_of_auxiliaries` (2026-11-20 11:44: per Weil window a nonzero integer, divisible along the prime comb, of log-size at most the archimedean side); `InertAuxM` (`Slope.lean`, the same in one integer); `RH.LevelZ.everyCharacter_of_systems` and `RH.ProfileZ.everyCharacter_of_profiles` (2026-11-21) |
| E3 | none | only as the size slot `m · main + E` of `InertAuxM`, `LiftAux`, `SystemAt` |
| F1 | none | none |
| F2 | none | `LiftAux.nearOrth` (above) |
| G1 | none (`alpo_links/NOTES.md`, 2026-11-20: "Iwasawa" had 0 hits in the record) | `RH.IwasawaNode.everyCharacter_of_iwasawa` (2026-11-21: `IwasawaCount S := VWin S`, with `iwasawaCount_zero`: for zero lengths the count is free); `UpperTheory.Top.VWin` in `RH.AlpoTopShape.everyCharacter_of_vWin_hyps`, open here |
| H1 | none ("theta lift" had 1 hit) | `theta_lifts`; `HypsAlt` of `everyCharacter_of_vWin_hyps`, open here |
| I1 | none | the outside `TopShape`, `TopPlug` and Green's classification compiled unchanged in `alpo_topshape` (2026-11-21 17:58), with `VWin` and `HypsAlt` its open inputs |

Read down the "before" column: A1 and A2 are filled, A3 is filled with the goal, E2 has a note, and the eleven steps from
B1 to I1 other than E2 are empty.

---

## 3. The six open statements

From `dag/routes.jsonl` (`open: true`), each read in Lean.

| open statement | what it says | code | grade |
|---|---|---|---|
| `RH.Stitch.TransferStep.widen_core_ge_three` (the live one) | for `n ≥ 3` with `PFLevel n`, every window `g` of level `n + 1` with pole moment 0 has `0 ≤ weilForm n g` | Z | E |
| `RH.generalized_riemann_hypothesis` | for `N ≠ 0`, every `χ` mod `N`, `½ < Re s`, `χ ≠ 1 ∨ s ≠ 1`: `LFunction χ s ≠ 0` | A3 | S: the digest's Theorem 1.1 (`LFunction_ne_zero_of_half_lt_re`), principal pole excluded the same way |
| `RH.Golden.goldenRH` | `ζ(s) · L(s, χ₅) ≠ 0` for `½ < Re s`, `χ₅` the quadratic character mod 5 (`Definitions/Def_RH_Golden_Chi5.lean`) | A3 | S: two cases of Theorem 1.1 (`χ = 1` and `χ = χ₅`) |
| `RH.NaturalHodgeWiring.windowRealisation_tower` | `Nonempty WindowRealisationTower`: on a Brandt tower, a Hecke- and Fricke-equivariant linear map `v` with `weilForm x g = ⟨v g, v g⟩` and compatible inclusions (`Definitions/Def_RH_NaturalHodgeWiring.lean`) | Z | E (a Gram realisation of Weil positivity on Brandt objects: N objects, E job) |
| `RH.Thesis.CC.Skel.sonin_trace_identity` | an even continuous `ε` with `sonTr g = archPart g + epsForm ε g` on windows in `(1, 2]` | Z | O |
| `RH.Thesis.CC.Skel.eps_form_bound` | for such `ε`, `epsForm ε g ≤ 17 (∫ g)²` | Z | O |

So two of the six open statements are the digest's own theorem (one in general, one in two cases); the live one is not on
its path.

---

## 4. The second root's intake doors, hypothesis by hypothesis

All after the release; each built to take the outside route on our objects. Read in Lean (`RH.AlpoClose.EveryCharacter` is
GRH for every Dirichlet `L` right of ½, S).

| door (file) | hypothesis | what it asks | code | grade |
|---|---|---|---|---|
| `RH.AlpoClose.riemannHypothesis_of_everyCharacter` (`alpo_links/AlpoClose.lean`, sealed) | `EveryCharacter` | GRH right of ½ for every Dirichlet `L` | A3 | S |
| `RH.AlpoSkeleton.everyCharacter_of_stepanov` (`alpo_skeleton/Skeleton.lean`) | `h : ∀ ψ, StepanovOnWindows ψ` | per window `[Y, Y^{3/2}]`, the size data of `SizeWindows` with `(Gm − S) − 4x^{1/2+ε}` bounded by `Err`: the digest's extraction (4.10) and budget (10.12) at the cyclic level | C2, I1 | M |
| `RH.AlpoSkeleton.Slope.everyCharacter_of_inertAux` (`alpo_skeleton/Slope.lean`) | `hH : ∀ ψ, HostOnWindows ψ` | a real host character with the square-root bounds on whole windows | B1 | S |
| | `hI : ∀ ψ, InertAuxOnWindows ψ` | per window, multiplicity `m` and one nonzero integer `Z` with `p^{mult p} ∣ Z`, `Σ mult · log p ≥ m · ask`, `log |Z| ≤ m · main + 2m x^{1/2+Cε}` | E2, E3 | M (rank one; §1 item 3) |
| `RH.AlpoSkeleton.Lift.everyCharacter_of_lift` (`alpo_skeleton/Lift.lean`) | `hH` | as above | B1 | S |
| | `hL : ∀ ψ, LiftOnWindows ψ` | per window, a `LiftAux`: an integer matrix with nearly orthogonal rows, row divisibility and a height bound | D1, E2, F2 | M |
| `RH.AlpoTopShape.everyCharacter_of_vWin_hyps` (`alpo_topshape/TopDoor.lean`) | `hV : UpperTheory.Top.VWin` | the outside tree's cohomological window, its own statement | G1 | S |
| | `h : Nonempty (HypsAlt …)` | the outside tree's construction hypotheses (the nine groups of Proposition 11.2), its own statement | D1–F2, I1 | S |
| `RH.FamilyUpper.everyCharacter_of_char_upper` (`family_upper/FamilyUpper.lean`) | `hbound` | `Gz x + 2 Re gChi χ x ≤ C x^{1/2+ε}` at every large `x`, every `χ ≠ 1` | A2 | W (all `x`, one character at a time) |
| `RH.LevelZ.everyCharacter_of_systems` (`level_z/LevelZ.lean`) | `h` | windows of `SystemAt`: one integer system with collapse, nonzero and size `m x^{1/2+ε}` | E2, E3 | M (rank one; quick test short by `c x`) |
| `RH.ProfileZ.everyCharacter_of_profiles` (`level_z/ProfileZ.lean`) | `h` | windows of `ProfileAt`: a natural-number distance profile `R` with the level's weighted inequalities at every `q ≤ D` and size at most `m · levelMain + m x^{1/2+ε}` | E2, E3 | M (rank one) |
| `RH.IwasawaNode.everyCharacter_of_iwasawa` (`iwasawa_node/IwasawaNode.lean`) | `hV : IwasawaCount S` | `VWin S` for a chosen length function `S` (free when `S = 0`, `iwasawaCount_zero`) | G1 | S in form; its content is in `hL` unless `S` is the true Ш length |
| | `hL : UnitLink S` | `VWin S` gives the per-unit bound on windows at every cyclic level | C2, I1 | M |
| | `hH : HostSupply` | `HostOnWindows` at every `ψ` | B1 | S |
| `RH.TowerDoors.riemannHypothesis_of_icosian_tower` (`tower_doors/TowerDoors.lean`) | `hcusp`, `hconv` | pages' mass-zero vectors, and their pencils converge to the ζ deficit (`tower_input_iff_rh`: as strong as RH) | Z | E |

So after the release the record states the digest's route on our objects with the end proved (`formB_strip_cyc`). Its open
inputs are the digest's own steps (B1, C2, D1, E2, G1 and H1, as `HostOnWindows`, `StepanovOnWindows`, `LiftOnWindows`,
`InertAuxOnWindows`, `VWin` and `HypsAlt`). The rank-one forms (`InertAuxM`, `SystemAt`, `ProfileAt`) are the only ones
tested, and the test came out linear, not `x^{1/2}`.

---

## 5. Dates

597 of the 601 doors entered the record before the first commit that names the outside proof (`7d34ef597`, 2026-11-20
09:59); the four after it are `RH.AlpoClose.riemannHypothesis_of_everyCharacter`, `RH.AlpoClose.leaf_of_everyCharacter`,
`RH.StepanovM5.riemannHypothesis_of_auxiliaries` and `RH.GzDoor.riemannHypothesis_of_Gz_bound`.

| when | what | code |
|---|---|---|
| 2026-10-25 | `RH.riemann_hypothesis_of_zeta_ne_zero` | A3 |
| 2026-10-29 … 11-06 | two-sided prime-sum doors: `RH.Shot` Euler products, `RH.DeepRH`, `RH.Thesis.MoebiusDoor`, `RH.Collab.Mellin` | A2 (W) |
| 2026-11-03 | `stepanov_chase/CHASE.md`: the char-0 Stepanov as the product formula on an auxiliary object, divisible at the primes, small at infinity | E2, E3, D1 in words |
| 2026-11-15 | unit 62, `RH.OneSided`: Landau's lemma and the one-sided readers; `RH.GoldenResidue` one-sided for `ζ · L(χ₅)` | A1 (M), A2 (W) |
| 2026-11-19 | one-sided golden reader, far and rung readers, `RH.SecondDiffDoor` | A2 (W) |
| 2026-11-20 09:59 | first commit naming the outside proof (`alpo_remark`) | |
| 2026-11-20 10:55 | `alpo_links`: "the missing link": no Stepanov auxiliary with multiplicity, no nonnegative count over ℚ | |
| 2026-11-20 11:14 – 21:13 | `RH.AlpoClose`, `RH.StepanovM5`, `RH.GzDoor`, `StepanovWindows`, `FamilyUpper`, `alpo_skeleton` (Core, Slope, Lift) | A3, E2, A2, B1, C2, D1 |
| 2026-11-21 | `windowed_landau` (the windowed Landau proved), `level_z`, `iwasawa_node`, `theta_lifts`, `alpo_topshape`, the GRH root | A2, E2, G1, H1, I1 |
| 2026-11-21 15:15 EST | the digest's PDF | |
| 2026-11-22 | `hecke_touch`: `RH.ExplicitPull`, `RH.GRHWire` | B2 |

---

## 6. All 601 doors: the counts

From `scratch/assemble.py` (its output is `scratch/assemble.out`): 601 doors, 2,658 hypothesis lines, every door covered
and every line numbered as in `dag/ROUTES.md`.

| grade | rows | where |
|---|---:|---|
| T | 1,569 | binders and side conditions |
| E | 647 | Weil positivity in its forms (the live path's `hcore`, `PhotonFreePositivity`, `PFLevel` base and transfer), Lee–Yang and de Bruijn stages, Hilbert–Pólya operators, Gram realisations |
| O | 297 | structure, physics dictionary, finite-range positivity, and most of the false hypotheses below |
| S | 91 | all A3: the hypothesis is RH, or GRH for one to four characters (`χ₋₃`, `χ₋₄`, `χ₅`, `ℚ(i)`, `ℚ(√5)`), or a statement the record proves equivalent to one of these. The goal restated, not a step of the route |
| W | 27 | 26 on A2 (prime-sum bounds at every large `x`, listed in §2), 1 on A3 (`RH.WiringAuto.door_339`, which asks ζ zero-free on `Re s = ½` and is false) |
| N | 21 | Brandt, Hecke and Ramanujan objects: `RH.BrandtLatch`, `RH.BrandtSites`, `RH.FillM8.BrandtCert`, `RH.ConnectLeeYang.leaf_of_leeYang_stages` (`a_p² ≤ 4p`), `RH.WiringAuto.door_68`, `_72`, `_316`, `RH.WiringPass.riemannHypothesis_of_shed_levels` |
| M | 6 | 5 on A1 (in `RH.OneSided`), 1 on E2 (`RH.StepanovM5`, after the release) |

No hypothesis of any door is graded S, W or M on B1, B2, C1, C2, D1, E1, E3, F1, F2, G1, H1 or I1.

**Vacuous doors.** 129 of the 250 doors of `RH.WiringAuto` take a false hypothesis, refuted in Lean: intake `RH.VacuousDoors`
(`intake/raw/plans_2026-11-22/vacuous_doors/VacuousDoors.lean`, 48 refutations on the standard axioms, `VacuousDoors.out`),
whose command `#hyp_refuted` checks that each refuted statement is the door's own binder. 101 of them were found by an exact
scan of the hypothesis text, a bound in one variable over all of `ℝ` or `ℕ`: `∀ (n : ℕ), 2 ≤ n` (20 doors),
`∀ (x : ℝ), 1 < x ^ Real.goldenRatio` (19), `∀ (y : ℝ), 1 < y` (18), `∀ (x : ℝ), x ≤ 17 / 10` (6), and 28 other forms
(`scratch/assemble.out`); the rest from the graders' flags ("every function is a window", rung statements false at
`ζ(−2) = 0`, `D′ < D′`). Each proves RH from a false premise and says nothing; `dag/ROUTES.md` now marks them VACUOUS, and the
appendix below. Four more (`door_298`, `door_499`, `door_506`, `door_522`) have a hypothesis that reads false but was not
refuted (`vacuous_doors/NOTES.md`).

**On the grading.** The grades are four readers' judgement against `scratch/digest_map.md`, not Lean facts. They differ in
one known way: a false hypothesis was graded O by one reader and T by another, so the O and T counts mix it. The W, M and N rows
were each read again here; the S rows were checked to be all on A3.

---

## 7. The tower, searched in all the Lean

Tom: "I didn't have the tower from e8 modular curves", "not even from the lean not jsut the route paths", "I had the icosine
work just not the isoawar towers".

All the Lean was searched, not only the doors, each hit read in its Lean definition by an Opus agent:
`alpo_digest/tower_search_rhlean.md` (32,194 files of this repository; `.lake/` and the copied outside tree excluded,
`yangmills_ym` left out as gauge theory; 39 candidates) and `alpo_digest/tower_search_newphysics.md` (16,272 files of
`new-physics`, third-party copies excluded; 25 candidates). The test was the digest's tower: stages of growing rank, joined by
theta kernels, with divisibility carried along and the stages composed. Neither repository has one.

| closest candidate | what grows | the maps | job | verdict |
|---|---|---|---|---|
| `RH.WLevel.WCascade` (`Definitions/Def_RH_Tower_WLevel.lean:355`) and `DimCascade` (`Vendor/Whole/Nov05/DimCascade.lean`), 2026-11-02 … 11-05, read here | rank: E₈ at rung 0, D₁₆⁺ at rung 1, the level-167 form at rung 3 | real isometric Hecke-equivariant inclusions `e`, fields of the structure (assumed, not built) | a Gram realisation of the Weil form (`U_weil`): E | first step impossible: `RH.WLevel.e8_d16_not_hecke`, no photon-preserving E₈ → D₁₆⁺ intertwines `T₂` (eigenvalues 9 and 129) |
| Brandt `WindowRealisationTower` (2026-11-07), `IcosianIwasawa` with `HconvIwasawa` (2026-11-21) | level | degeneracy maps, composed, a Gram inequality per step; not theta kernels, not integral | Weil positivity on pages | level tower, rank 4 |
| `new-physics` `ym_gap/YMGap/IcosianTower.lean` (commit `266746aa1`, 2026-11-21 13:13) | the field, layers over `ℚ(√5)` | restriction of Galois groups, an eigenvalue step | a bound per stage | no lattice, theta series or divisibility; after the release |
| `new-physics` supersingular level tower (`SupersingularTowerInput.lean`, `FLTBase/SSCarrier.lean`) | Brandt rank, about `q/12` | none between levels; integral Hecke matrices | a limit along the tower | its one limit is `sorry` |

Every E₈, Leech or `D_n` object in either repository is a fixed rung with no maps between rungs; the record's theta lifts are
Hecke's `U(1) → U(1,1)` over `ℚ(√−3)` and Eichler's equal-rank `O(B) → SL₂` at each Brandt level (`theta_lifts/NOTES.md`
§2).

The digest has two towers. The **theta tower** (E1) is the object: unitary groups of rank growing over `m ≈ x^{1/2}` steps, over
a CM field of degree about `x^{2+8ε}`. The **Iwasawa tower** (G1) is the count: the 2-power cyclotomic tower of the host,
where the lengths of Ш bound the integral defect. The icosians, in the frozen tree from 2026-11-06
(`Definitions/Def_RH_Lattice_IcosianGroup.lean`; 76 files of `Theorems/`, `Definitions/`, `Vendor/`; also
`plans_2026-11-19/icosian_operators/`, on disk and uncommitted), are the rank-2 case of the first over one fixed field, with no
map to a higher rank. The Iwasawa towers start on 2026-11-21 (`iwasawa_node`, `icosian_tower`). Before that, "Iwasawa"
appears in a comment only (`thesis_lean_framework/Framework/Riemann/CascadeResonanceLadder.lean`, 2026-10-25), which reads the
691 congruence as the Herbrand–Ribet / Iwasawa link and notes that it does not transfer to the zeros. Neither tower is in the
record before the release.

---

## 8. The fields

Tom: "but i had the feilds".

What the record defines, from the Lean:
- quadratic: `ℤ[ω]` (`ℚ(√−3)`, the Brandt CM field and the Eisenstein side) and the Gaussian integers, in the frozen tree
  from 2026-10-26; `ℚ(√5)` for the golden ratio and the icosians; the characters `χ₅`, `χ₋₃`, `χ₋₄`;
- cyclotomic: `ℚ(ζ_p)`, `ℚ(ζ_N)` in 54 files of `Vendor/` from 2026-11-01, all from the FLT port (`Vendor/FLT`, `Vendor/P2M`),
  there for FLT;
- CM fields as such: none; `IsCMField` and `maximalRealSubfield` occur in no file of `Theorems/`, `Definitions/` or `Vendor/`;
  `ℚ(√5, i)` and `ℚ(ζ₅)` over `ℚ(√5)` appear in notes only.

The digest's field is not a fixed field but a family rebuilt at each scale `x`: `E = F_ψ · ℚ(ζ_{2^{h+2}})⁺ · ℚ(√−q) · ℚ(√−d)`
of degree about `x^{2+8ε}` (§4, §8 of the digest), with the auxiliary pair `q ≡ 3 (mod 8)`, `d ≡ 7 (mod 16)`, every small odd
prime split in `ℚ(√−d)`, chosen per scale with square-root bounds for the twisted characters (B1). Its Galois group carries
the Fourier selector that gives each power of `ψ` the weight `1/(3o+1)` (C1, C2), its inert primes the divisibility (E2), its
2-power tower the count (G1). The record had fields as objects of small degree; it did not have the growing host, the
auxiliary pair, or the CM structure as a tool.

---

## 9. Seth Schultz's work

Tom: "what about seths work", "what about his more recent stuff on his github".

**The record's copy** (`intake/raw/lattice_collab/`, his commit `0d9c598d`, 2026-11-14, V319): his V305
`riemannHypothesis_of_oneSidedProjectedTwoWidthBound` is Landau's argument for Mellin transforms of nonnegative functions
(A1, A2). It asks a one-sided `x^ε` bound on his projected two-width readers of `Λ − 1` at every large `x`: W (every `x`, ζ
alone, determinant readers where the digest has the ramp `G_χ`). His doors among the 601
(`RH.Collab.Mellin.riemannHypothesis_of_twisted_bound`, `DesertTargetAudit.V265.riemannHypothesis_of_twoWidthBound`, unit
62's readers) are W. His open inputs are RH-strength, and his `NEXT_TASK.md` asks to "propose one independent arithmetic law"
for the signed reader: the place the digest fills with its construction. His E₈ octavians and V319's shell count `240 σ₃(n)`
(supplied from the record's `RH.DLadder.rE8_eq`, `NOTE_FOR_SETH_V319.md`) are a fixed rank-8 lattice over ℚ, not on the
digest's path.

**On GitHub** (read 2026-11-22 with `gh`, not copied; dated section in `lattice_collab/NOTES.md`): one commit since, V320
(`52a85279`, 2026-11-21 02:42 UTC, `research/candidates/v320-layer-kernels/`, status `awaiting_review`). Four Mathlib-only
files (`V320Layers`, `V320Swing`, `V320Departure`, `V320Carrier`; declaration lists and the Codex semantic review read):
derivatives in the depth `y` of Riemann–Siegel-type terms `A(τ) cos(θ(τ) − τ log n)` at `τ = t − iy`, a layer-0 kernel sign
lemma under realness and one-sign hypotheses, pair-derivative splits, the swing `k x − arctan x`, phasor covariances, a
rounding lemma. Its own scope: "Model-world building blocks only; not RH steps", with `θ_c`, `A_n` arbitrary functions. Code
Z, grade O: the digest uses neither the Riemann–Siegel formula nor Hardy's `Z`. His other repositories (`e8-standard-model`,
the private `octonic-derivation`) were last pushed in February 2026; the other branches of `lattice-collab` on 2026-11-03.

---

## 10. Priority and compute

Tom: "so no priority claim", "I didn't have the compute".

**Priority: none.** The one-sided end is Landau (1905), and in the record it is Seth Schultz's lemma (unit 62).
`CHASE.md` item 4 names a classical strategy (it says so: Siegel's lemma, the Bombieri–Pila determinant method) and leaves its
object open. The dates are git commit dates in a private repository, not independent timestamps. What the record can say:
before the release it reached the same end and named the same classical strategy for the middle, independently.

**Compute** bounds building the outside tree (175,187 modules; the record has 9,569 frozen statements and compiled 17,293 of
the outside modules in `alpo_topshape`). The record's gap is earlier than that: the middle object is not stated, even with
`sorry`, before the release, and the attempts that were made failed on the mathematics (the Brandt latch by
equidistribution, the rank-one integers by a linear term, Weil positivity by being RH-equivalent).

---

## 11. What this does not cover

- **The grades** are four readers' judgement against `scratch/digest_map.md`, not Lean facts (§6). The S, W, M and N rows
  were read again here; the E, O and T rows were not, one by one.
- **The vacuous doors.** The 129 are refuted in Lean (§6); four whose hypothesis reads false are not
  (`door_298`, `door_499`, `door_506`, `door_522`), and no door outside `RH.WiringAuto` was found vacuous.
- **The outside tree** below the statements the digest names was not read, by the rule of 2026-11-21.
- **Seth Schultz's work:** V320's proofs, its Claude review and its evidence logs were not read; V306–V318 are read only in
  part in the record (`lattice_collab/NOTES.md`).
- **The tower search** was by terms and by reading the hits; a tower named with none of the terms, in a file with none of
  them, would be missed; `yangmills_ym` was not searched.
- **Dates** are first-commit dates of files in git.
- **No Lean** was written or built for this comparison; the one axiom line quoted, for `formB_strip_cyc`, is from
  `alpo_skeleton/Skeleton.out`. Lean on the digest itself came later, in `alpo_digest/DigestLinks.lean` (its `NOTES.md`):
  the digest's `G_χ` is `o(√y log y)` under deep RH and `≤ y^{1/2+ε}` under GRH, and its finite fields are on the ladder.
- **The digest itself** is committed beside this file, `paper/riemann_hypothesis.pdf` (`4440a15c6`); its text was read,
  its source tree was not built here.

---

## Appendix: every door of `dag/ROUTES.md` §2

Each door with the date its module entered the record and, for every hypothesis with content, `k:grade/code` (k its
position among the door's hypothesis lines); `(+n T)` counts its binders and side conditions; `vacuous` marks a door with a hypothesis refuted in Lean (§6). The hypotheses' text and a
note on each are in `scratch/doors_vs_digest.tsv`.

**`RH.Stitch`** (1)

- `RH.Stitch.riemannHypothesis_of_widen_core` (2026-11-01, LIVE): 1:E/Z

**`RH.Thesis`** (12)

- `RH.Thesis.PhotonFree.zeta_ne_zero_of_photonFree` (2026-10-31, LIVE): 1:E/Z (+2 T)
- `RH.Thesis.Transfer.zeta_ne_zero_of_base_and_transfer` (2026-10-31, LIVE): 1:E/Z 2:E/Z (+2 T)
- `RH.Thesis.BanachWiden.riemannHypothesis_of_banach_approx` (2026-11-01): 2:E/Z 3:E/Z (+1 T)
- `RH.Thesis.BanachWiden.riemannHypothesis_of_fixedPoint_approx` (2026-11-01): 2:E/Z 3:E/Z (+1 T)
- `RH.Thesis.BanachWiden.riemannHypothesis_of_ricciScaling_approx` (2026-11-01): 2:E/Z 3:E/Z (+1 T)
- `RH.Thesis.BornHeight.riemannHypothesis_of_construction` (2026-11-01): 1:E/Z
- `RH.Thesis.Fib.zeta_ne_zero_of_golden_induction` (2026-10-31): 2:E/Z 3:E/Z (+3 T)
- `RH.Thesis.MoebiusDoor.rh_of_mertensSqrt` (2026-11-01): 1:W/A2
- `RH.Thesis.MoebiusDoor.riemannZeta_ne_zero_of_half_lt_re` (2026-11-01): 1:W/A2 (+2 T)
- `RH.Thesis.Polya.rh_of_realRooted_near_zero` (2026-11-01): 1:E/Z
- `RH.Thesis.Throat.zeta_ne_zero_of_throat_gram` (2026-10-31): 6:E/Z 7:E/Z (+7 T)
- `RH.Thesis.riemannZeta_ne_zero_of_mem_Ioo` (2026-11-01): no hypothesis with content (+2 T)

**`RH.riemann_hypothesis`** (1)

- `RH.riemann_hypothesis` (2026-10-25, LIVE): no hypothesis with content (+1 T)

**`RH.riemann_hypothesis_of_zeta_ne_zero`** (1)

- `RH.riemann_hypothesis_of_zeta_ne_zero` (2026-10-25, LIVE): 1:S/A3

**`RH.zeta_ne_zero_of_half_lt_re`** (1)

- `RH.zeta_ne_zero_of_half_lt_re` (2026-10-25, LIVE): no hypothesis with content (+2 T)

**`DesertTargetAudit`** (1)

- `DesertTargetAudit.V265.riemannHypothesis_of_twoWidthBound` (2026-11-15): 1:W/A2

**`RH.AlpoClose`** (2)

- `RH.AlpoClose.leaf_of_everyCharacter` (2026-11-20): 1:S/A3
- `RH.AlpoClose.riemannHypothesis_of_everyCharacter` (2026-11-20): 1:S/A3

**`RH.BerryKeating`** (1)

- `RH.BerryKeating.Operator.riemannHypothesis_of_berryKeating` (2026-11-02): 2:E/Z 3:E/Z (+1 T)

**`RH.BlowupReader`** (1)

- `RH.BlowupReader.riemannHypothesis_of_corrected_tendsto` (2026-11-19): 2:S/A3 (+1 T)

**`RH.Bootstrap`** (21)

- `RH.Bootstrap.CriticalDuality.riemannHypothesis_of_steps_or_tail` (2026-11-19): 1:E/Z
- `RH.Bootstrap.GoldenChain.riemannHypothesis_of_magicW_ge_five` (2026-11-19): 1:E/Z 2:E/Z
- `RH.Bootstrap.GoldenChain.riemannHypothesis_of_oneSided_golden_reader` (2026-11-19): 1:W/A2
- `RH.Bootstrap.GoldenChain.riemannHypothesis_of_pfLevelG` (2026-11-19): 1:E/Z 2:E/Z
- `RH.Bootstrap.GoldenChain.riemannHypothesis_of_pfLevelG_ge_three` (2026-11-19): 1:E/Z 2:E/Z
- `RH.Bootstrap.GoldenChain.riemannHypothesis_of_pfLevelG_ge_three_levels` (2026-11-19): 1:E/Z
- `RH.Bootstrap.GoldenChain.riemannHypothesis_of_pfLevelG_levels` (2026-11-19): 1:E/Z
- `RH.Bootstrap.GoldenChain.thesisRH_of_pfLevelG` (2026-11-19): 1:E/Z 2:E/Z
- `RH.Bootstrap.Kerr.riemannHypothesis_of_zeros_in_gap` (2026-11-16): 1:S/A3
- `RH.Bootstrap.Kerr.riemannHypothesis_of_zeros_in_kerr_range` (2026-11-16): 1:S/A3
- `RH.Bootstrap.NullWire.riemannHypothesis_of_approxLifts` (2026-11-16): 1:E/Z
- `RH.Bootstrap.NullWire.riemannHypothesis_of_approx_far_at_critical` (2026-11-16): 1:E/Z
- `RH.Bootstrap.NullWire.riemannHypothesis_of_far_at_critical` (2026-11-16): 1:E/Z
- `RH.Bootstrap.NullWire.riemannHypothesis_of_lifts` (2026-11-16): 1:E/Z
- `RH.Bootstrap.NullWire.riemannHypothesis_of_magicP_at_critical` (2026-11-16): 1:E/Z
- `RH.Bootstrap.NullWire.riemannHypothesis_of_magicP_or_critical` (2026-11-16): 1:E/Z
- `RH.Bootstrap.NullWire.riemannHypothesis_of_steps_or_critical` (2026-11-16): 1:E/Z
- `RH.Bootstrap.Winding.riemannHypothesis_of_power_levels_hecke` (2026-11-16): 1:S/A3
- `RH.Bootstrap.Winding.riemannHypothesis_of_winding_bound` (2026-11-16): 1:S/A3
- `RH.Bootstrap.Winding.riemannHypothesis_of_winding_levels` (2026-11-16): 1:E/Z 2:E/Z
- `RH.Bootstrap.riemannHypothesis_of_far` (2026-11-16): 1:E/Z

**`RH.BoundGivesHeat`** (3)

- `RH.BoundGivesHeat.riemannHypothesis_of_ramanujanAt` (2026-11-19): 2:E/Z (+1 T)
- `RH.BoundGivesHeat.riemannHypothesis_of_ramanujanBound` (2026-11-19): 1:E/Z
- `RH.BoundGivesHeat.zeta_ne_zero_of_ramanujanAt` (2026-11-19): 2:E/Z (+3 T)

**`RH.BrandtLatch`** (3)

- `RH.BrandtLatch.riemannHypothesis_of_deficit_limit` (2026-11-19): 3:E/Z 4:E/Z (+2 T)
- `RH.BrandtLatch.riemannHypothesis_of_intertwining_limit` (2026-11-19): 3:N/Z 6:N/Z 7:N/Z 8:E/Z (+4 T)
- `RH.BrandtLatch.riemannHypothesis_of_pencil_limit` (2026-11-19): 3:N/Z 6:N/Z 7:E/Z (+4 T)

**`RH.BrandtSeries`** (1)

- `RH.BrandtSeries.zeta_ne_zero_of_neg` (2026-11-19): no hypothesis with content (+2 T)

**`RH.BrandtSites`** (4)

- `RH.BrandtSites.rh_of_brandtCert_ferromagnets` (2026-11-15): 4:N/Z 11:E/Z (+9 T)
- `RH.BrandtSites.rh_of_brandtCert_ferromagnets_vitali` (2026-11-15): 4:N/Z 11:O/Z 13:E/Z (+10 T)
- `RH.BrandtSites.rh_of_brandtCert_sites` (2026-11-15): 4:N/Z 6:N/Z 10:N/Z 11:N/Z 17:E/Z (+12 T)
- `RH.BrandtSites.rh_of_brandtCert_sites_vitali` (2026-11-15): 4:N/Z 6:N/Z 10:N/Z 11:N/Z 17:O/Z 19:E/Z (+13 T)

**`RH.CascadeBridge`** (1)

- `RH.CascadeBridge.rh_of_cascadeBridge` (2026-11-02): 1:E/Z

**`RH.CodeHodge`** (2)

- `RH.CodeHodge.riemannHypothesis_of_code_cells` (2026-11-18): 3:E/Z 4:O/Z (+2 T)
- `RH.CodeHodge.riemannHypothesis_of_code_cells_ge_three` (2026-11-18): 3:E/Z 4:O/Z (+2 T)

**`RH.CoinDoor`** (1)

- `RH.CoinDoor.riemannHypothesis_of_flips_pay` (2026-11-19): 1:E/Z

**`RH.Collab`** (1)

- `RH.Collab.Mellin.riemannHypothesis_of_twisted_bound` (2026-11-06): 2:W/A2 (+1 T)

**`RH.Companion`** (3)

- `RH.Companion.companionUnitary_imp_leaf` (2026-11-06): 1:E/Z
- `RH.Companion.companionUnitary_imp_mathlibRH` (2026-11-06): 1:E/Z
- `RH.Companion.companionUnitary_imp_thesisRH` (2026-11-06): 1:E/Z

**`RH.Connect`** (1)

- `RH.Connect.SheetIdentity.riemannHypothesis_of_sheetExcess` (2026-11-18): 1:E/Z

**`RH.ConnectLeeYang`** (6)

- `RH.ConnectLeeYang.leaf_of_leeYang_stages` (2026-11-06): 2:N/Z 7:E/Z (+5 T)
- `RH.ConnectLeeYang.rh_of_deBruijn_sequence` (2026-11-06): 6:E/Z 7:E/Z (+5 T)
- `RH.ConnectLeeYang.rh_of_leeYang_approximants` (2026-11-06): 7:E/Z 8:O/Z 9:E/Z (+6 T)
- `RH.ConnectLeeYang.rh_of_realRooted_polynomials` (2026-11-06): 2:E/Z 3:E/Z (+1 T)
- `RH.ConnectLeeYang.rh_of_siteProd_approximants` (2026-11-06): 3:E/Z 8:E/Z (+6 T)
- `RH.ConnectLeeYang.riemannHypothesis_of_evenSector'` (2026-11-01): 1:E/Z

**`RH.ConnectRuelle`** (4)

- `RH.ConnectRuelle.rh_of_leeYang_ising_approximants` (2026-11-06): 13:E/Z (+12 T)
- `RH.ConnectRuelle.rh_of_leeYang_ising_diagonal` (2026-11-06): 11:E/Z (+10 T)
- `RH.ConnectRuelle.rh_of_primon_stages` (2026-11-06): 13:E/Z (+12 T)
- `RH.ConnectRuelle.rh_of_xiIsLeeYangLimit` (2026-11-06): 1:E/Z

**`RH.ConnectWeil`** (1)

- `RH.ConnectWeil.riemannHypothesis_of_matrices` (2026-11-01): 1:E/Z

**`RH.Connections`** (20)

- `RH.Connections.NullWindow.Wire.riemannHypothesis_of_no_critical_null_vector` (2026-11-10): 1:E/Z
- `RH.Connections.NullWindow.Wire.riemannHypothesis_of_no_euler_lagrange_null_vector` (2026-11-10): 1:E/Z
- `RH.Connections.NullWindow.Wire.riemannHypothesis_of_no_null_vector_ge_three` (2026-11-10): 1:E/Z
- `RH.Connections.NullWindow.Wire.riemannHypothesis_of_no_route1_skeleton` (2026-11-10): 1:E/Z
- `RH.Connections.NullWindow.riemannHypothesis_of_cut_overlap` (2026-11-18): 5:O/Z 8:E/Z (+6 T)
- `RH.Connections.NullWindow.riemannHypothesis_of_kernel_overlap` (2026-11-18): 8:O/Z 11:E/Z (+9 T)
- `RH.Connections.NullWindow.riemannHypothesis_of_localised_ground_states` (2026-11-18): 1:O/Z 2:E/Z 8:O/Z 9:E/Z (+5 T)
- `RH.Connections.NullWindow.riemannHypothesis_of_localised_limit` (2026-11-18): 1:E/Z 5:O/Z 9:E/Z (+6 T)
- `RH.Connections.NullWindow.riemannHypothesis_of_lowerAt_tendsto` (2026-11-18): 5:E/Z (+4 T)
- `RH.Connections.NullWindow.riemannHypothesis_of_nearNull_overlap` (2026-11-18): 5:O/Z 13:E/Z 16:E/Z (+13 T)
- `RH.Connections.NullWindow.riemannHypothesis_of_nearNull_overlap_rate` (2026-11-18): 5:O/Z 12:E/Z 15:E/Z 16:E/Z (+12 T)
- `RH.Connections.NullWindow.riemannHypothesis_of_no_null_vector` (2026-11-09): 1:E/Z
- `RH.Connections.NullWindow.riemannHypothesis_of_overlap` (2026-11-18): 5:O/Z 13:E/Z 14:E/Z (+11 T)
- `RH.Connections.NullWindow.riemannHypothesis_of_overlap_rate` (2026-11-18): 5:O/Z 13:E/Z 14:E/Z (+11 T)
- `RH.Connections.WidenShell.riemannHypothesis_of_crossBound` (2026-11-09): 1:E/Z 2:E/Z
- `RH.Connections.Wire.riemannHypothesis_of_mixed_steps` (2026-11-15): 1:E/Z
- `RH.Connections.Wire.riemannHypothesis_of_regularizedL_ne_zero` (2026-11-10): 1:S/A3
- `RH.Connections.Wire.riemannHypothesis_of_regularizedL_ne_zero_renormalized` (2026-11-10): 1:S/A3
- `RH.Connections.Wire.riemannHypothesis_of_rungMap_two` (2026-11-10): 1:E/Z
- `RH.Connections.Wire.riemannHypothesis_of_xiZeros_re_le` (2026-11-10): 1:S/A3

**`RH.ConnesVSQuad`** (25)

- `RH.ConnesVSQuad.GroundLimit.rh_of_xi_ne_zero_rightStrip` (2026-11-19): 1:S/A3
- `RH.ConnesVSQuad.GroundLimit.riemannHypothesis_of_weil_ground_states_envelope` (2026-11-15): 9:O/Z 10:O/Z 20:E/Z (+17 T)
- `RH.ConnesVSQuad.GroundLimit.riemannHypothesis_of_weil_ground_states_envelope_cfun` (2026-11-19): 9:O/Z 10:O/Z 20:E/Z (+17 T)
- `RH.ConnesVSQuad.GroundLimit.riemannHypothesis_of_weil_ground_states_limit` (2026-11-15): 9:O/Z 10:O/Z 21:E/Z (+18 T)
- `RH.ConnesVSQuad.GroundLimit.riemannHypothesis_of_weil_ground_states_limit_cfun` (2026-11-19): 9:O/Z 10:O/Z 21:E/Z (+18 T)
- `RH.ConnesVSQuad.GroundLimit.riemannHypothesis_of_weil_ground_states_real_axis` (2026-11-19): 9:O/Z 10:O/Z 12:O/Z 23:O/Z 26:E/Z (+21 T)
- `RH.ConnesVSQuad.GroundLimit.riemannHypothesis_of_weil_ground_states_real_axis_envelope` (2026-11-19): 9:O/Z 10:O/Z 12:O/Z 22:O/Z 25:E/Z (+20 T)
- `RH.ConnesVSQuad.GroundLimit.riemannHypothesis_of_weil_ground_states_real_points` (2026-11-19): 9:O/Z 10:O/Z 12:O/Z 22:O/Z 25:E/Z (+20 T)
- `RH.ConnesVSQuad.GroundLimit.riemannHypothesis_of_weil_ground_states_two_points` (2026-11-19): 9:O/Z 10:O/Z 12:O/Z 18:O/Z 19:O/Z 23:E/Z (+17 T)
- `RH.ConnesVSQuad.GroundLimit.riemannHypothesis_of_zeroFree_limit_real_axis` (2026-11-19): 7:E/Z 9:O/Z 12:E/Z (+9 T)
- `RH.ConnesVSQuad.QiGround.riemannHypothesis_of_specialQ_ground_states_limit` (2026-11-15): 4:O/Z 12:O/Z 13:O/Z 14:O/Z 25:E/Z (+20 T)
- `RH.ConnesVSQuad.QiGround.riemannHypothesis_of_specialQ_ground_states_limit_cfun` (2026-11-19): 4:O/Z 12:O/Z 13:O/Z 14:O/Z 25:E/Z (+20 T)
- `RH.ConnesVSQuad.QiGround.riemannHypothesis_of_weilK_ground_states_limit` (2026-11-15): 9:O/Z 10:O/Z 21:E/Z (+18 T)
- `RH.ConnesVSQuad.QiGround.riemannHypothesis_of_weilK_ground_states_limit_cfun` (2026-11-19): 9:O/Z 10:O/Z 21:E/Z (+18 T)
- `RH.ConnesVSQuad.QiGround.riemannHypothesis_of_weilK_ground_states_limit_dedekind` (2026-11-15): 9:O/Z 10:O/Z 21:E/Z (+18 T)
- `RH.ConnesVSQuad.Wire.rh_of_toeplitz_ground_states` (2026-11-15): 4:O/Z 6:O/Z 8:O/Z 14:E/Z (+10 T)
- `RH.ConnesVSQuad.Wire.rh_of_toeplitz_ground_states_cfun` (2026-11-19): 4:O/Z 6:O/Z 8:O/Z 14:E/Z (+10 T)
- `RH.ConnesVSQuad.Wire.riemannHypothesis_of_density_ground_states` (2026-11-15): 12:O/Z 13:O/Z 14:O/Z 21:E/Z (+17 T)
- `RH.ConnesVSQuad.Wire.riemannHypothesis_of_specialQ_ground_states` (2026-11-15): 4:O/Z 12:O/Z 13:O/Z 14:O/Z 21:E/Z (+16 T)
- `RH.ConnesVSQuad.Wire.riemannHypothesis_of_specialQ_ground_states_cfun` (2026-11-19): 4:O/Z 12:O/Z 13:O/Z 14:O/Z 21:E/Z (+16 T)
- `RH.ConnesVSQuad.Wire.riemannHypothesis_of_weilPairing_nonneg_ge_four` (2026-11-15): 1:E/Z
- `RH.ConnesVSQuad.Wire.riemannHypothesis_of_weil_ground_states` (2026-11-15): 9:O/Z 10:O/Z 17:E/Z (+14 T)
- `RH.ConnesVSQuad.Wire.riemannHypothesis_of_weil_ground_states_cfun` (2026-11-19): 9:O/Z 10:O/Z 17:E/Z (+14 T)
- `RH.ConnesVSQuad.Wire.riemannHypothesis_of_weil_pairing_ground_states` (2026-11-15): 9:O/Z 10:O/Z 17:E/Z (+14 T)
- `RH.ConnesVSQuad.rh_of_toeplitz_kernels` (2026-11-15): 3:O/Z 5:O/Z 7:O/Z 12:E/Z (+8 T)

**`RH.DeepRH`** (2)

- `RH.DeepRH.zeta_ne_zero_of_primeSum` (2026-10-31): 2:W/A2 (+3 T)
- `RH.DeepRH.zeta_pole_corrected_door` (2026-10-31): 2:W/A2 (+3 T)

**`RH.DimCascade`** (1)

- `RH.DimCascade.rh_of_dimCascade` (2026-11-15): 1:E/Z

**`RH.DimensionCollapse`** (1)

- `RH.DimensionCollapse.rh_of_strip` (2026-11-06): 1:S/A3

**`RH.DoorCascade`** (1)

- `RH.DoorCascade.rh_of_curveTowerLimit` (2026-11-06): 1:E/Z

**`RH.DoorDeBruijn`** (4)

- `RH.DoorDeBruijn.LiXi.riemannHypothesis_of_li_poly_lower` (2026-11-06): 1:E/Z
- `RH.DoorDeBruijn.LiXi.riemannHypothesis_of_li_subexp_lower` (2026-11-06): 1:E/Z
- `RH.DoorDeBruijn.LiXi.thesisRH_of_li_poly_lower` (2026-11-06): 1:E/Z
- `RH.DoorDeBruijn.LiXi.thesisRH_of_li_subexp_lower` (2026-11-06): 1:E/Z

**`RH.EFBridge`** (1)

- `RH.EFBridge.riemannHypothesis_of_offLine_zero` (2026-11-15): 1:E/Z

**`RH.EisChain`** (4)

- `RH.EisChain.riemannHypothesis_of_Leta0_ne_zero` (2026-11-15): 1:S/A3
- `RH.EisChain.riemannHypothesis_of_pfLevelE` (2026-11-15): 1:E/Z 2:E/Z
- `RH.EisChain.riemannHypothesis_of_pfLevelE_ge_three` (2026-11-15): 1:E/Z 2:E/Z
- `RH.EisChain.thesisRH_of_pfLevelE` (2026-11-15): 1:E/Z 2:E/Z

**`RH.EisCriterion`** (2)

- `RH.EisCriterion.riemannHypothesis_of_pfLevelE` (2026-11-16): 1:E/Z
- `RH.EisCriterion.riemannHypothesis_of_pfLevelE_ge_three` (2026-11-16): 1:E/Z

**`RH.FillM8`** (1)

- `RH.FillM8.BrandtCert.Eisenstein.rh_of_congruence_banach` (2026-11-17): 6:N/Z 8:E/Z (+6 T)

**`RH.Flips`** (1)

- `RH.Flips.riemannHypothesis_of_dilation_galerkin` (2026-11-19): 3:O/Z 4:E/Z 5:O/Z (+2 T)

**`RH.FoldOrbits`** (4)

- `RH.FoldOrbits.rh_of_foldStep` (2026-11-06): 1:E/Z
- `RH.FoldOrbits.rh_of_rungDefinite` (2026-11-06): 1:S/A3
- `RH.FoldOrbits.zeta_ne_zero_of_re_nonpos` (2026-11-06): no hypothesis with content (+2 T)
- `RH.FoldOrbits.zeta_ne_zero_of_rh` (2026-11-06): 1:S/A3 (+2 T)

**`RH.FoldStepChase`** (3)

- `RH.FoldStepChase.Wire.riemannHypothesis_of_quasiRH_and_abscissa` (2026-11-15): 1:S/A3 2:E/Z
- `RH.FoldStepChase.Wire.riemannHypothesis_of_quasiRH_and_foldStepAt` (2026-11-15): 1:S/A3 2:E/Z
- `RH.FoldStepChase.zeta_mirror_ne` (2026-11-15): 1:S/A3 (+4 T)

**`RH.Golden`** (1)

- `RH.Golden.zeta_ne_zero_of_goldenRH` (2026-10-29): 1:S/A3 (+2 T)

**`RH.GoldenFold`** (1)

- `RH.GoldenFold.zeta_ne_zero_of_linearGoldenFold` (2026-11-06): 1:E/Z (+2 T)

**`RH.GoldenResidue`** (2)

- `RH.GoldenResidue.riemannHypothesis_of_dedekindGolden` (2026-11-15): 1:S/A3
- `RH.GoldenResidue.riemannHypothesis_of_oneSided_golden` (2026-11-15): 1:S/A3 2:W/A2

**`RH.GrossKeatingHeight`** (2)

- `RH.GrossKeatingHeight.riemannHypothesis_of_gkHeight` (2026-11-19): 1:E/Z
- `RH.GrossKeatingHeight.riemannHypothesis_of_heightHalf` (2026-11-19): 2:E/Z (+1 T)

**`RH.GroundExists`** (2)

- `RH.GroundExists.riemannHypothesis_of_compact_cut_overlap` (2026-11-18): 4:O/Z 7:E/Z (+5 T)
- `RH.GroundExists.riemannHypothesis_of_ground_overlap` (2026-11-18): 6:E/Z (+5 T)

**`RH.GzDoor`** (1)

- `RH.GzDoor.riemannHypothesis_of_Gz_bound` (2026-11-20): 3:W/A2 (+2 T)

**`RH.Hammer`** (6)

- `RH.Hammer.DeBruijnWired.RH.Plans.FillM13.rh_of_lambdaT_le_zero` (2026-11-06): 1:E/Z 2:E/Z
- `RH.Hammer.JensenClosed.RH.Jensen.rh_of_jensen_hyperbolic` (2026-11-06): 1:E/Z
- `RH.Hammer.WeilCohnElkies.riemannHypothesis_of_magic2` (2026-11-06): 1:E/Z
- `RH.Hammer.WeilCohnElkies.riemannHypothesis_of_magicE` (2026-11-06): 1:E/Z
- `RH.Hammer.WeilCohnElkies.riemannHypothesis_of_magicP` (2026-11-06): 1:E/Z
- `RH.Hammer.WeilCohnElkies.riemannHypothesis_of_magicP_hodge` (2026-11-06): 1:E/Z

**`RH.HawkingPage`** (1)

- `RH.HawkingPage.riemannHypothesis_of_confined_rungs` (2026-11-16): 1:S/A3

**`RH.HeatStep`** (1)

- `RH.HeatStep.riemannHypothesis_of_paysHeat` (2026-11-19): 1:E/Z

**`RH.HodgeRealisation`** (1)

- `RH.HodgeRealisation.rh_of_hodgeRealisation` (2026-11-02): 1:E/Z

**`RH.Horn`** (1)

- `RH.Horn.rh_of_hornLimit` (2026-11-06): 1:O/Z 2:O/Z 3:E/Z

**`RH.HornWick`** (2)

- `RH.HornWick.rh_of_door` (2026-11-06): 1:E/Z
- `RH.HornWick.rh_of_shedIsWeil` (2026-11-06): 1:E/Z

**`RH.Hub`** (1)

- `RH.Hub.mathlibRH_imp_thesisRH` (2026-10-31): 1:S/A3

**`RH.Hurwitz`** (1)

- `RH.Hurwitz.riemannHypothesis_of_zeroFree_limit` (2026-10-29): 7:E/Z 8:E/Z (+6 T)

**`RH.JitterbugStates`** (2)

- `RH.JitterbugStates.riemannHypothesis_of_cuboct_lines` (2026-11-19): 1:S/A3
- `RH.JitterbugStates.riemannHypothesis_of_triangle_state` (2026-11-19): 4:S/A3 (+3 T)

**`RH.KerrComplexTime`** (2)

- `RH.KerrComplexTime.Wire.riemannHypothesis_of_cool_corners` (2026-11-15): 1:S/A3
- `RH.KerrComplexTime.Wire.riemannHypothesis_of_photon_rung_inner_horizon` (2026-11-15): 1:S/A3

**`RH.KerrModeMap`** (1)

- `RH.KerrModeMap.Wire.riemannHypothesis_of_hecke_bound` (2026-11-15): 1:S/A3

**`RH.LeeYangHurwitz`** (1)

- `RH.LeeYangHurwitz.riemannHypothesis_of_leeYang_stages` (2026-10-31): 7:E/Z (+6 T)

**`RH.LeeYangOpening`** (1)

- `RH.LeeYangOpening.rh_of_unitRoot_products` (2026-11-19): 7:E/Z (+6 T)

**`RH.LeechLock`** (3)

- `RH.LeechLock.riemannHypothesis_of_leechLock` (2026-11-18): 1:O/Z 2:S/A3
- `RH.LeechLock.riemannHypothesis_of_lock` (2026-11-18): 6:O/Z 7:S/A3 (+5 T)
- `RH.LeechLock.riemannZeta_shift_ne_zero` (2026-11-18): no hypothesis with content (+3 T)

**`RH.Letter`** (10)

- `RH.Letter.rh_of_xi_ne_zero_halfStrip` (2026-11-19): 1:S/A3
- `RH.Letter.rh_of_zeta_ne_zero_halfStrip` (2026-11-19): 1:S/A3
- `RH.Letter.riemannHypothesis_of_fact64` (2026-11-19): 7:E/Z 8:E/Z (+6 T)
- `RH.Letter.riemannHypothesis_of_gap_and_trial` (2026-11-19): 10:E/Z 11:E/Z 13:E/Z 18:E/Z 20:E/Z 25:E/Z 26:E/Z (+19 T)
- `RH.Letter.riemannHypothesis_of_half_strip_limit` (2026-11-19): 3:E/Z 4:E/Z (+2 T)
- `RH.Letter.riemannHypothesis_of_temple` (2026-11-19): 7:E/Z 9:E/Z 11:E/Z 12:E/Z 13:E/Z (+8 T)
- `RH.Letter.riemannHypothesis_of_theorem61_and_fact64` (2026-11-19): 10:E/Z 11:E/Z 12:E/Z 24:E/Z (+20 T)
- `RH.Letter.zeta_ne_zero_of_close_at` (2026-11-19): 2:E/Z (+1 T)
- `RH.Letter.zeta_ne_zero_of_gap_trial_at` (2026-11-19): 6:E/Z 7:E/Z 8:E/Z 12:E/Z 13:E/Z (+8 T)
- `RH.Letter.zeta_ne_zero_of_level_close` (2026-11-19): 6:E/Z 7:E/Z (+5 T)

**`RH.LevelThree`** (1)

- `RH.LevelThree.Band.Wire.riemannHypothesis_of_pfLevel_ge_four` (2026-11-10): 1:E/Z

**`RH.LevinsonReflection`** (1)

- `RH.LevinsonReflection.riemannHypothesis_of_reflections` (2026-11-19): 3:E/Z 4:E/Z (+2 T)

**`RH.LevinsonStep`** (2)

- `RH.LevinsonStep.riemannHypothesis_of_cross` (2026-11-15): 2:E/Z 3:E/Z (+1 T)
- `RH.LevinsonStep.riemannHypothesis_of_oddPos_three_of_cross` (2026-11-15): 1:E/Z 2:E/Z

**`RH.NaturalHodge`** (2)

- `RH.NaturalHodge.rh_of_natural` (2026-11-02): 1:E/Z
- `RH.NaturalHodge.rh_of_natural_even` (2026-11-02): 1:E/Z

**`RH.NaturalHodgeWiring`** (1)

- `RH.NaturalHodgeWiring.riemannHypothesis_of_windowRealisation_tower` (2026-11-07): 1:E/Z

**`RH.NaturalOfMeasure`** (2)

- `RH.NaturalOfMeasure.riemannHypothesis_of_density` (2026-11-06): 2:E/Z 5:E/Z (+3 T)
- `RH.NaturalOfMeasure.riemannHypothesis_of_measure` (2026-11-06): 3:E/Z (+2 T)

**`RH.OddSectorTwo`** (1)

- `RH.OddSectorTwo.riemannHypothesis_of_cross_two` (2026-11-15): 1:E/Z

**`RH.OddThree`** (1)

- `RH.OddThree.riemannHypothesis_of_cross_three` (2026-11-16): 1:E/Z

**`RH.OneSided`** (24)

- `RH.OneSided.riemannHypothesis_of_bddBelow` (2026-11-19): 3:E/Z (+2 T)
- `RH.OneSided.riemannHypothesis_of_dilationRamanujan` (2026-11-18): 1:E/Z
- `RH.OneSided.riemannHypothesis_of_lowerAt_rpow` (2026-11-19): 1:E/Z
- `RH.OneSided.riemannHypothesis_of_oneSided_far` (2026-11-19): 3:W/A2 (+2 T)
- `RH.OneSided.riemannHypothesis_of_oneSided_mertens` (2026-11-15): 3:W/A2 (+2 T)
- `RH.OneSided.riemannHypothesis_of_oneSided_of_rel` (2026-11-15): 2:M/A1 5:W/A2 (+3 T)
- `RH.OneSided.riemannHypothesis_of_oneSided_riesz` (2026-11-15): 4:W/A2 (+3 T)
- `RH.OneSided.riemannHypothesis_of_oneSided_rungs` (2026-11-19): 4:W/A2 (+3 T)
- `RH.OneSided.riemannHypothesis_of_oneSided_sharp` (2026-11-15): 3:W/A2 (+2 T)
- `RH.OneSided.riemannHypothesis_of_photonFreePos` (2026-11-16): 1:E/Z
- `RH.OneSided.riemannHypothesis_of_softLower` (2026-11-19): 1:E/Z
- `RH.OneSided.riemannHypothesis_of_statPos` (2026-11-16): 1:E/Z
- `RH.OneSided.zeta_ne_zero_of_dilationRamanujan` (2026-11-18): 1:E/Z (+2 T)
- `RH.OneSided.zeta_ne_zero_of_oneSided_dilAvg` (2026-11-15): 10:W/A2 13:M/A1 (+11 T)
- `RH.OneSided.zeta_ne_zero_of_oneSided_dilAvgP` (2026-11-15): 10:W/A2 13:M/A1 (+11 T)
- `RH.OneSided.zeta_ne_zero_of_oneSided_exponent` (2026-11-15): 6:W/A2 (+7 T)
- `RH.OneSided.zeta_ne_zero_of_oneSided_far` (2026-11-16): 11:W/A2 14:M/A1 (+12 T)
- `RH.OneSided.zeta_ne_zero_of_oneSided_far_self` (2026-11-19): 5:W/A2 (+6 T)
- `RH.OneSided.zeta_ne_zero_of_oneSided_mertens_exponent` (2026-11-15): 5:W/A2 (+6 T)
- `RH.OneSided.zeta_ne_zero_of_one_lt_re_of_softLower` (2026-11-19): no hypothesis with content (+2 T)
- `RH.OneSided.zeta_ne_zero_of_photonFreePos` (2026-11-16): 1:E/Z (+2 T)
- `RH.OneSided.zeta_ne_zero_of_softLower` (2026-11-19): 3:E/Z (+4 T)
- `RH.OneSided.zeta_ne_zero_of_statPos` (2026-11-16): 1:E/Z (+2 T)
- `RH.OneSided.zeta_ne_zero_of_statPos_pair` (2026-11-16): 1:E/Z 10:M/A1 (+8 T)

**`RH.OverlapGap`** (8)

- `RH.OverlapGap.riemannHypothesis_of_approx_cut_overlap` (2026-11-19): 7:E/Z 10:E/Z (+8 T)
- `RH.OverlapGap.riemannHypothesis_of_approx_ground_overlap` (2026-11-19): 7:E/Z (+6 T)
- `RH.OverlapGap.riemannHypothesis_of_approx_kernel_overlap` (2026-11-19): 12:E/Z 15:E/Z (+13 T)
- `RH.OverlapGap.riemannHypothesis_of_approx_nearNull_overlap` (2026-11-19): 7:E/Z 17:E/Z 20:E/Z (+17 T)
- `RH.OverlapGap.riemannHypothesis_of_approx_overlap` (2026-11-19): 7:E/Z 17:E/Z 18:E/Z (+15 T)
- `RH.OverlapGap.riemannHypothesis_of_gap` (2026-11-19): 8:E/Z 9:E/Z (+7 T)
- `RH.OverlapGap.riemannHypothesis_of_ground_xiKernel_overlap` (2026-11-19): 6:E/Z (+5 T)
- `RH.OverlapGap.riemannHypothesis_of_xiKernel_overlap` (2026-11-19): 5:E/Z 8:E/Z (+6 T)

**`RH.P2M`** (1)

- `RH.P2M.riemannZeta_neg_odd_ne_zero` (2026-11-02): no hypothesis with content (+2 T)

**`RH.Paths`** (2)

- `RH.Paths.FirstFailure.rh_of_allLevels` (2026-11-06): 1:E/Z
- `RH.Paths.SpecZ.rh_of_specZCohomology` (2026-11-15): 1:E/Z

**`RH.PencilGaps`** (2)

- `RH.PencilGaps.Wire.riemannHypothesis_of_eichlerGram_sectors_no_harch` (2026-11-15): 3:E/Z 5:E/Z 7:E/Z (+4 T)
- `RH.PencilGaps.riemannHypothesis_of_eichlerGram_sectors` (2026-10-29): 3:E/Z 6:E/Z 8:E/Z (+5 T)

**`RH.PhotonRenorm`** (1)

- `RH.PhotonRenorm.riemannHypothesis_of_renormalized` (2026-10-29): 2:E/Z (+1 T)

**`RH.PhotonSector`** (1)

- `RH.PhotonSector.riemannHypothesis_of_photonTower` (2026-10-29): 2:E/Z (+1 T)

**`RH.PinnedLatch`** (1)

- `RH.PinnedLatch.riemannHypothesis_of_pinned_limit` (2026-11-19): 6:E/Z 7:E/Z (+5 T)

**`RH.Plans`** (9)

- `RH.Plans.DedekindGaussian.riemannHypothesis_of_dedekindGaussian_ne_zero` (2026-11-15): 1:S/A3
- `RH.Plans.DoorWiden.rh_of_brandt_banach` (2026-11-15): 3:E/Z 4:E/Z (+2 T)
- `RH.Plans.DoorWiden.rh_of_margin_induction` (2026-11-15): 3:E/Z 4:E/Z (+2 T)
- `RH.Plans.Hammer.NaturalOfMeasure.riemannHypothesis_of_density` (2026-11-15): 2:E/Z 5:E/Z (+3 T)
- `RH.Plans.Hammer.NaturalOfMeasure.riemannHypothesis_of_measure` (2026-11-15): 3:E/Z (+2 T)
- `RH.Plans.Stitches.cascade_imp_leaf` (2026-11-15): 1:E/Z
- `RH.Plans.Stitches.even_imp_leaf` (2026-11-15): 1:E/Z
- `RH.Plans.Stitches.natural_imp_leaf` (2026-11-15): 1:E/Z
- `RH.Plans.WidenPrime.rh_of_steps` (2026-11-15): 1:E/Z 2:E/Z

**`RH.QiChain`** (3)

- `RH.QiChain.riemannHypothesis_of_pfLevelK` (2026-11-15): 1:E/Z 2:E/Z
- `RH.QiChain.riemannHypothesis_of_pfLevelK_ge_four` (2026-11-15): 1:E/Z 2:E/Z
- `RH.QiChain.thesisRH_of_pfLevelK` (2026-11-15): 1:E/Z 2:E/Z

**`RH.QiCriterion`** (2)

- `RH.QiCriterion.riemannHypothesis_of_pfLevelK` (2026-11-16): 1:E/Z
- `RH.QiCriterion.riemannHypothesis_of_pfLevelK_ge_four` (2026-11-16): 1:E/Z

**`RH.RicciHorth`** (2)

- `RH.RicciHorth.rh_of_brandt_banach_clip` (2026-11-16): 8:E/Z (+7 T)
- `RH.RicciHorth.rh_of_brandt_banach_heckeClip` (2026-11-16): 7:E/Z (+6 T)

**`RH.RiemannRochAttack`** (2)

- `RH.RiemannRochAttack.rh_of_weilRR` (2026-11-06): 1:E/Z
- `RH.RiemannRochAttack.rh_of_weilRRQ` (2026-11-06): 1:E/Z

**`RH.RungRoute`** (3)

- `RH.RungRoute.riemannHypothesis_of_contraction` (2026-11-15): 6:E/Z (+5 T)
- `RH.RungRoute.riemannHypothesis_of_isometry` (2026-11-15): 5:E/Z (+4 T)
- `RH.RungRoute.riemannHypothesis_of_rungMaps` (2026-11-07): 1:E/Z

**`RH.SecondDiffDoor`** (2)

- `RH.SecondDiffDoor.riemannHypothesis_of_secondDiff` (2026-11-19): 2:W/A2 (+1 T)
- `RH.SecondDiffDoor.zeta_ne_zero_of_secondDiff` (2026-11-19): 2:W/A2 (+3 T)

**`RH.Sections`** (13)

- `RH.Sections.SquareDoor.riemannHypothesis_of_pinned_completions` (2026-11-18): 1:E/Z
- `RH.Sections.SquareDoor.riemannHypothesis_of_shared_diagonals` (2026-11-18): 1:E/Z
- `RH.Sections.SquareDoor.riemannHypothesis_of_squareResiduals` (2026-11-18): 1:E/Z
- `RH.Sections.riemannHypothesis_of_approx` (2026-11-15): 3:E/Z (+2 T)
- `RH.Sections.riemannHypothesis_of_approx_xi` (2026-11-15): 1:E/Z
- `RH.Sections.riemannHypothesis_of_dist_xi` (2026-11-15): 1:E/Z
- `RH.Sections.riemannHypothesis_of_grass_completions` (2026-11-15): 1:E/Z
- `RH.Sections.riemannHypothesis_of_grass_ladder` (2026-11-19): 6:E/Z 7:E/Z (+5 T)
- `RH.Sections.riemannHypothesis_of_loop_completions` (2026-11-15): 1:E/Z
- `RH.Sections.zeta_ne_zero_of_approx` (2026-11-15): 6:E/Z (+5 T)
- `RH.Sections.zeta_ne_zero_of_close` (2026-11-15): 7:E/Z (+6 T)
- `RH.Sections.zeta_ne_zero_of_grass_close` (2026-11-15): 7:E/Z (+6 T)
- `RH.Sections.zeta_ne_zero_of_section_close_xi` (2026-11-15): 6:E/Z (+5 T)

**`RH.Shot`** (11)

- `RH.Shot.rh_of_selfAdjoint` (2026-10-31): 1:S/A3
- `RH.Shot.riemannZeta_ne_zero_of_real` (2026-10-29): no hypothesis with content (+3 T)
- `RH.Shot.zeta_ne_zero_of_HSP` (2026-10-29): 4:E/Z (+5 T)
- `RH.Shot.zeta_ne_zero_of_eulerProduct_converges` (2026-10-29): 1:W/A2 (+2 T)
- `RH.Shot.zeta_ne_zero_of_goldenEulerProduct` (2026-10-29): 1:W/A2 (+2 T)
- `RH.Shot.zeta_ne_zero_of_hilbertPolya` (2026-10-29): 3:E/Z (+4 T)
- `RH.Shot.zeta_ne_zero_of_selfAdjoint` (2026-10-29): 1:S/A3 (+2 T)
- `RH.Shot.zeta_ne_zero_of_selfAdjoint_of_noRealZero` (2026-10-29): 1:S/A3 2:S/A3 (+2 T)
- `RH.Shot.zeta_ne_zero_of_tower` (2026-10-29): 2:E/Z (+3 T)
- `RH.Shot.zeta_ne_zero_of_transport` (2026-10-29): 6:E/Z (+7 T)
- `RH.Shot.zeta_ne_zero_of_weil_positivity` (2026-10-29): 1:E/Z (+2 T)

**`RH.StepanovM5`** (1)

- `RH.StepanovM5.riemannHypothesis_of_auxiliaries` (2026-11-20): 1:M/E2

**`RH.SymmetricLevels`** (1)

- `RH.SymmetricLevels.riemannHypothesis_of_symmetricLevels` (2026-10-29): 1:E/Z

**`RH.TowerLimit`** (1)

- `RH.TowerLimit.Wire.rh_of_brandtSystem_windowMap` (2026-11-15): 3:E/Z 4:E/Z (+2 T)

**`RH.TowerLimitRealisation`** (2)

- `RH.TowerLimitRealisation.riemannHypothesis_of_limitWindowRealisation` (2026-11-15): 1:E/Z
- `RH.TowerLimitRealisation.riemannHypothesis_of_limitWindowRealisation_wire` (2026-11-15): 1:E/Z

**`RH.TwelveFold`** (1)

- `RH.TwelveFold.riemannHypothesis_of_Z12_ne_zero` (2026-11-19): 1:S/A3

**`RH.VitaliLeeYang`** (10)

- `RH.VitaliLeeYang.leaf_of_leeYang_stages_vitali` (2026-11-15): 7:E/Z 10:E/Z (+8 T)
- `RH.VitaliLeeYang.rh_of_deBruijn_sequence_vitali` (2026-11-15): 6:E/Z 7:E/Z 9:E/Z (+6 T)
- `RH.VitaliLeeYang.rh_of_leeYang_approximants_vitali` (2026-11-15): 7:E/Z 8:E/Z 9:E/Z 11:E/Z (+7 T)
- `RH.VitaliLeeYang.rh_of_leeYang_ising_approximants_vitali` (2026-11-15): 13:E/Z 15:E/Z (+13 T)
- `RH.VitaliLeeYang.rh_of_leeYang_ising_diagonal_vitali` (2026-11-15): 11:E/Z 13:E/Z (+11 T)
- `RH.VitaliLeeYang.rh_of_primon_stages_vitali` (2026-11-15): 13:E/Z 16:E/Z (+14 T)
- `RH.VitaliLeeYang.rh_of_realRooted_polynomials_vitali` (2026-11-15): 2:E/Z 3:E/Z 5:E/Z (+2 T)
- `RH.VitaliLeeYang.rh_of_siteProd_approximants_vitali` (2026-11-15): 8:E/Z 10:E/Z (+8 T)
- `RH.VitaliLeeYang.riemannHypothesis_of_leeYang_stages_vitali` (2026-11-15): 7:E/Z 10:E/Z (+8 T)
- `RH.VitaliLeeYang.riemannHypothesis_of_zeroFree_limit_vitali` (2026-11-15): 7:E/Z 8:E/Z 11:E/Z (+8 T)

**`RH.WLevel`** (1)

- `RH.WLevel.rh_of_wCascade` (2026-11-06): 1:E/Z

**`RH.WalkAngle`** (1)

- `RH.WalkAngle.TwoPrimes.riemannHypothesis_of_real_hecke_two_three` (2026-11-19): 1:S/A3

**`RH.WardSpectral`** (1)

- `RH.WardSpectral.rh_of_spectral` (2026-11-15): 1:E/Z

**`RH.WeilParity`** (1)

- `RH.WeilParity.riemannHypothesis_of_sectors` (2026-10-29): 1:E/Z 2:O/Z 3:E/Z 4:E/Z

**`RH.Window`** (6)

- `RH.Window.leaf_of_thesisRH` (2026-10-31): 1:S/A3 (+2 T)
- `RH.Window.zeta_ne_zero_of_definite_double` (2026-10-31): 3:E/Z (+4 T)
- `RH.Window.zeta_ne_zero_of_golden_fold` (2026-10-31): 6:E/Z (+7 T)
- `RH.Window.zeta_ne_zero_of_krein_double` (2026-10-31): 6:E/Z (+7 T)
- `RH.Window.zeta_ne_zero_of_photon_double` (2026-10-31): 5:E/Z (+6 T)
- `RH.Window.zeta_ne_zero_of_square_plus_nonneg` (2026-10-31): 5:E/Z (+6 T)

**`RH.Wire`** (1)

- `RH.Wire.riemannHypothesis_of_weil_eq_onLine` (2026-11-06): 1:E/Z

**`RH.WiringAuto`** (250)

- `RH.WiringAuto.door_1` (2026-11-15): 1:E/Z 2:E/Z
- `RH.WiringAuto.door_10` (2026-11-15): 1:S/A3
- `RH.WiringAuto.door_100` (2026-11-15, vacuous): 1:O/Z 2:O/Z 3:O/Z 4:O/Z
- `RH.WiringAuto.door_104` (2026-11-15): 3:S/A3 (+2 T)
- `RH.WiringAuto.door_105` (2026-11-15): 3:S/A3 (+2 T)
- `RH.WiringAuto.door_106` (2026-11-15): 3:S/A3 (+2 T)
- `RH.WiringAuto.door_107` (2026-11-15, vacuous): 3:O/Z (+2 T)
- `RH.WiringAuto.door_108` (2026-11-15, vacuous): 1:O/Z 2:O/Z
- `RH.WiringAuto.door_11` (2026-11-15): 1:E/Z
- `RH.WiringAuto.door_110` (2026-11-15, vacuous): 1:S/A3 2:O/Z 3:O/Z
- `RH.WiringAuto.door_111` (2026-11-15, vacuous): 1:O/Z 2:O/Z
- `RH.WiringAuto.door_112` (2026-11-15, vacuous): 1:E/Z 2:O/Z 3:O/Z
- `RH.WiringAuto.door_113` (2026-11-15, vacuous): 1:O/Z 2:O/Z 3:O/Z
- `RH.WiringAuto.door_114` (2026-11-15, vacuous): 1:O/Z
- `RH.WiringAuto.door_115` (2026-11-15, vacuous): 1:O/Z 2:O/Z
- `RH.WiringAuto.door_116` (2026-11-15, vacuous): 1:S/A3 2:O/Z
- `RH.WiringAuto.door_117` (2026-11-15, vacuous): 1:O/Z
- `RH.WiringAuto.door_118` (2026-11-15, vacuous): 1:O/Z
- `RH.WiringAuto.door_119` (2026-11-15, vacuous): 1:O/Z 2:O/Z
- `RH.WiringAuto.door_126` (2026-11-15): 1:E/Z 2:E/Z
- `RH.WiringAuto.door_13` (2026-11-15): 1:E/Z 2:E/Z
- `RH.WiringAuto.door_14` (2026-11-15): 1:E/Z 2:E/Z
- `RH.WiringAuto.door_148` (2026-11-15, vacuous): 1:O/Z 2:E/Z
- `RH.WiringAuto.door_158` (2026-11-15): 1:E/Z
- `RH.WiringAuto.door_160` (2026-11-15): 1:O/Z 2:E/Z 3:E/Z
- `RH.WiringAuto.door_162` (2026-11-15, vacuous): 1:O/Z 2:O/Z
- `RH.WiringAuto.door_163` (2026-11-15): 1:E/Z
- `RH.WiringAuto.door_166` (2026-11-15, vacuous): 1:E/Z 2:O/Z
- `RH.WiringAuto.door_169` (2026-11-15): 1:E/Z
- `RH.WiringAuto.door_17` (2026-11-15, vacuous): 1:E/Z 2:O/Z 3:E/Z 4:E/Z 5:O/Z
- `RH.WiringAuto.door_171` (2026-11-15): 2:E/Z (+5 T)
- `RH.WiringAuto.door_172` (2026-11-15): 2:E/Z 5:E/Z (+4 T)
- `RH.WiringAuto.door_173` (2026-11-15): 2:E/Z 5:S/A3 (+4 T)
- `RH.WiringAuto.door_174` (2026-11-15): 2:E/Z 5:E/Z (+4 T)
- `RH.WiringAuto.door_175` (2026-11-15): 2:E/Z 6:O/Z (+4 T)
- `RH.WiringAuto.door_176` (2026-11-15): 2:E/Z (+5 T)
- `RH.WiringAuto.door_179` (2026-11-15): 2:E/Z 6:O/Z (+4 T)
- `RH.WiringAuto.door_180` (2026-11-15): 2:E/Z 5:E/Z (+4 T)
- `RH.WiringAuto.door_181` (2026-11-15): 2:E/Z 5:O/Z 6:E/Z (+4 T)
- `RH.WiringAuto.door_182` (2026-11-15): 2:E/Z (+5 T)
- `RH.WiringAuto.door_183` (2026-11-15): 2:E/Z (+5 T)
- `RH.WiringAuto.door_185` (2026-11-15): 2:E/Z 5:O/Z (+3 T)
- `RH.WiringAuto.door_189` (2026-11-15): 2:E/Z (+5 T)
- `RH.WiringAuto.door_190` (2026-11-15): 2:E/Z 7:O/Z (+5 T)
- `RH.WiringAuto.door_191` (2026-11-15): 2:E/Z 6:O/Z (+4 T)
- `RH.WiringAuto.door_192` (2026-11-15): 2:E/Z 5:O/Z 6:E/Z (+4 T)
- `RH.WiringAuto.door_193` (2026-11-15): 2:E/Z 5:S/A3 (+4 T)
- `RH.WiringAuto.door_194` (2026-11-15): 2:E/Z 5:O/Z (+3 T)
- `RH.WiringAuto.door_195` (2026-11-15): 2:E/Z (+5 T)
- `RH.WiringAuto.door_196` (2026-11-15): 2:E/Z 5:O/Z (+5 T)
- `RH.WiringAuto.door_199` (2026-11-15): 2:E/Z 5:O/Z (+3 T)
- `RH.WiringAuto.door_2` (2026-11-15, vacuous): 1:O/Z
- `RH.WiringAuto.door_200` (2026-11-15, vacuous): 2:O/Z 5:O/Z 6:O/Z (+3 T)
- `RH.WiringAuto.door_201` (2026-11-15, vacuous): 2:O/Z 5:E/Z 6:O/Z (+3 T)
- `RH.WiringAuto.door_202` (2026-11-15, vacuous): 2:O/Z 5:S/A3 6:O/Z (+3 T)
- `RH.WiringAuto.door_203` (2026-11-15, vacuous): 2:O/Z 5:E/Z 6:O/Z (+3 T)
- `RH.WiringAuto.door_204` (2026-11-15, vacuous): 2:O/Z 5:O/Z 6:E/Z (+3 T)
- `RH.WiringAuto.door_205` (2026-11-15, vacuous): 2:O/Z 5:O/Z 6:O/Z (+3 T)
- `RH.WiringAuto.door_208` (2026-11-15, vacuous): 2:O/Z 5:O/Z 6:E/Z (+3 T)
- `RH.WiringAuto.door_209` (2026-11-15, vacuous): 2:O/Z 5:E/Z 6:O/Z (+3 T)
- `RH.WiringAuto.door_210` (2026-11-15, vacuous): 2:O/Z 5:O/Z 6:E/Z 7:O/Z (+3 T)
- `RH.WiringAuto.door_211` (2026-11-15, vacuous): 2:O/Z 5:O/Z 6:O/Z (+3 T)
- `RH.WiringAuto.door_212` (2026-11-15, vacuous): 2:O/Z 5:O/Z 6:E/Z 7:O/Z (+3 T)
- `RH.WiringAuto.door_213` (2026-11-15, vacuous): 2:O/Z 5:O/Z 6:O/Z (+3 T)
- `RH.WiringAuto.door_214` (2026-11-15, vacuous): 2:O/Z 5:O/Z 6:O/Z (+3 T)
- `RH.WiringAuto.door_216` (2026-11-15): 2:O/Z 5:E/Z (+3 T)
- `RH.WiringAuto.door_220` (2026-11-15, vacuous): 2:O/Z 5:O/Z 6:O/Z (+3 T)
- `RH.WiringAuto.door_222` (2026-11-15, vacuous): 2:O/Z 5:O/Z 6:E/Z (+3 T)
- `RH.WiringAuto.door_223` (2026-11-15, vacuous): 2:O/Z 5:O/Z 6:E/Z 7:O/Z (+3 T)
- `RH.WiringAuto.door_224` (2026-11-15, vacuous): 2:O/Z 5:S/A3 6:O/Z (+3 T)
- `RH.WiringAuto.door_225` (2026-11-15): 2:O/Z 5:E/Z (+3 T)
- `RH.WiringAuto.door_226` (2026-11-15, vacuous): 2:O/Z 5:O/Z 6:O/Z (+3 T)
- `RH.WiringAuto.door_227` (2026-11-15, vacuous): 2:O/Z 5:O/Z 6:O/Z 7:O/Z (+3 T)
- `RH.WiringAuto.door_230` (2026-11-15): 2:O/Z 5:E/Z (+3 T)
- `RH.WiringAuto.door_231` (2026-11-15): 2:S/A3 (+1 T)
- `RH.WiringAuto.door_232` (2026-11-15, vacuous): 1:E/Z 4:O/Z (+2 T)
- `RH.WiringAuto.door_233` (2026-11-15): 1:E/Z 4:O/Z (+2 T)
- `RH.WiringAuto.door_234` (2026-11-15): 1:E/Z 4:E/Z (+2 T)
- `RH.WiringAuto.door_235` (2026-11-15): 1:E/Z 4:S/A3 (+2 T)
- `RH.WiringAuto.door_236` (2026-11-15): 1:E/Z 4:E/Z (+2 T)
- `RH.WiringAuto.door_237` (2026-11-15): 1:E/Z 4:E/Z (+2 T)
- `RH.WiringAuto.door_238` (2026-11-15, vacuous): 1:E/Z 4:O/Z (+2 T)
- `RH.WiringAuto.door_240` (2026-11-15): 1:E/Z 4:E/Z (+2 T)
- `RH.WiringAuto.door_241` (2026-11-15): 1:E/Z 4:E/Z (+2 T)
- `RH.WiringAuto.door_242` (2026-11-15): 1:E/Z 4:O/Z 5:E/Z (+2 T)
- `RH.WiringAuto.door_243` (2026-11-15): 1:E/Z (+2 T)
- `RH.WiringAuto.door_244` (2026-11-15): 1:E/Z 4:E/Z 5:E/Z (+2 T)
- `RH.WiringAuto.door_245` (2026-11-15, vacuous): 1:E/Z 4:O/Z (+2 T)
- `RH.WiringAuto.door_246` (2026-11-15): 1:E/Z 4:O/Z (+2 T)
- `RH.WiringAuto.door_248` (2026-11-15): 1:E/Z 4:E/Z (+2 T)
- `RH.WiringAuto.door_252` (2026-11-15, vacuous): 1:E/Z 4:O/Z (+2 T)
- `RH.WiringAuto.door_254` (2026-11-15): 1:E/Z 4:E/Z (+2 T)
- `RH.WiringAuto.door_255` (2026-11-15): 1:E/Z 4:S/A3 (+2 T)
- `RH.WiringAuto.door_256` (2026-11-15): 1:E/Z 4:E/Z (+2 T)
- `RH.WiringAuto.door_257` (2026-11-15, vacuous): 1:E/Z 4:O/Z (+2 T)
- `RH.WiringAuto.door_258` (2026-11-15, vacuous): 1:E/Z 4:O/Z 5:O/Z (+2 T)
- `RH.WiringAuto.door_261` (2026-11-15): 1:E/Z 4:E/Z (+2 T)
- `RH.WiringAuto.door_262` (2026-11-15, vacuous): 1:O/Z 4:O/Z 5:O/Z (+2 T)
- `RH.WiringAuto.door_263` (2026-11-15, vacuous): 1:O/Z 4:O/Z 5:E/Z (+2 T)
- `RH.WiringAuto.door_264` (2026-11-15, vacuous): 1:O/Z 4:E/Z 5:O/Z (+2 T)
- `RH.WiringAuto.door_265` (2026-11-15, vacuous): 1:O/Z 4:S/A3 5:O/Z (+2 T)
- `RH.WiringAuto.door_266` (2026-11-15, vacuous): 1:O/Z 4:E/Z 5:O/Z (+2 T)
- `RH.WiringAuto.door_267` (2026-11-15, vacuous): 1:O/Z 4:O/Z 5:E/Z (+2 T)
- `RH.WiringAuto.door_268` (2026-11-15, vacuous): 1:O/Z 4:O/Z 5:O/Z (+2 T)
- `RH.WiringAuto.door_27` (2026-11-15, vacuous): 1:E/Z 2:O/Z 3:E/Z
- `RH.WiringAuto.door_271` (2026-11-15, vacuous): 1:O/Z 4:O/Z 5:E/Z (+2 T)
- `RH.WiringAuto.door_272` (2026-11-15, vacuous): 1:O/Z 4:E/Z 5:O/Z (+2 T)
- `RH.WiringAuto.door_273` (2026-11-15, vacuous): 1:O/Z 4:O/Z 5:E/Z 6:O/Z (+2 T)
- `RH.WiringAuto.door_274` (2026-11-15, vacuous): 1:O/Z 4:O/Z 5:O/Z (+2 T)
- `RH.WiringAuto.door_275` (2026-11-15): 1:O/Z 4:E/Z (+2 T)
- `RH.WiringAuto.door_276` (2026-11-15, vacuous): 1:O/Z 4:O/Z 5:O/Z (+2 T)
- `RH.WiringAuto.door_277` (2026-11-15, vacuous): 1:O/Z 4:O/Z 5:E/Z (+2 T)
- `RH.WiringAuto.door_279` (2026-11-15): 1:O/Z 4:E/Z (+2 T)
- `RH.WiringAuto.door_283` (2026-11-15, vacuous): 1:O/Z 4:O/Z 5:O/Z (+2 T)
- `RH.WiringAuto.door_285` (2026-11-15, vacuous): 1:O/Z 4:O/Z 5:E/Z (+2 T)
- `RH.WiringAuto.door_286` (2026-11-15, vacuous): 1:O/Z 4:S/A3 5:O/Z (+2 T)
- `RH.WiringAuto.door_287` (2026-11-15): 1:O/Z 4:E/Z (+2 T)
- `RH.WiringAuto.door_288` (2026-11-15, vacuous): 1:O/Z 4:O/Z 5:O/Z (+2 T)
- `RH.WiringAuto.door_289` (2026-11-15, vacuous): 1:O/Z 4:O/Z 5:O/Z 6:O/Z (+2 T)
- `RH.WiringAuto.door_292` (2026-11-15): 1:O/Z 4:E/Z (+2 T)
- `RH.WiringAuto.door_293` (2026-11-15): 1:S/A3
- `RH.WiringAuto.door_294` (2026-11-15): 1:S/A3
- `RH.WiringAuto.door_295` (2026-11-15): 1:S/A3
- `RH.WiringAuto.door_297` (2026-11-15): 1:E/Z 2:E/Z 3:E/Z
- `RH.WiringAuto.door_298` (2026-11-15): 1:E/Z 2:E/Z 3:E/Z 4:O/Z
- `RH.WiringAuto.door_3` (2026-11-15, vacuous): 2:O/Z 3:E/Z 4:E/Z (+1 T)
- `RH.WiringAuto.door_306` (2026-11-15): 1:E/Z 2:O/Z 3:E/Z 4:E/Z
- `RH.WiringAuto.door_316` (2026-11-15): 1:E/Z 2:N/H1 3:O/Z
- `RH.WiringAuto.door_318` (2026-11-15, vacuous): 1:E/Z 2:O/Z
- `RH.WiringAuto.door_319` (2026-11-15, vacuous): 1:E/Z 2:O/Z
- `RH.WiringAuto.door_32` (2026-11-15, vacuous): 1:E/Z 2:S/A3 3:O/Z 4:O/Z
- `RH.WiringAuto.door_320` (2026-11-15): 1:E/Z 2:O/Z
- `RH.WiringAuto.door_321` (2026-11-15, vacuous): 1:O/Z 3:O/Z 4:E/Z 5:E/Z (+1 T)
- `RH.WiringAuto.door_322` (2026-11-15, vacuous): 1:O/Z 2:O/Z 3:E/Z 4:E/Z
- `RH.WiringAuto.door_323` (2026-11-15, vacuous): 1:O/Z 2:O/Z 3:E/Z 4:E/Z
- `RH.WiringAuto.door_324` (2026-11-15): 1:O/Z 3:E/Z (+1 T)
- `RH.WiringAuto.door_326` (2026-11-15): 1:E/Z 2:S/A3
- `RH.WiringAuto.door_330` (2026-11-15): 1:S/A3
- `RH.WiringAuto.door_333` (2026-11-15, vacuous): 1:E/Z 2:O/Z
- `RH.WiringAuto.door_334` (2026-11-15): 1:E/Z
- `RH.WiringAuto.door_335` (2026-11-15): 1:S/A3
- `RH.WiringAuto.door_337` (2026-11-15): 1:E/Z
- `RH.WiringAuto.door_338` (2026-11-15, vacuous): 1:S/A3 (+1 T)
- `RH.WiringAuto.door_339` (2026-11-15, vacuous): 1:S/A3 2:W/A3
- `RH.WiringAuto.door_340` (2026-11-15): 6:S/A3 (+5 T)
- `RH.WiringAuto.door_343` (2026-11-15): 1:E/Z
- `RH.WiringAuto.door_348` (2026-11-15, vacuous): 1:E/Z 3:E/Z 4:E/Z (+1 T)
- `RH.WiringAuto.door_362` (2026-11-15, vacuous): 1:E/Z 2:S/A3 (+1 T)
- `RH.WiringAuto.door_372` (2026-11-15, vacuous): 1:E/Z 3:E/Z (+1 T)
- `RH.WiringAuto.door_382` (2026-11-15, vacuous): 1:E/Z 2:E/Z (+1 T)
- `RH.WiringAuto.door_384` (2026-11-15, vacuous): 1:E/Z 3:O/Z 4:E/Z 5:E/Z (+1 T)
- `RH.WiringAuto.door_386` (2026-11-15, vacuous): 1:E/Z (+2 T)
- `RH.WiringAuto.door_387` (2026-11-15, vacuous): 1:E/Z 2:E/Z (+1 T)
- `RH.WiringAuto.door_390` (2026-11-15, vacuous): 1:E/Z 2:E/Z (+1 T)
- `RH.WiringAuto.door_393` (2026-11-15, vacuous): 1:E/Z 3:E/Z (+1 T)
- `RH.WiringAuto.door_395` (2026-11-15): 1:E/Z 2:E/Z
- `RH.WiringAuto.door_396` (2026-11-15, vacuous): 1:E/Z 3:E/Z 4:E/Z (+1 T)
- `RH.WiringAuto.door_397` (2026-11-15, vacuous): 1:E/Z 3:E/Z (+1 T)
- `RH.WiringAuto.door_398` (2026-11-15, vacuous): 1:E/Z 3:E/Z 4:E/Z (+1 T)
- `RH.WiringAuto.door_399` (2026-11-15, vacuous): 1:E/Z 3:E/Z (+1 T)
- `RH.WiringAuto.door_4` (2026-11-15): 1:E/Z 2:E/Z
- `RH.WiringAuto.door_400` (2026-11-15, vacuous): no hypothesis with content (+3 T)
- `RH.WiringAuto.door_401` (2026-11-15): 3:E/Z (+2 T)
- `RH.WiringAuto.door_402` (2026-11-15): 3:S/A3 (+2 T)
- `RH.WiringAuto.door_403` (2026-11-15): 3:E/Z (+2 T)
- `RH.WiringAuto.door_404` (2026-11-15): 3:E/Z (+2 T)
- `RH.WiringAuto.door_405` (2026-11-15, vacuous): no hypothesis with content (+3 T)
- `RH.WiringAuto.door_407` (2026-11-15): 3:E/Z (+2 T)
- `RH.WiringAuto.door_408` (2026-11-15): 3:E/Z (+2 T)
- `RH.WiringAuto.door_409` (2026-11-15): 4:E/Z (+3 T)
- `RH.WiringAuto.door_410` (2026-11-15, vacuous): no hypothesis with content (+3 T)
- `RH.WiringAuto.door_411` (2026-11-15): 3:E/Z 4:E/Z (+2 T)
- `RH.WiringAuto.door_412` (2026-11-15, vacuous): no hypothesis with content (+3 T)
- `RH.WiringAuto.door_413` (2026-11-15): 3:E/Z (+2 T)
- `RH.WiringAuto.door_418` (2026-11-15, vacuous): no hypothesis with content (+3 T)
- `RH.WiringAuto.door_421` (2026-11-15): 3:E/Z 4:E/Z (+2 T)
- `RH.WiringAuto.door_422` (2026-11-15): 3:S/A3 (+2 T)
- `RH.WiringAuto.door_424` (2026-11-15, vacuous): no hypothesis with content (+3 T)
- `RH.WiringAuto.door_425` (2026-11-15, vacuous): 3:O/Z (+3 T)
- `RH.WiringAuto.door_426` (2026-11-15): 3:E/Z (+2 T)
- `RH.WiringAuto.door_427` (2026-11-15): 3:E/Z (+2 T)
- `RH.WiringAuto.door_437` (2026-11-15): 1:E/Z 2:E/Z 3:E/Z
- `RH.WiringAuto.door_440` (2026-11-15, vacuous): 1:E/Z 2:E/Z (+1 T)
- `RH.WiringAuto.door_453` (2026-11-15, vacuous): 1:S/A3 (+1 T)
- `RH.WiringAuto.door_461` (2026-11-15): 1:E/Z
- `RH.WiringAuto.door_469` (2026-11-15, vacuous): 2:E/Z 3:E/Z (+2 T)
- `RH.WiringAuto.door_472` (2026-11-15): 1:E/Z
- `RH.WiringAuto.door_473` (2026-11-15, vacuous): 1:E/Z 2:E/Z (+1 T)
- `RH.WiringAuto.door_475` (2026-11-15, vacuous): 1:O/Z 2:E/Z 3:E/Z 4:E/Z (+1 T)
- `RH.WiringAuto.door_477` (2026-11-15, vacuous): 1:E/Z 2:E/Z (+1 T)
- `RH.WiringAuto.door_48` (2026-11-15, vacuous): 1:E/Z 3:E/Z 4:E/Z (+2 T)
- `RH.WiringAuto.door_480` (2026-11-15, vacuous): 1:E/Z (+2 T)
- `RH.WiringAuto.door_483` (2026-11-15, vacuous): 1:E/Z 2:E/Z (+1 T)
- `RH.WiringAuto.door_484` (2026-11-15): 1:E/Z
- `RH.WiringAuto.door_485` (2026-11-15): 1:E/Z 2:E/Z
- `RH.WiringAuto.door_487` (2026-11-15): 1:E/Z 2:E/Z
- `RH.WiringAuto.door_489` (2026-11-15, vacuous): 2:E/Z (+2 T)
- `RH.WiringAuto.door_490` (2026-11-15, vacuous): 2:E/Z (+2 T)
- `RH.WiringAuto.door_492` (2026-11-15, vacuous): 2:E/Z 5:E/Z 6:E/Z (+3 T)
- `RH.WiringAuto.door_493` (2026-11-15, vacuous): 2:E/Z 4:E/Z 5:E/Z (+2 T)
- `RH.WiringAuto.door_494` (2026-11-15, vacuous): 2:E/Z 4:E/Z 5:E/Z (+2 T)
- `RH.WiringAuto.door_495` (2026-11-15): 2:E/Z 4:E/Z (+2 T)
- `RH.WiringAuto.door_497` (2026-11-15): 1:S/A3 2:S/A3
- `RH.WiringAuto.door_499` (2026-11-15): 1:E/Z (+1 T)
- `RH.WiringAuto.door_5` (2026-11-15): 1:E/Z 2:E/Z
- `RH.WiringAuto.door_500` (2026-11-15, vacuous): no hypothesis with content (+1 T)
- `RH.WiringAuto.door_501` (2026-11-15, vacuous): 1:S/A3 (+1 T)
- `RH.WiringAuto.door_502` (2026-11-15): 4:W/A2 (+3 T)
- `RH.WiringAuto.door_505` (2026-11-15): 3:E/Z 5:E/Z 7:E/Z (+4 T)
- `RH.WiringAuto.door_506` (2026-11-15): 3:E/Z 5:E/Z 7:E/Z (+5 T)
- `RH.WiringAuto.door_509` (2026-11-15, vacuous): 2:E/Z 3:E/Z (+2 T)
- `RH.WiringAuto.door_512` (2026-11-15, vacuous): 1:S/A3 (+2 T)
- `RH.WiringAuto.door_515` (2026-11-15, vacuous): 1:E/Z 3:E/Z (+2 T)
- `RH.WiringAuto.door_516` (2026-11-15, vacuous): 2:O/Z 3:E/Z 4:E/Z 5:E/Z (+2 T)
- `RH.WiringAuto.door_517` (2026-11-15, vacuous): 1:E/Z 3:E/Z (+2 T)
- `RH.WiringAuto.door_519` (2026-11-15, vacuous): 2:E/Z 3:E/Z (+2 T)
- `RH.WiringAuto.door_52` (2026-11-15, vacuous): 1:E/Z 2:E/Z 4:E/Z (+2 T)
- `RH.WiringAuto.door_521` (2026-11-15): 3:E/Z (+2 T)
- `RH.WiringAuto.door_522` (2026-11-15): 3:E/Z (+3 T)
- `RH.WiringAuto.door_54` (2026-11-15, vacuous): 1:E/Z 3:O/Z 4:E/Z 5:E/Z 6:E/Z (+2 T)
- `RH.WiringAuto.door_56` (2026-11-15, vacuous): 1:E/Z (+2 T)
- `RH.WiringAuto.door_57` (2026-11-15, vacuous): 1:E/Z 2:E/Z 4:E/Z (+2 T)
- `RH.WiringAuto.door_6` (2026-11-15): 2:E/Z (+1 T)
- `RH.WiringAuto.door_60` (2026-11-15, vacuous): 1:E/Z 2:E/Z (+2 T)
- `RH.WiringAuto.door_63` (2026-11-15, vacuous): 1:E/Z 3:E/Z 4:E/Z (+2 T)
- `RH.WiringAuto.door_65` (2026-11-15, vacuous): 1:S/A3 (+1 T)
- `RH.WiringAuto.door_66` (2026-11-15, vacuous): 2:E/Z (+2 T)
- `RH.WiringAuto.door_68` (2026-11-15): 1:E/Z 2:N/H1 3:E/Z
- `RH.WiringAuto.door_69` (2026-11-15): 1:S/A3
- `RH.WiringAuto.door_7` (2026-11-15): 1:S/A3
- `RH.WiringAuto.door_71` (2026-11-15, vacuous): 1:E/Z (+1 T)
- `RH.WiringAuto.door_72` (2026-11-15): 1:E/Z 2:N/H1 3:E/Z
- `RH.WiringAuto.door_75` (2026-11-15, vacuous): 1:O/Z 2:O/Z (+1 T)
- `RH.WiringAuto.door_76` (2026-11-15): 1:O/Z 2:O/Z 3:E/Z
- `RH.WiringAuto.door_77` (2026-11-15): 1:O/Z 2:O/Z 3:S/A3
- `RH.WiringAuto.door_78` (2026-11-15): 1:O/Z 2:O/Z 3:E/Z
- `RH.WiringAuto.door_79` (2026-11-15): 1:O/Z 2:O/Z 3:E/Z
- `RH.WiringAuto.door_8` (2026-11-15): 1:S/A3
- `RH.WiringAuto.door_80` (2026-11-15, vacuous): 1:O/Z 2:O/Z (+1 T)
- `RH.WiringAuto.door_82` (2026-11-15): 1:O/Z 2:O/Z 3:E/Z
- `RH.WiringAuto.door_83` (2026-11-15): 1:O/Z 2:O/Z 3:E/Z
- `RH.WiringAuto.door_84` (2026-11-15): 1:O/Z 2:O/Z 4:E/Z (+1 T)
- `RH.WiringAuto.door_85` (2026-11-15, vacuous): 1:O/Z 2:O/Z (+1 T)
- `RH.WiringAuto.door_86` (2026-11-15): 1:O/Z 2:O/Z 3:E/Z 4:E/Z
- `RH.WiringAuto.door_87` (2026-11-15, vacuous): 1:O/Z 2:O/Z (+1 T)
- `RH.WiringAuto.door_9` (2026-11-15): 1:S/A3
- `RH.WiringAuto.door_93` (2026-11-15, vacuous): 1:O/Z 2:O/Z (+1 T)
- `RH.WiringAuto.door_96` (2026-11-15): 1:O/Z 2:O/Z 3:E/Z 4:E/Z
- `RH.WiringAuto.door_97` (2026-11-15): 1:O/Z 2:O/Z 3:S/A3
- `RH.WiringAuto.door_99` (2026-11-15, vacuous): 1:O/Z 2:O/Z (+1 T)

**`RH.WiringPass`** (28)

- `RH.WiringPass.riemannHypothesis_of_IR_nonneg` (2026-11-15): 1:E/Z
- `RH.WiringPass.riemannHypothesis_of_S3` (2026-11-15): 1:E/Z
- `RH.WiringPass.riemannHypothesis_of_S3_above_cut` (2026-11-15): 1:E/Z
- `RH.WiringPass.riemannHypothesis_of_all_cuts` (2026-11-15): 1:E/Z
- `RH.WiringPass.riemannHypothesis_of_bostConnes_dominance` (2026-11-15): 1:E/Z
- `RH.WiringPass.riemannHypothesis_of_brandt_hilbertPolya` (2026-11-15): 3:E/Z (+2 T)
- `RH.WiringPass.riemannHypothesis_of_certified_gram_sectors` (2026-11-15): 11:E/Z 13:E/Z 15:E/Z (+12 T)
- `RH.WiringPass.riemannHypothesis_of_completedRung` (2026-11-15): 1:S/A3
- `RH.WiringPass.riemannHypothesis_of_d2Lines_explicit` (2026-11-15): 1:S/A3
- `RH.WiringPass.riemannHypothesis_of_d4Lines_explicit` (2026-11-15): 1:S/A3
- `RH.WiringPass.riemannHypothesis_of_dilationStep` (2026-11-15): 1:E/Z
- `RH.WiringPass.riemannHypothesis_of_dilation_galerkin` (2026-11-15): 1:E/Z
- `RH.WiringPass.riemannHypothesis_of_domination` (2026-11-15): 1:E/Z
- `RH.WiringPass.riemannHypothesis_of_e8Lines_explicit` (2026-11-15): 1:S/A3
- `RH.WiringPass.riemannHypothesis_of_even_and_odd` (2026-11-15): 1:E/Z 2:E/Z
- `RH.WiringPass.riemannHypothesis_of_kernel_domination` (2026-11-15): 1:E/Z
- `RH.WiringPass.riemannHypothesis_of_magic` (2026-11-15): 1:E/Z
- `RH.WiringPass.riemannHypothesis_of_magicD` (2026-11-15): 1:E/Z
- `RH.WiringPass.riemannHypothesis_of_oddLinearRealisation` (2026-11-15): 1:E/Z 3:E/Z 4:E/Z (+1 T)
- `RH.WiringPass.riemannHypothesis_of_orbitFoldStep` (2026-11-15): 1:S/A3
- `RH.WiringPass.riemannHypothesis_of_pfl_one` (2026-11-15): 1:E/Z
- `RH.WiringPass.riemannHypothesis_of_primeCerts` (2026-11-15): 1:E/Z 2:E/Z
- `RH.WiringPass.riemannHypothesis_of_prime_power_levels` (2026-11-15): 1:E/Z 2:E/Z
- `RH.WiringPass.riemannHypothesis_of_real_step` (2026-11-15): 1:E/Z
- `RH.WiringPass.riemannHypothesis_of_rungDefiniteUpTo` (2026-11-15): 1:S/A3
- `RH.WiringPass.riemannHypothesis_of_sevenEighths_and_low_rungs` (2026-11-15): 1:S/A3 2:S/A3
- `RH.WiringPass.riemannHypothesis_of_shed_levels` (2026-11-15): 2:N/H1 3:E/Z (+1 T)
- `RH.WiringPass.riemannHypothesis_of_statPos` (2026-11-15): 1:E/Z

**`RH.ZQSwitch`** (3)

- `RH.ZQSwitch.MagicMap.Wire.riemannHypothesis_of_poincare_ge_three` (2026-11-15): 1:E/Z
- `RH.ZQSwitch.MagicMap.riemannHypothesis_of_poincare` (2026-11-15): 1:E/Z
- `RH.ZQSwitch.Rung.riemannHypothesis_of_rungMagic` (2026-11-07): 1:E/Z

**`RH.ZeroModel`** (1)

- `RH.ZeroModel.riemannHypothesis_of_parts` (2026-11-19): 1:E/Z

**`TestA`** (1)

- `TestA.rh_of_eichlerGram_even` (2026-11-15): 4:E/Z (+3 T)

**`ZetaPoleDoor`** (2)

- `ZetaPoleDoor.door` (2026-11-15): 2:E/Z (+2 T)
- `ZetaPoleDoor.zeta_pole_corrected_door` (2026-11-15): 2:E/Z (+3 T)

**`riemannHypothesis_of_all_rungs`** (1)

- `riemannHypothesis_of_all_rungs` (2026-11-06): 1:S/A3

**`riemannHypothesis_of_collapseRung_two`** (1)

- `riemannHypothesis_of_collapseRung_two` (2026-11-06): 1:S/A3

**`riemannHypothesis_of_re_logDeriv_xi_nonneg`** (1)

- `riemannHypothesis_of_re_logDeriv_xi_nonneg` (2026-11-06): 1:E/Z

**`riemannZeta_ne_zero_re_zero`** (1)

- `riemannZeta_ne_zero_re_zero` (2026-11-06): no hypothesis with content (+1 T)

**`sectors_no_harch`** (1)

- `sectors_no_harch` (2026-11-15): 1:E/Z 2:E/Z 3:E/Z
