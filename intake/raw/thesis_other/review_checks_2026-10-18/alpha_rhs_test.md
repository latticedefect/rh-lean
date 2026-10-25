# α right-hand-side test, pre-registered (2026-10-18)

Brief: `alpha_test_brief_2026-10-18.md`, SHA-256 `88edfcc1e800710cb9b25b447372b5248793f74458aa32adafd9b1aa7de2692a` (checked before starting).
Declaration: `alpha_rhs_candidates.json`, SHA-256 **`f988a5332858b7418105e0f3e05417d5fadf4ff37e0ffb115c061642e37dd99e`**, written 2026-10-18 10:42:21 EDT by `checks/alpha_rhs_declare.py`, before any family member's δ or fixed point was computed. The Stage 2 script recomputes this hash from the file and prints it as its first line.

Scripts and their outputs, all in `checks/`. Every number below comes from one of these:

| script | output | what it does |
|---|---|---|
| `alpha_rhs_corpus_search.py` | `alpha_rhs_corpus_search_out.txt` | corpus search (§6) |
| `alpha_rhs_declare.py` | `alpha_rhs_declare_out.txt`, the declaration JSON | Stage 1; diffs A, c, rhs and the 4×3 margins against the sources |
| `alpha_rhs_test.py` | `alpha_rhs_test_out.txt`, `alpha_rhs_test_out.json`, `alpha_rhs_test_F_CODATA2018_hits.json` | Stage 2 (pure Python, `Fraction`/`Decimal`; numpy for integer counting only) |
| `alpha_rhs_sage_crosscheck.sage` | `alpha_rhs_sage_crosscheck_out.txt`, `_out.json` | Sage 10.9 check of B₂(167) and R₁₆₇ only |
| `alpha_rhs_typed_diff.py` | `alpha_rhs_typed_diff_out.txt` | diffs Sage against Python, the targets against their sources, the 2018 hits against the vocabulary, and this report's tables against the Stage 2 JSON |

Tier marks: **[T]** theorem-grade, **[C]** computation-grade (exact arithmetic unless stated), **[I]** identification-grade.

## 1. Verdict

**α⁻¹ is calibrated, not predicted under this rule.** The declared pass rule (§3.4 of the brief) needed exactly one family member within one 2018 σ of CODATA 2018, and that member to be the thesis's own. Instead, **K(CODATA 2018) = 4,203**, and the thesis member is one of them. [C]

- **Every target is hit.** The same family puts 4,203, 7,466, 3,229, 1,209 and 9,816 right-hand sides within ±2.1×10⁻⁸ of CODATA 2018, CODATA 2022, Parker 2018 (Cs), Morel 2020 (Rb) and Fan 2023 (aₑ) respectively. The rule picks out none of the five determinations; by the declared threshold (K ≥ 10 for every target), F has no discriminating power. [C]
- **The negative control confirms it.** Freeing the three named margins as well (family F′) gives K′ ≈ 4.8–5.1×10¹⁰ for every target. By the declared rule, the naming vocabulary has no discriminating power. [C]
- **Standing pulls of the thesis value** against each target's own published σ: CODATA 2018 −1.0×10⁻⁷σ (the calibration point), CODATA 2022 −4.43σ, Parker 2018 +1.41σ, Morel 2020 −11.09σ, Fan 2023 −5.47σ (§4). [C]

## 2. The declared family and its size

What is fixed. These are as defined in `ch6_checks.py`, and the declaration script checked each one by script (all 12 diffs OK, `alpha_rhs_declare_out.txt`) [C]:

- **The matrix A** (rows g(1), g(−1), g′(1), g′(−1), Re g(i), Im g(i), mod3₁, mod3₂; det −768) matches the Lean `constraintA` in `DetAForcedMatrix.lean`, script 13's A and the harness's A.
- **The thesis digits c** match the Lean `alphaVacuumDigits`.
- **A·c** matches both the Lean `alphaRHS` and the chapter's eq:alpha-rhs-values.
- **The table margins** R = (−34, −96, 111, 51) and C = (129, 28, −125) match the chapter's 4×3 table.
- **The three named margins** are R₀ = −σ₃ = −34, C₁ = σ₁b = 28 and C₂ = −S³ = −125.
- **The digit map** is δ = Σ cₖ/240ᵏ.
- **The fixed point β\*** is the unique root above 3 of (z − 122 − δ)P(z) − zP′(z). P is the characteristic polynomial of B₂(167), rebuilt by `ch5_checks.brandt(167)` and equal to the `ch6_checks.py` literal.

The family F:

- **Rule.** Each of the six unnamed entries (R₁, R₂, R₃, C₀, g′(1), g′(−1)) is replaced by a value in V. V is the set of integers x with |x| ≤ 1000 at harness naming level ≤ 2: an exact entry of script 13's vocabulary not marked '?', an atom, or ±(u+v), ±(u−v), ±uv or ±u/v of two atoms. The digits must be integral with |cₖ| ≤ 120.
- **Vocabulary.** The vocabulary has 243 entries, 237 named (script 13, SHA-256 `45d64973…5f97`). The 39 atoms come from `harness.py` (SHA-256 `3a349427…7113`), line 42.
- **Size of V.** |V| = 886 of the 2,001 integers in [−1000, 1000]. V contains every integer in [−176, 176]. [C]
- **The thesis member is in F.** Its six entries name at levels 2, 0, 0, 2, 0, 0. The named margins are at level 0. [C]
- **C₀ is not a free entry.** C₀ = ΣR − C₁ − C₂ is implied by the other margins. The six replaced entries are therefore five free values plus the requirement that the implied C₀ is nameable. [T]
- **Coordinates.** With R₀, C₁, C₂ fixed, F is parameterized by the free digits (c₁, c₂, c₃, c₄, c₆); c₈ = −34 − c₄, c₇ = 28 − c₁ − c₄ and c₅ = −91 − c₂ + c₄ are forced. [T]

| family | size estimate | standard error | draws in the family / draws |
|---|---|---|---|
| F | 5.631×10¹⁰ | 6.5×10⁷ | 692,618 / 10⁷ |
| F (variant Va) | 5.556×10¹⁰ | 6.5×10⁷ | 683,379 / 10⁷ |
| F (variant Vb) | 5.697×10¹⁰ | 6.6×10⁷ | 700,753 / 10⁷ |
| F′ | 1.0719×10¹⁸ | 1.1×10¹⁵ | 941,916 / 10⁷ |

**Variants.** Both were declared in advance, are reported here, and are not used for the verdict. Va uses the chapter's and `ch6_checks.py`'s balanced convention −120 ≤ cₖ < 120 instead of the brief's |cₖ| ≤ 120. Vb drops the requirement that C₀ be nameable.

**How the sizes were estimated.** The sizes exceed 10⁷, so, as declared, they come from seeded uniform sampling of the free digits. F used 10⁷ draws of 5 digits with seed 20261018; F′ used 10⁷ draws of 8 digits with seed 20261019; both use numpy PCG64. Only the sizes are sampled. The counts K(t) and K′(t) in §3 are exhaustive. [C, sampled]

## 3. Counts K(t) and K′(t), window ±2.1×10⁻⁸ for every target

| target | value (published σ) | K | K, Va | K, Vb | K′ | distinct (c₁..c₄) among F hits | thesis member among hits | nearest other F member, \|β\*−t\| |
|---|---|---|---|---|---|---|---|---|
| CODATA2018 | 137.035999084(21) | 4,203 | 4,191 | 4,203 | 51,163,831,733 | 93 | yes | 3.4×10⁻¹⁴ |
| CODATA2022 | 137.035999177(21) | 7,466 | 7,439 | 7,466 | 49,224,645,159 | 96 | no | 1.04×10⁻¹⁰ |
| Parker2018_Cs | 137.035999046(27) | 3,229 | 3,211 | 3,229 | 47,579,708,600 | 50 | no | 5.9×10⁻⁹ |
| Morel2020_Rb | 137.035999206(11) | 1,209 | 1,208 | 1,209 | 48,039,815,302 | 18 | no | 1.57×10⁻⁸ |
| Fan2023_ae | 137.035999166(15) | 9,816 | 9,786 | 9,816 | 50,837,477,922 | 118 | no | 1.62×10⁻¹² |

All counts are exact enumerations [C]. The method:

- **From window to δ-interval.** On (3, ∞), h(z) = z − 137 − R(z) is strictly increasing (certificate in §5). So |β\* − t| ≤ w holds exactly when ⌈240⁸h(t−w)⌉ ≤ 240⁸δ ≤ ⌊240⁸h(t+w)⌋, evaluated in exact rationals. For CODATA 2018 that interval is δ ∈ [0.00413307831406577, 0.00413312032465722]. [T for the equivalence given §5; C for the bounds]
- **Prefixes.** Only 140 or 141 four-digit prefixes (c₁..c₄) can reach each window.
- **F.** For each prefix, the remaining free digit c₆ is enumerated over all 241 values.
- **F′.** For each prefix, the count over (c₅, c₆, c₇, c₈) is exact: the two moment conditions are coupled through an integer matrix product, and the window-edge prefixes are enumerated directly.

### 3a. K′ cross-check by sampling

| target | K′ exact | K′ sampled ± SE | z (exact − sampled)/SE |
|---|---|---|---|
| CODATA2018 | 51,163,831,733 | 5.085×10¹⁰ ± 1.5×10⁸ | +2.15 |
| CODATA2022 | 49,224,645,159 | 4.932×10¹⁰ ± 1.5×10⁸ | −0.66 |
| Parker2018_Cs | 47,579,708,600 | 4.773×10¹⁰ ± 1.4×10⁸ | −1.06 |
| Morel2020_Rb | 48,039,815,302 | 4.819×10¹⁰ ± 1.4×10⁸ | −1.03 |
| Fan2023_ae | 50,837,477,922 | 5.082×10¹⁰ ± 1.5×10⁸ | +0.14 |

The sampling used 10⁶ uniform draws per target over the window prefixes, seed 20261020. All five values fall within the declared 4-SE tolerance; the largest deviation is 2.15 SE. [C, sampled]

### 3b. What the CODATA 2018 hits consist of

- **Shared prefix.** All 4,203 hits share (c₁, c₂, c₃) = (1, −2, 16). [C]
- **The fourth digit.** c₄ takes 93 values, from −31 to 61. The lower end is set by the forced c₅ = −89 + c₄ ≥ −120. [C; T for the bound]
- **Other values of c₆.** 62 hits share the thesis prefix (1, −2, 16, −8) and differ from the thesis member only in c₆, which runs from −49 to 120.
- **The nearest neighbour.** The member nearest to the 2018 central value, apart from the thesis's own, is the thesis vector with c₆ = 120 instead of 113. Its entries R₂ = 118, C₀ = 136, g′(1) = 285 and g′(−1) = −667 are all in V, and it lies 3.4×10⁻¹⁴ from the central value. [C]

Reading [I]: the window fixes the three base-240 digits that the 2018 uncertainty resolves. The rule then admits about 19–72 completions per value of c₄, because V names every integer in [−176, 176] and 44% of [−1000, 1000].

## 4. Standing pulls of the thesis value

The pulls use β\*\_thesis = 137.035999083999997850019345962678786079769 (recomputed; it equals the chapter's printed 137.03599908399999785001934596267878607977 to all 41 printed digits) and each target's own published σ. [C]

| target | value (σ_t) | β\*_thesis − t | pull |
|---|---|---|---|
| CODATA2018 | 137.035999084(21) | −2.15×10⁻¹⁵ | −0.0000001 |
| CODATA2022 | 137.035999177(21) | −9.30×10⁻⁸ | −4.43 |
| Parker2018_Cs | 137.035999046(27) | +3.80×10⁻⁸ | +1.41 |
| Morel2020_Rb | 137.035999206(11) | −1.220×10⁻⁷ | −11.09 |
| Fan2023_ae | 137.035999166(15) | −8.20×10⁻⁸ | −5.47 |

No model uncertainty is attached to β\*_thesis. The chapter's only spread is the §6.4.7 Weyl-orbit ensemble, which it labels hypothetical and "not an action-derived prior". Its §6.4.4 also notes that the digits beyond the third are below the experimental resolution. The pulls are therefore against the measurement σ alone. These five rows are the live test that updates itself as measurements improve. [C]

## 5. Checks

- **B₂(167) rebuilt.** The pure-Python rebuild (`ch5_checks.brandt(167)`, 15×15, row sums 3) has a characteristic polynomial identical to the `ch6_checks.py` literal and to Sage's `BrandtModule(167).hecke_matrix(2).charpoly()`. [C]
- **R₁₆₇ checked two ways.** In Sage, R(z) = zP′/P − 15 equals the trace form Tr[B(zI−B)⁻¹] exactly at z = 137 and at all ten window endpoints. The Sage values equal the Python rationals exactly. [C]
- **Monotonicity certificate.** Sturm sequences on P give 15 real roots, 7 negative and none above 3, with P(3) = 0 and P′(3) = 90387 ≠ 0. On (3, ∞), each negative eigenvalue contributes at most |λ|/(z+|λ|)² ≤ 1/(4z) < 1/12 to R′, and the positive ones contribute negatively. So R′ < 7/12 and h′ > 5/12. Since h → −∞ at 3⁺ and h → +∞, β\* is unique for every δ, and the window equivalence in §3 is exact. [T given the exact Sturm counts]
- **Every F hit solved directly.** All 25,923 F hits across the five targets had β\* solved by Banach iteration at 60 digits; every one lies inside its window. [C]
- **2018 hits re-verified independently.** `alpha_rhs_typed_diff.py` rebuilds the vocabulary from script 13 and the harness and re-checks all 4,203 CODATA 2018 hits: box, named margins, six entries nameable, and δ in the window. All pass. [C]
- **F′ counting method validated.** It equals brute force on reduced digit boxes (|c₅..c₈| ≤ 12 and ≤ 20) in 24 cases: three prefixes × four window shapes × two box sizes, the shapes including the partial-c₅ edge cases. Separately, 2,000 sampled F′ hits had β\* solved directly, all inside the window. [C]
- **Thesis fixed point.** The recomputed value agrees with the chapter's printed digits (§4). [C]
- **Targets against their sources.** Each declared value and σ appears in its quoted sentence, and each quoted sentence occurs in the saved primary-source text (`alpha_rhs_typed_diff_out.txt`). [C]

## 6. Corpus search (rebuild rule)

**Terms**, case-insensitive regexes:

| term | pattern |
|---|---|
| integer relation | `integer[ _-]?relation\|lindep\|algdep` |
| PSLQ | `pslq` |
| LLL | `\bLLL\b\|lenstra` |
| lattice reduction | `lattice[ _-]?reduc\|basis[ _-]?reduc\|reduced[ _-]?basis` |
| continued fraction | `continued[ _-]?fraction\|contfract\|gencontfract` |
| Brandt module | `brandt` |
| Hecke operator | `hecke` |
| fine-structure | `fine[ _-]?structure` |
| resolvent trace | `resolvent` |
| extra: base-b digits (Mathlib names) | `Nat\.digits\|digits_add\|ofDigits` |
| extra: Smith normal form | `smith[ _-]?normal\|smithNormal` |

Each term was searched over file names in HEAD and over the contents of every blob present locally (`alpha_rhs_corpus_search_out.txt`).

| tree | files in HEAD | contents readable |
|---|---|---|
| `thesis_final/lean/Framework/` (incl. `Vendored/SpherePacking/`, 17 files) | 239 | 239 |
| `lean_rh_final/SpherePacking/` | 829 | 0 |
| `lean_rh_final/ClassicalRH/` (incl. `Confluence/`) | 131 | 3 |
| `lean_rh_final/RiemannHypothesis/` | 172 | 0 |
| `lean_rh_final/PrimeNumberTheoremAnd/` (the 8 `Mathlib/` files there included) | 68 | 0 |
| `lean_rh_final/RHClose/` | 1,906 | 0 |

**Why most contents were unreadable.** In this blobless clone, 2,819 distinct blobs of the lean_rh_final trees are absent locally. Each way of fetching them failed with "remote: Repository not found":

- a direct `git fetch` of the blob IDs, with the user's keychain credentials and with `gh` credentials;
- `git sparse-checkout add` of the five trees, as instructed. Git rolled this back: the sparse patterns and `git status` were byte-identical before and after.

No full Mathlib is vendored anywhere in the tree. [C]

**Outcome.**

- **No algorithmic hits.** PSLQ, LLL, lattice reduction and continued fraction have no hits in any readable file or any file name.
- **"Integer relation" hits are prose or false positives.** In Framework they are six prose uses referring to the framework's own arithmetic identities. The three name hits in RHClose are false positives ("…Shel**lIndep**endent…").
- **The other terms hit the thesis's own formalization and one vendored file.** Brandt, Hecke, resolvent and fine-structure hits are the framework's own formalization of B₂(167), its resolvent and α (for example `Framework/Brandt/BrandtMatrix167.lean`, `Framework/Alpha/ResolventDecomposition.lean`, `ResolventContraction.lean` and `Alpha/DetAForcedMatrix.lean`). The exception is the vendored `Framework/Vendored/HeckeOperatorsFromFLT.lean`; there are also file names in ClassicalRH, RHClose and RiemannHypothesis.
- **What the computation stands on.** The integer counting under a naming rule has nothing to stand on. The fixed part is checked against `Framework/Alpha/DetAForcedMatrix.lean` (A, c and rhs diffed by script).
- **The absence claim covers only readable files.** It covers the 239 Framework files and the 3 readable ClassicalRH files in full, and every file name in the other trees. It does **not** cover the contents of the 2,819 unreadable blobs. [C]

## 7. Sources read

- **The brief:** in full.
- **`06_alpha/chapter.md`:** §6.3–§6.4 (lines 537–2038), §6.5 (2039–2062) and §6.6.5 (2163–2209), all in full. The rest of the chapter was not read.
- **`THE_PICTURE_2026-09-06.md`:** lines 440–474, which contain the requested 452–463.
- **Review material:** `chapter6_evaluation.md` in full; `checks/ch6_checks.py` in full; `checks/ch5_checks.py` lines 1–162 (the part executed). `ss167.py` was not read.
- **The harness:** `harness.py` and `findings.md` in full; `results.md` and `results.json` not read.
- **Vocabulary source:** `07_mass_spectrum/sage/13_rhs_reconstruction.sage` in full.
- **Lean files:** `lean/Framework/Alpha/DetAForcedMatrix.lean` and `DetAForced.lean`, both in full.
- **Shared notes folder:** the sibling note `class_split_4loop_2026-10-18.md`, in full.
- **CODATA 2018** (Tiesinga et al., Rev. Mod. Phys. 93, 025010 (2021), NIST-hosted PDF): pages 1, 6 (§IV.D) and 44 (Table XXX) in full, of 63 pages.
  - Quote: "inverse fine-structure constant α−1 137.035 999 084(21) 1.5 × 10−10".
- **CODATA 2022:** the NIST value page in full and the arXiv:2409.03787 abstract in full; the paper's body was not read.
  - Quote: "Numerical value 137.035 999 177 Standard uncertainty 0.000 000 021 … Concise form 137.035 999 177(21) … Source: 2022 CODATA recommended values".
- **Parker et al., Science 360, 191 (2018):** the arXiv:1812.04130v2 abstract in full; body not read.
  - Quote: "…we recorded the most accurate measurement of the fine-structure constant to date: alpha = 1/137.035999046(27) at 2.0 x 10^-10 accuracy."
- **Morel et al., Nature 588, 61 (2020):** the HAL record hal-03107990v1 (abstract and metadata, DOI 10.1038/s41586-020-2964-7) in full; body not read.
  - Quote: "…determine the fine-structure constant α⁻¹ = 137.035999206(11) with a relative accuracy of 81 parts per trillion."
- **Fan et al., Phys. Rev. Lett. 130, 071801 (2023):** the arXiv:2209.13084v2 abstract in full; body not read.
  - Quote: "The new measurement and SM theory together predict α⁻¹ = 137.035 999 166 (15) [0.11 ppb]…"

## 8. Disclosures and deviations

- **What I knew before the hash.** I had already read the chapter's printed fixed point, its 14-member one-row family and its 7,645 corner-only count. I had also read the evaluation's digit vectors that reproduce CODATA 2022, Rb 2020 and Cs 2018, and the five target values. No δ or β\* of any family member was computed before the hash. The declaration lists this.
- **Two families and one window, as specified.** The test is about the brief's family, a six-entry replacement family. It is not the chapter's 14-alternative family, which frees only g(−1). The window is one 2018 σ for every target, as the brief specifies, not each target's own σ.
- **The digit bound.** The brief's |cₖ| ≤ 120 differs from the chapter's −120 ≤ cₖ < 120. Variant Va shows the difference is 0.1–0.6% of K (from 1 of 1,209 at Morel to 18 of 3,229 at Parker).
- **C₀.** C₀ cannot be chosen independently of the other margins (§2). Variant Vb shows its nameability never binds inside the windows: K is unchanged.
- **The targets are not independent.** CODATA 2018 lists Berkeley-18 (Parker 2018) and Harvard-08 among its α inputs (Rev. Mod. Phys. 93, p. 6). Which inputs CODATA 2022 uses was not read.
- **Dangling references.** `tau_alpha_rhs_family` (THE_PICTURE line 462) and `review_checks_2026-10-02/alpha_single_rhs_family_audit.md` (chapter lines 840, 859, 946, 963, 992, 1003) are not among the 108,671 paths in HEAD. Their contents were not guessed.
- **Primary sources.** These were fetched to the session scratchpad and read there; they are not in the repository. Their SHA-256 hashes are in the declaration.

## 9. Not done

- **No PSLQ experiment.** The optional `pslq_gate` experiment on the real residual δ = β\* − 137 − R(β\*) was not run.
- **Family sizes are sampled.** |F| and |F′| were sampled, not enumerated.
- **The corpus content search is incomplete.** It did not cover the 2,819 unreadable lean_rh_final blobs.
- **Paper bodies not read.** The bodies of the CODATA 2022, Parker, Morel and Fan papers were not read; only the pages and abstracts listed in §7 were.
- **Out of scope.** Other naming levels (three-term) and other constants were not tested, per §7 of the brief.
- **Nothing else changed.** Nothing was committed. The chapter, the thread and THE_PICTURE were not edited. The only files created are the two in `review_checks_2026-10-18/` and the `checks/alpha_rhs_*` files listed above.
