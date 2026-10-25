# Class-split search: four-loop check

Date: 2026-10-18. Status: **search-stage check; four-loop findings provisional.** The 2026-10-06 class-split entry was a search for a rule, not a claimed rule (Tom, 2026-10-18). The class-level numbers rule out the simplest extensions of its three-loop match. They do not test rules built on finer structure. Every finding that uses C₄ is provisional until the thesis's own C₄ assembly is finished. Three parts of C₄ are unfinished: (1) the thesis's own four-loop assembly, where family06 has 105,514 terms in 473 sectors left; (2) the sector split, which depends on that assembly; (3) Laporta's closed form, which still has six elliptic constants without an analytic fit. The class values used here are Laporta's published numerical values. Nothing committed.
Scripts and outputs: `checks/class_split_4loop_*` (§8). Tiers: [T] theorem-grade, [C] computation-grade, [I] identification-grade.

## What the class-level numbers rule out

[C] The open-line (no closed electron loop) four-loop ratio is

    C4^open / C3^open = −2.40543192745407143650

At three loops the open-line ratio −2.62948185 sat on λ* = −2.62911166154294937147, a degree-10 eigenvalue of B₂(197). With Laporta's published C₄, the class-level numbers rule out these candidate rules. Every item that uses C₄ is provisional, as the status line explains.

1. [C, provisional] **The open line stays on λ*.** The four-loop ratio is 9.3% from λ*. With AKN's numerical Group V value it is 105σ away. The five-loop ratio, −3.12, is further still.
2. [C, provisional] **The open-line ratio sits on some eigenvalue of B₂(167) or B₂(197).** The nearest of the 32 is −2.43034756524979716846, from B₂(167)'s degree-12 block. The relative gap is 1.04×10⁻² and the chance probability is 0.266. A random number in the spectral range comes as close 16.5% of the time.
3. [C, provisional] **The two-step ratio is λ*² or another squared eigenvalue.** C₄^open/C₂^open = 6.32503959. That is 9.3% from λ*² and 2.7% from the nearest square, with chance 0.684.
4. [T] **A class ratio outside [−2√2, 3] is a single T₂ eigenvalue of B₂(p).** This fails at every prime level, because every eigenvalue other than 3 obeys |λ| ≤ 2√2. That excludes four ratios: closed C₃/C₂, total C₃/C₂, open C₄/C₂ and open C₅/C₄. The bound itself is not provisional, and neither are the two three-loop ratios. The two ratios that use C₄ are provisional.
5. [C, provisional] **Either class carries the golden relation C₄ ≈ −φC₃ by itself.** The total's relation is a 0.13% cancellation between an open-line term of −0.7126 and a closed-loop term of +0.7116.

[I] These rule out readings at the class level only. Rules built on sectors, gauge-invariant sets, mass-dependent loops, the source δ, other Hecke operators or combinations of eigenvalues are untouched. §4 lists the class values any such rule has to reproduce.

## 1. Method, and what was fixed in advance

- **Method source.** `QED_G2_THREAD.md` §3, entry "Electron line vs photon vacuum, split by closed loops (2026-10-06)", and its receipt `09_strong_yangmills_qed_precision/review_checks_2026-10-05/class_split_two_primes.sage`. The receipt is git blob `ead48fbb`, committed in `59e2c55` on 2026-10-11 (the date in the file is 2026-10-06).
- **Declaration file.** `class_split_4loop_candidates.json` (this folder), written by `checks/class_split_4loop_declare.py` at 03:42:35 −0400. The comparison script was written after this file was hashed. It refuses to run if the hash differs.

      SHA-256  9e6dae74b220b948bfa4b2595399936dbe6798a06db0f1e5e73713b1e3e32e9f

- **Framing.** The declaration was written as if the 2026-10-06 entry were a claimed rule with pass criteria, following the brief this check was given. Tom's account is that the entry was a search. The JSON is hashed and left unchanged. This report reads its criteria as the record of which extensions were checked.
- **Method copied from the receipt and thread, with no parameter chosen here:**
  - R1. The 32 eigenvalues of T₂ on the Brandt modules of levels 167 (15) and 197 (17), pooled. No combinations.
  - R2. The consecutive ratios C_m/C_{m−1}, m = 2, 3, 4, for the open line, the closed loops and the total. That gives eight ratios.
  - R3–R4. The nearest candidate by absolute distance, and the relative gap |x − r|/|x|.
  - R5. The chance probability p = min(1, 2|x − r|/s), where s is the mean distance from r to its neighbours in the sorted list.
  - R6. The look-elsewhere chance P = 1 − (1 − p_min)^N. The receipt computes no look-elsewhere number. The thread's "about 6%" over "the 7 other ratios" equals 1 − (1 − 0.00923)⁷ = 0.0629.
  - R7. The thread states no tolerance. The coverage uses the three-loop match's own relative gap, τ = 1.40784 × 10⁻⁴.
- **Declared additions:**
  - B. The open-line two-step ratio C₄/C₂, compared three ways: against R1; against the strong-form point λ*²; and against the 32 squares λ².
  - C. The primary ratio recomputed with the numerical Group V values.
  - D. An auxiliary five-loop open-line ratio.
  - Coverage measures K1–K4.
  - Criterion as written: a match if p(C₄^open/C₃^open) ≤ 0.05. The script prints the declaration's label for the outcome.
- **Disclosure: this check was not blind.** Step 1 required reading the thread and the receipt, and both print the four-loop values. The receipt's JSON already lists open_line C4/C3 = −2.4054319, nearest −2.4303476, chance 0.27. So the four-loop step of the method had in fact been run on 2026-10-06. Laporta's, AKN's and Volkov's four-loop numbers were also read before the declaration. Choices made with those numbers in view are listed in the JSON's `disclosure` field: B2, B3, the C sources, D, the 0.05 threshold, and K1–K4. The primary outcome depends only on the copied method and the 0.05 threshold.

## 2. Inputs

| quantity | value | source | cross-check |
|---|---|---|---|
| C₂ | −0.32847896557919378458 | Petermann closed form | AKN print −0.328478965579193 |
| C₂^open | −0.34416638743829646719 | C₂ − (119/36 − π²/3) | receipt polynomial at n_det = 0, agreement 8×10⁻⁹⁰; Volkov 2018 −0.3441651(34), +0.38σ |
| C₃ | 1.18124145658720000627 | receipt polynomial at n_det = 1, which is the Laporta–Remiddi 1996 closed form | AKN 2018 print 1.181241456587 |
| C₃^open | 0.90497926916749319454 | receipt polynomial at n_det = 0, the 50 open-line graphs | Volkov 2018 Table XVII analytic 0.904979; numerical 0.90485(10), −1.3σ; the thread's ratio times C₂^open gives 0.9049793 |
| C₄ | −1.912245764926445574152647167439830054061 | Laporta 2017 eq. (2), 64 digits printed | AKN 2012 eq. (5) −1.9106(20), +0.82σ; AKN 2015 −1.91298(84), −0.87σ |
| C₄^open | −2.176866027739540077443259355895893938670 | Laporta eq. (5), 40 digits | equals Table 2 sets 1–6 exactly (518 graphs); AKN 2012 Group V −2.17550(194), +0.70σ; Volkov 2018 −2.181(10), −0.41σ |
| C₄^closed | +0.264620262813094503290612188456063884609 | Laporta eq. (6), 40 digits | Table 2 sets 7–25, gap −2.0×10⁻³⁹ from truncation |
| C₅^open (auxiliary) | 6.793(90) and 6.800(128) | Volkov 2019 abstract; Aoyama–Hayakawa–Hirayama–Nio 2024 abstract | numerical only |

**Provenance of C₃ and C₄.**
- [C] **C₃ total.** The value used agrees with the thread's derived-masters C₃ in all 47 digits the thread prints (`QED_G2_THREAD.md` §3, every master from the thesis's own AMFlow runs). The difference, 2.1×10⁻⁴⁸, is the thread's truncation. The test script prints this comparison.
- **C₃ open/closed split.** The split comes from the all72 receipt `charged_multiplicity_source.json`. It builds the same 72 graphs as a polynomial in the closed-loop count, using Laporta–Remiddi's published masters; its own flag reads `published_master_values_used: true`. No split from the derived-masters run was read. That run's output is not in this sparse checkout, and the GitHub repository now returns "not found", so whether the run records a split is unchecked. [C, per the thread's record, not rechecked here] The thread reports that every derived master matched the published table. If so, the split agrees far beyond the 3 digits this check needs.
- **C₄.** These are Laporta's published values. The thesis's own four-loop assembly is unfinished: the thread's C₄ row lists Laporta's weights and masters as inputs, and family06 has 105,514 terms in 473 sectors left. Laporta's class values are numerically complete to 1100 digits, and AKN and Volkov confirm them independently. The four-loop findings in this report are nonetheless provisional until the thesis's own assembly is finished and compared with them. The sector-level split depends on that assembly.

[C] The C₂ and C₃ polynomials were re-evaluated in pure Python at n_det = 0, 1, 2. They agree with the receipt's 50-digit values to 3×10⁻⁵⁰ or better. The constants were computed independently: π, ln 2, ζ(3) and ζ(5) by Borwein acceleration, and Li₄(½) by its series.

[C] Laporta's 25 sets were matched to AKN 2012's 13 groups by value, and every group agrees within 1.6σ. The largest pull is group IV(c), +1.51σ. The diagram counts sum to 891. Volkov 2018's six open-line classes (k, m, m₀) are Laporta's sets 1–6, and Volkov's quoted semi-analytic digits agree with Table 2. The set-to-group matching is [I] bookkeeping, because Laporta gives no per-set diagram counts.

[C] Eigenvalues: Sage's `BrandtModule(p).hecke_matrix(2)` and the pure-Python rebuild via `checks/ch5_checks.py` give identical characteristic polynomials at both primes. All 32 roots agree to better than 5×10⁻⁶⁰.

    B₂(197): (z−3)(z+2)(z⁵−5z³+z²+3z−1)(z¹⁰−15z⁸+z⁷+78z⁶−7z⁵−165z⁴+15z³+123z²−9z−26)

## 3. Results

Rows and items that use C₄ are provisional; see the status line.

**A: the thread's eight ratios.** [C] All eight reproduce the receipt within its printed precision. The receipt prints ratios at Sage's 30-bit precision and p values at 6-bit precision.

| ratio | value | nearest | block | rel. gap | p |
|---|---|---|---|---|---|
| open C₂/C₁ | −0.688332775 | −0.530275677 | 197 deg 10 | 0.230 | 0.781 |
| open C₃/C₂ | −2.62948185 | −2.62911166 | 197 deg 10 | 1.41×10⁻⁴ | 0.00923 |
| **open C₄/C₃** | **−2.40543193** | **−2.43034757** | **167 deg 12** | **0.0104** | **0.266** |
| closed C₃/C₂ | 17.6104264 | 3 | 167 Eisenstein | 0.830 | 1 |
| closed C₄/C₃ | 0.957859146 | 0.896375027 | 197 deg 10 | 0.0642 | 0.294 |
| total C₂/C₁ | −0.656957931 | −0.530275677 | 197 deg 10 | 0.193 | 0.626 |
| total C₃/C₂ | −3.59609467 | −2.62911166 | 197 deg 10 | 0.269 | 1 |
| total C₄/C₃ | −1.61884410 | −1.61803399 | 167 golden | 5.00×10⁻⁴ | 0.00616 |

- **Primary row.** The relative gap to λ* is 0.0930, against τ = 1.408×10⁻⁴. The chance is 0.266, against the 0.05 threshold. Neither declared criterion is met.
- **B, the two-step ratio.** C₄^open/C₂^open = 6.32503959.
  - Against R1 it has p = 1, because it lies outside the spectrum.
  - λ*² = 6.91222813 sits at relative gap 0.0928, so the strong form does not hold.
  - The nearest square is 6.49697033, which is 2.5489² from B₂(167). It sits at relative gap 0.0272 with p = 0.684, so the weak form does not hold either.
- **C, numerical values.**
  - AKN 2012 Group V gives −2.40392(214). That is 12.3σ from −2.43035 and 105σ from λ*.
  - Volkov 2018 gives −2.4100(110). That is 1.8σ from −2.43035 and 19.8σ from λ*.
  - Laporta's value is exact to 40 digits, so the gap is not a precision effect.
- **D, five loops.** C₅^open/C₄^open = −3.1205(41) with Volkov 2019 and −3.1238(59) with the 2024 Aoyama–Hayakawa–Hirayama–Nio value. Both lie below the spectrum's minimum, so p = 1.

[T] Every eigenvalue other than the Eisenstein 3 obeys |λ| ≤ 2√2 = 2.828. This is the Ramanujan bound at p = 2 for weight-2 cusp forms, which applies to the Brandt module through Eichler's correspondence and Deligne's theorem. Here the eigenvalues other than 3 lie in [−2.6291, 2.6393]. So under R1, any ratio with |x| > 2.83 that is not near 3 cannot match. That covers four of the ten ratios compared with R1: closed C₃/C₂, total C₃/C₂, open C₄/C₂ and open C₅/C₄. The method has power only for ratios within about [−2.83, 3].

**Class split of the golden relation (provisional).** [C] The thread's total C₄/C₃ sits on −φ at relative gap 5.0×10⁻⁴. The split by class uses φ = (1+√5)/2 and the same inputs as A. It is computed in section I of `checks/class_split_4loop_test.py`.

| class | C₄/C₃ | relative gap to −φ | C₄ + φC₃ |
|---|---|---|---|
| open line | −2.40543193 | 0.327 | −0.712578811112 |
| closed loops | +0.957859146 | 2.69 | +0.711621871865 |
| total | −1.61884410 | 5.00×10⁻⁴ | −0.000956939248 |

- [C] The open-line and closed-loop terms of C₄ + φC₃ are each about 0.71 and opposite in sign. Their sum, the thread's r₄, is 0.134% of either term.
- [C] The script reproduces the thread's receipt value r₄ = −0.00095693925 (`09_.../review_checks_2026-10-05/cn_ratio_spectra.json`) to a relative 2×10⁻⁹. The residual open + closed − total is −1.3×10⁻⁴⁰, the truncation of Laporta's 40 digits.
- [I] Neither class carries the golden relation. It appears only in the total, through a near cancellation between the electron line and the closed loops.
- [I] The thread's "Why C4 next" entry plans two tests. The first asks whether the golden mode is carried by the K3 sectors or only by the total, and at the class level the answer is only by the total. The second asks whether r₄ sits in the electron-line sectors. The open-line class alone gives −0.7126, about 745 times r₄. Both questions remain open at the sector level, which needs the unfinished C₄ assembly (§7).

## 4. Constraints on candidate rules

[C] Any rule the search settles on has to reproduce these class values. Each is printed to 12 digits; the full precision is in `checks/class_split_4loop_test.json`. The C₄ column and every ratio that uses it are Laporta's values and provisional until the thesis's own C₄ assembly is finished.

| class | C₁ | C₂ | C₃ | C₄ |
|---|---|---|---|---|
| open line | 1/2 | −0.344166387438 | 0.904979269167 | −2.17686602774 |
| closed loops | 0 | 0.0156874218591 | 0.276262187420 | 0.264620262813 |
| total | 1/2 | −0.328478965579 | 1.18124145659 | −1.91224576493 |

The five-loop open line is C₅^open = 6.793(90) from Volkov 2019, or 6.800(128) from Aoyama–Hayakawa–Hirayama–Nio 2024. Both are numerical only.

| ratio | open line | closed loops | total |
|---|---|---|---|
| C₂/C₁ | −0.688332775 | — | −0.656957931 |
| C₃/C₂ | −2.62948185 | 17.6104264 | −3.59609467 |
| C₄/C₃ | −2.40543193 | 0.957859146 | −1.61884410 |
| C₄/C₂ | 6.32503959 | | |
| C₅/C₄ | −3.1205(41), −3.1238(59) | | |

What a candidate rule must accommodate:
- [C] **Both open-line steps.** The rule has to give the three-loop match, 1.41×10⁻⁴ from λ*, and the four-loop step of −2.405 together. The open line is not geometric: its successive ratios are −0.688, −2.629, −2.405 and −3.12.
- [T] **The ratios outside the bound.** Four ratios lie outside [−2√2, 3]: closed C₃/C₂, total C₃/C₂, open C₄/C₂ and open C₅/C₄. None of them can be a single T₂ eigenvalue of any B₂(p). They need a combination, another operator or a different reading. For T_q the bound is 2√q, with Eisenstein value q + 1.
- [C] **The golden relation in the total.** C₄ ≈ −φC₃ holds at relative gap 5.0×10⁻⁴ in the total only, as a 0.13% cancellation between the classes. A rule that produces it has to produce that cancellation too.
- [C] **The trial ledger.** The comparisons made against this 32-eigenvalue set so far are 8 ratios on 2026-10-06 plus B1, B3 and D here. Row C reuses the primary ratio. Any match found later should be counted against all of them; §5 gives the look-elsewhere numbers.

## 5. Look-elsewhere and coverage

[C] Look-elsewhere chance, P = 1 − (1 − p_min)^N:

| family | N | p_min | P |
|---|---|---|---|
| primary four-loop ratio alone | 1 | 0.266 | 0.266 |
| comparisons new in this check: open and closed C₄/C₃, B1, B3, D | 5 | 0.266 | 0.787 |
| the thread's 7 new ratios plus B1, B3, D | 10 | 0.00923 | 0.0886 |
| the thread's 7 new ratios, as on 2026-10-06 | 7 | 0.00923 | 0.0629 |
| the thread's new ratios inside [−2√2, 3], where a match is possible | 5 | 0.00923 | 0.0453 |
| the same plus B3 | 6 | 0.00923 | 0.0541 |

[C] Coverage of the candidate set. The hull is [−2.62911, 3], with 31 distinct values.

| measure | fraction |
|---|---|
| K1: within τ of some candidate, uniform on the hull | 0.00227 |
| K2: the same on [−3, 3] | 0.00219 |
| K3: chance p ≤ 0.05, uniform on the hull | 0.0492 |
| K4: chance p ≤ 0.00923, uniform on the hull | 0.00908 |
| within 1.04×10⁻², the primary's own gap, on the hull | 0.165 |

The Monte Carlo check uses 10⁶ draws with seed 20261018. It gives K1 = 0.002355 ± 0.000048, which is 1.8σ from the exact value. Three other seeds give 0.00222, 0.00227 and 0.00227. It gives K3 = 0.04908 ± 0.00022.

How to read the coverage [C]:
- R5's chance probability is calibrated against a uniform null on the hull, because K3 ≈ 0.05 and K4 ≈ p_hit.
- A random number in the spectral range lands within the three-loop tolerance of some candidate 0.23% of the time. That is lower than the match's p = 0.0092 because the match sits at the spectrum's lower edge, where the neighbour spacing of 0.080 is wide.
- The three-loop match's family-wise chance depends on which ratios are counted. A uniform null on the hull cannot produce the four ratios that lie outside the bound, so counting them is inconsistent with K1. Counting only the ratios inside [−2√2, 3] gives 1.1% over five and 1.4% over six with B3 under the relative-gap measure. Under R5 the same counts give 4.5% and 5.4%. Counting every ratio, as the thread did, gives 6.3% over seven and 8.9% over ten under R5.
- Correction: an earlier version of this paragraph gave 1.6% and 2.2%. Those figures applied the relative-gap measure to all seven and all ten ratios, which mixed the two conventions. The script still prints them for reference.
- A random number comes as close as the four-loop ratio did 16.5% of the time, so the four-loop ratio shows no match to this candidate set.

## 6. Reading [I]

- Read as a search result, the 2026-10-06 open-line three-loop match is one number among ten comparisons against this candidate set. Its family-wise chance lies between 1.1% and 8.9%, depending on the measure and on whether ratios that cannot match are counted (§5).
- Provisionally, its simplest extension, an open line staying on 197's degree-10 eigenvalue, does not hold at four loops: the gap is 9.3%, or 105σ with AKN's numerical value. It does not hold at five loops either.
- The total C₄/C₃ ≈ −φ, with p = 0.0062, is the only other ratio below 1%. It was known before the 2026-10-06 run. Its provisional class split (§3) shows it is a property of the total only, arising from a 0.13% cancellation between the open line and the closed loops.
- The search stays open below the class level. The patterns the thread looks for at C₄ would show in sectors. Those need the unfinished family06 assembly, or Laporta's 25 published sets in the meantime, with every comparison added to the trial ledger (§4).
- The thread's cell-picture bullet "the open-line C₃/C₂ on 197's degree-10 eigenvalue" (§3, "The cell picture of g−2") should carry this result beside it. The thread's wording "candidate set declared before the run" reads as a pre-registered claim. If the entry was a search, rewording it would avoid the misreading this check started from.

## 7. Not done

- Laporta's 25 sets, including the six open-line classes that Volkov's (k, m, m₀) split matches, were not compared with eigenvalues here. For the search they are the finest published C₄ split, and any comparison should be added to the trial ledger.
- No tolerance-free test of the −φ relation was made. It is outside this check.
- The golden relation was split only into the two classes. The sector split the thread plans for C₄ needs the thesis's own C₄ assembly, which is unfinished: family06 has 105,514 terms in 473 sectors left (`QED_G2_THREAD.md` §3).
- Nothing was committed. Tom said "Don't commit yet". The SHA-256 and file times date the declaration only within this working tree; a commit would date it publicly.

## 8. Reproduce

    . research_tools/env.sh && cd checks
    sage class_split_4loop_eigs.sage                   # eigenvalues -> class_split_4loop_eigs.json, _out.txt
    python3 class_split_4loop_eigs_check.py            # pure-Python rebuild via ch5_checks.py -> _check_out.txt
    python3 class_split_4loop_declare.py               # writes the candidates JSON, prints its SHA-256 -> _declare_out.txt
    python3 class_split_4loop_test.py                  # comparison -> class_split_4loop_test_out.txt, .json
    python3 -I class_split_4loop_typed_diff.py <dir>   # published values vs source texts -> _typed_diff_out.txt

Run these from the repo root as shown; the Sage script writes into the current directory, so it must run inside `checks/`. The scripts read the committed receipts through `git show HEAD:`. The comparison script checks the declared SHA-256 first. The diff script needs the source texts in one directory: `pdftotext -layout` output of the five arXiv PDFs and the arXiv API abstracts. Its docstring lists the versions, and its output records each input's SHA-256. The texts are not in the repo.

## 9. Sources and how much was read

- **S. Laporta, Phys. Lett. B 772 (2017) 232, arXiv:1704.06996v2.** Read in full except the analytic-fit expressions, eqs. (8)–(24), which this check does not use. Table 2 and eqs. (2), (5), (6) were parsed from the PDF text by script.
- **T. Aoyama, M. Hayakawa, T. Kinoshita, M. Nio, PRL 109 (2012) 111807, arXiv:1205.5368v2.** Read the abstract, Table I, eq. (5) and the Group V passage, eq. (16). The abstract's −1.9097(20) includes mass-dependent terms. Eq. (5), −1.9106(20), is the mass-independent A₁⁽⁸⁾.
- **Aoyama et al., PRD 91 (2015) 033006, arXiv:1412.8284v3, and PRD 97 (2018) 036001, arXiv:1712.06060v2.** Read the eighth-order statements: eq. (7) of 2015 and eqs. (6)–(10) of 2018. The full texts were searched for "Group V", "518" and "eighth". Neither paper gives a new four-loop per-group table.
- **S. Volkov, PRD 98 (2018) 076018, arXiv:1807.05281v2.** Read Sec. IV.A and Tables XVI and XVII. His 2017 paper, PRD 96 (2017) 096018, Table I, prints 0.90437 as the three-loop comparison value. That disagrees with the receipt and with his own 2018 value of 0.904979. The 2018 value is used here.
- **Five-loop values.** Volkov, PRD 100 (2019) 096004, arXiv:1909.08015v4, abstract. Aoyama, Hayakawa, Hirayama, Nio, arXiv:2412.06473v3, abstract. Both were checked against the raw arXiv API text.
- **S. Laporta, E. Remiddi, Phys. Lett. B 379 (1996) 283.** Abstract and the total closed form only. The paper does not split the classes. C₃^open comes from the thread's own all72 receipt and is checked against Volkov 2018.
- **Diff of embedded values.** `checks/class_split_4loop_typed_diff.py` compared every published value in the comparison script with its source. Laporta's 25 sets and three equations were checked against his PDF text, AKN's and Volkov's values against theirs, and the two five-loop values against the raw arXiv abstracts. 57 items, 0 mismatches. The AKN and Volkov values had been typed by hand and were diffed only after the first version of this report.
