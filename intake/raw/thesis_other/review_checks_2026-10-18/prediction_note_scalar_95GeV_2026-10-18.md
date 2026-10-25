# Prediction note: a second scalar at m_H √(7/12)

Date of record: 2026-10-18. Origin of the formula: Chapter 8 (`08_gauge_group_fcc/chapter.md`, the Pati–Salam/Connes comparison paragraph), where it is labelled "a separate numerical ansatz" with Open Problem `open:sigma-scalar-pati-salam-mass`; listed again in Chapter 13 §13.5 as a pending test. Author of this note: the external review session. Tier: [computation] for the numbers; the formula itself is [identification] in the thesis's own ledger.

## 1. The statement

    m_S = m_H · √(7/12),      7/12 = b / Z_A  (frustration count over FCC kissing number).

With PDG 2024 m_H = 125.20 ± 0.11 GeV:

    m_S = 95.623 ± 0.084 GeV.

The thesis prints 95.66 GeV from an older m_H; the number above uses the current one and should supersede it.

## 2. The experimental situation at the date of record

| search | result at ~95 GeV |
|---|---|
| CMS, full Run 2, diphoton, 70–110 GeV | local 2.9 σ, global 1.3 σ, at 95.4 GeV |
| ATLAS, full Run 2, diphoton, 66–110 GeV | local 1.7 σ at about 95 GeV |
| combined (secondary sources) | about 3.1 σ local, unconfirmed by an official combination |
| LEP (historical) | the 98 GeV bb̄ excess, ~2.3 σ |

The thesis supplies no production cross section, width or branching fraction. The prediction is therefore a mass only, and it is testable only in the sense that a confirmed scalar elsewhere than 95.5–95.75 GeV falsifies it, while a confirmed scalar at 95.4 ± 0.3 GeV is consistent with it.

## 3. What a confirmation would and would not establish

Four square-root fractions with numerator and denominator at most 20 give a mass within 1 GeV of 95.4 GeV with the same m_H: √(11/19) → 95.26, √(7/12) → 95.62, √(10/17) → 96.02, √(4/7) → 94.64. Two plain fractions do as well: 13/17 → 95.74, 10/13 → 96.31. So a 95 GeV scalar is nameable in the thesis's vocabulary whatever its exact mass within that window. A confirmation at the current experimental resolution (±0.3 GeV) would therefore not single out 7/12. A confirmation at ±0.1 GeV, which the HL-LHC diphoton channel can reach, would separate √(7/12) from √(11/19) and 13/17 and would then be a genuine test of this specific ansatz.

What would strengthen the prediction now: a derived production mechanism or branching ratio, since the thesis assigns the scalar to a specific representation (the Pati–Salam singlet in the 15 → 8 + 3 + 3̄ + 1 decomposition) and that assignment has consequences for how it couples.

## 4. The prediction, stated once

**A scalar at 95.62 ± 0.08 GeV.** Falsified if the 95 GeV excess resolves into no resonance, or into one outside 95.3–95.9 GeV at 95% confidence. Not confirmed by any observation coarser than ±0.1 GeV without an accompanying coupling prediction.

## 5. Integrity

As for the tau note: to be committed and pushed so the commit carries the date; SHA-256 in the commit message; later changes go in a new dated note.
