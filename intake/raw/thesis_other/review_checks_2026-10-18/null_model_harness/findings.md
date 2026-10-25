# Null-model harness: findings (2026-10-18)

Machine output: `results.md`, `results.json` (seeds inside). Code: `harness.py`. Requirements: `../null_model_harness_requirements.md`. Tier: [computation] throughout; the one interpretive sentence is marked.

## 1. Controls

- The stored proton digit array [37, −86, −37, 37, 119, 55, −120, 35] is reproduced exactly by expanding (stored PDG target ÷ the script's m_e − 1836) in balanced base 240. The engine's digits are the target's expansion; this is now established on the thesis's own stored inputs, not on a reconstruction.
- No integer below 2486 is unnamed at the three-term level, so the planted-prime negative control had to be defined at the two-term level, where it passes (2003 is unnamed). The first integers unnamed at each level are 10 (atoms), 177 (two-term), 2486 (three-term).

## 2. The naming test

Nine integers per particle: the backbone and the eight RHS values A·c.

| | exact vocabulary | ≤ two-term | ≤ three-term |
|---|---|---|---|
| 15 real particles, mean named of 9 | 6.00 | 7.60 | 8.87 |
| 2,000 random targets, m_e anchor, base 240: mean (95% range) | 3.47 (1–6) | 6.97 (5–9) | 8.97 (8–9) |
| 500 random targets, m_p anchor, base 240 | 3.49 (1–6) | 7.30 (5–9) | 9.00 (9–9) |
| 500 random targets, m_p anchor, base 12 | 8.03 (6–9) | 8.98 (9–9) | 9.00 (9–9) |

At the two-term and three-term levels the real particles sit inside the random-target range, and at three-term they sit slightly below its mean. Per the requirements' criterion this is **no evidence**: the procedure names the integers of a fake particle as readily as those of a real one.

The exact-vocabulary excess (6.00 against 3.47, and 90 of 135 real integers named against 31.9 for random dictionaries of the same size) is the signature of the dictionary's origin. Script 13 §7 builds `vocab` by taking each real RHS value and "attempt[ing] to express it as a product/sum of framework constants"; a dictionary assembled from the answers names the answers. The two- and three-term levels, which use only the 39 base integers and not the assembled dictionary, are the comparison that does not have this circularity.

## 3. Naming capacity

Fraction of integers in [−L, L] that the vocabulary can name:

| L | exact dictionary | two-term | three-term |
|---|---|---|---|
| 120 | 0.69 | 1.00 | 1.00 |
| 500 | 0.23 | 0.69 | 1.00 |
| 1700 | 0.07 | 0.29 | 1.00 |
| 5000 | 0.02 | 0.12 | 0.94 |

The real RHS values lie in [−1654, 1654], where three-term coverage is 100%. Chapter 7's naming of digits and RHS values is therefore unfalsifiable at the three-term level by construction, and the Chapter 7 evaluation's statement that every integer in [−120, 120) is nameable with two operations is confirmed exactly (coverage 1.00 at L = 120).

## 4. Backbones and the prime

- A random target anchored on m_e receives a two-term-nameable backbone 63% of the time and a three-term one 97% of the time. The real fourteen integer backbones: 7 of 14 at two-term, 13 of 14 at three-term. Same rates.
- Replacing B₂(167) by B₂(163), B₂(173), B₂(181), B₂(191) or B₂(251) in the walk-count vocabulary leaves the backbone naming unchanged: 7 of 14 at two-term (6 at 191), 13 or 14 of 14 at three-term, at every prime. The backbones are named by the fixed integers (3, 5, 7, 12, 102, 133, 137, …), not by anything computed at 167; the proton's 1836 is 102·18 as readily as 34·54.

## 5. The lepton equation

| arm | fraction of random targets whose best fraction (q ≤ 50) lands within the real residual |
|---|---|
| muon, p = 263, k = 3, real 9.1 ppm | 0.033 |
| tau, p = 349, k = 6, real 132 ppm | 0.373 |

The muon's digit-free residual is reached by random targets 3.3% of the time; this agrees with the 1-in-341 count in `checks/ch12_lepton_dig.py` and is the only quantity in the harness with p < 0.05. The tau's bare residual is reached 37% of the time and carries no evidence; its value is as a prediction (see the dated tau note).

## 6. Verdict

[computation] The digit/RHS/naming step of the mass-spectrum engine does not distinguish physics from random targets at any naming level that is not circular. The prime 167 does no work in it. The one surviving lead is the muon at p = 0.033, which rests on one chosen fraction and one registered integer. [identification] The chapter text that calls RHS values "framework constants" and digits "forced" should be replaced by the rates above.

## 7. What should change in the thesis

1. Chapter 7 §7.1–7.2: state the null rates next to every "framework constant" identification, or remove the identifications.
2. Script 13's `vocab` is a record of the fitting, not a dictionary of the theory; label it as such.
3. Keep the digit-free muon as the single result to build on, and the tau and the 95.6 GeV scalar as the two tests.
4. Commit and push `review_checks_2026-10-18/` so the two prediction notes carry a date.
