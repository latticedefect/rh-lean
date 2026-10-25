# Prediction note: the five-loop QED coefficient C₅ from the thesis's proposal

Date of record: 2026-10-18. Author of the proposal: the thesis (Chapter 9 §9.5.7; `c4_c7_regulated/C5_MECHANISM_PERIOD_TARGETS.md`). Author of this note: the external review session. Tier: [computation] for every number; [identification] for the proposal itself. Script: `checks/ch9_c5_prediction.py`, output beside it.

## 1. The proposal

    C₅ = −3·C₄ + 2/13

where C₄ is the four-loop mass-independent coefficient of (α/π)⁴ in the electron anomaly and C₅ the five-loop one. The −3 is the thesis's "−n_c" reading (§9.5.7). The 2/13 is N_{b,1}/N_{b,6} = Tr B_b / Q_b(2), the ratio of the first and sixth resolvent traces of the twelve-dimensional wild sector B_b of B₂(167) with the quadratic kernel 1 − tB + 2t²; those traces are (2, 14, 3, 10, −12, 13) and N₆ = 127 + 4 + 13 = 144 (recomputed exactly in `checks/ch9_c5_ingredients.py`).

The proposal has no free parameter left. Given C₄ it is one number.

## 2. Inputs

| input | value | source |
|---|---|---|
| C₄ | −1.912245764926445574152647167439830054… | Laporta, Phys. Lett. B 772 (2017) 232, arXiv:1704.06996, eq. (2) |
| 2/13 | exact | wild-sector traces of B₂(167), verified |

## 3. The number

    C₅(proposal) = 5.890583448625490568611787656165644…
    −3·C₄ alone  = 5.736737294779336722457941502319490…

## 4. Standing comparisons (as of this date)

| determination | value | pull of the proposal |
|---|---|---|
| Volkov, Phys. Rev. D 110 (2024) 036001, arXiv:2404.00649, total A₁⁽¹⁰⁾ | 5.891(61) | −0.007 σ |
| Aoyama–Hayakawa–Kinoshita–Nio 2019 total, superseded | 6.737(159) | −5.3 σ |
| Aoyama–Hayakawa–Hirayama–Nio 2024, arXiv:2412.06473, Set V revision | 6.800 ± 0.128 | Set V only; consistent with Volkov's Set V 6.793(90); not a total |

## 5. Disclosures that fix the weight of this note

1. **Ex post.** Chapter 9 §9.5.7 states that the May-2026 notes do not establish an ex-ante prediction of Volkov's 2024 result. −3·C₄ alone lies 2.5σ below it; the 2/13 was identified afterwards and closes the gap.
2. **Look-elsewhere on the 2/13.** The additive term needed to land on Volkov's centre is 0.1543 ± 0.061. Of the 60 ordered ratios a/b of two distinct wild traces with either sign, 5 distinct values fall within that 1σ window: 1/7, 2/13, 1/6, 1/5, 3/14. The 2/13 is therefore one of five admissible choices from the same six numbers at the present resolution, which is why today's agreement carries little weight.
3. **Resolution.** Volkov's uncertainty is 0.061, about 1% of C₅. At that resolution the proposal cannot be separated from any number in 5.83–5.95.

## 6. What would count

Because the number is now fixed and dated, a future determination of C₅ tests it:

- **Confirmation territory:** a published total A₁⁽¹⁰⁾ with uncertainty ≤ 0.010 whose central value lies within 0.010 of 5.8906. That would exclude 1/7 (5.879), 1/6 (5.903), 1/5 (5.937) and 3/14 (5.951) and leave 2/13 alone among the five.
- **Falsification:** a published total with uncertainty ≤ 0.020 whose central value is more than 3σ from 5.8906, or any analytic or semi-analytic C₅ differing from 5.8906 beyond its stated error.
- **Not a test:** improvements of Set V alone; comparisons at the current ±0.061.

## 7. Hash

The SHA-256 of this file as first written is recorded below by the review session and in the memory of that session. Any later edit changes it.

    SHA-256 (body above this line, as first written): f8fdcbb07c7a79ef1afbbfd8c735f0c7806aec5198d989989a92e1e4cf6e125c
