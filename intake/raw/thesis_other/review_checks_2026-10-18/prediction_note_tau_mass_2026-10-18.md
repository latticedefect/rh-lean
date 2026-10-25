# Prediction note: the tau mass from the digit-free lepton equation

Date of record: 2026-10-18. Author of the equation: the thesis (Chapter 7 §7.3.1c, receipts `07_mass_spectrum/sage/92`–`94`). Author of this note: the external review session. Tier: [computation] for every number below; [identification] for the equation's physical reading. Nothing in this note has been fitted to the 2024 tau data; the inputs are the ones stored in the thesis on 2026-09-07.

## 1. The equation

For a charged lepton at Brandt level p with H(p) = dim B₂(p), the thesis's lepton mass equation is

    n* = b + δ + c · [ Z_p(φ^{n*}) − H(p) ],      Z_p(x) = Tr[ x (xI − B₂(p))⁻¹ ],      m = m_e φ^{n*},

with φ the golden ratio, b a rational "framework depth", δ an eight-digit base-240 correction, and c the stiffness. Receipt 92 (2026-09-07) registered, before running, the stiffness rule

    c = k · b / 144,      k = (H(p) − 17) / 2,

which gives k = 3 at the muon level p = 263 (H = 23) and k = 6 at the tau level p = 349 (H = 29). The stored depths are b_μ = 144/13 and b_τ = 305/18.

This note records the value of the equation **with δ = 0**, because the digit arrays are the base-240 expansion of the residual to the stored target (Chapter 7 evaluation, §2c) and therefore cannot be used in a prediction.

## 2. Inputs (all stored in the repository before this note)

| input | value | source |
|---|---|---|
| m_e | 0.51099895069 MeV | `07_lepton_tower.sage` |
| B₂(263), B₂(349) | characteristic polynomials recomputed independently | `checks/ch5_checks.py` |
| b_μ, b_τ | 144/13, 305/18 | `07_lepton_tower.sage` §2 |
| k_μ, k_τ | 3, 6 | receipt 92 |
| c_μ, c_τ | 3/13, 305/432 | receipt 92 |
| δ | 0 (digit-free) | this note |

## 3. The numbers

Fixed points of the equation with δ = 0 (`checks/ch12_lepton_dig.py`, Decimal, 60 digits, iteration to 10⁻⁴⁵):

| lepton | m from the equation | comparison | pull |
|---|---|---|---|
| muon, p = 263, c = 3/13 | **105.659337 MeV** | PDG 105.6583755(23) | +9.1 ppm |
| tau, p = 349, c = 305/432 (k = 6) | **1777.165 MeV** | PDG 2024: 1776.93 ± 0.09 | +2.6 σ |
| | | Belle II 2023: 1777.09 ± 0.08 ± 0.11 | +0.5 σ |
| | | BESIII 2014: 1776.91 ± 0.12 (+0.10/−0.13) | +1.6 σ |

For reference, the same equation with the stored eight digits gives 1776.8515 MeV (receipt 92's "k = 6 prediction"), which is −0.9 σ from PDG 2024 and −1.7 σ from Belle II 2023. The muon's bare depth alone, m_e φ^{144/13}, is 105.526 MeV (−1252 ppm); the gas term closes that to +9.1 ppm with no free parameter once k is fixed.

## 4. The prediction, stated once

**m_τ = 1777.165 MeV**, from the digit-free equation with b_τ = 305/18 and k = 6. Alternative on the same inputs with the stored digits: 1776.852 MeV. The two differ by 0.31 MeV, three times the current PDG uncertainty, so a measurement at ±0.05 MeV decides between them, and a measurement at ±0.1 MeV already tests the digit-free value against PDG 2024.

What would falsify the digit-free value: m_τ measured below 1777.0 MeV or above 1777.33 MeV at 95% confidence by a single experiment with sub-0.1 MeV total uncertainty. What would falsify the digit-laden value: m_τ outside 1776.70–1777.00 MeV on the same terms.

## 5. What this prediction is worth, by the thesis's own standards

- The muon residual of 9.1 ppm is reached by one fraction among the 341 fractions a/q, q ≤ 50, in the muon window (`ch12_lepton_dig.py`). Under a random-fraction null that is roughly a 3% event. It is the only number in Chapters 4–13 that survives removal of the fitted digits with a residual smaller than chance.
- The tau residual of 132 ppm against PDG 2024 is reached by 1 of 416 fractions, but the window is wide and the expected count is 0.46, so the tau's bare agreement is not evidence by itself. Its value is as a test, not as a fit.
- b_μ = 144/13 reads as Z_A²/N₊; b_τ = 305/18 has no reading in the thesis. If a single rule produces both, the lepton sector becomes zero-parameter and the muon's 9.1 ppm becomes evidence. Until then the prediction stands on two chosen rationals and one registered integer rule.
- The k-rule k = (H(p) − 17)/2 was fitted to the muon (k = 3) and the g−2 member (k = 1) and then applied to the tau. That is the right order of operations and it is why this note exists.

## 6. Integrity

This file is intended to be committed and pushed so that its git commit carries the date. Its SHA-256 is to be recorded in the commit message. Any later change to b_τ, k, or m_e should be made in a new dated note, not by editing this one.
