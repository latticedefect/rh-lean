# bootstrap.pdf, appendices D–H: what two Opus agents re-derived on 2026-11-18

Not a transcription (the page notes `p067-099.md`, `p100-131*.md` and `literature/papers/bootstrap.txt` are that). This
is only what the two reads checked or found, so it is not done again. Agent reports; not re-checked by the session.

## Appendices D, E (pp. 90–99)

* Every explicit constant of E.1–E.4 was recomputed and holds: `e^{1/4}/4 ≈ 0.321 ≤ 0.33` (the Hankel remainder (E.3)),
  `15e/72 ≤ 0.57`, `2.51/√8 ≤ 1`, `1.45/√8 ≤ 0.52`, `(1/3)·6^{2/3} ≥ 1`, `M_E = π tan(3π/8)`,
  `M_E′ = (π²/2) sec²(3π/8)`, `(1 + 1/(4x₁*²))^{1/2} ≈ 2.044 ≤ 2.05`, `13πx₁* ≈ 11.46 > 11`.
* Corollary E.3: `C_glob = 2^5 = 32` (the text extraction prints `25`).
* (D.13), the eikonal identity, is tagged [orientation]; integrated it is `c′ Im Φ₀(b₀(x)) + k_x v₀(x) = 2πc′N(x)`, the
  Legendre identity `x·v₀(x) − ∫₀^{v₀(x)} F = ∫_{x₁*}^x v₀`.
* No zeta function, no Mellin transform in D or E. Lemma D.1 is the Poisson-kernel identity at the edge.
* Not explicit in the paper: `C`, `C_EM` of (D.10), `M₁′`, the Hankel constant inside `M`, `M′`; so `ε_core` of (E.12) is
  not a number for the comb. "At most 1 for c′ ≥ 5" in D.2(b) needs `n₁ ≤ 7/4`. Corollary E.2's thresholds are not
  quantified. No mathematical error found.

## Appendices F, G, H (pp. 99–123)

* No code, repository or certificate file is named anywhere in the PDF. Table 4's eleven rows are stated as certified
  with Arb through python-flint; the inequalities themselves do not depend on `c`.
* Recomputed and correct: `sup h⁺_∞ = 6 − 4 log 3` (row 7), `I(0) = 4 − 3 log 3 + 4 log 2 = 3.47675` and
  `e^{3.476} ≥ 32` (row 8), `μ₁ = 17e⁴/1728 = 0.53713` (row 3), the end values `6 − 3 log 2 − 2 log 2π` and
  `I(0) − 2 log 2π` (row 6), `C_det = 4(2ζ(2) + 0.86) = 16.5995`, `2(11/7)^{1/2} ≤ 2.6`,
  `5.0·1.5625·e^{1.6995} ≤ 42.75`, `2/sinh(2(u₁ − 0.25)) = 1.22992` (row 10(c)), the two derivative formulas of (F.25).
* Not recomputed: the constants `6.43, 1.71, 1.94` of (F.27); the `12j(j+1)`, `14j(j+1)` bookkeeping of F.10.
* The threshold `c₀^att` is not effective, and the stated conditions already force a large `c` (the agent's arithmetic):
  `ℓ_c ς̂₆₀₂ ≤ 0.24` needs `c′ ≳ 1.2·10⁴`; `ℓ_c ς̂₁₀₂ ≤ 0.1` needs `c′ ≳ 7.6·10³`; `R̄ ≤ 1` with `N₁ = 100` needs
  `c′ ≳ 1.9·10⁷`.
* `R_vac ≤ 0.1221` is the certified limit `0.1021` plus a hand bound `δ_tail ≤ 6·10⁻⁴` plus `0.01` granted by taking `c`
  large, not derived.
* The zeta function appears only as `ζ(2)` (a Basel sum in Lemma F.7) and `ζ(2k)` in the series of
  `log(sin πu/(πu))` (H.1, row 6). No Mellin transform. "Airy" is a length scale only; no Airy function is used.
* The two-sided Bessel asymptote used in G.2 is Lemma B.4 of appendix B, not in F–H.

## Not read on 2026-11-18

Appendices B, C, I, the notation index and the references (the agent for these was stopped). Their page notes of
2026-11-16 are `p067-099.md` (B, C) and `p100-131.part3.md` (I, references).
