# band_hM — RESULTS

VERDICT: POSITIVE — numerically (double precision; no certificate). At `a = log 2.99/2 = 0.5476366937`, `T = 45`, `J = 45`
the smallest eigenvalue of the normalised pencil is `λ_min = 2.486863×10⁻⁸`, above the asserted `lam = 2.437×10⁻⁸`
by `4.986×10⁻¹⁰` (2.0 % of `λ_min`). `hM` is not proved by this: it is a measured margin of a double-precision matrix,
not a Lean statement, and the quantities below are what a proof would have to certify.

## Numbers (`data/hM_margin.out`)
| quantity | value |
|---|---|
| `k(0)` closed form `−γ − π/2 − 3 log 2 − log π` against the digamma series | `−5.372183419226` (agree to 12 digits) |
| `k(45)`, `S = log 2/√2`, `μ = k(45) − 2S` | `1.968764845450640`, `0.490129071734274`, `0.988506701982093` |
| `λ_min` of the leading `J×J` section, `J = 1, 2, 3, 4` | `9.5×10⁻²`, `5.8×10⁻⁴`, `2.9×10⁻⁴`, `2.4×10⁻⁵` |
| … `J = 5 … 12` | `5.8×10⁻⁷`, `2.9×10⁻⁷`, `5.66×10⁻⁸`, `3.07×10⁻⁸`, `2.82×10⁻⁸`, `2.63×10⁻⁸`, `2.52×10⁻⁸`, `2.4907×10⁻⁸` |
| … `J = 15, 20, …, 45` | `2.486863×10⁻⁸` (constant); second eigenvalue `1.1127×10⁻³`; largest `2.2055` |
| slack `λ_min − lam` | `4.986×10⁻¹⁰` = 2.0 % of `λ_min` |
| entry tolerance (normalised basis, Weyl worst case) `slack/J` | `1.11×10⁻¹¹` |
| function-level minorant tolerance `η` (`sup(m − μ − ℓ) ≤ η` costs `≤ η‖p‖²` by Plancherel) | `η ≤ 4.99×10⁻¹⁰` (`3.2×10⁻¹¹` without Plancherel, the loss factor being `T·2a/π = 15.7`, per the closing section of `BandHM.lean`) |
| exact `LDLᵀ` of `M̃ − lam·I` rounded to `10⁻ᵈ`, `d = 8` | **fails at pivot 10** (`min pivot −1.894`) |
| … `d = 9 … 16` | all 45 pivots positive, smallest `3.395×10⁻³` |
| sensitivity of `λ_min` to the relative shift `δa/a` | `10⁻³`: `−4.42×10⁻¹⁰` (88 % of the slack); `10⁻⁵`: `−5.0×10⁻¹²`; `10⁻⁷`: `−4.8×10⁻¹⁴` |
| quadrature self-check (32 nodes × 0.375 panels, 140 `w`-nodes) | `λ_min` differs by `4.6×10⁻¹⁵` |
| monomial Gram `G_jk = 2a^{2j+2k+1}/(2j+2k+1)`, `j,k < 45`, exact Fractions (`data/monomial_gram.out`) | LDL pivots from `10⁰` to `10^−98.8` (ratio `10^98.8`) |

## Reading
* `hM` is true to the precision of the computation, with a thin margin (2 %); a Lean certificate needs about nine to twelve
  digits per entry in an orthogonal basis (`d = 9` suffices for the witness), and a function-level minorant of `m − μ` good
  to `3×10⁻¹¹` (the stricter target). `ArchEnclosure` (receipt `2026-11-02_arch_enclosure`) gives `2.5×10⁻¹³` for the
  `k` part, a factor `≥ 128` below the stricter target; the pencil entries `(1/π)∫ĉ_jĉ_kℓ` are not computed in Lean.
* The monomial basis cannot carry the witness (pivots over `10⁹⁹`); it has to be built in the Legendre basis and transported
  by the exact `a`-scaled coefficients. Not done in Lean.
* Caveats. `Mt` is accurate to about `10⁻¹⁴` in double precision, i.e. three orders of magnitude below `slack/J`; the
  `LDLᵀ` rows `d = 9…16` apply to those double-precision entries rounded, so they show a witness *exists for this matrix*,
  not that the true matrix has one. `hM_margin.py` is not an enclosure.
* This reproduces, independently and in the standard library only, the 2026-10-30 `band_sweep` value (`2.487×10⁻⁸`).
