# photon_lock — results (run and written up 2026-11-15)

VERDICT: INCONCLUSIVE by the registered rule, because control C1 failed (a hash of a file whose byte order is not reproducible; the content control C2 passes to 30 digits). H1 holds on all seven resolved levels (`q = 0.63937 … 0.63988` at levels 4 to 10, within `0.002` of `0.640`); H2 is NOT-EXACT (`q − 16/25` between `−6.3·10⁻⁴` and `−1.2·10⁻⁴` at levels 5 to 10); H3 holds (two eigenvectors carry it, to six digits and better).

Every number is in `data/photon_lock.jsonl` and `data/results.json`.

## Controls
* **C1 FAIL (ill-posed by me):** the regenerated cache's sha256 is `57a5b01f…`, the recorded one `1606f386…`; the file's
  byte order depends on the order in which parallel workers finish (`RUN.md`).
* **C2 PASS:** at `J = 80`, 150 digits, the photon-free minima at levels 3, 4, 5 equal `widen_budget`'s to a relative
  `5·10⁻³¹`, `5·10⁻³²`, `7·10⁻³¹` (`9.451034…·10⁻⁴`, `9.854893…·10⁻⁸`, `3.126262…·10⁻¹²`).
* **C3 PASS:** 100 against 150 digits at `J = 60`: `q` identical in the 40 stored digits at every level.
* **C4 PASS:** `q(4) = 0.639800`, `q(5) = 0.639515` against the double-precision `0.63976`, `0.63978`.

## The lock (`J = 80`, 150 digits; `J = 60` in brackets)
| level | `λ₀` (full) | `λ₁` (full) | `λ_PF` | `q = λ_PF/λ₁` | `q − 16/25` | two-level value | `|c₁/c₀|` | resolved |
|---|---|---|---|---|---|---|---|---|
| 3 | 5.5·10⁻⁸ | 1.5·10⁻³ | 9.5·10⁻⁴ | 0.647958 (0.647958) | +7.96·10⁻³ | 0.647983 | 0.73705 | yes |
| 4 | 7.5·10⁻¹³ | 1.5·10⁻⁷ | 9.9·10⁻⁸ | 0.639800 (0.639798) | −2.00·10⁻⁴ | 0.639802 | 0.75032 | yes |
| 5 | 9.3·10⁻¹⁸ | 4.9·10⁻¹² | 3.1·10⁻¹² | 0.639515 (0.639514) | −4.85·10⁻⁴ | 0.639515 | 0.75079 | yes |
| 6 | 7.3·10⁻²³ | 1.3·10⁻¹⁶ | 8.2·10⁻¹⁷ | 0.639375 (0.639379) | −6.25·10⁻⁴ | 0.639375 | 0.75102 | yes |
| 7 | 6.7·10⁻²⁸ | 1.6·10⁻²¹ | 1.1·10⁻²¹ | 0.639636 (0.639639) | −3.64·10⁻⁴ | 0.639636 | 0.75059 | yes |
| 8 | 4.1·10⁻³³ | 2.1·10⁻²⁶ | 1.4·10⁻²⁶ | 0.639642 (0.639648) | −3.58·10⁻⁴ | 0.639642 | 0.75058 | yes |
| 9 | 2.7·10⁻³⁸ | 2.0·10⁻³¹ | 1.3·10⁻³¹ | 0.639797 (0.639779) | −2.03·10⁻⁴ | 0.639797 | 0.75033 | yes |
| 10 | 1.6·10⁻⁴³ | 2.2·10⁻³⁶ | 1.4·10⁻³⁶ | 0.639877 (0.639943) | −1.23·10⁻⁴ | 0.639877 | 0.75020 | yes |
| 11 | 1.0·10⁻⁴⁸ | 1.9·10⁻⁴¹ | 1.2·10⁻⁴¹ | 0.640021 (0.641096) | +2.1·10⁻⁵ | 0.640021 | 0.74997 | no |
| 12 | 7.9·10⁻⁵⁴ | 1.9·10⁻⁴⁶ | 1.2·10⁻⁴⁶ | 0.640131 (0.640632) | +1.31·10⁻⁴ | 0.640131 | 0.74979 | no |

* **H1 holds.** From level 4 to level 10 the photon-free minimum is `0.6394` to `0.6399` times the full form's second
  eigenvalue, while both fall by twenty-nine orders of magnitude (to forty orders at level 12, unresolved in `J`).
* **H2: not exactly `16/25` at any level.** The deviation is a few `10⁻⁴`, negative from level 4 to 10, least at level 6,
  shrinking after it, and positive at levels 11 and 12 where the two basis sizes still differ by `10⁻³` and `5·10⁻⁴`. The
  values stay within `6.3·10⁻⁴` of `16/25` from level 4 to 12; whether they converge to it is not decided.
* **H3 holds, and almost exactly.** `q` equals `c₀²/(c₀² + c₁²)` to `2·10⁻⁶` at level 4 and `2·10⁻¹⁰` at level 10: the
  photon-free minimum is fixed by the full form's two lowest eigenvectors and their pole moments. The ratio of those two pole
  moments is `0.7503 … 0.7510` at levels 4 to 10 (`0.7500` and `0.7498` at 11, 12): `3/4` to one part in a thousand.
* The two lowest eigenvectors carry `c₀² + c₁² = 1.08 … 1.18` of the pole functional's `‖c‖² = 1.44 … 2.83`: a shrinking
  share (75% to 42%), with the ratio between them fixed.

## Reading (mine)
What is quantised here is a ratio of two pole moments: the full form's weakest direction and its second weakest couple to
the pole in the proportion `4 : 3`, to `10⁻³`, at every level from 4 up, and that alone fixes how the photon-free minimum
sits between the full form's two lowest eigenvalues (`16/25` of the way, to `6·10⁻⁴`). It is a statement about two
eigenvectors of a positive form, measured, with no derivation; the small level-dependent deviation is real (it is resolved
at levels 4 to 10) and has not been explained.

## What the run does not say
Not a proof of anything; integer levels only; resolved to level 10. The remark in the proposal that `3/4` and `16/25` are
`(a/M)²` of the record's rungs `D = 4` and `D = 5` is arithmetic and was not tested.
