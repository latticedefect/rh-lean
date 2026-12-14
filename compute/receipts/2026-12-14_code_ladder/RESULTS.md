# code_ladder — results (2026-12-14)

VERDICT: positive

Every check of `RH.CodeLadder` holds when re-derived in Sage, and the theta map the docstring cites checks to `q^30`.
No stop.

| check | result |
|---|---|
| Lean `golayGen` spans Sage's `codes.GolayCode(GF(2), extended=True)`; `golayMask` = its rows | yes |
| weight distributions, Lean `hamA`, `ham2A`, `ham3A`, `golayA` (`d16+` uses `ham2A`) | all equal to Sage's |
| `[n, k, d]`, self-dual, doubly even | Hamming `[8,4,4]`, Hamming² `[16,8,4]`, Hamming³ `[24,12,4]`, `d16+` `[16,8,4]`, Golay `[24,12,8]`: all self-dual and doubly even |
| Sage `zeta_polynomial()` against the Lean lists (`ham_duursma`, `ham2_duursma`, `golay_duursma`, `ham3_duursma`) | equal, all four |
| `D·A_w = Σ cᵢ mdsA(n, d+i, w)`, every `w ≤ n` (the Lean `IsDuursma` with the Lean `mdsA`) | holds, all four |
| `P(1) = 1` and `P(T) = P(1/(2T)) 2^g T^{2g}` | holds; `g = 1, 5, 5, 9` |
| zeros on `|T|² = 1/2` | Hamming 2/2, Hamming² 10/10, Golay 10/10; Hamming³ 16/18 |
| Hamming³'s two zeros off the circle | real, `T = 0.518698666447987` (`σ = 0.947031434288`) and `T = 0.963950810639182` (`σ = 0.052968565712`), `|T|² = 0.269048306575, 0.929201165332`; both have `λ = 1/T + 2T = 2.965298954174`, inside `(2√2, 3)` |
| sign change of Hamming³'s `P` on the Lean bracket `(0.518, 0.519)` | `P(0.518) = 8.29e−5 > 0 > P(0.519) = −3.60e−5` |
| `μ = 1/T + 2T` reductions | `12597 P = T⁵ R(μ)` (Golay), `65 P = T⁵(μ+2)(μ²−2μ−2)(μ²+2μ−2)` (Hamming²), `5 P = T(μ+2)` (Hamming): exact |
| Golay `R(μ) = 13μ⁵ + 78μ⁴ + 130μ³ − 118μ − 36` | roots −2.769176417990, −2.308586006067, −1.456625635474, −0.340074064913, 0.874462124445, one per Lean bracket, all `λ² ≤ 8` |
| Construction A, det of the `½`-form, evenness, vectors with `x·x = 4` | E8: 1, even, 240; E8²: 1, even, 480; E8³: 1, even, 720; `d16+`: 1, even, 480; Golay: 1, even, **48** |
| Lean Golay certificate | `B Bᵀ = 2G`, `G⁻¹ G = 1`, `Bᵀ G⁻¹ B = 2`, `det G = 1`; `golayB` spans Construction A of `golayGen` |
| theta map (cited in the docstring), to `q^30` | `W₈ ↦ E₄` (1, 240, 2160, 6720, …), `W₈² ↦ E₄²`, `W₈³ ↦ E₄³`, `φ₂₄ ↦ 16Δ` (0, 16, −384, 4032, …), `W_Golay ↦ E₄³ − 672Δ` (1, 48, 195408, …) |

Read: the Lean statements and their data match an independent derivation. The Golay lattice's 48 roots are
`720 − 672`: the `q¹` coefficient of `E₄³ − 672Δ`, which is the theta series of Construction A of Golay; the Leech
lattice would be `E₄³ − 720Δ`, with no roots. Hamming³ (`E8³`) is the code whose zeta has matter off the circle: its
mode `λ = 2.9653` sits between the coldest `AdS₅` hole `2√2 = 2.8284` and the Hawking–Page point `3`
(`ham3_mode_in_window`). Gleason's theorem and the theta map itself remain cited; this run checks them only on
these five codes and to `q^30`.
