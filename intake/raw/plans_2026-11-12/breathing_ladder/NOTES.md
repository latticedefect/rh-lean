# The breathing ladder: the margin is where RH hides

Tom 2026-11-12: "the margin decrease as things move forward is actually an interesting fact and likely where the RH answer
lies… it is RH hiding", "what happens when we oscillate dimensions through the ladder back and forth", "the things are
swapping and disappearing because of dimensional breathing across the dimensional ladder", "you can see from the correct
lattice", "its folding and unfolding.. but the primes never fold", "write it up this idea then chase it".

This page is the idea as it stands, with each piece marked as Lean (sealed or intake), measured (a receipt), or reading (an
argument, not checked).

## 1. The lattice (dimension) ladder: the primes never fold

The Gaussian summed over a rank-`D` lattice has Mellin spectrum (Gamma factor) × (the lattice's Epstein zeta). On every rung
the Epstein zeta contains `ζ` unchanged:

| rung | Epstein zeta | Lean |
|---|---|---|
| `D = 1` | `ζ` | — |
| `D = 2` (`ℤ²`) | `4 ζ(s) L(s, χ₋₄)` = the Dedekind zeta of `ℚ(i)` | sealed `RH.Plans.DLadder.Low.two_squares_count`, `d2_lines_of_grh`, `grh_strip_of_d2_lines` |
| `D = 8` (`E₈`) | `240 · 2^{−s} ζ(s) ζ(s − 3)` | sealed `RH.Plans.DLadder.ZE8_eq_zeta`, `mellin_P8reg_eq_zero_iff_zeta`, `e8_lines_of_rh`, `rh_strip_of_e8_lines` |
| `D = 16` | `ζ(s) ζ(s − 7)` | sealed `RH.Plans.CascadeBridge` (`rh_of_cascadeBridge`, `level167_window_rank_le_14`, `dimension_unbounded`) |

The prime factor `ζ(s)`, with its Euler product and its zeros, is the same on every rung ("the primes never fold"). What moves
with `D` is the partner factor (`L(s, χ₋₄)`, `ζ(s − 3)`, `ζ(s − 7)`, and from `D = 24` cusp forms): in the rung's normalised strip
`ζ`'s zeros sit on the line `1/D` and the partner's on the mirror line `1 − 1/D` (`E₈`: `1/8`, `7/8`, `e8_lines_of_rh`).
Unfolding (`D` up) pushes the two lines apart; folding (`D` down) brings them together; they coincide only at `D = 2`
(`d2_lines_of_grh`: both on `Re s = ½`).

**Reading.** So `D = 2` is the one rung above `D = 1` whose whole spectrum lies on one line, which is why a Weil positivity
criterion, a single quadratic form, exists there (`PFLevelK`, the `ℚ(i)` route) and not on the rungs `D ≥ 3`, where `ζ`'s zeros
sit off the rung's centre in mirror pairs and the right statement is the two-line one.

## 2. The margin is where RH hides

On an even window `g` the Weil form is `W(g) = Σ_ρ ĝ(γ_ρ)²` over the zeros (explicit formula). The margin at level `x` is the
minimum of `W` over pole-free windows of half-length `½ log x`; its minimiser is the ground state.

- **Measured** (`compute/receipts/2026-10-30_ground_state`, positive): on rung 1 the ground state's Fourier transform vanishes at
  `ζ`'s zeros, computed from the digamma kernel and the primes alone: at `x = 2.99` (`λ_min = 2.5·10⁻⁸`) it vanishes at
  14.134747, 21.0243, 25.032… against 14.134725, 21.0220, 25.0109…, and the match to the first zero sharpens with the level
  (off by 3.9 at `x = 1.5`, 0.17 at `1.99`, `2.2·10⁻⁵` at `2.99`). This is the Connes–Consani–Moscovici observation.
- **Measured** (`2026-11-01_widen_budget`, `2026-11-08_dedekind_gaussian_ladder`): the margins fall along the ladder on both
  rungs: rung 1 `9.5·10⁻⁴, 10⁻⁷, 3·10⁻¹², …` at `x = 3, 4, 5`; rung 2 `1.51, 1.44, 1.18, 0.37, 0.092, 0.022, …` at `x = 3 … 12`,
  with `λ^K ≥ λ` at every level (the partner `L(s, χ₋₄)` adds mass).
- **Lean** (intake `plans_2026-11-08/connes_quadratic/Toeplitz.lean`): `ground_state_roots_on_circle` (the lowest eigenvector of
  a Hermitian Toeplitz matrix with a simple lowest eigenvalue has all its polynomial roots on the unit circle: a Lee–Yang
  object) and `rh_of_toeplitz_kernels`; `plans_2026-11-10/wire_connes/WireConnes.lean`: `riemannHypothesis_of_weil_ground_states`
  (if the ground-state transforms converge to `Ξ`, with a gap above the ground energy (H2) and even trial vectors (H3), then RH).
- **Reading.** The margin must fall: a window of half-length `½ log x` can make `ĝ` small at the zeros it resolves, so the
  minimum is driven to 0 and its minimiser is pinned to the zeros. An off-line zero would appear as `λ_min(x) < 0` at a large
  enough level. So RH is the statement that the falling minimum never crosses zero, and the fall is the ground state locking
  onto the zeros one by one. On rung 2 the ground state must lock onto two interleaved families, `ζ`'s zeros (14.13, 21.02,
  25.01, …) and `L(s, χ₋₄)`'s (6.02, 10.24, 12.99, 16.34, …); the primes' zeros are inside every rung, so the margin falls on
  every rung.

## 3. Swapping and disappearing (Tom's dimensional breathing)

As the level `x` moves (the window breathes), the low eigenvalues of the form move continuously. Where two come close their
eigenvectors can exchange character ("swapping"); an eigenvalue collapses toward 0 when its eigenvector locks onto a new zero
("disappearing"). On rung 2 the two zero families give the low eigenvectors two kinds of zero to lock onto, so exchanges
between them are expected. The spectrum at each `x` does not depend on the direction the ladder is walked; walking it up and
back down is a check that the exchanges found are properties of the form, not of the scan.

None of this is measured yet beyond `x = 2.99` on rung 1. The registered test is
`compute/receipts/2026-11-12_breathing_ladder` (proposal there).

## 4. What would move the proof

The open input of the Connes route is the convergence of the ground states to `Ξ` (with H2, H3): that is "RH hiding in the
margin" as a Lean hypothesis. The test above measures how the ground states and the low spectrum behave along the ladder; it
proves nothing, and a positive result would make the case for proving the convergence (or the gap H2) rather than certifying
levels one at a time.

## Measured (2026-11-12): `compute/receipts/2026-11-12_breathing_ladder` — inconclusive

By the registered rule the verdict is inconclusive: one control missed, the eigenvectors' transform zeros at `J = 48` against
`J = 64` (worst shift 0.013 against 0.01, at the top of the ladder, rung 2 `x = 12`, rank 3, near `τ = 31.4`; everywhere else
`≤ 0.006`, eigenvalues within `4·10⁻³`). A precision limit at the largest windows, not a failure of the form: the other controls
pass (the ladder's `λ^K` to `≤ 5·10⁻⁴`, `Ar_χ` two ways to `10⁻⁵⁹`, `L(χ₋₄)`'s first zero, reproducibility exact).

Under that verdict:
- **The primes never fold (H2): holds.** On rung 2 every `ζ` zero below 40 (14.13, 21.02, 25.01, 30.42, 32.94, 37.59) is locked
  by one of the four lowest eigenvectors at some level, beside all 14 `L(s, χ₋₄)` zeros below 40.
- **Swapping (H1): not seen as registered.** Two rank swaps (at `x ≈ 2.53` and `2.93`, partial mixing, overlaps 0.71–0.75) and ten
  near-crossings, none with an exchange of locked zeros by the registered criterion.
- **Reading, not registered.** The ground state locks the lowest `L` zeros late: `6.02` first at `x = 7.125`, `10.24` at
  `8.575` (near the steep falls of `log λ₁` at 7.4 and 8.3). The criterion "a transform zero within 0.05 of a target" also
  catches chance coincidences at high `τ` on short windows, so "first lock" at small `x` is weak evidence; a persistent-lock
  criterion (the distance shrinking over consecutive levels) is the better test.

## 5. Why 12 and 240 are everywhere, the jump after 12, and the primes that have not smoothed out (2026-11-12)

Tom: "the first few primes are tough because it hasn't smoothed out yet its the kerr geometry", "it jumps to the next after 12",
"why mod 12 is everwhere and 240 roots of e8 etc", "write it down in detail chase it". Each item is marked Lean, measured
(a receipt), standard (a published theorem, not checked here) or reading.

### 5.1 12, 24, 240, 480, 65520/691 are the photon's constants

On every rung the photon is the Eisenstein series, and its constant is a value of `ζ` at a negative odd integer.
`E_k = 1 − (2k/B_k) Σ σ_{k−1}(n) qⁿ`, and `−2k/B_k = 2/ζ(1 − k)` (standard: `ζ(1 − k) = −B_k/k`):

| weight `k` | rung `D = 2k` | `ζ(1 − k)` | coefficient `2/ζ(1 − k)` | where it appears here |
|---|---|---|---|---|
| 2 | — | `−1/12` | `−24` | `E₂`; `Δ = η²⁴`; Eichler's mass `(p − 1)/12` (below) |
| 4 | 8 (`E₈`) | `1/120` | `240` | `Θ_{E₈} = E₄`, `r(n) = 240 σ₃(n)`: sealed `RH.Plans.DLadder.thetaE8MF_eq_E4`, `ZE8_eq_zeta` (`240 · 2^{−s} ζ(s) ζ(s − 3)`) |
| 8 | 16 | `1/240` | `480` | `Θ = E₈`, `480 σ₇`: sealed `RH.Plans.CascadeBridge` |
| 12 | 24 (Leech) | `691/32760` | `65520/691` | `Θ_Λ = E₁₂ − (65520/691) Δ` (standard) |

So "240 roots of E8" is `2/ζ(−3)` and "12" is `−1/ζ(−1)`: the same photon constant, read at different weights. This is
the functional-equation mirror of the photon's `ζ(s) ζ(s − 1)` (`RH.CascadeBridge.photon_carries_zeta`).

### 5.2 Mod 12 in the Brandt dimensions

Standard (Eichler's mass formula and class number for the definite quaternion algebra ramified at `p`):
`Σ 1/wᵢ = (p − 1)/12` with `wᵢ = |𝒪ᵢ^×/{±1}|`, so the Brandt dimension (class number) is
`h(p) = (p − 1)/12 + ¼(1 − (−4/p)) + ⅓(1 − (−3/p))`. The two corrections are the elliptic points of orders 2 and 3, `i` and
`ρ`: the CM points of discriminant `−4` and `−3`, i.e. `ℚ(i)` (our rung 2) and `ℚ(√−3)`, the two class-number-one points on
the unit arc of the jitterbug (`compute/receipts/2026-10-30_jitterbug`). So `p mod 12` (= `p mod 4` and `p mod 3`) fixes
the correction.

**Measured** (the Brandt modules of `compute/receipts/2026-11-12_born_exact`, `data/eigs.json`; the formula reproduces every
dimension exactly):

| `p` | `p mod 12` | `(p − 1)/12` + corrections | dimension |
|---|---|---|---|
| 101 | 5 | 8.33 + 2/3 | 9 |
| 167 | 11 | 13.83 + 1/2 + 2/3 | 15 |
| 263 | 11 | 21.83 + 7/6 | 23 |
| 389 | 5 | 32.33 + 2/3 | 33 |
| 503 | 11 | 41.83 + 7/6 | 43 |
| 701 | 5 | 58.33 + 2/3 | 59 |
| 1009 | 1 | 84 | 84 |
| 1511 | 11 | 125.83 + 7/6 | 127 |
| 2003 | 11 | 166.83 + 7/6 | 168 |
| 3001 | 1 | 250 | 250 |

`167 ≡ 11 mod 12` gives the full correction `7/6` (`h = 15`): the thesis's `Prime167Forced`.

### 5.3 The jump after 12

Two different "12"s, both real:
- **Lattice ladder** (standard): weight 12 (`D = 24`) is the first weight with a cusp form, `Δ`. Below it every even unimodular
  theta is pure Eisenstein (photon); at `D = 24` a third zero family, `L(Δ, s)`, joins `ζ`'s and the partner's.
- **Level ladder** (rung 2): `breathing_ladder` stopped at `x = 12`. The next prime power is the split prime 13
  (`χ₋₄(13) = +1`, weight `2 log 13/√13`), entering for `x > 13`; then 16, the split 17, the inert 19. So the form changes
  character past 12, and the follow-up run extends rung 2 to `x = 20`.

### 5.4 The small primes have not smoothed out

Standard (Serre 1997, "Répartition asymptotique des valeurs propres de l'opérateur de Hecke `T_p`"): for a fixed prime `p`, the
Satake angles of `T_p` over the cusp forms of level `N` equidistribute, as `N → ∞`, toward the `p`-adic Plancherel measure
`μ_p = (p + 1) / ((√p + 1/√p)² − 4 cos² θ) · μ_ST`, not toward Sato–Tate `μ_ST = (2/π) sin² θ dθ`; `μ_p → μ_ST` as `p → ∞`.
For `p = 2` the density factor runs from `3/4.5 = 0.67` at `θ = π/2` to `3/0.5 = 6` at `θ = 0, π`: far from smooth. The small
primes are also the heaviest terms of the prime comb (weight `log p/√p`). So the start of the ladder is ruled by the primes
whose statistics have not settled ("it hasn't smoothed out yet"). The follow-up run measures this on the Brandt modules at
`p = 2, 3, 5, 7, 11, 13`. Tom's identification with the Kerr geometry is his reading; nothing here tests it.

### 5.5 What the follow-up tests

`compute/receipts/2026-11-12_breathing_ladder_2` (proposal there): the ladder again at a larger basis (`J = 64`, checked at
`J = 80`), rung 2 to `x = 20`, a persistent-lock criterion in place of the single-level one, the slope of `log λ₁` across the
split prime 13, and the Brandt angle distributions at the small primes against Sato–Tate and Plancherel.
