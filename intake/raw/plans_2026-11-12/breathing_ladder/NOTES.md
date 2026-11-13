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

## Measured (2026-11-12): `compute/receipts/2026-11-12_breathing_ladder_2` — Part A negative, Part B positive

Every control passed (C1 to 2·10⁻⁴; `J = 64` against `J = 80`: 3.2·10⁻³ in `λ₁ … λ₄`, 4.9·10⁻³ in the transforms' zeros; C3 to
10⁻⁶⁹; C4, C5 exact; C6, C7). So the first run's failed control was precision at the top of a `J = 48` basis, as Tom said.

**Part A (rung 2 to `x = 20`).**
- H3 refuted by R3: the margin does not fall faster across the split prime 13. Mean slope of `log λ₁` per unit of `x`:

  | `[a, a+1]` | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 19 |
  |---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
  | `S` | −0.49 | −0.04 | −0.20 | −1.22 | −1.38 | −1.46 | −1.41 | −1.13 | −1.01 | −1.31 | **−1.94** | −1.61 | −1.36 | −1.07 | −1.35 | −1.20 | −1.05 | −0.93 |

  The steepest unit is `[12, 13]`, where no prime power enters (11 is inert, weight `1 + χ₋₄(11) = 0`; 12 is not a prime power).
  After the plateau on `[2, 5]` (`λ₁` between 1.18 and 2.48) the slope stays between −0.93 and −1.94 per unit (mean −1.29);
  `λ₁` runs from 2.48 at `x = 2` to `5.5·10⁻⁹` at `x = 20`, above zero throughout (the ladder, not a proof).
- H1 not seen: 14 avoided crossings among ranks 1–4, one hands a locked zero across (`x = 2.55`, ζ's 32.94 from rank 3 to 4).
  The swaps are the first run's two (`x ≈ 2.53, 2.93`), nothing after 3. The low eigenvectors do not exchange their zeros at
  near-crossings; the "swapping" is confined to the bottom of the ladder.
- H2 holds: every ζ zero below 40 (14.13, 21.02, 25.01, 30.42, 32.94, 37.59) holds a lock for at least 9 consecutive levels.

Post hoc (not registered; reported because it is the clearest thing in the data):
- **The ground state takes the Dedekind zeros one by one, in order, and keeps them.** Its locks that last to `x = 20` are exactly
  the zeros of `ζ_{ℚ(i)} = ζ · L(·, χ₋₄)` below 19, with onsets in increasing order of the zero:

  | zero | 6.02 (L) | 10.24 (L) | 12.99 (L) | 14.13 (ζ) | 16.34 (L) | 18.29 (L) |
  |---|---|---|---|---|---|---|
  | lock from `x =` | 7.13 | 8.58 | 12.68 | 13.53 | 13.73 | 13.95 |

  None is released. Rung 1 does the same with ζ alone: 14.13, 21.02, 25.01, 30.42 from `x = 2.84, 3.19, 3.44, 3.90`. Rank 2 follows
  with the same zeros later (6.02 from 12.33, 10.24 from 13.75, 12.99 from 16.63, 16.34 and 18.29 from 17.4, 14.13 from 17.65).
  Other locks of the ground state (21.45, 25.73, 30.42, 32.94, 28.36, 23.28, …) are transient (9–61 levels).
- The steep falls of `log λ₁` (local slope below −1.3 over ±2 steps) are at `x = 5.83, 7.43, 8.30, 12.55, 13.50, 16.65`. Four sit
  0.03–0.28 before an onset (8.30 → 10.24 at 8.58; 12.55 → 12.99 at 12.68; 13.50 → 14.13 at 13.53; 16.65 → a transient 32.94 at
  16.73). So the margin drops as the ground state is about to take the next zero: the "disappearing" of §3 is a lock, not a prime.

What this says about the idea. "The primes never fold" holds in the form measured: once the ground state takes a zero it keeps it,
on both rungs. "Swapping" and "the jump after 12" are not seen on the level ladder. The margin's fall is the ground state reading
off the zeros of `ζ_K` one at a time, which is the known ground-state behaviour (Connes–Consani–Moscovici on rung 1;
`2026-10-30_ground_state`), now seen on `ℚ(i)`. It reads the zeros; it does not constrain where they are, so it does not move
`widen_core` or any route's open input.

**Part B (small primes, positive, and known).** Brandt modules of levels 2003, 3001, 4001, 5003 (dimensions 168, 250, 334, 418);
1,166 cusp angles at each `p`; Kolmogorov–Smirnov distances:

| `p` | 2 | 3 | 5 | 7 | 11 | 13 |
|---|---|---|---|---|---|---|
| `D_ST` (Sato–Tate) | 0.096 | 0.069 | 0.042 | 0.034 | 0.027 | 0.022 |
| `D_PL` (`p`-adic Plancherel) | 0.007 | 0.011 | 0.012 | 0.011 | 0.011 | 0.010 |

The angles follow Serre's measure at every `p`, and Sato–Tate's distance falls with `p` as the density factor's `O(1/p)` departure
predicts. This is §5.4 measured: the small primes have not smoothed out, exactly as Serre's theorem says. Nothing new, and nothing
on RH.

## How the margin closes (post hoc on `breathing_ladder_2`'s data; Tom: "its how that margin closed")

Not registered: read off the stored eigenvectors and transform zeros (`data/ladder.jsonl`, `conv.jsonl`). A registered test is
needed before any of it is used.

**Rung 2 (`ℚ(i)`).**
1. On `[2, 4.5]` the ground state is a bulk state: its transform has no zero near any zero of `ζ_{ℚ(i)}` (its lowest zero is at
   19.8, 14.7, 13.6, 12.5 at `x = 2, 2.5, 3, 4`) and `λ₁` stays at 1.4–1.5 (the plateau).
2. At `x ≈ 4.575` ranks 1 and 2 nearly cross (`λ₂/λ₁ = 1.084`, the closest approach on the ladder). The bulk state goes on as
   rank 2 (overlap 0.98 between rank 1 at `x = 3` or 4 and rank 2 at `x = 5.25`, 0.98 with rank 2 at `x = 6`), flat at
   `λ₂ ≈ 1.45` up to `x ≈ 7`. The new ground state is the branch that came down from above.
3. The new ground state's lowest transform zero slides down onto `L(·, χ₋₄)`'s first zero `γ₁ = 6.02095`: 9.43 (`x = 4.5`),
   7.00 (5), 6.22 (6), 6.08 (7), 6.037 (8), 6.023 (10), `γ₁ + 9.2·10⁻⁹` (20). It decreases at every grid step from 4.6 to 20 and
   never goes below `γ₁`. Its next zeros slide down the same way onto 10.24, 12.99, 14.13 (ζ's), 16.34 and 18.29, each from above.
4. **The margin is the slide's remaining distance.** `λ₁ ≈ C(x) (z₁ − γ₁)` with `C` between 0.6 and 1.8 on `[5, 20]`, while `λ₁`
   falls by `2·10⁸`:

   | level | `λ₁` | `z₁` | `z₁ − γ₁` | `C = λ₁/(z₁ − γ₁)` | `λ₂/λ₁` |
   |---|---|---|---|---|---|
   | 5 | 1.18 | 6.9957 | 0.975 | 1.21 | 1.23 |
   | 6 | 0.367 | 6.2235 | 0.203 | 1.81 | 3.96 |
   | 7 | 0.0924 | 6.0783 | 0.0573 | 1.61 | 15.5 |
   | 8 | 0.0216 | 6.0368 | 0.0158 | 1.36 | 60.3 |
   | 10 | 1.78·10⁻³ | 6.0227 | 1.74·10⁻³ | 1.03 | 337 |
   | 12 | 1.73·10⁻⁴ | 6.0212 | 2.04·10⁻⁴ | 0.85 | 824 |
   | 15 | 1.41·10⁻⁶ | | 1.95·10⁻⁶ | 0.72 | 1.3·10⁴ |
   | 20 | 5.49·10⁻⁹ | | 9.20·10⁻⁹ | 0.60 | 1.7·10⁴ |

   The distance converges in the basis: `J = 64` against `J = 80` gives `1.7369·10⁻³ / 1.7364·10⁻³` at 10, `1.954·10⁻⁶ /
   1.950·10⁻⁶` at 15, `9.204·10⁻⁹ / 9.175·10⁻⁹` at 20.

**Rung 1 (`ζ`)** does the same with no plateau: the lowest zero slides from 24.5 (`x = 1.75`) onto 14.1347, and
`C = λ₁/(z₁ − 14.1347)` runs 0.150, 0.130, 0.099, 0.076, 0.062, 0.052, 0.045, 0.040 at `x = 2.25, 2.5, 2.75, 3, 3.25, 3.5, 3.75, 4`
while `λ₁` falls from 0.2 to `9.9·10⁻⁸` (`J = 80` agrees: `z₁ − γ₁ = 1.2369·10⁻² / 1.2371·10⁻²` at 3, `2.465·10⁻⁶ / 2.469·10⁻⁶`
at 4). At equal distance `ℚ(i)`'s `C` is about 18 times `ζ`'s (1.36 at distance 0.016 against 0.076 at 0.012); that is the room
the `ℚ(i)` certificates used.

So the margin does not close by a prime entering. It closes because the window, widening, lets the ground state's transform
zeros come down, and each stops on a zero of `ζ_K`; the margin at a level is how far the lowest one still has to go.

## Levels 1–5 in this light (Tom: "we have level 1,2,3,4,5... why can't we see a pattern between them what is the proof")

What each proof is (from `dag/STATE.md` §2 and the folders' notes):

| level | `ζ` (the live path) | `ℚ(i)` |
|---|---|---|
| `≤ 2` | `RH.Stitch.B2.photonFree_le_two`: no prime power below 2, so the form is the archimedean term alone; a tabulated step bound of the kernel (`phiQ`, `thtab`) | from level 3 by `pfLevelK_mono` |
| 3 (`≤ 7/2`) | `RH.LevelThree.Band.Wire.weilForm_nonneg_of_le_seven_halves`: a `70 × 70` polynomial block checked by the kernel | `RH.QiChain.pfLevelK_three`: algebra, `weilFormK 3 ≥ 2 weilForm 3 + (2 − √2) log 2 ‖g‖²`, then `ζ`'s level 3 |
| 4 | open (`λ₁ ≈ 10⁻⁷`) | `RH.QiCheck.pfLevelK_four`: a weighted dual certificate, 7 far cosines, `c = −2.775`, 496 kernel-checked pieces |
| 5 | open (`λ₁ ≈ 3·10⁻¹²`) | `RH.QiCheck5.pfLevelK_five`: the same shape, 14 far cosines, `c′ = −0.136`, 664 pieces |

Why the certificates show no pattern: each is a sparse LP solution found independently (`qi_four_magicW`, `qi_five_magicW`);
the cosines just above `log x` carry large alternating coefficients (108, −148, 50 at level 4; 222, −307, 96 at level 5) that
together act like a polynomial factor, not like primes. What they share: both are tight at `τ ≈ 0` (`F(0) = 0.044`, 0.027), the
bottom of the gap below `γ₁ = 6.02`, which is where the ground state lives; and the LP's best margin is the ground state's
eigenvalue (1.415 against `λ₁(4) = 1.44`), as duality says.

The pattern is in the ground state, not the certificates. `ℚ(i)` levels 3 and 4 are on the bulk state (no zero near `γ₁`); level
5 is just after the near-crossing, with the sliding zero still 0.97 above `γ₁`. That is why their margins are of order 1 and the
certificates were feasible. From level 6 on, a certificate has to beat `C (z₁ − γ₁)`: 0.37 at 6, 0.092 at 7, 0.022 at 8,
`1.8·10⁻³` at 10, `9·10⁻⁹` at 20 for `ℚ(i)`; for `ζ`, `9.9·10⁻⁸` at level 4, where the sliding zero is `2.5·10⁻⁶` above 14.1347.
In words: the certificate at level `x` has to see the first zero to about the distance the sliding zero still has to go, and
that distance goes to 0. Every level together needs every zero exactly, which is RH.

## Against the routes (every door of `dag/ROUTES.md` §2 and every open statement; what the data bears on)

Grouped by the kind of input; every door named.

- **Positivity at levels** (the data is floating-point evidence of photon-free positivity at every grid level, `ζ` to 4 and
  `ℚ(i)` to 20, and the margin law sizes what each level's proof must beat; it proves no level):
  `RH.Stitch.riemannHypothesis_of_widen_core`, `RH.riemann_hypothesis`, `RH.zeta_ne_zero_of_half_lt_re`,
  `RH.Thesis.Transfer.zeta_ne_zero_of_base_and_transfer`, `RH.Thesis.PhotonFree.zeta_ne_zero_of_photonFree`,
  `RH.Paths.FirstFailure.rh_of_allLevels`, `RH.LevelThree.Band.Wire.riemannHypothesis_of_pfLevel_ge_four`,
  `RH.ConnectWeil.riemannHypothesis_of_matrices`, `RH.Connections.WidenShell.riemannHypothesis_of_crossBound`,
  `RH.Thesis.Fib.zeta_ne_zero_of_golden_induction` (the step `x → x^φ` crosses several slides: `ℚ(i)` 4 → 9.4 takes `λ₁` from
  1.44 to `4·10⁻³`), `RH.Thesis.BanachWiden.riemannHypothesis_of_banach_approx`, `RH.Thesis.BanachWiden.riemannHypothesis_of_fixedPoint_approx`,
  `RH.Thesis.BanachWiden.riemannHypothesis_of_ricciScaling_approx`, `RH.RiemannRochAttack.rh_of_weilRR`, `rh_of_weilRRQ`, `RH.ConnectLeeYang.riemannHypothesis_of_evenSector'`,
  `RH.WeilParity.riemannHypothesis_of_sectors` (the run computed the even sector only), and the open
  **`RH.Stitch.TransferStep.widen_core_ge_three`** (`ζ`'s level 4: margin `9.9·10⁻⁸ = 0.040 × 2.5·10⁻⁶`).
- **Dual certificates** (the margin law is the ceiling on their margin): `RH.ZQSwitch.Rung.riemannHypothesis_of_rungMagic`,
  `RH.Hammer.WeilCohnElkies.riemannHypothesis_of_magic2`, `RH.Hammer.WeilCohnElkies.riemannHypothesis_of_magicE`, `RH.Hammer.WeilCohnElkies.riemannHypothesis_of_magicP`, `RH.Hammer.WeilCohnElkies.riemannHypothesis_of_magicP_hodge`; intake
  `RH.QiChain.riemannHypothesis_of_pfLevelK_ge_four`, `RH.QiCheck.riemannHypothesis_of_pfLevelK_ge_five`,
  `RH.QiCheck5.riemannHypothesis_of_pfLevelK_ge_six` (with `WeilCriterionK`).
- **Null vectors at a first failure** (no failure level up to 20; the ground state stays simple, closest approach
  `λ₂/λ₁ = 1.084` at 4.575): `RH.Connections.NullWindow.riemannHypothesis_of_no_null_vector`, `RH.Connections.NullWindow.Wire.riemannHypothesis_of_no_critical_null_vector`,
  `RH.Connections.NullWindow.Wire.riemannHypothesis_of_no_euler_lagrange_null_vector`, `RH.Connections.NullWindow.Wire.riemannHypothesis_of_no_null_vector_ge_three`, `RH.Connections.NullWindow.Wire.riemannHypothesis_of_no_route1_skeleton`.
- **The form as a sum over on-line zeros or as squares** (the slide is what `hW` of `RH.Wire.riemannHypothesis_of_weil_eq_onLine`
  predicts: the cheapest window cancels the on-line zeros one by one; nothing here tests a realisation):
  `RH.Wire.riemannHypothesis_of_weil_eq_onLine`, `RH.NaturalOfMeasure.riemannHypothesis_of_measure`, `RH.NaturalOfMeasure.riemannHypothesis_of_density`,
  `RH.Window.zeta_ne_zero_of_definite_double`, `RH.Window.zeta_ne_zero_of_square_plus_nonneg`, `RH.Window.zeta_ne_zero_of_krein_double`, `RH.Window.zeta_ne_zero_of_golden_fold`,
  `RH.Window.zeta_ne_zero_of_photon_double`, `RH.Thesis.Throat.zeta_ne_zero_of_throat_gram`, `RH.HodgeRealisation.rh_of_hodgeRealisation`,
  `RH.NaturalHodge.rh_of_natural`, `rh_of_natural_even`, `RH.NaturalHodgeWiring.riemannHypothesis_of_windowRealisation_tower`
  (its open input, the open `RH.NaturalHodgeWiring.windowRealisation_tower`, is false as frozen), `RH.PencilGaps.riemannHypothesis_of_eichlerGram_sectors`, `RH.Thesis.BornHeight.riemannHypothesis_of_construction`.
- **Ground states and real-rooted approximants** (the closest fit): intake `RH.ConnesVSQuad.Wire.riemannHypothesis_of_weil_ground_states`
  asks, at a sequence of levels, H2 (a gap above the ground state), H3 (the ground state even) and `hconv` (the ground states'
  transforms, rescaled, converge to `Ξ`); its Theorem 6.1 already gives real zeros for each ground state under H2 and H3. The data:
  H2's gap holds at every grid level (photon-free; the door's matrix `qWeil` keeps the pole term, and by interlacing the
  photon-free `λ₁` lies between the full matrix's first two eigenvalues, so this is not H2 itself); H3 not tested (even basis
  only); `hconv`'s picture at the level of zeros (each transform zero slides down onto a zero and stays), on rung 1 toward `ζ`'s
  zeros, on rung 2 toward `ζ_{ℚ(i)}`'s, for which no door exists (it would conclude GRH for `ζ_{ℚ(i)}`, hence RH). Also
  `RH.ConnesVSQuad.Wire.riemannHypothesis_of_specialQ_ground_states`, `RH.ConnesVSQuad.Wire.rh_of_toeplitz_ground_states`, `RH.ConnesVSQuad.rh_of_toeplitz_kernels`, and the sealed
  `RH.ConnectLeeYang.rh_of_leeYang_approximants`, `rh_of_realRooted_polynomials`, `rh_of_siteProd_approximants`,
  `leaf_of_leeYang_stages`, `rh_of_deBruijn_sequence`, `RH.ConnectRuelle.rh_of_leeYang_ising_approximants`,
  `rh_of_leeYang_ising_diagonal`, `rh_of_primon_stages`, `rh_of_xiIsLeeYangLimit`, `RH.LeeYangHurwitz.riemannHypothesis_of_leeYang_stages`,
  `RH.Hurwitz.riemannHypothesis_of_zeroFree_limit`, `RH.Thesis.Polya.rh_of_realRooted_near_zero`,
  `RH.Hammer.DeBruijnWired.RH.Plans.FillM13.rh_of_lambdaT_le_zero`, `RH.Hammer.JensenClosed.RH.Jensen.rh_of_jensen_hyperbolic`.
  The open `RH.Thesis.CC.Skel.sonin_trace_identity` and `eps_form_bound` (Connes–Consani Theorems 7 and 11) are the prolate side
  of the same picture; not tested.
- **The dimension ladder** (not measured: the run moved the level `x` at `D = 1` and `D = 2` only; the doors ask about
  `M_D(w) = ζ(w) ζ(w − D/2 + 1)` on `Re w = D/4` for `D ∈ (2, 4]`): `RH.FoldOrbits.rh_of_rungDefinite`,
  `riemannHypothesis_of_all_rungs`, `RH.FoldOrbits.rh_of_foldStep`, `RH.RungRoute.riemannHypothesis_of_rungMaps`,
  `RH.Connections.Wire.riemannHypothesis_of_rungMap_two`, `riemannHypothesis_of_collapseRung_two`, `RH.CascadeBridge.rh_of_cascadeBridge`,
  `RH.WLevel.rh_of_wCascade`, `RH.DoorCascade.rh_of_curveTowerLimit`, `RH.SymmetricLevels.riemannHypothesis_of_symmetricLevels`,
  `RH.Horn.rh_of_hornLimit`, `RH.HornWick.rh_of_door`, `rh_of_shedIsWeil`, `RH.PhotonSector.riemannHypothesis_of_photonTower`,
  `RH.PhotonRenorm.riemannHypothesis_of_renormalized`, `RH.Connections.Wire.riemannHypothesis_of_regularizedL_ne_zero`,
  `RH.Connections.Wire.riemannHypothesis_of_regularizedL_ne_zero_renormalized`, `RH.GoldenFold.zeta_ne_zero_of_linearGoldenFold`, and the open `RH.Flips.widenCore_of_dilation_galerkin`
  (vacuous as frozen).
- **Operators, zero location, primes, arithmetic** (nothing here bears on them): `RH.BerryKeating.Operator.riemannHypothesis_of_berryKeating`,
  `RH.Shot.rh_of_selfAdjoint`, `RH.Shot.zeta_ne_zero_of_HSP`, `RH.Shot.zeta_ne_zero_of_hilbertPolya`, `RH.Shot.zeta_ne_zero_of_selfAdjoint`,
  `RH.Shot.zeta_ne_zero_of_selfAdjoint_of_noRealZero`, `RH.Shot.zeta_ne_zero_of_tower`, `RH.Shot.zeta_ne_zero_of_transport`,
  `RH.Shot.zeta_ne_zero_of_weil_positivity`, `RH.Shot.zeta_ne_zero_of_eulerProduct_converges`, `RH.Shot.zeta_ne_zero_of_goldenEulerProduct`,
  `RH.DeepRH.zeta_ne_zero_of_primeSum`, `zeta_pole_corrected_door`, `RH.Collab.Mellin.riemannHypothesis_of_twisted_bound`,
  `RH.Thesis.MoebiusDoor.rh_of_mertensSqrt`, `riemannZeta_ne_zero_of_half_lt_re`, `RH.DoorDeBruijn.LiXi.riemannHypothesis_of_li_poly_lower`,
  `RH.DoorDeBruijn.LiXi.riemannHypothesis_of_li_subexp_lower`, `thesisRH_of_li_poly_lower`, `thesisRH_of_li_subexp_lower`, `RH.Companion.companionUnitary_imp_leaf`,
  `RH.Companion.companionUnitary_imp_mathlibRH`, `RH.Companion.companionUnitary_imp_thesisRH`, `RH.Connections.Wire.riemannHypothesis_of_xiZeros_re_le`, `RH.DimensionCollapse.rh_of_strip`,
  `riemannHypothesis_of_re_logDeriv_xi_nonneg`, `RH.Golden.zeta_ne_zero_of_goldenRH` with the open `RH.Golden.goldenRH` (a `ℚ(√5)`
  rung would be this run's analogue; not run).
- **Conversions and known non-vanishing** (no input): `RH.riemann_hypothesis_of_zeta_ne_zero`, `RH.Hub.mathlibRH_imp_thesisRH`,
  `RH.Window.leaf_of_thesisRH`, `RH.FoldOrbits.zeta_ne_zero_of_rh`, `zeta_ne_zero_of_re_nonpos`, `RH.P2M.riemannZeta_neg_odd_ne_zero`,
  `RH.Shot.riemannZeta_ne_zero_of_real`, `RH.Thesis.riemannZeta_ne_zero_of_mem_Ioo`, `riemannZeta_ne_zero_re_zero`.

**Correction found on the way.** `born_exact` (LIVE_PROOF §8, `born_floor/NOTES.md`, `born_photon/NOTES.md`, STATE §5) called the
level-independent law of `B/dim` "Sato–Tate". At `p = 2` the Hecke angles follow Serre's `μ₂`, not Sato–Tate (`D_PL = 0.007`
against `D_ST = 0.096`, Part B here). The growth with the dimension and the verdict stand; the label is `μ₂`.

## What the ground states turn into (post hoc on `breathing_ladder_2`'s data; Tom: "can't we read it from the results what the it is")

Not registered. `E_x(t) = [ĝ_x(t)/ĝ_x(0)] / [Ξ(t)/Ξ(0)]` for the photon-free ground state (rung 2: against `Ξ(t) Ξ_χ(t)`,
`Ξ_χ = (4/π)^{(s+1)/2} Γ((s+1)/2) L(s, χ₋₄)` at `s = ½ + it`):

| rung 1, `x` | `t = 2` | 4 | 6 | 8 | 10 | 12 | 15 | 19 | 22 | 26 |
|---|---|---|---|---|---|---|---|---|---|---|
| 2.5 | 17.75 | 77.2 | 214 | 520 | 1238 | 3165 | 5821 | 1.2·10⁵ | **−2.8·10⁵** | **−1.0·10⁷** |
| 3.0 | 17.56 | 74.1 | 195 | 435 | 918 | 1923 | 5941 | 3.4·10⁴ | 1.2·10⁵ | 7.0·10⁵ |
| 4.0 | 17.39 | 71.2 | 178 | 370 | 710 | 1315 | 3286 | 1.2·10⁴ | 3.3·10⁴ | 1.5·10⁵ |

| rung 2, `x` | `t = 2` | 4 | 7 | 9 | 12 | 14.5 | 17 |
|---|---|---|---|---|---|---|---|
| 6 | 20.33 | 137 | 1375 | 15536 | 5.4·10⁵ | **−1.4·10⁷** | 2.9·10⁸ |
| 12 | 18.96 | 101 | 769 | 3216 | 43421 | **−36351** | 2.1·10⁶ |
| 14 | 18.78 | 97.0 | 678 | 2563 | 24822 | 2.1·10⁵ | 3.3·10⁶ |
| 20 | 18.45 | 90.3 | 543 | 1757 | 12135 | 78092 | 7.0·10⁵ |

Read: the ground state's transform is `Ξ` (rung 2: `Ξ Ξ_χ`) times a smooth envelope `E_x` that is positive, with no zeros, up to the
height the window has resolved; past it `E_x` changes sign where a zero of `Ξ` has not been taken yet (rung 2 at 14.5 until the slide
reaches 14.13 at `x ≈ 13.5`). As `x` grows, the resolved range grows and `E_x` settles on it (rung 1 at `t = 10`: 1238, 918, 786, 710
at `x = 2.5, 3, 3.5, 4`). So the zeros come from `Ξ` and the envelope from the window; `E_x` is not constant, so the transforms do not
converge to `Ξ` itself with a fixed scale.

For the routes: the door `RH.ConnesVSQuad.Wire.riemannHypothesis_of_weil_ground_states` asks the limit to be `xiLine`. The sealed
`RH.Hurwitz.riemannHypothesis_of_zeroFree_limit` takes any limit `L`, analytic on `Re s > 1/2`, with `L 2 ≠ 0` and `L = 0` at every
zero of `ζ` there; approximants with only real zeros in `t` are zero-free on `Re s > 1/2`. So a door "ground states (real zeros by
Theorem 6.1 under H2, H3) converging to some `L` that vanishes at `ζ`'s zeros" fits the data's shape `E · Ξ`; not built. Its open
input would still be the convergence and that the limit carries every zero of `Ξ` (an off-line one included), which the data at
finite levels cannot show.

## The spin axis `d − 1/2` (Tom: "the reason is spin axis = d−1/2", "or an error has been made or new connections are available")

**What it is, exactly (standard).** A weight-`k` Eisenstein series (the photon of a `D`-dimensional lattice theta, `k = D/2`) has
Hecke eigenvalue `1 + p^{k−1}`; normalised by `p^{(k−1)/2}` it is `2 cosh((k−1)/2 · log p)`, so the photon's Satake angle is
imaginary, `i (d − 1/2) log p` with `d = k/2 = D/4`. Here `d` is the centre of `L(E_k, s) = ζ(s) ζ(s − k + 1)` (the midpoint line
`Re w = D/4` of the sealed `RH.FoldOrbits.RungDefinite D`), and `d − 1/2` is the distance from `ζ`'s line to that centre.
- `d = 1/2` (`D = 2`, `ℚ(i)`): weight 1, `a_p = 1 + χ₋₄(p) = 2 cos θ` with `θ` real (0 split, `π/2` inert); offset 0, the photon
  on the axis and the two lines merged: the sealed `RH.Plans.DLadder.Low.d2_lines_of_grh`.
- `d = 1` (weight 2: Brandt modules, `ζ`'s own pole at `s = 1`): offset `1/2`, the angle `i/2` that `RH.BornPhoton.satakeU_photon`
  puts the Born witness's photon at (`(q + 1)/(2√q) = cosh(½ log q)`).
- `d = 2` (`E8`, weight 4, `a_p = 1 + p³`): offset `3/2`.

**Where it sits in the level ladder.** In the window variable `τ` (`s = ½ + iτ`) the pole `s = 1` is `τ = −i/2`, the spin axis at
`d = 1`. The photon-free ground state's transform vanishes there by construction (`ĝ(±i/2) = ∫ g e^{∓w/2} = 0`), and `Ξ` carries
the matching factor `τ² + ¼` (from `s(s − 1)` in `ξ`). So `ĝ = (τ² + ¼) ĥ` (the sealed `RH.Thesis.CC.cosTransform_Q`: `ĝ` of
`g = h/4 − h''`), and the two factors `(τ − i/2)(τ + i/2)` cancel in `ĝ/Ξ`. Measured (post hoc, `breathing_ladder_2` data):
`W_x(t) = [ĝ_x(t)/ĝ_x(0)] / [Z(t)/Z(0)]`, `Z` Hardy's function, is a smooth bump that settles as `x` grows (rung 1 at `t = 6`: 146.8,
133.4, 126.4, 121.9 at `x = 2.5, 3, 3.5, 4`; rung 2 against `Z Z_χ` at `t = 3`: 24.1, 22.2, 21.5, 20.9 at `x = 8, 12, 16, 20`).

**A consequence for the routes (new).** The sealed `RH.Hurwitz.riemannHypothesis_of_zeroFree_limit` needs approximants with no zero
on `Re s > 1/2`, and `s = 1` (the spin axis) is in that region. The photon-free ground states vanish at `s = 1`, so they cannot be
its approximants as they are; `ĥ = ĝ/(τ² + ¼)` can. The door's own form (pole term included, `door_ground_states`) has no forced
zero at `s = 1`, which is why Theorem 6.1 there can give all zeros real.

**Checked for an error (none found).** `2026-10-30_ground_state`'s band pencil (`ground_state.py`, read end to end) includes the pole
term `2 M₀ M₀ᵀ` and replaces the multiplier beyond `T = 45` by its lower bound `k(T) − 2 · comb`, so its `λ_min = 2.487·10⁻⁸` at
`x = 2.99` is a lower bound of the door's even `μ₁`, consistent with `5.54·10⁻⁸` at `x = 3` in `door_ground_states`.


## Level by level (Tom: "like we can compare level by level and now the change and everything else")

Post hoc on `breathing_ladder_2`'s photon-free ground states (`J = 64`). `z₁`: the ground state's transform zero nearest the first
zero of `ζ_K`; `d = z₁ − γ₁`; `C = λ₁/d`; the last column lists every target zero within 0.05 of a transform zero at that level (the
single-level criterion, so transient ones appear too).

**`ℚ(i)`**, the prime powers entering on `(n − 1, n)` with weight `(1 + χ₋₄(m)) Λ(m)/√m`:

| n | enters | λ₁ | λ₁(n)/λ₁(n−1) | z₁ | d = z₁−6.0209 | d(n)/d(n−1) | C = λ₁/d | λ₂/λ₁ | zeros of ζ_K held (±0.05) |
|---|---|---|---|---|---|---|---|---|---|
| 2 | — | 2.48 |  | 19.75948 | 13.7 |  | — | 1.5 | — |
| 3 | 2(0.490) | 1.507 | 0.608 | 13.56607 | 7.55 |  | — | 2.04 | — |
| 4 | 3(0.000) | 1.441 | 0.956 | 12.53579 | 6.51 |  | — | 1.37 | — |
| 5 | 4(0.347) | 1.182 | 0.82 | 6.99569 | 0.975 |  | 1.21 | 1.23 | — |
| 6 | 5(1.440) | 0.3665 | 0.31 | 6.22350 | 0.203 | 0.208 | 1.81 | 3.96 | 14.13, 25.01 |
| 7 | — | 0.09241 | 0.252 | 6.07829 | 0.0573 | 0.283 | 1.61 | 15.5 | 29.66 |
| 8 | 7(0.000) | 0.0216 | 0.234 | 6.03678 | 0.0158 | 0.276 | 1.36 | 60.3 | 6.02, 16.34, 25.01 |
| 9 | 8(0.245) | 0.005463 | 0.253 | 6.02563 | 0.00468 | 0.296 | 1.17 | 184 | 6.02, 10.24, 32.59 |
| 10 | 9(0.732) | 0.001783 | 0.326 | 6.02269 | 0.00174 | 0.371 | 1.03 | 337 | 6.02, 10.24 |
| 11 | — | 0.0006475 | 0.363 | 6.02165 | 0.000699 | 0.402 | 0.926 | 450 | 6.02, 10.24, 29.66, 32.59 |
| 12 | 11(0.000) | 0.0001727 | 0.267 | 6.02115 | 0.000204 | 0.291 | 0.848 | 824 | 6.02, 10.24, 21.45 |
| 13 | — | 2.701e-05 | 0.156 | 6.02098 | 3.41e-05 | 0.167 | 0.793 | 3.25e+03 | 6.02, 10.24, 12.99, 30.42 |
| 14 | 13(1.423) | 5.466e-06 | 0.202 | 6.02096 | 7.25e-06 | 0.213 | 0.754 | 8.83e+03 | 6.02, 10.24, 12.99, 14.13, 16.34, 18.29, 28.36 |
| 15 | — | 1.407e-06 | 0.257 | 6.02095 | 1.95e-06 | 0.27 | 0.72 | 1.34e+04 | 6.02, 10.24, 12.99, 14.13, 16.34, 18.29, 23.28 |
| 16 | — | 4.795e-07 | 0.341 | 6.02095 | 6.94e-07 | 0.355 | 0.691 | 1.13e+04 | 6.02, 10.24, 12.99, 14.13, 16.34, 18.29 |
| 17 | 16(0.173) | 1.313e-07 | 0.274 | 6.02095 | 1.98e-07 | 0.286 | 0.662 | 1.28e+04 | 6.02, 10.24, 12.99, 14.13, 16.34, 18.29, 25.01, 32.94 |
| 18 | 17(1.374) | 3.987e-08 | 0.304 | 6.02095 | 6.25e-08 | 0.315 | 0.638 | 1.66e+04 | 6.02, 10.24, 12.99, 14.13, 16.34, 18.29 |
| 19 | — | 1.394e-08 | 0.35 | 6.02095 | 2.26e-08 | 0.362 | 0.616 | 1.82e+04 | 6.02, 10.24, 12.99, 14.13, 16.34, 18.29, 28.36, 32.59 |
| 20 | 19(0.000) | 5.492e-09 | 0.394 | 6.02095 | 9.2e-09 | 0.407 | 0.597 | 1.68e+04 | 6.02, 10.24, 12.99, 14.13, 16.34, 18.29, 37.59 |

**`ζ`**, every quarter level (2 enters for `x > 2`, 3 for `x > 3`, 4 for `x > 4`):

| x | enters | λ₁ | ratio to previous | z₁ | d | d ratio | C | λ₂/λ₁ | zeros of ζ held |
|---|---|---|---|---|---|---|---|---|---|
| 1.5 | — | 1.085 |  | 33.79420 | 19.7 |  | — | 1.57 | — |
| 1.75 | — | 0.7619 | 0.702 | 24.48012 | 10.3 |  | — | 1.81 | — |
| 2.0 | — | 0.547 | 0.718 | 19.75936 | 5.62 |  | — | 2.13 | — |
| 2.25 | 2 | 0.1995 | 0.365 | 15.46291 | 1.33 |  | — | 4.52 | — |
| 2.5 | — | 0.05236 | 0.262 | 14.53887 | 0.404 | 0.304 | 0.13 | 17 | — |
| 2.75 | — | 0.009136 | 0.174 | 14.22691 | 0.0922 | 0.228 | 0.0991 | 88.8 | — |
| 3.0 | — | 0.0009453 | 0.103 | 14.14710 | 0.0124 | 0.134 | 0.0764 | 702 | 14.13 |
| 3.25 | 3 | 0.0001243 | 0.131 | 14.13673 | 0.002 | 0.162 | 0.062 | 2.13e+03 | 14.13, 21.02 |
| 3.5 | — | 1.185e-05 | 0.0954 | 14.13495 | 0.000228 | 0.114 | 0.0521 | 6.26e+03 | 14.13, 21.02, 25.01 |
| 3.75 | — | 1.13e-06 | 0.0954 | 14.13475 | 2.5e-05 | 0.11 | 0.0451 | 1.31e+04 | 14.13, 21.02, 25.01 |
| 4.0 | — | 9.87e-08 | 0.0873 | 14.13473 | 2.47e-06 | 0.0986 | 0.04 | 2.09e+04 | 14.13, 21.02, 25.01, 30.42 |

What changes from level to level:
- From `ℚ(i)` level 6 on, the margin's ratio per level is the sliding distance's ratio per level times a slow drift of `C` (0.85–1.0
  per level): the margin falls by exactly as much as the zero still has to slide.
- The per-level fall is not steady: largest at levels 6 (0.31, after the near-crossing and the split prime 5), 13 and 14 (0.156,
  0.202), smallest near 10–11 and again by 20 (0.39). The dip at 13–14 is where the ground state takes 12.99, 14.13, 16.34 and 18.29
  in quick succession (onsets 12.68, 13.53, 13.73, 13.95), with the split prime 13 entering between them; the largest single fall
  (`[12, 13]`) comes before 13 enters.
- On `ζ` the per-quarter fall steepens almost steadily (0.70 to 0.087 per quarter level), with one reversal right after 3 enters (0.103
  at `x = 3`, 0.131 at 3.25); `C` drifts from 0.13 to 0.040.
- `λ₂/λ₁` grows at every level from 6 on (`ℚ(i)`) and from 2 on (`ζ`), apart from dips at `ℚ(i)` levels 16 and 20: the ground
  state separates from the rest.


## Measured (2026-11-12): `compute/receipts/2026-11-12_door_ground_states` — ML inconclusive, D positive

Registered before the run (`proposal.md`, 4d5e9ed4). The form is the Connes–van Suijlekom door's: the Weil form with its pole term,
`+2(cᵀv)²` on even functions, `−2(sᵀv)²` on odd ones. Every control passed (C1 exactly, 562 levels; `J = 64` against `J = 80`:
`6.0·10⁻³` in the eigenvalues, `3.4·10⁻³` in `d`; C3 `1.5·10⁻⁶⁹`; C4, C5 no failure; C6 `2.8·10⁻¹⁴`; C7 asserted; C8 0).

**Part ML (the margin law): inconclusive by the rule.** In all four series (both rungs, both sectors) the sliding zero stays above
`γ₁` at every level (ML-a) and never moves up (ML-b). `C = μ₁/d` stays within a factor 10 in three series (rung 1 odd 7.2, rung 2
even 7.4, rung 2 odd 3.7) and not in the fourth (rung 1 even, 17.5; the refutation threshold was 100). `C` falls steadily in every
series rather than wandering. Post hoc (endpoint fits, not registered): `μ₁ ∝ d^p` with `p` = 1.14 (rung 1 even), 1.12 (rung 1 odd),
1.09 (rung 2 even), 1.06 (rung 2 odd). So the margin follows the remaining slide as a power a little above 1, not in strict
proportion.

**Part D (the door's H2, H3 on `ζ`): positive.** At every one of the 201 levels on `[1.5, 4]` the ground state is even and the gap
is large (`μ₂/μ₁ ≥ 6.9`); `μ₂` is always the odd sector's ground state, `μ₁^odd/μ₁^even` growing from 6.9 to 658. Rung 2 (reported,
no verdict) the same at all 361 levels on `[2, 20]` (ratio 3.3 to 945).

The door's form against the photon-free one: no plateau. With the pole term the ground state may carry a pole moment, and it is far
cheaper: `μ₁^even = 6.4·10⁻⁴` at `ℚ(i)` level 5 against the photon-free `λ₁ = 1.18`; `5.5·10⁻⁸` at `ζ`'s level 3 against `9.5·10⁻⁴`.
Its slide onto 6.02 is under way by level 3 (`d = 0.86`) and at `1.2·10⁻²` by level 5.

Level by level (ratios to the previous row):

`ℚ(i)`:

| n | μ₁ even | ratio | d even | C even | μ₁ odd | ratio | d odd | C odd | odd/even |
|---|---|---|---|---|---|---|---|---|---|
| 2 | 0.4729 |  | 5.38 | — | 1.547 |  | 9.35 | — | 3.27 |
| 3 | 0.0881 | 0.186 | 0.855 | 0.103 | 1.039 | 0.671 | 4.03 | — | 11.8 |
| 4 | 0.009789 | 0.111 | 0.129 | 0.0759 | 0.4422 | 0.426 | 0.871 | 0.508 | 45.2 |
| 5 | 0.0006372 | 0.0651 | 0.0117 | 0.0544 | 0.08446 | 0.191 | 0.163 | 0.518 | 133 |
| 6 | 7.36e-05 | 0.116 | 0.00175 | 0.0421 | 0.01226 | 0.145 | 0.0282 | 0.435 | 167 |
| 7 | 1.066e-05 | 0.145 | 0.000315 | 0.0339 | 0.001967 | 0.16 | 0.00545 | 0.361 | 185 |
| 8 | 2.215e-06 | 0.208 | 7.82e-05 | 0.0283 | 0.0003843 | 0.195 | 0.00125 | 0.307 | 173 |
| 9 | 4.759e-07 | 0.215 | 1.95e-05 | 0.0244 | 0.0001037 | 0.27 | 0.000387 | 0.268 | 218 |
| 10 | 7.641e-08 | 0.161 | 3.5e-06 | 0.0218 | 2.926e-05 | 0.282 | 0.000122 | 0.24 | 383 |
| 11 | 8.366e-09 | 0.109 | 4.17e-07 | 0.0201 | 5.949e-06 | 0.203 | 2.72e-05 | 0.219 | 711 |
| 12 | 1.139e-09 | 0.136 | 6.09e-08 | 0.0187 | 7.391e-07 | 0.124 | 3.62e-06 | 0.204 | 649 |
| 13 | 2.429e-10 | 0.213 | 1.39e-08 | 0.0175 | 1.337e-07 | 0.181 | 6.92e-07 | 0.193 | 551 |
| 14 | 6.643e-11 | 0.274 | 4.04e-09 | 0.0164 | 3.073e-08 | 0.23 | 1.68e-07 | 0.183 | 463 |
| 15 | 1.531e-11 | 0.23 | 9.88e-10 | 0.0155 | 9.374e-09 | 0.305 | 5.37e-08 | 0.175 | 612 |
| 16 | 3.693e-12 | 0.241 | 2.52e-10 | 0.0147 | 2.367e-09 | 0.252 | 1.42e-08 | 0.167 | 641 |
| 17 | 1.173e-12 | 0.318 | 8.4e-11 | 0.014 | 6.584e-10 | 0.278 | 4.13e-09 | 0.16 | 561 |
| 18 | 3.859e-13 | 0.329 | 2.89e-11 | 0.0134 | 2.18e-10 | 0.331 | 1.42e-09 | 0.153 | 565 |
| 19 | 1.121e-13 | 0.291 | 8.75e-12 | 0.0128 | 7.925e-11 | 0.364 | 5.36e-10 | 0.148 | 707 |
| 20 | 2.87e-14 | 0.256 | 2.32e-12 | 0.0124 | 2.713e-11 | 0.342 | 1.9e-10 | 0.143 | 945 |

`ζ`:

| x | μ₁ even | ratio | d even | C even | μ₁ odd | ratio | d odd | C odd | odd/even |
|---|---|---|---|---|---|---|---|---|---|
| 1.5 | 0.09028 |  | 5.36 | — | 0.6212 |  | 12.2 | — | 6.88 |
| 1.75 | 0.01483 | 0.164 | 1.32 | — | 0.294 | 0.473 | 4.9 | — | 19.8 |
| 2.0 | 0.001329 | 0.0896 | 0.213 | 0.00624 | 0.0731 | 0.249 | 1.21 | — | 55 |
| 2.25 | 0.0001433 | 0.108 | 0.0402 | 0.00356 | 0.01234 | 0.169 | 0.285 | 0.0433 | 86.1 |
| 2.5 | 1.026e-05 | 0.0716 | 0.00452 | 0.00227 | 0.00169 | 0.137 | 0.058 | 0.0291 | 165 |
| 2.75 | 6.929e-07 | 0.0675 | 0.000434 | 0.0016 | 0.0001383 | 0.0818 | 0.00665 | 0.0208 | 200 |
| 3.0 | 5.537e-08 | 0.0799 | 4.62e-05 | 0.0012 | 1.493e-05 | 0.108 | 0.000932 | 0.016 | 270 |
| 3.25 | 3.468e-09 | 0.0626 | 3.64e-06 | 0.000952 | 1.239e-06 | 0.083 | 9.67e-05 | 0.0128 | 357 |
| 3.5 | 2.469e-10 | 0.0712 | 3.15e-07 | 0.000784 | 9.247e-08 | 0.0746 | 8.63e-06 | 0.0107 | 375 |
| 3.75 | 1.428e-11 | 0.0579 | 2.15e-08 | 0.000665 | 8.344e-09 | 0.0902 | 9.05e-07 | 0.00922 | 584 |
| 4.0 | 7.566e-13 | 0.053 | 1.31e-09 | 0.000579 | 4.769e-10 | 0.0572 | 5.88e-08 | 0.00811 | 630 |

What it means for the door `riemannHypothesis_of_weil_ground_states`: its H2 and H3 look true at every level computed (numerically,
on truncations; the door needs them proved, for the infinite matrices, at a sequence of levels). Its third input `hconv` asks the
transforms to converge to `Ξ`; the slide is what that looks like on the zeros, and the envelope reading above says the limit shape
is `Ξ` times a smooth factor, so the sealed Hurwitz door with a general limit is the better fit.

## Shells and harmonics (post hoc on `door_ground_states`'s data; Tom: "you are seeing shells and harmonics")

Not registered.
- **Harmonics.** Merging both sectors, the six lowest states alternate even, odd, even, odd, even, odd at 187 of 201 `ζ` levels and
  330 of 361 `ℚ(i)` levels. In the zero-free gap `|τ| < γ₁` the first four have 0, 1, 2, 3 nodes (counting `±τ`, and `τ = 0` for
  odd states) at most levels: the ordering of an oscillator's levels.
- **They are prolate (Slepian) harmonics.** Inside the gap, the `n`-th state's transform is the `n`-th prolate spheroidal function
  `S_{0n}(c, τ/γ₁)` with `c = a γ₁ = ½ log x · γ₁` (time window `[−a, a]`, band `[−γ₁, γ₁]`), correlation on `|τ| ≤ 0.98 γ₁`:

  | rung, `x` | `c` | state 1 / `n = 0` | 2 / 1 | 3 / 2 | 4 / 3 |
  |---|---|---|---|---|---|
  | `ζ`, 2 | 4.90 | 0.9990 | 0.9954 | 0.9969 | 0.9425 |
  | `ζ`, 3 | 7.76 | 0.9994 | 0.9998 | 0.9960 | 0.9765 |
  | `ζ`, 4 | 9.80 | 0.9965 | 0.9943 | 0.9926 | 0.9926 |
  | `ℚ(i)`, 5 | 4.85 | 0.9990 | 0.9884 | 0.8253 | 0.7544 |
  | `ℚ(i)`, 10 | 6.93 | 0.9991 | 0.9996 | 0.9911 | 0.9366 |
  | `ℚ(i)`, 20 | 9.02 | 0.9941 | 0.9902 | 0.9867 | 0.9792 |

- **Shells.** Above `γ₁` every state's transform zeros sit on the zeros of `ζ_K`, taken in order (the slide), in runs such as
  `ℚ(i)`'s four captures at levels 12.7–14.

So the envelope asked about above has a name inside the gap: it is the prolate function whose band is the gap below the first zero.
This is the Connes–Consani–Moscovici prolate picture (Weil form, prolate wave operators), here with the band read off as `[−γ₁, γ₁]`;
the width `c = ½ log x · γ₁` grows with the level, which is the "difference between levels". Quantities to test next, registered
first: the prolate concentration eigenvalues `λ_n(c)` against the margins, and whether the band edge moves to `γ₂` once the
first zero is held.


## Measured (2026-11-12): `compute/receipts/2026-11-12_prolate_harmonics` — negative (the band is not `γ₁`)

Registered before the run (`proposal.md`, 8ea9009d); every control passed. The harmonics hold, the fixed band does not:
- **Prolate shape, at the band `γ₁`:** `ρ₀`, `ρ₁ ≥ 0.98` at every level with `aγ₁ ≥ 4` on both rungs (minima 0.9941, 0.9887); `ρ₂ ≥ 0.98`
  at every `ζ` level and 74% of `ℚ(i)`'s (misses at `x < 8`).
- **The band moves (RP2, negative):** the best-fitting band rises with the level, `ζ` 0.85 → 1.25 `γ₁` over `x = 1.76 … 3.96`, `ℚ(i)`
  0.80 → 1.35 `γ₁` over `x = 3.8 … 19.8`; within 5% of `γ₁` at only 23% and 12% of the levels. Post hoc: the top of each ladder is
  near the midpoint of the first two zeros (`1.244 γ₁`, `1.351 γ₁`). The node band (from state 3's node) has median 1.015 (`ζ`),
  1.131 (`ℚ(i)`).
- **Margin against the prolate leakage:** the margin is far below `1 − λ₀(aγ₁)` and falls faster: the ground state does better than
  the prolate by cancelling at the zeros.

So the section "Shells and harmonics" above is corrected: the states are prolate harmonics, but their band is not pinned to the gap
below `γ₁`; it widens with the level, from below `γ₁` toward the midpoint between `γ₁` and `γ₂`. The flat correlation surface means the
band is weakly determined; a sharper estimator (fitting `c` and the band jointly, or the zeros of states 3 and 4 against `η_k(c)`) is
the next measurement if the band matters.

## Measured (2026-11-12): `compute/receipts/2026-11-12_rung_minus3` — `ℚ(√−3)` on the ladder, positive

Registered before the run (94b5c664); every control passed (the conductor-4 path reproduces `door_ground_states`' `ℚ(i)` rows exactly;
`J = 64` against `J = 80` to `7.8·10⁻³`). `ζ_{ℚ(√−3)} = ζ · L(χ₋₃)` is the field of the modular group's order-3 cycle, and also
`L(η₀)`, the October work's photon target (the hexagonal lattice); `ℚ(i)` is the order-2 cycle, the square lattice.

- **T1:** the photon-free ground state takes the first eight zeros of `ζ_{ℚ(√−3)}` in order and keeps them all to `x = 20`: 8.04 (from
  `x = 6.40`), 11.25 (7.90), 14.13 (9.80), 15.70 (10.55), 18.26 (11.45), 20.46 (17.30), 21.02 (17.95), 24.06 (19.35).
- **T2:** the door form's ground state slides onto `γ₁ = 8.0397` from above, never moving up, in both sectors (244 and 277 levels).
- **T3:** the door form's ground state is even at every level, `μ₂/μ₁ ≥ 6.8`.

Against `ℚ(i)` (reported; the differences are the archimedean constant `log 3` against `log 4` and the primes, not shown to be the cycle):
- No plateau and no near-crossing: `λ₁^{pf}` falls from the start (within 20% of its `x = 2` value only to 2.35, against 4.5 on
  `ℚ(i)`), and `λ₂/λ₁` has no small minimum (`ℚ(i)`'s 1.08 at 4.575 has no counterpart). The first capture comes earlier (`x = 6.40` on
  8.04, against 7.13 on 6.02) although the first zero is higher, and by `x = 20` eight zeros are held, against six.
- Margins far smaller: photon-free `λ₁ = 0.52, 0.023, 1.3·10⁻⁵, 3.8·10⁻¹²` at levels 4, 6, 10, 20 (`ℚ(i)`: 1.44, 0.37, `1.8·10⁻³`,
  `5.5·10⁻⁹`). So the `ℚ(i)` certificates' room (levels 3–5 on the plateau) is particular to `ℚ(i)`; on `ℚ(√−3)` level 4 already has
  margin 0.52 and level 5 has 0.14.
- `C = μ₁/d` drifts more than on `ℚ(i)`: 0.00076–0.032 (even), 0.010–0.16 (odd).
- Prime powers entering on `(n − 1, n]`, weight `1 + χ₋₃(m)`: 2 (0) at 3, 3 (1) at 4, 4 (2) at 5, 5 (0) at 6, 7 (2) at 8, 8 (0) at 9,
  9 (1) at 10, 11 (0) at 12, 13 (2) at 14, 16 (2) at 17, 17 (0) at 18, 19 (2) at 20 (the receipt's table leaves this column empty, a display
  error recorded in its `RUN.md`).

## The photon is the Perron–Frobenius ground state of the form without its pole term (2026-11-12; Tom: "you should be looking at the math the routes and the lean")

**The argument (standard Beurling–Deny / Perron–Frobenius, applied here; not checked against the literature).** Write the Weil form
on a window `[−a, a]` without its pole term, `M = Ar + Σ Pr_m` (widen_budget's w-space formula), through the autocorrelation
`f(y) = ∫ g(w) g(w + y) dw`, using `f(0) − f(y) = ½ ∫ (g(w) − g(w + y))² dw`:

`M(g) = C(a) ‖g‖² + ∫₀^{2a} k(y) ∫ (g(w) − g(w + y))² dw dy − 2 Σ_{m<x} Λ(m) m^{−1/2} f(log m)`, `k(y) = e^{−y/2}/(1 − e^{−2y}) > 0`,

with `C(a) = −(γ + log π + log(1 − e^{−4a})) + 2∫₀^{2a} (e^{−2y} − e^{−y/2})/(1 − e^{−2y}) dy`. The middle term is a jump-process
Dirichlet form (it does not increase under `g ↦ |g|`, since `(|g(u)| − |g(v)|)² ≤ (g(u) − g(v))²`), and the prime terms reward
positive correlation (`f_g(y) ≤ f_{|g|}(y)`). So `M(|g|) ≤ M(g)` for every `g`: the lowest state of `M` can be taken `≥ 0`, and since
`k > 0` on `(0, 2a)` couples every pair of points of the window, it is strictly positive, simple, and (by the reflection symmetry)
even, **at every level**. The pole term breaks this: `2A₊A₋` with `A_± = ∫ g e^{±w/2}` increases under `g ↦ |g|`.

**Measured (post hoc, `J = 24`, ζ):** `M`'s lowest state is even with no sign change on `(−a, a)`, negative energy and a large pole
overlap: the photon.

| `x` | lowest of `M` (even) | next even | lowest odd | sign changes: lowest / lowest odd |
|---|---|---|---|---|
| 2 | −1.286 | 0.582 | 0.0849 | 0 / 1 |
| 3 | −2.171 | `9.48·10⁻⁴` | 0.0151 | 0 / 3 |
| 4 | −2.835 | `1.03·10⁻⁷` | `1.11·10⁻⁵` | 0 / 3 |

The next even eigenvalue is the photon-free minimum (`9.45·10⁻⁴` at 3, `9.87·10⁻⁸` at 4): the zero-detecting state is `M`'s second even
state, and the photon-free restriction removes the photon only up to the misalignment of the pole vector `c` with the photon.

**For the routes.**
- The live statement in this language: `PFLevel x` (`M ≥ 0` on `cᵀv = 0`) forces `M` to have at most one negative direction, and by
  the argument above that direction is the positive photon. With `M` invertible and exactly one negative eigenvalue, positivity on the
  hyperplane is `cᵀ M⁻¹ c ≤ 0` (the criterion `widen_budget.a0_spec` and the `photon_norm` receipt already use). So the step at each
  level is: `M`'s second eigenvalue stays `≥ 0` and `cᵀ M⁻¹ c ≤ 0`. The first half is where the zeros enter; the photon half is the
  structural part this argument controls.
- The door's H3 is not implied: the door's form adds the pole term, which lifts the even sector (`+2(cᵀv)²`, the photon most) and lowers
  the odd one (`−2(sᵀv)²`), so the even ground state of the door's form is a competition the Beurling–Deny argument does not decide (at
  `x = 3` the odd sector drops from `1.5·10⁻²` without the pole term to `1.5·10⁻⁵` with it, still above the even `5.5·10⁻⁸`).
- In Sturm–Liouville terms the photon is state 0 (no node); the harmonic ordering measured above starts from it.
- A Lean version (the positivity, simplicity and evenness of `M`'s ground state at every level) needs Beurling–Deny for this integral
  form on `L²(−a, a)`; not built.

## The Weyl ladder of the archimedean form, and what the primes cancel (2026-11-12; Tom: "chase", "push it higher 2,3,5 are primordial")

Exploratory, not registered (ζ, `J = 24 … 40`, 40–50 digits; the prediction from `τ₀` was stated before the scan was read).

**Without primes the second state stays odd, and the archimedean form alone loses positivity.** The form without its pole term and
without primes (`Ar` alone, a pure jump-process form) has the photon as its ground state and then an odd second state, as jump
processes on an interval do (the second eigenfunction of a symmetric stable process on an interval is odd: Bañuelos–Kulczycki,
Kwaśnicki). Its lowest odd eigenvalue crosses 0 at `x = 2.126`, its second even one at `3.449`. With the primes, both stay positive,
and the second state of the full `M` turns even from `x ≈ 2.65` (odd below: `λ₂^even = 0.0283`, `λ₁^odd = 0.0198` at 2.60; `0.0138`,
`0.0198` at 2.70). So the even zero-detecting state comes second because of the primes.

**The archimedean negative directions follow a Weyl law, not the primes.** The archimedean kernel `k(τ) = Re ψ(¼ + iτ/2) − log π`
changes sign at `τ₀ = 6.28984` (within 0.1% of `2π`, which is Stirling: `k(τ) ≈ log(τ/2π)`). A time-limited (`|w| ≤ a`) operator with
symbol negative on `|τ| < τ₀` has about `(2a)(2τ₀)/(2π) = (τ₀/π) log x` negative directions, so a new one every `π/τ₀ = 0.4995` in
`log x`. Measured, the `k`-th negative direction of `Ar` appears at

| `k` | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 |
|---|---|---|---|---|---|---|---|---|---|---|
| `x_k` | 2.126 | 3.449 | 5.739 | 9.403 | 15.55 | 25.57 | 42.19 | 69.46 | 114.5 | 188.6 |
| parity | odd | even | odd | even | odd | even | odd | even | odd | even |

with spacings in `log x` of 0.484, 0.509, 0.494, 0.503, 0.497, 0.501, 0.499, 0.500, 0.499 (Weyl: 0.4995), alternating parity. The
thresholds are geometric (ratio `e^{π/τ₀} = 1.649`), not locked to primes.

**What the primes do.** With the primes (`M = Ar + Σ Pr_m`) there is exactly one negative direction, the photon, at every level resolved
(90 levels to `x = 31` at `J = 40`, 50 digits; beyond `x ≈ 31` the second eigenvalue is below `10⁻⁴⁹`, the precision floor, and the
count is not meaningful). So the prime powers below `x` cancel the `≈ (τ₀/π) log x − 1` archimedean negative directions other than the
photon: one at `x = 2.2` (the prime 2 alone), two at 3.6 (2, 3), three at 6 (2, 3, 4, 5), six at 30 (16 prime powers).

**"2, 3, 5 are primordial", made exact.** The first three archimedean negative directions after the photon appear at 2.126, 3.449 and
5.739, so they are cancelled by the prime powers `≤ 2`, `≤ 3` and `≤ 5` alone: the first by the single term `−2 (log 2/√2) A_g(log 2)`,
the second by the terms of 2 and 3 (the sealed level-`7/2` theorem `RH.LevelThree.Band.Wire.weilForm_nonneg_of_le_seven_halves` covers
exactly that regime, `3.449 < 3.5`), the third by 2, 3, 4, 5. Later directions arrive with many prime powers available (16 below 30
for the sixth), so the first ones are where the cancellation has the least room. In this language, positivity at every level is: the
prime powers below `x` cancel every archimedean negative direction except the photon; the count to cancel grows like `2 log x`, the
supply like `x/log x`, and the content is that the cancellation is exact in sign, which is RH.

**A Lean target this gives.** The odd sector at levels `2 < x < 3` is rescued by the prime 2 alone: `Ar_odd(g) − 2(log 2/√2)A_g(log 2) ≥ 0`
on odd windows, a single explicit inequality (the full odd minimum is 0.0326 at `x = 2.2`, 0.0198 at 2.6) of the same kind as the
sealed level-3 certificate.

## Measured (2026-11-12): `compute/receipts/2026-11-12_sturm_commutator` — the Sturm–Liouville lead does not hold

The harmonic ordering (even/odd alternating, `n` nodes) suggested the door's form might commute, or nearly, with a prolate second-order
operator, which would give H2 and H3 at every level. Registered and measured: it does not. The form commutes with the best `P_c` no
better than the same form with its primes scrambled, the prolate term removes only about a third of the commutator, and no single `c`
carries the four lowest states. So the ordering is not inherited from a commuting operator; H2/H3 at every level need another argument.
