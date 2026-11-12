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
