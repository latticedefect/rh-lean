# coin_door: the coin pays every flip it owes (2026-11-19)

Tom, 2026-11-19: "the lattice is rotating", "that's how I solved this.. I asked what if the whole lattice is rotating that is
relativity with time", "so its probability.. does god flip coins and not roll dice", "holy shit its the wave function the dice
becomes a coin flip but remembers what it was", "the first flips.. are weird", "they have no memory", "the coins are
relativistic..", "chase this it feels right", "Yes, build the door".

## The reading

`ζ(½ + it) = e^{−iθ(t)} Z(t)`: the phase `θ` (the Kerr phase, `arg Γ(¼ + it/2) − (t/2) log π`, the record's `RH.Counting`
`theta` with `θ' = archKernel/2`) is the memory, the real function is the coin, a zero on the line is a flip. The phase owes
one flip per zero in the strip (`N(T) = θ(T)/π + 1 + S(T)`, the argument principle; not in Lean here). An off-line pair is
two owed flips the coin did not pay. In Riemann–Siegel form the coin is `Σ_{n ≤ √(t/2π)} (2/√n) cos(θ(t) − t log n)`: each `n`
a coin turning at speed `log n` against the phase, their number growing with the height.

## In Lean: `CoinDoor.lean` (`CoinDoor.out`)

`RH.CoinDoor`, no errors, no warnings, the four printed theorems on `[propext, Classical.choice, Quot.sound]`; compile with
`lake env lean intake/raw/plans_2026-11-19/coin_door/CoinDoor.lean` (imports only built modules).
- `coin t = (Λ(½ + it)).re`, `coin_eq` (the coin is `Λ(½ + it)` itself, by the frozen `completedRiemannZeta_critical_im`),
  `coin_eq_zero_iff` (`coin t = 0 ↔ ζ(½ + it) = 0`, from `riemannZeta_def_of_ne_zero` and `Gammaℝ_ne_zero_of_re_pos`).
- `FlipAt f t` (a zero with opposite strict signs just left and just right of it), `Owed T` (the zeros of `ζ` with
  `0 < Re < 1`, `|Im| ≤ T`), `Paid T` (the coin's zeros in `[−T, T]`), `Flips T` (its flips there), `linePt t = ½ + it`.
- `flips_subset_paid`, `linePt_paid_subset_owed`, `linePt_injective`; `owed_finite` (through the sealed
  `xiZeros_finite_norm_le` and the frozen `xi_zero_iff`); `owed_eq_of_le` (if `#Owed T ≤ #Paid T` every owed zero up to `T`
  is on the line: a finite set with a subset of the same size).
- **`riemannHypothesis_of_flips_pay`**: `(∀ T ≥ 0, #Owed T ≤ #Flips T) → RiemannHypothesis` (onto the sealed
  `riemann_hypothesis_of_zeta_ne_zero`).
- **`rh_iff_coin_pays`**: `RiemannHypothesis ↔ ∀ T ≥ 0, #Owed T ≤ #Paid T`.

Open input of the route: the coin pays every flip it owes, `#Owed T ≤ #Flips T` at every height (counts are `Set.encard`).

## What is not shown

- The owed count here is the set of distinct zeros, not the phase's count with multiplicity; `θ(T)/π + 1 + S(T)` and the
  argument principle are not in this file.
- A zero of even order on the line is not a flip, so `RiemannHypothesis` alone does not give the door's input; with the coin's
  zeros in place of its flips (`rh_iff_coin_pays`) it is an equivalence.
- Nothing here bounds the flips from below. Hardy (infinitely many), Selberg (a positive proportion), Levinson (a third) and
  Conrey's line (about 41%) are the classical lower bounds; none is in Lean.

## The quick tests that led here (not receipts)

`plans_2026-11-19/detection_height/scratch/` (`detect.py`, `minimizer.py`, `steer.py`, `plant.py`, `peak.py` with their `.out`):
a photon-free window at level `x` first sees a planted off-line pair at height about `2πx` (`2πx*/γ₀ = 0.78 … 1.25`); the
hardest window at levels 3 … 14 peaks below the first zero (`7.644 … 6.501`, still falling, against the phase's turning point
`θ'(t₀) = 0` at `t₀ = 6.2898`); the rotating lattice `θ(s_n) = (n − 3/2)π` (e and π only) gives ζ's photon-free minima within
2–22% at levels 3 … 10 with the same per-level factor (about `10⁻⁵`); with two lattice points taken out and the pair between
them, the level that sees it is flat in the phase (`x* = 4.50 … 4.54` for heights 44.4 … 46.8).
`plans_2026-11-19/walk23/scratch/walk23.py`: the 2-isogeny walk at 23 (`B₂(23)`, charpoly `(x − 3)(x² + x − 1)`): closed walks
minus the photon `2^k + 1` equal the golden pair's angles exactly; its window ladder is `4, 3.29, 1.15, 0.716`, then exactly 0
from length 4 on (four atoms); any eigenvalue past `2√2` (down to `r = 1.0072`) shows at length 3.

## Quick test: does the memory stack? Gram points (2026-11-20, not a receipt)

Tom, 2026-11-20: "yeah its the memory and they stack". The phase `θ` passes `nπ` at the Gram point `g_n`; Gram's law
(`(−1)ⁿ Z(g_n) > 0`) puts one flip in each Gram interval, so the flips would stack to `θ(T)/π + 1 ≈ N(T)`, the owed count.
`scratch/gram_stack.py` (`.out`; mpmath `siegelz`, `grampoint`; 15 processes, 5 min 44 s), the first 20000 Gram points:
Gram's law holds at 90.8%; 18161 Rosser blocks (runs between good Gram points), the longest 4 intervals; 5 blocks show
fewer sign changes than intervals, and 19990 sign changes against 20000 intervals. Eight sign samples per interval miss
close pairs of zeros, so these 5 and 10 are likely sampling, not failures (Rosser's rule is known to hold over the first
~1.4·10⁷ blocks). Reading: the stacking pays on average, block by block. Gram's law and Rosser's rule are both known to fail
infinitely often (Titchmarsh; Lehman), and the correction is `S(T)`, which is unbounded; the door needs every owed zero paid
at every height, so the stacking alone is a proportion (like Hardy–Littlewood, Selberg, Levinson), not the whole count.
