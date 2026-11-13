# door_births — proposal (registered 2026-11-13, before any computation)

Tom: "yeah I've been saying that the margins adn the how it grows/shrinsk is shere the rh is hiding", "Register it", "golden residue
my friends". Context: `compute/receipts/2026-11-12_door_ground_states` (the Connes–van Suijlekom door's form, pole term included, both
parity sectors, `ζ` on `x ∈ [1.5, 4]`, `ℚ(i)` on `[2, 20]`); `intake/raw/plans_2026-11-08/golden_residue/` (`ζ_{ℚ(√5)} = ζ·L(·, χ₅)`,
residue `2 log φ/√5`, Lean).

## The law to test
Read post hoc off door_ground_states' stored spectra (2026-11-13): the door's low eigenvalues alternate parity (even, odd, even, …) at
every level, and new near-null directions are born one at a time at a fixed spacing in a natural variable `u`, each later margin
falling about `10^{2.4}` per later birth, each eigenvalue repeating the path of the one born before it.

Mechanism (a counting heuristic, not a proof). On the window `[−a, a]`, `a = ½ log x`, the transform of an even (odd) window has about
`aT/π` free zeros below height `T` (half the Shannon number `2aT/π`); the field's zeros below `T` number `N_K(T)`, one real
constraint per zero in each sector. The zero density `N_K′(T)` equals `a/π` at a height `T*`; below it the window has more freedom
than there are zeros, and the surplus `aT*/π − N_K(T*)` is the number of near-null directions per sector. With
`N_K(T) = (n_K T/2π) log(T/2πe) + (T/2π) log|d_K| + c_K + S_K(T)`:
* `ζ` (`n = 1`, `d = 1`): `T* = 2πx`, surplus `x − 7/8 − S(2πx)` per sector: a birth every 1 in `x` per sector, every ½ overall;
* a quadratic field of discriminant `d`: `T* = 2π√x/√|d|`, surplus `(2/√|d|)√x − c_K − S_K(T*)` per sector: a birth every `√|d|/2`
  in `√x` per sector, every `√|d|/4` overall. `ℚ(i)` (`d = −4`): ½. **`ℚ(√5)` (`d = 5`): `√5/4 = 0.5590`.**

Under RH the door's form is a sum of squares over the zeros and every margin falls toward 0 from above; the counting law does not
use RH (it counts zeros on or off the line). What this run tests is the law and the copying, on levels and a field not yet computed.

## Objects (fixed before the run)
* The form: door_ground_states' (`F_even = M + 2ccᵀ`, `F_odd = M − 2ssᵀ`, `M` = archimedean pairing + prime comb of the field, the
  Legendre bases `P_{2i+parity}(w/a)`, `J = 64`), script `compute/sage/door_births/door_births.py`, a copy of
  `compute/sage/door_ground_states/door_ground_states.py` with only: `NLOW = 10`; a field `rung 5`, `ℚ(√5) = ζ·L(·, χ₅)`: archimedean
  matrix `Ar + (Ar + log 5 · G)` (`L(·, χ₅)` is even with conductor 5: its kernel is `ζ`'s plus `log 5`; a constant kernel `c` pairs
  as `c ∫ g²`, the Gram matrix `G`), prime weights `1 + χ₅(m)` (`χ₅(m) = (m/5)`), the same pole vector (the poles of `Λ_K` at
  `0, 1` are simple, so the pole term is `ζ`'s; the residue `2 log φ/√5` does not enter the form); the analysis below; controls C3, C4.
* Levels (new): rung 1 (`ζ`) `x = 4.05, 4.10, …, 8.00` (80); rung 2 (`ℚ(i)`) `x = 20.25, 20.50, …, 50.00` (120); rung 5 (`ℚ(√5)`)
  `x = 2.0, 2.1, …, 10.0` and `10.25, 10.50, …, 30.00` (81 + 80). `dps = 90`, `N = 360` Gauss–Legendre nodes, 14 processes.
* `u = x` (rung 1), `u = √x` (rungs 2, 5); predicted overall spacing `s = ½, ½, √5/4`.
* Birth: for each sector and index `k` (the `k`-th lowest eigenvalue of that sector), the `u` at which `log₁₀ μ_k` first falls below
  `−2`, by linear interpolation in `u` between adjacent levels. A rung's births are those inside its new range, ordered by `u`.
  Also reported at `−1` and `−3`.
* Point predictions (threshold `−2`), from the seen births with the law's per-sector slope 1 (in `u`) and the mean seen offset:
  `ζ` even `4.80, 5.80, 6.80, 7.80`, odd `4.29, 5.29, 6.29, 7.29`; `ℚ(i)` even `√x = 4.975, 5.975, 6.975`, odd `5.471, 6.471`.
  `ℚ(√5)`: no point predictions (never computed); slope and alternation only.
* Copy deviation: on each level `u` and merged index `n` (the `n`-th lowest of both sectors) with `μ_{n+1}(u) < 10⁻²`,
  `dev = log₁₀ μ_{n+1}(u) − log₁₀ μ_n(u − s)` (interpolated; only where `u − s` is in the computed range).

## Disclosure
Seen before this registration: door_ground_states' data (rung 1 `x ≤ 4`, rung 2 `x ≤ 20`), its RESULTS tables, and for this analysis
(2026-11-13) its births and copy deviations: threshold `−2` births `ζ` `1.793e, 2.279o, 2.788e, 3.298o, 3.827e` (gaps 0.486–0.529),
`ℚ(i)` `√x = 1.998e, 2.472o, 2.973e, 3.555o, 3.955e, 4.387o` (gaps 0.400–0.582); at `−1` and `−3` the same pattern; copy deviation at
shift ½: median `|dev|` 0.124 (`ζ`), 0.247 (`ℚ(i)`), max 0.386, 0.749 (at 0.55: 0.090, 0.227). The `ℚ(i)` spacing ½ in `√x` was
derived from `N_K` before its births were measured (in this session, not registered); its RESULTS table had been read the day before.
`ℚ(√5)`'s spacing `√5/4` is derived here from `N_K` alone. The golden Weil form of `ζ·L(·, χ₅)` (kernel `2k + log 5`, weights
`Λ(m)(1 + χ₅(m))`) was computed by `2026-11-07_golden_comb` and `2026-11-07_golden_split`: its even photon-free minimum at integer
levels 3–21 (seen: `1.30, 0.756, 0.308, 0.111, 0.0360, 0.0119, 0.00322, 0.000875` at 4–11, `3.8·10⁻⁸` at 20). Its door form (pole
term, both sectors, ten eigenvalues) has not been computed, and no births of it have been measured. Levels beyond `x = 4` (`ζ`) and `20` (`ℚ(i)`) of the door's form were computed only
by the breathing ladder (photon-free and `M` spectra, `J ≤ 40`), not stored as door spectra with ten eigenvalues.

## HYPOTHESIS
B (birth law): on each of the three rungs, the births alternate parity, and the least-squares slope of birth position (in `u`) against
birth number is within ±6% of `s` (`ζ`: [0.470, 0.530]; `ℚ(i)`: [0.470, 0.530]; `ℚ(√5)`: [0.5255, 0.5926]).
P (points): every point prediction is matched by a measured birth of the same parity within ±0.25 in `u`, with no unpredicted birth in
the predicted ranges.
C (copying): on each rung, median `|dev|` ≤ 0.35 and max `|dev|` ≤ 1.0 at shift `s`.

## WHAT WOULD REFUTE IT
B: on some rung the slope is outside ±15% of `s`, or two or more consecutive births share a parity. For `ℚ(√5)` a slope of ½ (the
`ℚ(i)` value) or a Weyl-type law (constant spacing in `log x`) would be outside the window.
P: a predicted birth off by more than 0.5, missing, or an extra birth in a predicted range.
C: median `|dev|` > 0.7 on some rung.

## Verdict rule (three parts; a failed control makes the affected parts inconclusive)
Each part positive if its HYPOTHESIS holds, negative if its refutation holds, inconclusive otherwise (also B inconclusive on a rung
with fewer than four births).

## Controls
* C1 (no drift): rung 1 `x = 3.0, 4.0` and rung 2 `x = 12.5, 20.0` at door_ground_states' settings (`dps = 70`, `N = 360`, `J = 64`):
  the four lowest eigenvalues per sector equal the stored ones to `10⁻⁸` relative.
* C2 (truncation, precision): `J = 80` against `J = 64` at rung 1 `x = 6, 8`, rung 2 `x = 35, 50`, rung 5 `x = 15, 30`: every
  eigenvalue with `log₁₀ μ < −1` agrees within 0.05 in `log₁₀`; `N = 480` and `dps = 110` against the run's settings at the top level
  of each rung: `10⁻⁶` relative.
* C3 (`ℚ(√5)`'s prime side): for `m ≤ 60`, `Λ(m)(1 + χ₅(m))` equals `Λ_K(m) = Σ_{N𝔭^k = m} log N𝔭` from the splitting law
  (`p ≡ ±1 mod 5` two primes of norm `p`, `p ≡ ±2` one of norm `p²`, `5` one of norm 5).
* C4 (`ℚ(√5)`'s form): at `x = 30` the even ground state's lowest transform zero is within 1% of the lowest zero of
  `ζ·L(·, χ₅)` on the line (mpmath: sign changes of the real function `(5/π)^{s/2} Γ(s/2) L(s, χ₅)`, `s = ½ + it`, refined, and
  `ζ`'s 14.1347).

* C5 (`ℚ(√5)`'s form against the earlier implementation): the even photon-free minimum (door_ground_states' `pf_even`) of rung 5
  at `x = 5, 10, 15, 20` equals the golden runs' value at that level (`golden_n`, largest `J` stored) within 1% relative.

## NODES
None in the DAG. Context: `RH.ConnesVS.theorem_6_1`, `RH.ConnesVSQuad.GroundLimit.riemannHypothesis_of_weil_ground_states_envelope`
(intake), the door's H2/H3 (`dag/STATE.md` §4).
