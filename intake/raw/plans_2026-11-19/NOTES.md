# 2026-11-19: the ladder as information compression (quick tests, not receipts)

Tom, 2026-11-19: "the lattice is rotating", "what if the whole lattice is rotating that is relativity with time", "does god flip
coins and not roll dice", "the dice becomes a coin flip but remembers what it was", "the first flips.. are weird", "they have no
memory", "the coins are relativistic", "golay code give fixed 23 bits… extended is 24 which everything is in the base of", "the
codes, twist coinflip.. missing peice", "you can see it from the dimensional collapse", "okay write it up but it should compress
the codes and data", "like information compression".

Every number below was measured by a script in this folder (`.py` with its `.out` beside it); none is a receipt, so none is cited
in `dag/STATE.md` until it is rerun as one. The Lean of the day is `coin_door/` (sealed whole, its own `NOTES.md`).

## The reading

The open statement `widen_core_ge_three` (positivity of the photon-free Weil form from level `n` to `n + 1`) read as a code:

| object | in the record | as information |
|---|---|---|
| a window of level `x` | `IsWindow x g`, support `[−log x/2, log x/2]` | a channel: it can steer round points of density up to `log x/(2π)` per unit height (exponential type `log x/2`) |
| `ζ`'s zeros near height `T` | density `(1/2π) log(T/2π)` | the source: its rate per unit height |
| the Kerr phase `θ(t) = arg Γ(¼ + it/2) − (t/2) log π` | `RH.Counting` `theta`, `θ' = archKernel/2` | the codebook: one bit owed per turn of `π` |
| the coin `Λ(½ + it)` | `RH.CoinDoor.coin` (real on the line) | the decoded bit stream: one sign change per zero on the line |
| the primes, weight `Λ(n) = log p` | the comb of the Weil form | the data: each integer a stack of prime bits |
| `log` of the Gram | Weil form = additive over primes | information adds, probability multiplies |

## 1. Capacity against rate: each level is a band of zeros (`detection_height/scratch/detect.py`)

One off-line pair planted among `ζ`'s zeros (PARI, to height 1500, the smooth density above), the zero side of the explicit
formula, photon-free: the first level `x*` at which a window goes negative. Rate equals capacity at `T = 2πx`.

| pair (height, δ) | 27.6, 0.3 | 27.6, 0.05 | 46.2, 0.3 | 46.2, 0.05 | 63.2, 0.3 |
|---|---|---|---|---|---|
| `x*` | 5.0 | 5.5 | 6.45 | 7.0 | 7.8 |
| `2πx*/γ₀` | 1.14 | 1.25 | 0.88 | 0.96 | 0.78 |

The channel by itself (`capacity.py`, no `ζ`): evenly spaced points of density `ρ` to height 200 with the density `ρ` above,
the minimum of `Σ 2ĝ(γ)²` over windows with `‖g‖ = 1`, at capacity `log x/(2π) = c·ρ`:

| `ρ` | `c` = 0.6, 0.8, 0.9, 1.0 | `c` = 1.1 | 1.25 | 1.5 |
|---|---|---|---|---|
| 0.3 | 1.885, 1.885, 1.885, 1.885 (= 2π·0.3) | 5.4e−8 | 1.0e−22 | 1.1e−46 |
| 0.5 | 3.142 at every `c ≤ 1` (= 2π·0.5) | 3.8e−13 | 3.0e−35 | at the floor |
| 0.8 | 5.027, 5.027, 5.026 (= 2π·0.8); 2.553 at `c = 1` | 2.0e−20 | 2.5e−53 | — |

Below capacity every window pays exactly `2πρ‖g‖²` (the points are a tight frame: nothing can hide); above it the window hides
and the price collapses; the switch is at `c = 1`, `x = e^{2πρ}`. This is Landau's sampling density, here as the ladder's law.
So the step `n → n + 1` is the band of zeros between heights `≈ 2πn` and `≈ 2π(n + 1)`.

Height, not speed (`velocity.py`; ym_gap's `ZeroPair`: a pair's velocity is `tanh((β − ½) log x)`, zero on the line, the
extremal hole): the first level `x*` that sees a pair planted at offset `δ = β − ½`:

| `δ` | 0.4 | 0.2 | 0.1 | 0.05 | 0.02 | 0.01 | 0.005 |
|---|---|---|---|---|---|---|---|
| `x*` at 27.6 | 4.88 | 5.16 | 5.35 | 5.53 | 5.77 | 5.92 | 6.07 |
| `x*` at 46.2 | 6.23 | 6.66 | 6.84 | 7.05 | 7.28 | 7.43 | 7.62 |
| velocity at `x*` (46.2) | 0.62 | 0.36 | 0.19 | 0.097 | 0.040 | 0.020 | 0.010 |

The level is set by the height (`2πx*/γ₀ = 0.85 … 1.38`); an eightyfold slower pair is seen about `0.55` levels later per tenfold in
`δ`. The velocity at detection falls with `δ`: the ladder does not wait for a pair to move fast, it resolves non-extremal pairs
down to an offset that shrinks about tenfold every two levels at their band. The record's Davenport–Heilbronn control
(`2026-10-25_dh_control`: its pair at 85.7, conductor 5, seen between levels 46 and 100) fits the same rule with the conductor in
the rate (`5T/2π ≈ 68`).

## 2. The codebook sets the price (`minimizer.py`, `steer.py`, `peak.py`, `plant.py`)

The photon-free minimum `λ(x)` (the cost of steering round every band below `2πx`) for `ζ`'s zeros against the rotating
lattice `θ(s_n) = (n − 3/2)π` (e and π only, no data):

| level | 3 | 4 | 5 | 6 | 8 | 10 |
|---|---|---|---|---|---|---|
| `ζ`'s zeros | 3.9e−3 | 7.3e−7 | 2.9e−11 | 6.1e−16 | 6.9e−26 | 5.9e−36 |
| rotating lattice | 4.0e−3 | 7.5e−7 | 3.6e−11 | 6.7e−16 | 8.0e−26 | 6.2e−36 |
| `photon_lock` (150 digits) | 9.5e−4 | 9.9e−8 | 3.1e−12 | 8.2e−17 | 1.4e−26 | 1.4e−36 |

The price per band is about `10⁻⁵` and is the codebook's: the data (where the zeros sit) moves it by 2–22%. The hardest window
peaks at `7.644, 7.163, 6.935, 6.806, 6.719, 6.660, 6.583, 6.534, 6.501` (levels 3 … 14), below the first zero and falling
toward the codebook's turning point `θ'(t₀) = 0`, `t₀ = 6.2898`, where the phase stops turning backward (the first flips, no
memory). An off-line pair that takes two codewords' place (two lattice points out) is seen at `x* = 4.50 … 4.54` wherever it sits
in the gap; one added on top of the full lattice is hardest to see at phase `≈ 0.22–0.25π` (a 0.2% bump).

## 3. A finite code saturates (`walk23/scratch/walk23.py`, `frob_vs_hecke.py`)

The 2-isogeny walk at 23 (`B₂(23)`, charpoly `(x − 3)(x² + x − 1)`), where positivity is a theorem: closed walks
`6, 2, 0, 11, 16, 42, …` minus the photon `2^k + 1` are the golden pair's angles exactly. Its ladder is `4, 3.29, 1.15, 0.716`, then
exactly `0` from length 4: four codewords, decoded once the window is as long as the code. Any eigenvalue past `2√2` (down to
`r = 1.0072`) is seen at length 3. `ζ`'s code never ends: a new band every level.

The walk's Weil form is the Gram of Frobenius powers paired against the transposes of the others (rank 4, exact). The Hecke Gram
`T(2^m) = Σ F^i V^j` folds each power with its dual (rank 2) and is at `d = 0.45 … 0.72` from it even here.

## 4. The coin pays its debts (`coin_door/CoinDoor.lean`, sealed)

`RH.CoinDoor.rh_iff_coin_pays`: RH iff at every height the strip's zeros are no more than the coin's zeros;
`riemannHypothesis_of_flips_pay`: if the coin's sign changes are at least as many, RH. Standard axioms.

## 5. Gram against information (`twisted_gram/scratch/twisted_gram.py`, `frob_gram.py`)

At the Brandt levels 5003, 20021 (linear_gram's stored data), distance to the η form `Arch₁₀₈ − Comb_η` (1 = unrelated):

| Gram | to the form | to the comb |
|---|---|---|
| Hecke (linear_gram's) | 0.52 – 0.82 | 0.95 – 1.00 |
| Fricke-twisted `Re<v_g, W v_h>` | 0.96 – 1.00 | 0.95 – 1.00 |
| Frobenius-split (no root chosen: `F(k) = 2^{−ω(k)} Σ_{d²|k} μ(d) G(k/d²)/√(k/d²)`) | 0.53 – 0.93 | 0.97 – 1.00 |

A Gram of characters multiplies over the primes (`Π_ℓ cos(v_ℓ θ_ℓ)`, like a probability); the Weil form adds over them
(`Σ_ℓ log ℓ (α_ℓ^k + β_ℓ^k) ℓ^{−k/2}`, like an information). At one prime they agree (§3); across primes the form is the
logarithm of the Gram. The Fricke twist sends the window's integers outside the window (the dual starts at `N + 1`).

## 6. No redundancy: the lock (`gluing/scratch/gluing.py`, `pinning.py`)

Photon-free minimum of `ζ`'s form on joint_weil's window:

| level | arch alone | every prime, weight `Λ` | without 2 | without 3 | 2 doubled |
|---|---|---|---|---|---|
| 4 | −0.090 | +2.3e−6 | −0.357 | −0.022 | −0.450 |
| 5 | −0.248 | +9.7e−8 | −0.497 | −0.274 | −0.694 |
| 6 | −0.362 | +8.8e−10 | −0.516 | −0.493 | −0.761 |

The room each weight has, the others exact (`ε` in `Λ(1 + ε)`):

| level | prime 2 | prime 3 | all together |
|---|---|---|---|
| 4 | −1.6e−2 … +2.5e−5 | −4.4e−2 … +2.3e−4 | −6.9e−2 … +2.3e−5 |
| 5 | −6.5e−6 … +1.3e−6 | −2.5e−5 … +4.0e−6 | −2.2e−5 … +1.1e−6 |
| 6 | −5.1e−7 … +1.5e−8 | −1.8e−6 … +4.4e−8 | −1.9e−6 … +1.1e−8 |

The codebook alone cannot carry the form (the arch kernel is negative below `≈ 2π`, the same turning point); the data carry it only
all together, each at exactly `log p`, with no slack: the code has no redundancy, and every level removes more of what it had.
The odd integers (2 removed: unique factorisation, not all the integers) fail by 0.36 at level 4. In Tate's terms each place's
piece must be the self-dual one (the Gaussian at ∞, the indicator of `ℤ_p` at `p`), and the numbers they allow together are `ℤ`.

## 7. Other codebooks (`gluing/scratch/coinflips.py`, `code24.py`, `plant24.py`, `semilocal_turn.py`)

* `ζ`'s codebook with flipped coins (each prime's stack, or its odd powers, given −1): only all heads (`ζ`) is positive, at
  every level 4 … 8; every flip costs 0.03 … 1.9 (the edge prime 7 flipped alone at level 8: 8e−8).
* The code mod 24 (every unit squares to 1, so the eight characters are coins), each with its own codebook (`Γℝ(s)` or
  `Γℝ(s + 1)`: `¼ → ¾`, and `log` of its conductor): the sum's minimum is `16.7, 14.8, 13.4, 12.3, 11.1, 10.4, 9.8` at levels
  3 … 12, mostly the conductors' flat price; `ζ` is the one member with none.
* It corrects `ζ`'s error rather than reporting it: a pair planted in `ζ` is seen by `ζ` alone from level 5 and by the code
  mod 24 not by level 16 (`log₁₀ D = −2.86 … −1.93`): eight times the zeros, more than the window can steer round.
* Connes's semilocal phase `Θ_S'` (primes below the level) turns backward in stretches, one family per prime (period
  `2π/log p`), more with every level; his Sonin square keeps the positive part, which is why its residual grows
  (`2026-10-30_cand_connes`: 0.04, 0.09, 0.19). The hardest window stays near `t₀`, not at `Θ_S'`'s first turn (`3.31 … 1.00`).

## 8. The rungs: the collapse from E₈ (`Vendor/Whole/Nov16/HawkingPage.lean`, sealed; reasoning, no new run)

Rung `D` is `ζ(w)ζ(w − D/2 + 1)`, definite when it has no zero on `Re w = D/4`; rungs 4 and 8 are the spectral zetas of `ℤ⁴` and
`E₈`. The duality `t* = (t + 1)/(t − 1)` sends the open rungs `(2, 4)` to `D* > 12`, decided except at `8n + 12`
(`duality_preserving_refutes_rh`, `rh_iff_pullback_and_exceptional`); the obstruction there is a trivial zero, the codebook's own
flip. The record's `completedRung` (with `Γ(w)`) keeps it (`Γ(5)` finite where `ζ(−4) = 0`). Completing both factors with `ξ`
removes it, and then every rung above 12 is definite outright, so the pullback is RH with nothing carried: the duality is not a
symmetry of the zeros. The zeros' only symmetries are `s ↦ 1 − s` (`rungDefinite_reflect`, `D ↦ 4 − D`) and `s ↦ s̄`.

## 9. Heat per step (`heat_step/`, Lean)

ym_gap's `ZeroPair`: a pair's velocity `tanh((β − ½) log x)` is `4π r₊ T`, zero on the line (the extremal hole); the walk's bound of Ramanujan is exactly that each averaged half-step gives up at least its pair's squared velocity (`ramanujan_iff_heat`). On `ζ`'s side each zero pays `coshPart² − sinhPart²` (`RH.EFBridge.offLineSum_eq`): its cold and its heat. `RH.HeatStep.rh_iff_paysHeat`: RH iff at every integer level `n ≥ 4` every off-line pair pays its heat with its own cold on every photon-free window; `riemannHypothesis_of_paysHeat` the door. The Ramanujan bound at every level is already the input of sealed doors (`RH.Companion.RamanujanBound`: `W(T_p v) ≤ 4p·W(v)`, doors `WiringAuto.door_68`, `72`, `316`; `RH.OneSided.DilationRamanujan`); no Lean joins them to the heat yet (`heat_step/NOTES.md`).

## What the compression says

* The steps of the ladder are bands of the source, read at the channel's capacity (§1); the price of each band is set by the
  codebook, not the data (§2).
* A finite code decodes and stops (§3); `ζ`'s does not, so a proof of the step cannot go band by band: it has to be one
  statement that covers every band, as the Hodge index does for the walk.
* The data enter as information (logarithms, adding), not as probabilities (Grams, multiplying) (§5), with no redundancy (§6):
  the weights are pinned to `log p` tighter at every level, and only the full set of integers decodes under `ζ`'s codebook (§7).
* Codes with more codebooks (mod 24) are robust because they correct a single error, which also hides it (§7).
* No twist of the rungs moves definiteness from E₈ down except through the zeros' own symmetries (§8).

## Not shown

The capacity law is measured (§1, `capacity.py`; Landau's sampling density) and not a theorem in Lean; the window bases
are finite (16-function cosine span; Fourier sums of `cos⁴`-tapered cosines), and minima past level 6 on the 16-function span
sit at the float floor; the zero-side models use zeros to height 600 or 1500 with a smooth density above; Gram distances use
linear_gram's spans and its one free scalar.
