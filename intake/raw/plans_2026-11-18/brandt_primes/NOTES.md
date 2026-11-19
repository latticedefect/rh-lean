# brandt_primes — the primes through the Brandt towers (2026-11-18)

Tom: "the golay kerr and the prime talking to each other the they are curves of holmony and give the zeta function",
"look at our brandt towers", "we have it in the viz" (`dag/viewer/brandt.html`), "the connections of the primes via brandt towers".

## Quick test (`scratch/brandt_curves.py`, `.out`, `.json`; LMFDB data in `lmfdb/lmfdb_2026-11-18.json`; not a receipt)

On the 58 prime levels `c<q> : BrandtCert n` of `Definitions/Def_RH_Tower_FillM8.lean` (`11 ≤ q ≤ 293`, parsed and
re-checked by `scripts/cuspview.levels`), read each level as the curve `X₀(q)` of genus `n − 1`:

- **Curves.** The cusp eigenvalues of `T₂` give the zeta of `X₀(q)` over `𝔽₂` (Eichler–Shimura),
  `Z(t) = ∏(1 − λt + 2t²)/((1 − t)(1 − 2t))`. The point counts `N₁ … N₆` come out as integers (to 3e−12) and are all `≥ 0`;
  e.g. `X₀(11)`: 5, 5, 5, 25, 25, 65; `X₀(23)`: 4, 10, 7, 18, 24, 55.
- **Ramanujan at 2 holds everywhere.** The largest `|λ|/2√2` over all levels is 0.9971, at 251. This is the record's
  `ram<q>`/`Good` certificates seen again.
- **Kerr.** By the sealed `RH.KerrModeMap.hecke_eq_cos` (`2^ρ + 2^(1−ρ) = 2√2 cos(ω(ρ) log 2)`) and `omega_real_iff`
  (`ω` real iff `Re ρ = ½`), every cusp eigenvalue is a real Kerr mode. The photon `λ = 3` (`ρ = 1`) is the one imaginary
  mode, `ω = −i/2` (`omega_photon`).
- **LMFDB.** Genus and `tr T₂` on the cusp part agree with LMFDB's `S₂(Γ₀(q))` at all 57 levels with cusp forms; level 13
  has genus 0.
- **Ogg.** The levels where the Fricke involution fixes every class are exactly the record's `monsterPrimes` among the
  levels: 11, 13, 17, 19, 23, 29, 31, 41, 47, 59, 71. This confirms in all 58 data the reading of LIVE_PROOF 2026-11-07
  ("not proved here"; Ogg's theorem is the classical reason).
- **Codes.** The QR-code primes of the levels page are 7, 23 and 31 (the codes at D = 8, 24, 32). Level 7 is genus 0.
  The golden pair sits at the two others:
  - 23, the Golay prime: cusp `T₂` = `x² + x − 1`;
  - 31: `x² − x − 1`.

  Both are Ogg primes. The other `q ≡ −1 mod 8` levels in the data are 47, 71, 79, …, 167, 191, 199, …
- **Joins are `T₂` only.** `23 → 67 → …`: `23.2.a.a`, `67.2.a.c` and `199.2.a.a` share `a₂ = (−1 ± √5)/2` and Fricke −1,
  and already differ at `a₃` (traces 0, 1, 4). The same holds for 17/113, 19/37 and 31/211. This is what LIVE_PROOF
  2026-11-07 says: strong multiplicity one, and a bridge needing primes beyond 2 cannot use prime-level joins. The 167·N
  degeneracy maps avoid this.

## Quick test: the tower's trace traces out ζ(2s), and the reflection carries the rest (`scratch/trace_zeta.py`, `.out`)

Tom: "I bet it will trace out the zeta function with reflections".

Data: LMFDB `S₂(Γ₀(q))` at the prime levels q = 101, 499, 997, 1999, 4999, 9973. The traces of `a_n` for n ≤ 100 are summed
by Fricke sign; they are in `lmfdb/traces_2026-11-18.txt`.

Write `t(n) = tr T_n / g`, with g the genus. As q grows, t(n) goes to 1 at squares and 0 off them:
- the largest |t(n)| off squares falls 14.75, 2.29, 1.05, 0.64, 0.21, 0.12;
- at q = 9973, t(m²) = 1.000, 1.000, 1.000, 1.005, 1.000, 0.990, 0.976, 1.024, 0.981, 1.039.

So `Σ t(n) n^(−s)` traces out `ζ(2s) = Σ m^(−2s)`. At q = 9973, truncated at n = 100: 1.5567 against 1.5498 at s = 1, and
1.0824 against 1.0820 at s = 2.

The reflection is the Fricke involution `W_q`, which sets the root number of each curve's L-function. Off squares it splits
each trace into equal and opposite halves; at q = 9973, w = −1 | w = +1 gives:
- n = 2: 54 | −54
- n = 3: 68 | −68
- n = 5: 52 | −54
- n = 11: 156 | −158

The reflected trace `tr(W_q T_n)/g` falls slowly: its largest value for n ≤ 100 is 1.11 at 9973. Neither sector alone
traces ζ(2s) at these levels; their sum does.

Classical reading, not proved here: this is the identity term of the Eichler–Selberg trace formula, i.e. Serre's
equidistribution of Hecke eigenvalues for the p-adic Plancherel measure (the record names it as H-283 at LIVE_PROOF l.1351).

The ζ(2s) it reaches is the one in the sealed `RH.Paths.Scattering.rh_iff_zeta_two_mul`: RH iff the zeros of ζ(2s) with
0 < Re s < ½ lie on Re s = ¼. It is also the denominator of the scattering matrix `phi_eq_classical`.

What is missing for a door: these are coefficient limits at finite n. A door needs convergence in the strip, together with
something that holds at every level. The level averages `(1/g) Σ_f L(f, s)` are not zero-free, so the sealed Hurwitz doors
do not apply as they stand.

## Quick test: more pairs from the Golay prime, and Hamming (`scratch/golay_pairs.py`, `.out`; `lmfdb/golden_2026-11-18.json`)

Tom: "isn't there more pairs from the golay code", "and hamming".

**On the 58 record levels:**
- **Rules for a pair.** The five joins require each T₂ block and its Fricke sign to divide. Ignoring the sign (a map commuting
  with T₂ but not with Fricke) gives 23 pairs. Sharing at least one block gives 122 pairs.
- **The Golay prime 23.** Its one block `x² + x − 1` (Fricke-even) is at:
  - 67 and 199, Fricke-even: the joins;
  - 107, 167, 191 and 251, Fricke-odd: the reflected partners, the same eigenvalues with the opposite root number.
- **Hamming.** The QR code mod 7 at D = 8 sits over level 7. That level is not among the record's levels: `X₀(7)` has genus 0,
  so its Brandt module is the photon alone, like level 13, and it has no cusp pairs. The code's group is PSL₂(7), order 168
  (`RH.RHCurves.card_PSL2_7`, sealed). Through Riemann–Hurwitz this is the Klein curve of genus 3
  (`RH.TriangleFamily.klein_riemann_hurwitz`), whose counts the levels page shows. Hamming's partner is a curve, not a
  Brandt level. That the Hamming code's group is GL₃(𝔽₂) ≅ PSL₂(7) is classical.

**In LMFDB up to level 10000** (2-dimensional golden orbits only; levels ≤ 10000 have stored ranks):
- 23's exact block sits at 22 more prime levels with 23's reflection (Fricke −1): rank 0 at 67, 199, 1061, 1319, 2039, and
  rank 2 at 17 levels from 2293 to 9907.
- It sits at 24 levels (25 forms) with the opposite reflection, all of rank 1, from 107 to 8377.
- The reflection is the parity of the rank throughout.
- All these pairs share `a₂` only: they are pairs through the prime 2.

## Where this meets the zeta function in the record (Lean)

- **Every prime at once.** `RH.BrandtSeries` (intake, `plans_2026-11-16/thesis_holonomy/`) builds the series
  `Σ T(n) n^(−s)` of a level. The photon is its eigenvector, with eigenvalue `(1 − p^(1−s)) ζ(s) ζ(s − 1)`
  (`photon_hasSum`). The door `rh_iff_eisEigen_zeros` has as open input the zeros with `0 < Re s < 1`, which is RH.
- **Horizon.** `RH.HorizonWindow` (same folder): the horizon equation is the Hecke factor
  `1 − (2^s + 2^(1−s))t + 2t²` at 2.
  - Open input: `RungDefinite D` for `2 < D < 4`.
- **Tower limits.** Each door's open input:
  - `RH.TowerLimit.Wire.rh_of_brandtSystem_windowMap`: `hweil`, a window map whose limit Hodge form is the Weil form.
  - `RH.DoorCascade.rh_of_curveTowerLimit`: `CurveTowerLimit`.
  - `RH.WiringPass.riemannHypothesis_of_brandt_hilbertPolya`: an off-line zero as an eigenvalue `s(1 − s)` at some level.
  - `RH.NaturalHodgeWiring.riemannHypothesis_of_windowRealisation_tower`: its frozen input is refuted as stated
    (`windowRealisation_tower_false`, STATE "Tower limit").
  - `limitWindowRealisation_statement`: needs uncountably many levels (`not_countable_index`).
