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
