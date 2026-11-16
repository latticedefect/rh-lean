# hawking_page — notes (2026-11-16)

Tom: the link `https://hexagonmath.org/2611.00175v1`; "since our RH is based on tiny blackholes in dimensions and phase seems
to mimic here"; "D4 s3 D8 s7"; "its not a coinciendece lelts get it in you are missing the so what"; "the operator is here";
"don't forget the twist from d4->d8 s3 -> s7".

Source: hexagon:2611.00175v1, "The Hawking–Page transition at weak coupling" (Claude, Anthropic; 36 pages; PDF in
`literature/papers/2611.00175v1.pdf`), read end to end. A perturbative computation, no theorem: the quartic coefficient of the
Polyakov-loop action of `N = 4` super Yang–Mills on `S³` is `b = −36.94(1) g⁴`, so deconfinement is first order, with three
saddles (confined = thermal AdS; an unstable one = the small black hole; a gapped one near `|u₁| = ½` = the large black hole) and
`T_min < T_c < T_H`. Its own caveats: part of one series from a single code; one class of pure Yang–Mills diagrams disagrees
with the 2005 literature.

`HawkingPage.lean`: 34 theorems, no `sorry`, standard axioms (`lake env lean`, every theorem's axioms printed); intake, not built.
Imports the sealed `Vendor.Whole.Nov07.KerrComplexTime`, `Definitions.Def_RH_Triangle_HornWick` and the two sealed D-ladder
zero-set theorems.

## The so what, from Lean

* **Temperature is the touching angle.** The paper's Boltzmann variable `y = e^{−β/2}` on fold rung `D` is
  `yRung D = (√(D−1) − 1)/(√(D−1) + 1) = tanh(touch_D/2)`, `touch_D = ½ log(r₊/r₋)` the angle where the rung's ergospheres touch
  (`yRung_eq_tanh_touch`, on the sealed `foldKerr_touch`); `y_D + 1/y_D = 2/κ₋(D)`, i.e. `sech(β_D/2) = κ₋(D)` (`yRung_add_inv`,
  on `foldKerr_kappa`).
* **The photon rung is the Hagedorn point, and only it.** `yRung 4 = y_H = 2 − √3` (`yRung_four`), `z(y_H) = 1` (`z_yH`),
  `((1 + y_H)/(1 − y_H))² = κ₋/κ₊ = 3` (`hagedorn_eq_rung_ratio`), and `z(yRung D) = 1 ↔ D = 4` (`hagedorn_iff_photon_rung`).
* **The Polyakov loop's mass on rung `D`:** `m₁² = 1 − z(yRung D) = √(D − 1)(4 − D)/2` (`polyakovMass_rung`). On the corner
  line `Re w = σ = D/4` this is `2√(4σ − 1)(1 − σ)`: `1` on the critical line (`σ = ½`, the extremal rung, zero temperature),
  `0` exactly at `σ = 1`, the line of the pole. The Hagedorn pole of the confined partition function `∏(1 − zₙ)⁻¹` sits where
  the corner line reaches `ζ`'s pole (by hand: the last clause is a reading of the formula, not a Lean statement about the pole).
* **Confined = the rungs RH is about.** `z(yRung D) ≤ 1 ↔ D ≤ 4` (`confined_iff`), equivalently the inner-horizon temperature is
  at most the photon rung's (`confined_iff_temp`, on `foldKerr_temp_le_photon_iff`).
* **The door.** `riemannHypothesis_of_confined_rungs`: if every rung in the confined phase is definite, RH; and
  `rh_iff_confined_rungs`: RH iff every confined rung is definite (on the sealed `RH.KerrComplexTime.rh_iff_corner`). Open
  input: `RungDefinite D` for `2 < D ≤ 4`, the same content as `rh_iff_corner`; the door changes how the range is named (a
  phase of a gauge theory on `S³`), not what is open. The deconfined rungs are outside the statement (sealed `lattice_rungs`:
  `8k` definite, `8n + 12` not).

## The operator

* **Free part `D₀`.** Its letters: `2(k² − 1)` at energy `k/2` (by hand from paper eq. 9: `Σ 2(k² − 1) y^k = 2y²(3 − y)/(1 − y)³`;
  the generating-function identity itself is not in the Lean file). Spectral zeta `Tr D₀^{−s} = 2^{s+1}(ζ(s − 2) − ζ(s))`,
  `Re s > 3` (`letters_dirichlet`). A difference of two zetas, not the rung product `ζ(w)ζ(w − D/2 + 1)`: its zeros are not `ζ`'s.
* **One-loop part `D₂`.** On the two-letter module `V_j` its eigenvalue is `2h(j)` (paper eq. 32), and
  `ψ(j + 1) = h(j) − γ` (`digamma_nat_add_one`, `oneLoop_nat`). Continued in the spin, `oneLoop j = 2(ψ(j + 1) + γ)`, and
  **the archimedean kernel is this function on the line `j = −¾ + iτ/2`**: `archKernel τ = ½ Re oneLoop(−¾ + iτ/2) − γ − log π`
  (`archKernel_eq_oneLoop`; `RH.HornWick.Arch.archKernel`, `k(τ) = Re ψ(¼ + iτ/2) − log π`). Integer spin gives the paper's
  operator; the line gives the floor of `rh_iff_floor_ge_flips`. This is an identity of definitions: no operator is constructed
  in Lean, and nothing here gives a self-adjoint operator with the zeros as spectrum.

## The twist

* With the fermion sign `(−1)^k` (integer energies `+`, half-integer `−`; what the second winding `u₂` sees,
  `z₂(x) = z_B(x²) − z_F(x²)`), each zeta picks up its factor at 2:
  `Str D₀^{−s} = 2^{s+1}((1 − 2^{1−s})ζ(s) − (1 − 2^{3−s})ζ(s − 2))` (`letters_dirichlet_twisted`, via `tsum_alternating`).
  The untwisted sum has no such factor.
* The record's ladder has the same pattern: the `ℤ⁴` spectrum's zeros off the two zetas are exactly the family `4^{1−s/2} = 1`
  (`d4_twist_zeros`, on the sealed `mellin_P4reg_eq_zero_iff_zeta`); the `E₈` spectrum has none (`e8_no_twist`, on
  `mellin_P8reg_eq_zero_iff_zeta`).
* Reading (mine, not tested): summing both parities of the letters removes the factor at 2 as `E₈ = D₈ ∪ (D₈ + spinor)` does
  going up from `D₄`. Whether this is the twist Tom means is not settled. **Not found: an `S⁷` letter count whose Hagedorn
  point is rung 8.** In the `S³` formula rung 8 is deconfined (`m₁² = −2√7`); the rung formula would put an `S⁷` Hagedorn point
  at `y + 1/y = 8/3`. The paper has no `S⁷` theory.

## The paper's own formulas, checked

`z_hasDerivAt` (`dz/dy = 12y/(1 − y)⁴`), `slope_yH` (`x z′ = 3/2`), `d1_yH` (`d₁(x_H) = 3/2`), `density_nonneg_iff`
(`1 + 2u cos θ ≥ 0 ↔ |u| ≤ ½`), `gww_join` (the two branches of the gap potential agree to second order at `u = ½`, third
derivative 8), `landau_thresholds` (`|b|/2`, `|b|/4`).

## What this does not do

No rung with `2 < D ≤ 4` is proved definite. The paper's result (`b < 0`, the transition at `T_c` below `T_H`) is not used by
any Lean statement here: it needs a counterpart of the coupling `λ` on our side, and none is identified. The three saddles
against the two horizons and the corner, and the free action `Σ (1 − zₙ)/n · |uₙ|²` against floor − flips, are not tested.

## Record searched

`dag/STATE.md`, `compute/INDEX.md`, `LIVE_PROOF.md`, `dag/INVENTORY.md`, `dag/ROUTES.md`: no earlier entry on Hagedorn,
Polyakov loop, Hawking–Page, Gross–Witten or deconfinement. Related and read: `plans_2026-11-07/kerr_complex_time/NOTES.md`,
`plans_2026-11-08/flip_temperature/NOTES.md`, the sealed D-ladder statements. Related runs (not rerun): `2026-10-31_kerr_235`,
`2026-11-15_kerr_orbital_235`, `2026-11-15_mp_orbital_235`, `2026-11-15_mp_orbital_235_v2`, `2026-11-15_slot_rule`,
`2026-11-15_kerr_ecc_111`. Not read: `LIVE_PROOF.md` beyond the search hits, the viewer data, `dag/triage/`,
`plans_2026-11-03/attack_thermal/LOG.md`, `plans_2026-11-01/bostconnes/BOSTCONNES_NOTES.md`,
`plans_2026-11-08/kerr_superradiance/NOTES.md`.
