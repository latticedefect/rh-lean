# hecke_touch (2026-11-22): Hecke frequencies at the ergospheres' touch

Tom: "okay what else can we prove though about heck frequencies when they touch".

`HeckeTouch.lean` (namespace `RH.HeckeTouch`), built by `build.sh` against `LatticeClasses` (`.lake/intake_build_ymnewer/`,
from `plans_2026-11-17/ym_gap_newer/`) and the sealed `Vendor.Whole.Nov16.TouchStep` (3 s). `HeckeTouch.out`: no errors, no
`sorry`, and all 9 printed theorems on `[propext, Classical.choice, Quot.sound]`.

## What was already in the record

All of this is about the photon, the Eisenstein value, at the touch, with no hypotheses (sealed `Vendor/Whole/Nov16/`):
- `touch_equation`: `p + 1 = 2√p cosh(touch (p + 1))`, with `touch (p + 1) = ½ log p`;
- `rung_touch` and `euler_pole_at_touch`: at that angle the prime's Euler term has its pole;
- `touch_is_photon`: at `s = 1` every prime is at its touch;
- `e8_hecke_frequency`, `e8_shell_touch`, `e8_hecke_cubic`: `σ₃(p)` and the `E₈` shells as `e^{3τ} 2 cosh(3τ)`;
- `norm_fugacity_touch`: the fugacity leaves the unit circle at rate `2 · touch`.

Nothing in the record compared a cusp form's Hecke frequency with the touch.

## New here (`RH.HeckeTouch`)

These are stated on any `YangMills.HalfStepFamily`: `q + 1` half-steps from each class (`ward`), with counts symmetric for
the masses (`balance`). The record's Brandt levels are such families.

- **The photon at the touch:**
  - `photon_eigen`: the constant vector has value `q + 1`.
  - `photon_at_touch`: `q + 1 = 2√q cosh(touch (q + 1))`.
  - `photon_imaginary_angle`: `q + 1 = 2√q cos(i · touch (q + 1))`. The photon's frequency is the imaginary angle at which
    the two ergosurfaces meet.
- **The cusp side**, under the family's Ramanujan bound (`HalfStepFamily.Ramanujan`, a hypothesis). At every prime level
  it is `RH.FLTRamanujan.Levels.ramanujan_every_level` (`plans_2026-11-19/flt_ramanujan/`) on its eight named FLT inputs.
  - `cusp_sq_le`, `cusp_abs_le`: every mass-zero (photon-free) eigenvalue has `λ² ≤ 4q`, so `|λ| ≤ 2√q`.
  - `cusp_real_angle`: `λ = 2√q cos θ` with `θ` real. The cusp frequencies are real angles, where the ergosurfaces never
    meet.
  - `touch_gap_pos`: `2√q (cosh(touch) − 1) = (√q − 1)² > 0`.
  - `cusp_gap_to_touch`: every photon-free value stays below the touch by at least that gap. The same `(√q − 1)²` is
    `4(M − a)`, the Kerr hole's distance from extremality, whose square-root form is `RH.KerrFactor.euler_factor_ge`.
  - `touch_only_photon`: an eigenvector whose value reaches the touch, `|λ| = 2√q cosh(touch)`, is not photon-free.
- **Powers:** `touch_pow`: `touch (q^k + 1) = k · touch (q + 1)`. The touch of the rung of `q^k` is `k` touches of `q`.

On the compiled outside side (`plans_2026-11-21/alpo_topshape/TopKerr.lean`, no hypothesis):
- `two_sqrt_pow_sinh`: `2 √x^n sinh(n · ½ log x) = x^n − 1`;
- `green_degree_touch`: Green's cuspidal characters of `GL_d(𝔽_g)` have degree `Π_{1≤i<d} 2 g^{i/2} sinh(i · touch (g + 1))`.
  Each factor is the photon's boost at `i` touch angles. The record's photon deficit has the same `sinh`:
  `RH.CrossThread.photon_deficit`, `4l^x − (l^x + 1)² = −4l^x sinh²(x log l / 2)`.

## Quick test (`scratch/touch_11a.py`, `.out`; scratch, not a receipt)

At level 11 the Brandt module has two eigenvalues at each Hecke prime `ℓ ≠ 11`: the photon `ℓ + 1` and the cusp value
`a_ℓ` of 11a. The `a_ℓ` come from point counts, and match the known `a₃ = −1`, `a₅ = 1`, `a₇ = −2`, `a₁₃ = 4`. Over the 667
primes `3 ≤ ℓ < 5000`:
- the photon equals `2√ℓ cosh(touch)` to relative `6.2e−16`;
- `|a_ℓ| ≤ 2√ℓ` at every prime; the closest approach to the circle is `|a_ℓ|/(2√ℓ) = 0.9829`, at `ℓ = 2143`;
- the least ratio of the gap `(ℓ + 1) − |a_ℓ|` to `(√ℓ − 1)²` is `1.0008`, also at `ℓ = 2143`; the theorem says `≥ 1`.

## What it does not give

These are statements about each level and each Hecke prime separately. The cusp side rests on the Ramanujan hypothesis
of the family. Summed over the levels, per-level bounds give the record's `x²/2` pencils, not the square-root bound the open
routes ask for (`alpo_skeleton/N4_MECHANICS.md` §3).

## On the Iwasawa tower (`TowerTouch.lean`; Tom: "don't we use isoawa towers now")

`TowerTouch.lean` (namespace `RH.TowerTouch`) is built by `build.sh`. The script compiles `HeckeTouch` into
`.lake/hecke_touch_scratch/` against `.lake/intake_build/`, where `LatticeClasses` and `TowerDoors` are compiled.
`TowerTouch.out`: no errors, and all 6 printed theorems are on `[propext, Classical.choice, Quot.sound]`.

The theorems are on the record's towers: `RH.TowerDoors.Tower q`, where every page is a half-step family at `q` and the bound
of Ramanujan is a field, and `RH.TowerDoors.IcosianIwasawa q`, the icosian levels `𝔭ⁿ⁺¹` with the degeneracy maps `down` and
`mass_down`. They need no hypothesis beyond the tower.
- `tower_photon_at_touch`: on every page the photon's Hecke value is `2√q cosh(touch (q + 1))`. It is the same touch on every
  layer.
- `tower_contraction`: on every page, every photon-free `u` has `Σ m (T_q u)² ≤ ((q + 1)/cosh(touch))² Σ m u²`. The Hecke
  operator moves the photon by `2√q cosh(touch)` and the photon-free part by at most `2√q`. The ratio `cosh(touch) =
  (q + 1)/(2√q)` does not depend on the layer.
- `tower_cusp_below_touch`: on every page every photon-free eigenvalue is `2√q cos θ` at a real angle and stays below the
  touch by at least `(√q − 1)²`.
- `tower_touch_only_photon`: on every page, only the photon reaches the touch.
- `pullback_massZero`, `pullback_photon`: the degeneracy maps carry photon-free vectors to photon-free vectors, and the photon
  to the photon.

Quick test (`scratch/tower_touch.py`, `sage -python`, `.out`; scratch, not a receipt). It reads the record's saved spectra of
the icosian Eichler levels `3ⁿ`, pages 1 to 5 (`plans_2026-11-21/hconv/scratch/tower_fill_spec_n.npy`, from `tower_fill.py`).
It reports the least ratio of the gap to the touch to `(√N − 1)²` (the theorem says `≥ 1`), and how many cusp eigenvalues sit
at the Ramanujan edge `|λ| = 2√N`:

| page | `(2)`, N = 4: eigenvalues | least ratio | at the edge | norm 11, N = 11: eigenvalues | least ratio | at the edge |
|---|---|---|---|---|---|---|
| 2 | 1 | 4.000000 | 0 | 1 | 2.235990 | 0 |
| 3 | 13 | 1.000000 | 1 | 13 | 1.117995 | 0 |
| 4 | 121 | 1.000000 | 2 | 121 | 1.063110 | 0 |
| 5 | 1093 | 1.000000 | 5 | 1093 | 1.011903 | 0 |

Readings:
- At `(2)` the bound is met with equality from page 3 on, by eigenvalues `|λ| = 4 = 2√4` (`N` is a square). So
  `(√q − 1)²` is sharp on the tower.
- At norm 11 the least ratio falls toward 1 up the tower, as the cusp spectrum fills toward the edge (the record's fill
  result), and stays above it.
- `cosh(touch) = (N + 1)/(2√N)`: 1.25 at `N = 4`, 1.809068 at `N = 11`.

What the tower adds to the per-level statements: the gap and the ratio are the same on every layer, and the photon-free part
of each layer sits inside the next. What it does not add: anything about the limit of the layers beyond what each layer
satisfies. That limit is the record's open reach (`RH.IwasawaHconv.zero_meets_all_but_reach`).

## The critical strip as the ergoregion, and the tower leaves it empty (`ErgoBand.lean`; Tom: "okay but what elese do we we have")

`ErgoBand.lean` (namespace `RH.ErgoBand`), built by `build.sh`. `ErgoBand.out`: no errors, and all 7 printed theorems are on
`[propext, Classical.choice, Quot.sound]`.

A point `s` read at `q` has the Hecke pair `q^{s−½} + q^{½−s}`, whose complex angle has imaginary part
`imAngle q (Re s) = (Re s − ½) log q`. Against the touch `touch (q + 1) = ½ log q`:
- `line_iff_real_angle`: `Re s = ½` exactly at the real angles.
- `strip_iff_inside_touch`: `0 < Re s < 1` exactly strictly inside the touch. The critical strip is the band between the real
  angles and the touch, the ergoregion.
- `edge_iff_touch`, `pole_at_touch`: `Re s ∈ {0, 1}` exactly at the touch, and the pole `s = 1` is there.

On the families:
- `eigen_mass_identity`: `(λ − (q + 1)) Σ m v = 0` for every eigenvector, from `ward` and `balance`.
- `page_spectrum_dichotomy`: under Ramanujan, every eigenvalue is `q + 1` (the touch) or has `|λ| ≤ 2√q` (a real angle).
- `tower_ergoregion_empty`: on every layer of a tower, no eigenvalue lies in the band.

So on the Iwasawa route, the two sides read at the touch:
- **`ζ`'s side.** The pole is at the touch (`pole_at_touch`). A zero, read at `q`, lies a priori anywhere in the band
  (`strip_iff_inside_touch`), and RH puts every zero at the real angles (`line_iff_real_angle`).
- **The tower's side.** The photon is at the touch on every layer (`TowerTouch.tower_photon_at_touch`). Everything else is at
  the real angles, at least `(√q − 1)²` below it (`tower_cusp_below_touch`). The band is empty on every layer
  (`tower_ergoregion_empty`), and the layers nest along the degeneracy maps (`pullback_massZero`).

The open input on that route is `reach` (`RH.IwasawaHconv`): one linear family, compatible with the degeneracy maps and
intertwining `T_q`, that realises `ζ`'s measures. In this reading it is the map that carries `ζ`'s zeros into a tower whose band
is empty. It is not proved here.

### What else the record has next to this (looked up in `dag/STATE.md` and the folders' NOTES, not composed here)

- **On the tower:**
  - `RH.IwasawaHconv` (`plans_2026-11-21/hconv/`): along a compatible family the normalised Gram forms increase and
    converge (`ngram_mono`, `ngram_converges`), an old form's stays flat (`ngram_pullback`), and
    `riemannHypothesis_of_iwasawa` gives RH from reach. `localized_moment_nonneg`: every Ramanujan page fills only measures on
    `[−2√q, 2√q]`.
  - Quick tests: `ζ`'s `T_q`-moment matrices are positive on every span tested and catch a fake off-line zero
    (`iwasawa_fill.py`), and the icosian pages fill the interval up the tower (`tower_fill.py`).
  - `RH.TowerDoors` (the tower door and `IcosianIwasawa`, mass growth `N𝔭ⁿ`).
  - `RH.IcosianTower` (the cyclotomic `ℤ₅`-tower over `ℚ(√5)`, Ramanujan at every layer, `IwasawaZero ⇒ μ = λ = ν = 0` per
    level).
  - `RH.TowerDilation` (`ζ`'s pair at the layer norm `2^{2·5ⁿ}` is the tower rung of its pair at 2; `rh_iff_tower_pairsWithin`,
    open, as strong as RH).
- **The outside input `VWin` is an Iwasawa count too.** `RH.IwasawaNode` (`plans_2026-11-21/iwasawa_node/`) states it as the
  Ш lengths of Tate twists over the 2-power cyclotomic pages, with an icosian version `VWinIcosian` through `√5`.
  `iwasawaCount_zero`: with the lengths abstract the count is free, so only the true lengths carry content. Their tree
  proves `VWin` from `Row0b` (`alpo_topshape/NOTES.md`).
- **The Kerr side:**
  - `RH.KerrFactor`, `RH.KerrDoubling`;
  - the slope layer's `inert_pair_kerr` and `kap_inert_pow` (`alpo_skeleton/Slope.lean`);
  - `RH.AlpoTopKerr` (the compiled construction into the `KerrPicture` and the touch step);
  - `RH.CrossThread` (two primes' threads, `photon_deficit`), `RH.ModeClock`, `RH.GeometricClock`.
