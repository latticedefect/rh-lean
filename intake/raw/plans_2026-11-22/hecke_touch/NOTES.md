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

## The E8 code at the touch (`E8Touch.lean`; Tom: "what about our code from e8")

`E8Touch.lean` (namespace `RH.E8Touch`), built by `build.sh`. `E8Touch.out`: no errors, and all 5 printed theorems are on
`[propext, Classical.choice, Quot.sound]`.

What the record has on `E₈` (looked up in both graphs and `dag/STATE.md`; not composed here unless named below):
- `RH.Thesis.PackingE8`, `RH.DLadder`: `Θ_{E₈} = E₄`, `r_{E₈}(2m) = 240 σ₃(m)`;
- `RH.Doubling.E4_sq_eq_E8`; `RH.LadderRing`: `Δ` from `Θ_{E₈}³ − E₆²`;
- the `E8Lines` doors: `RH.DimensionCollapse.rh_iff_e8Lines`, `RH.DLadder.e8_lines_of_rh`, `rh_strip_of_e8_lines`,
  `RH.WiringPass.riemannHypothesis_of_e8Lines_explicit`;
- the icosian ring as `E₈`: `GoldenIcosian.roots_e8norm`, `e8_twisted_trace`;
- `RH.HopfE8`, `RH.Connect.H4Fold`;
- `RH.TouchStep.e8_hecke_frequency`, `e8_shell_touch`, `e8_hecke_cubic`: `σ₃(p) = e^{3τ} 2 cosh(3τ)`, `τ = touch (p + 1)`.

New here:
- `sigma_three_prime`: `σ₃(p) = 1 + p³`.
- `e8_photon_at_touch`: `σ₃(p) = 2√(p³) cosh(touch (p³ + 1))`. `E₄`'s Hecke value at `p` is the photon of
  `HeckeTouch.photon_at_touch` at `q = p³`.
- `e8_touch_three`: `touch (p³ + 1) = 3 · touch (p + 1)`. The weight-4 photon sits three touches out.
- `e8_shell_photon`: `r_{E₈}(2p) = 240 · 2√(p³) cosh(touch (p³ + 1))`.
- `one_class_photon_only`: in a family with one class every eigenvalue is `q + 1`, the photon at the touch.

Reading (not in Lean):
- `Θ_{E₈} = E₄` has no cusp part, so all of `E₈`'s Hecke frequencies are at the touch and none at the real angles. The same
  holds in weight 8, where `E₄² = E₈`. The first cusp frequencies of the lattice theta series come at weight 12 (`Δ`, Leech;
  `RH.LeechLock`).
- On the icosian tower the base is the maximal icosian order. It has one class (mass `1/60`, `golden_icosian/`; the class
  number is not a field of `RH.TowerDoors.IcosianIwasawa`, so `one_class_photon_only` is not applied to the tower here). So the
  base page carries only the photon. The cusp frequencies, at the real angles below the touch, appear only up the tower (the
  page counts 1, 2, 14, 122, 1094 of `tower_fill.py`).
- The `E8Lines` doors say the zeros of `E₈`'s Epstein zeta, `240 ζ(s) ζ(s − 3)`, lie on `Re s = ½` and `Re s = 7/2`. Those are
  the two horizons `r₋ = ½` and `r₊ = (D − 1)/2` of the fold rung `D = 8` (`kerr_of_rh/FRAMING.md`). Each strip around a
  horizon is a copy of the band of `ErgoBand.strip_iff_inside_touch`. The doors are equivalent to RH; nothing here changes
  that.

## Every rung of the ladder: `D = 2, 4, 8, 16, 24, 32` (`RungsTouch.lean`; Tom: "what about 16 and 24 32 and lower on the holds")

`RungsTouch.lean` (namespace `RH.RungsTouch`), built by `build.sh`. `RungsTouch.out`: no errors, and all 13 printed theorems
are on `[propext, Classical.choice, Quot.sound]`.

Rung `D` carries a theta series of weight `D/2`, Eisenstein part plus cusp part, and a Kerr hole with `M = D/4`,
`a = √(D − 1)/2`, `r₊ = (D − 1)/2`, `r₋ = ½`.
- `sigma_prime`: `σ_k(p) = 1 + p^k`.
- `eisenstein_photon_at_touch`, `eisenstein_touches`: the Eisenstein value is the photon at the touch of the rung of `p^k`,
  and that touch is `k` touches of `p`.
- `rung_horizon_gap`: `r₊ − r₋ = D/2 − 1`.
- `photon_touches_eq_gap`: for `D = 2m + 2` the weight-`D/2` photon sits `m` touches out, and `m` is the rung's horizon gap.
- Instances: `rung_photon_4` (`ℤ⁴`, `D₄`: 1 touch, the families' photon), `rung_photon_8` (`E₈`: 3), `rung_photon_16`
  (`E₈²`, `D₁₆⁺`: 7), `rung_photon_24` (Leech: 11), `rung_photon_32` (15).
- `horizons_meet_two`, `touch_two`: at `D = 2` the horizons meet (`r₊ = r₋ = ½`) and the touch is `0`. This is the extremal
  hole, where the real angles and the touch coincide and there is no band.
- `cusp_gap_weight`: a cusp value with Deligne's bound `|a| ≤ 2√(p^k)` (a hypothesis) stays below the photon `σ_k(p)` by at
  least `(√(p^k) − 1)²`.

Which rungs have cusp frequencies (classical, not in Lean): the spaces of cusp forms of weights 4 and 8 are zero.
- **Rungs 8 and 16** are all photon (`Θ_{E₈} = E₄`, `Θ_{E₈²} = Θ_{D₁₆⁺} = E₈`).
- **Rung 24** has the cusp form `Δ`: `Θ_Λ = E₁₂ − (65520/691) Δ`.
- **Rung 32** has the cusp form `Δ E₄`: `dim S₁₆ = 1`.
- **Rungs 2 and 4** carry Eisenstein series with character at level 4 (`r₂`, `r₄`).

Quick test (`scratch/rungs_touch.py`, `.out`; scratch, not a receipt). `τ(p)` comes from `q Π(1 − qⁿ)²⁴`, and the weight-16
eigenform's `a_p` from `Δ E₄`, up to `p < 1000` (168 primes).
- Deligne's bound holds exactly in integers (`a_p² ≤ 4p^k`) at every prime, at both rungs.
- The closest approach to the edge is `|a_p|/(2p^{k/2}) = 0.9594` at `p = 103` (Leech) and `0.9520` at `p = 349` (rung 32). So the
  gap to the photon exceeds `(p^{k/2} − 1)²` by at least `0.0406` and `0.0480` times `2p^{k/2}`.
- At these weights the ratio `gap/(p^{k/2} − 1)²` is `1 + O(p^{−k/2})`, so it is not the informative number here (it was at
  weight 2, `touch_11a.py`).
- The Leech shells `r(2p) = (65520/691)(σ₁₁(p) − τ(p))`, the photon minus the cusp, are integers at every prime: `r(4) = 196560`,
  then 16773120, 4629381120, 187489935360, 27052945920000, 169931095326720 at `p = 3, 5, 7, 11, 13`.

Reading. Down the ladder, the number of touches between the cusp frequencies and the photon is the rung's horizon gap
`D/2 − 1`. At `D = 2` the gap closes, the touch is `0`, and there is nothing between the real angles and the photon. Rungs 8
and 16 have only the photon. From rung 24 on there are cusp frequencies at real angles, kept below the photon by Deligne's
bound, a theorem not in Lean. For weight 2 our record has it at every prime level on the eight FLT inputs.

## The primes assigned on the tower's levels (`scratch/assign_primes.py`; Tom: "can you asign primes to the levels now?")

Quick test (scratch, not a receipt). The data are from the LMFDB (`hmf_forms`, `hmf_hecke`, `hmf_fields` for `F = ℚ(√5)`, label
`2.2.5.1`), queried 2026-11-22 through the LMFDB MCP and copied into the script as returned. Tower page `n` is the icosian
level `(3)ⁿ`, norm `9ⁿ`.
- The compression prime is `(3)`, inert, norm 9. Every form has `a_(3) = 0` there (because `(3)²` divides the level), so
  its datum at `(3)` is its Atkin–Lehner sign.
- The probe primes are `(2)` (norm 4, inert), `(√5)` (5, ramified), and the split primes over 11, 19, 29, 31, 41. At each,
  a form's datum is its angle `θ = arccos(a/(2√N))`.

**Counts against our Brandt computation** (`hconv/scratch/tower_fill.out`):
- page 1, level `(3)`: no newforms, so 0;
- page 2, level `(9)`: one newform (`81.1-a`), so 1;
- page 3, level `(27)`: newforms of total dimension 11, plus two old copies of `81.1-a`, so 13.

These are the tower's 0, 1, 13: the icosian Brandt pages match the Hilbert modular forms (Jacquet–Langlands).

**The assignment** (`assign_primes.out`, angles in degrees):

| form (birth level) | AL at (3) | CM | (2) | (√5) | 11a | 11b | 19a | 19b | 29a | 29b | 31a | 31b | 41a |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| 81.1-a (81) | +1 | yes | 104.5 | 90.0 | 90.0 | 90.0 | 117.3 | 117.3 | 90.0 | 90.0 | 44.1 | 44.1 | 90.0 |
| 729.1-a (729) | −1 | no | 104.5 | 132.1 | 154.8 | 63.1 | 55.0 | 117.3 | 123.9 | 123.9 | 153.9 | 95.2 | 62.1 |
| 729.1-b (729) | −1 | yes | 180.0 | 90.0 | 90.0 | 90.0 | 143.4 | 143.4 | 90.0 | 90.0 | 111.1 | 111.1 | 90.0 |
| 729.1-c (729) | +1 | no | 104.5 | 47.9 | 116.9 | 25.2 | 117.3 | 55.0 | 56.1 | 56.1 | 95.2 | 153.9 | 76.5 |
| 729.1-d (729) | +1 | yes | 60.0 | 90.0 | 90.0 | 90.0 | 23.4 | 96.6 | 90.0 | 90.0 | 8.9 | 128.9 | 90.0 |
| 729.1-e (729) | +1 | no | 104.5 | 47.9 | 25.2 | 116.9 | 55.0 | 117.3 | 56.1 | 56.1 | 153.9 | 95.2 | 117.9 |
| 729.1-f (729) | +1 | yes | 60.0 | 90.0 | 90.0 | 90.0 | 96.6 | 23.4 | 90.0 | 90.0 | 128.9 | 8.9 | 90.0 |
| 729.1-g (729) | −1 | no | 104.5 | 132.1 | 63.1 | 154.8 | 117.3 | 55.0 | 123.9 | 123.9 | 95.2 | 153.9 | 103.5 |
| 729.1-h [1] (729) | +1 | no | 60.0 | 18.4 | 129.8 | 129.8 | 96.6 | 96.6 | 113.2 | 113.2 | 79.7 | 79.7 | 70.7 |
| 729.1-h [2] (729) | +1 | no | 60.0 | 161.6 | 50.2 | 50.2 | 96.6 | 96.6 | 66.8 | 66.8 | 79.7 | 79.7 | 109.3 |
| 729.1-i [1] (729) | +1 | yes | 15.5 | 90.0 | 90.0 | 90.0 | 122.7 | 122.7 | 90.0 | 90.0 | 164.1 | 164.1 | 90.0 |
| 729.1-i [2] (729) | +1 | yes | 135.5 | 90.0 | 90.0 | 90.0 | 2.7 | 2.7 | 90.0 | 90.0 | 75.9 | 75.9 | 90.0 |

Every `|a| ≤ 2√N`, so every angle is real: the matter is below the touch at every probe prime (`TowerTouch`). The photon at
each probe prime is at the touch `½ log N`: 0.6931 at `(2)`, 0.8047 at `(√5)`, 1.1989 at 11, 1.4722 at 19, 1.6836 at 29,
1.7170 at 31, 1.8568 at 41.

What the table shows (read off the data; not in Lean):
- **The compression prime assigns a sign.** `+1` for seven forms (81.1-a, 729.1-c, d, e, f, h, i), `−1` for three (729.1-a,
  b, g).
- **The CM forms sit at 90° at exactly the probe primes of norm ≡ 2 mod 3:** `(√5)`, 11, 29, 41. That is what CM by
  `ℚ(√−3)` gives (`a = 0` at the primes inert in `F(√−3)/F`), i.e. by the triangle lattice `ℤ[ω]` of the jitterbug's rung 2.
  The LMFDB columns read here give `CM = yes` but not the CM field.
- **The sheet swap pairs the forms.** The forms that are not base change come in pairs (729.1-c and e, d and f, a and g) that
  swap the two primes over each split prime. That swap is the conjugation `√5 ↦ −√5` of `F`, the sheet swap of `d_motion`.
  The base-change forms (81.1-a, 729.1-b, h, i) are symmetric under it.
- **The birth level is the conductor.** One form is born at page 2. At page 3 there are eleven new ones, and the page-2 form is
  carried up twice.

## The viewer page: light on the tower's lattice (`dag/viewer/tower.html`; Tom: "so build a physical picture of the lattice and how photons travel through it", "we have a viewer section")

`scripts/towerview.py` writes `dag/viewer/tower.html` (72 KB, no library) from `scratch/tower_graphs.json`. That file is written
by `scratch/tower_graphs.py` (`sage -python`, run from the repository root), which runs the record's icosian builder
(`plans_2026-11-21/hconv/scratch/tower_fill.py`, `classes_at_power`) for pages 1–4 (levels 3, 9, 27, 81: 1, 2, 14, 122 classes). For
each page it checks two things:
- every class has `q + 1 = 5` neighbours at `(2)`;
- the masses `1/|units|` balance the counts, `m_i B_ij = m_j B_ji`.

It also adds the spectra of pages 1–5 from the saved `tower_fill_spec_n.npy`.

What the page shows:
- each page's classes as a graph, with node area by mass and edges as the neighbours at `(2)`;
- a pulse of light, sent from a clicked class and stepped by `f ↦ T_q f/(q + 1)` in the browser. Its photon part (the
  mass-weighted level) and its matter part (`‖f − photon‖` in the mass norm) are shown against the bound
  `0.8ᵗ = (1/cosh touch)ᵗ` of `TowerTouch.tower_contraction`;
- each page's Hecke values, with the matter in `[−4, 4]`, the photon at 5, and the band between them (`ErgoBand.tower_ergoregion_empty`);
- the tower table.

Checked in the browser pane (built-in browser, `javascript_tool`; no console errors):
- page 2: the matter part decays by exactly 0.2 per step (its matter value is `−1`, and `1/5 = 0.2`), and the run stops at
  floating-point precision after 18 steps;
- pages 3 and 4: over every pulse tried (14 and 40 starting classes, 60 steps each) no step ratio exceeds 0.8. The pulses from
  class 7 on page 3 and class 22 on page 4 settle at 0.79985, so the bound is reached by pulses that touch the edge modes
  `|λ| = 4`;
- page 1: a single class, so a pulse is all photon.

A first check without the precision floor read ratios of 1.41 on page 2. Those were floating-point noise after the matter part
had fallen below `1e−16` of the photon level, not a property of the lattice. The page now stops there.

The other viewer pages' "Pages" menus do not list `tower.html` yet; regenerating them is the once-on-request step of CLAUDE.md.

Added 2026-11-22 (Tom: "is this the deep RH hypothesis", "also can you write that down"), in `RungsTouch.lean`:
`clock_radius`, `‖p^{−(½ + it)}‖ = e^{−touch (p + 1)}` (std; `RungsTouch.out` now prints 14 theorems, all std). On the critical
line each prime's clock in the deep RH reading (`RH.ClockSum`) sits one touch inside the unit circle. Written up with the rest in
`paper/touch_2026-11-22.md` §10–§14.

### The light section rebuilt (Tom: "the viewwe pag you made is pretty bad in terms of vissulizaing how light travels on the lattice", "yeah and the flow")

The force-laid-out graph with recoloured nodes is replaced by:
- **Rings around the source.** The classes are laid out by graph distance from the clicked source, with area-preserving ring
  radii (each ring's annulus area is proportional to its number of classes), so light visibly moves outward.
- **The flow.** Each step, every class's light flies along its edges as packets sized by `p_i B_ij/(q + 1)`. Loops circle back
  to the class, and light also flows back toward the source.
- **Brightness.** Each class shows its light against the even glow (the photon level): dark, then amber at even, then pale when
  above even.
- **A light-cone map.** Rings by steps, each cell the ring's average light against the even glow.
- **A photon/matter panel.** Classes lit, the conserved total, the matter left, each step's factor against 0.8, and the decay
  chart.
- **The clock.** The animation runs on a timer, so views that throttle animation frames still advance.

Checked in the browser pane, page 4 (122 classes), source class 1:
- the rings hold 1, 4, 15, 41, 55, 6 classes;
- light first reaches ring `r` at step `r`;
- the total light stays `1.000000000000`;
- the largest step factor is 0.738;
- after 12 steps every class is lit and the matter is `8.5e−3` of its start;
- no console errors.

## Temperature and the ergosphere (`ErgoTemp.lean`; Tom: "what about temperatures and the ergospheres")

`ErgoTemp.lean` (namespace `RH.ErgoTemp`), built by `build.sh`. `ErgoTemp.out`: no errors, and all 7 printed theorems are on
`[propext, Classical.choice, Quot.sound]`.

What the record had:
- **The ergosurfaces.** `M ± √(M² − a² cos²θ)` (`RH.KerrComplexTime.ergo_mirror`), meeting at the imaginary angle
  `½ log(r₊/r₋)` (`ergo_touch`).
- **Surface gravities.** `kp` (`κ₊`) and `km`, whose Hawking temperatures are `κ/2π`.
- **The horizon-window temperature.** `RH.HorizonWindow.rungTemp D = 2^{D/4} + 2^{1−D/4}`, with `rh_iff_window_rungs` (RH iff
  every rung with `2√2 < rungTemp D < 3` is definite).

New here, on the prime's hole (`M = (p + 1)/4`, `a = √p/2`), with a Hecke value read as `λ = 2√p c`:
- `ergo_sq_eq`: `M² − a² c² = ((p + 1)² − λ²)/16`.
- `ergo_outside_iff_ramanujan`: the ergosurface at `c` is at or outside the outer horizon (`M² − a² c² ≥ M² − a²`) exactly when
  `λ² ≤ 4p`. So Ramanujan is the matter frequency sitting in the ergoregion.
- `ergo_photon`: at the photon `λ = p + 1`, `M² − a² c² = 0`. The two ergosurfaces meet: the touch.
- `surface_gravity_prime`: `κ₊ = (p − 1)/(p (p + 1)) = tanh(touch (p + 1))/p`. The hole's Hawking temperature
  `tanh(touch)/(2πp)` is set by the touch.
- `surface_gravity_extremal`: when the horizons meet, `κ₊ = 0`. The extremal hole (rung 2, touch 0) is cold.
- `rungTemp_eq`: `rungTemp D = 2√2 cosh(imAngle 2 (D/4))`. The window temperature is the Hecke value at `2` of the point
  `Re s = D/4`.
- `rungTemp_in_window_iff`: for `D > 0`, `2√2 < rungTemp D < 3` exactly when `D ≠ 2` and `D < 4`. The record's horizon window
  is the band between the real angles (`2√2`, the Ramanujan edge at 2) and the touch (`3`, the photon at 2), crossed as the rung
  goes from 2 to 4, i.e. as `Re s = D/4` goes from `½` to `1`.

Reading (not in Lean):
- The ergoregion at the prime is where matter lives (real angles, ergosurface outside the horizon).
- The photon is where the two ergosurfaces close up (the touch).
- The hole's temperature `tanh(touch)/(2πp)` rises from 0 at the extremal rung toward `1/(2πp)` as the touch grows.
- The record's "temperature window" for the rungs is the same band, read at the prime 2.

## The Fricke involution on the pages (`scratch/fricke_tower.py`, `.out`, `.json`; quick test, not a receipt; Tom: "so isn't this driven by the frieke involution", "how are the blackholes and the ergospheres moving and rotation and fliping that as light moves through it")

Model:
- The classes of page `n` are `I^× \ P¹(Z[φ]/3ⁿ)` (`I` has class number 1), through the splitting `I/3ⁿ = M₂(Z[φ]/3ⁿ)`.
- The step at the probe prime (2) sums over the 5 left classes of norm-2 icosians.
- Fricke `W` (Atkin–Lehner at `3ⁿ`) sends `[Im γ]` to `[Ker γ]`, for `γ` a primitive icosian of reduced norm `3ⁿ`. This is
  the path reversed: `γ ↦ γ̄`, and `Im γ̄ = Ker γ` mod `3ⁿ`.

Checks, on pages 1–4:
- the cusp spectrum of this `B` equals the stored tower spectrum;
- `W` is well defined (4880 samples on page 4), `W² = 1`, `WB = BW` exactly, and `W` preserves the unit orders;
- a pulse at a class and the same pulse at its mirror stay mirror images for 12 steps.

| page | level | classes | fixed by `W` | Fricke `+1`: modes (photon + matter), `λ < 0` | Fricke `−1`: modes (all matter), `λ < 0` |
|---|---|---|---|---|---|
| 1 | 3 | 1 | 1 | 1 (photon), 0 | 0, 0 |
| 2 | 9 | 2 | 2 | 2 (photon + 1), 1 | 0, 0 |
| 3 | 27 | 14 | 6 | 10 (photon + 9), 4 | 4, 4 (`λ = −4, −1, −1, −1`) |
| 4 | 81 | 122 | 18 | 70 (photon + 69), 34 | 52, 29 |

What this says:
- What moves the light is the step at (2). `W` commutes with it, so `W` moves nothing. Each mode's Fricke sign is kept for
  all time, and even and odd light never mix.
- The photon is Fricke even on every page.
- A mode's colour flip on the ergosphere (`λ < 0`, a latitude below the equator) happens in both sectors, so it is not the
  Fricke sign.

Where the rotation is, in Lean:
- On directed edges (light that never steps straight back), the record has the Hashimoto edge matrix (`RH.IharaKM.W`, edge
  reversal `J` with `J² = 1`, `RH.IharaKM.J_mul_J`).
- A vertex mode `λ` becomes the two roots of `x² − λx + q`. Under Ramanujan they lie on the circle
  (`RH.EsTower.ihara_root_on_circle`, `‖u‖² = 1/q` for the Ihara factor `q u² − λu + 1`, `u = 1/x`).
- Matter: `x = 2e^{±iθ}`, `θ = arccos(λ/4)`. That is a turn of `±θ` per step at radius `2`, one root each way round.
- The photon: `x = 4` and `1`.

Reading (not in Lean):
- On the `q = 4` hole (`r₊ = 2`, `r₋ = ½`), the photon's `4` and `1` are `2r₊` and `2r₋`.
- The simple step's flip is the edge turn seen through `λ = x + q/x`: past a quarter turn the two roots add to a negative number.
- Fricke implements the reflection `s ↔ 1 − s`. In the record's weight-2 normalisation this is `s ↔ 2 − s`
  (`RH.Bootstrap.TemperatureLink.completed_swap_via_temperature`, from the theta inversion `y ↦ 1/y`, `stripLevel_fricke_dual`).
- Read at the prime, that reflection is `x ↔ q/x`. On the photon it is `4 ↔ 1`, i.e. `r₊ ↔ r₋`: the map `r ↦ a²/r` sends
  `Δ(r)` to `(a²/r²)Δ(r)` and swaps the horizons, but maps the ergosurfaces to themselves only at the poles. On matter it is
  `θ ↦ −θ`: the same latitude circle, travelled the other way.

## Fricke against the step at the level prime (3) (`scratch/fricke_level.py`, `.out`, `.json`; quick test, not a receipt; Tom: "right it acts a mirror but isn't that the ergosphere motion and flipping and transfering the energy")

Same model and checks as the section above, plus `U₃`: the path of length `n` at 3 shifted one edge along. It drops the
first edge and adds one of the 9 non-backtracking edges at the end: `[γ = π₁γ″] ↦ Σ_{π : γπ primitive} [γ″π]`.

Checks, on pages 1–4:
- `U₃` is well defined, its rows sum to 9, and `U₃B = BU₃`;
- `WU₃W = U₃*`, the mass adjoint, exactly: Fricke reverses the step at 3;
- `U₃` is normal on pages 1–2 and not normal on pages 3–4.

On each eigenspace of the step at (2), i.e. each latitude circle:
- The photon has `U₃ = 9` and `W = +1`.
- Every matter mode has `U₃`-eigenvalue 0: matter is ramified at 3.
- `U₃` is a one-way shift (a Jordan block) along the copies that a form born on an earlier page has on this page.
  - On page 4, `λ = −1` (dimension 21) has `rank U₃, U₃², U₃³ = 6, 1, 0`: one block of size 3 (the page-2 form's three
    copies) and four of size 2 (page-3 forms).
  - Also on page 4, `λ = −4, −2.854, 3.854` each have one block of size 2, and `λ = 2` has four.
  - Matter that is new on page 4 has `U₃ = 0`.
- Any light is exactly even (photon only) after `n − 1` steps at 3, in either direction: 0, 1, 2, 3 steps on pages 1–4.
  After the same number of steps at (2) it is still `0.13, 0.25, 0.16` from even on pages 2–4.

What this says:
- At (2), the flow on the page, `W` commutes with the step: a conserved mirror.
- At 3, the direction the pages are built in, `W` turns the step around. Light in a circle is passed from copy to copy of
  the same form and out, in `n − 1` steps. Under `W` the passing runs the other way (`U₃ ↔ U₃*`).
- The transfer is between copies of one circle, never between circles (`U₃B = BU₃`).
- Nothing is amplified: `U₃/9` and `U₃*/9` both keep the total light.

Reading (not in Lean):
- On the 3-hole (`q = 9`, `r₊ = 9/2`) the photon's `9` is `2r₊`. The inner-horizon value `1` has no mode on the quaternion side.
- Matter at 3 has no pair `α, β`, so it has no ergosphere there: at 3 it is only passed along and absorbed.

The copies as strands (same script, with the export for the viewer):
- On each eigenspace of the step at (2), the layers `ker U₃ʲ ⊖ ker U₃ʲ⁻¹` are the strands.
- `U₃` maps each strand only into the one below: the largest term off that pattern is `9e−15` on page 4.
- In the browser, `U₃/9` carries a strand's light onto the strand below intact (to `2e−15`).
- `W` turns each chain over: it swaps the two strands of every 2-chain exactly, and on `λ = −1`, page 4, its pattern between
  the 3 strands is anti-triangular.
- The panel "The level prime (3)" in `dag/viewer/tower.html` draws this: the copies stacked outward on the ergosphere at (2),
  a strand-by-circle ladder, steps `↓3`, `↑3` (Fricke), `W`, `(2)`, the Fricke-even/odd split, and `W·↓3·W` against `↑3` on
  the current light.

## Our codes against light, and the speed of light in golden rungs (`scratch/codes_light.py`, `.out`; quick test, not a receipt; Tom: "okay what about our codes vs. light and the speed of light in a phi base")

Looked up first:
- The record has the codes: `RH.TwoSheets` (Golay as the extended QR code mod 23, `golay_enumerator`, `golayShell_two`: the sheet
  pair has 196560 norm-4 vectors), `RH.CyclicCode`, `RH.Connect.E8Fold.rootCodes_*`, and `codes.html` and `levels.html`.
- It has the light cone: `RH.LightCone.lam_real_eq_cosh`, where the energy `p^σ + p^{1−σ}` is `2√p cosh` of the rapidity.
  `rest_frame` says the energy is at least `2√p`, with equality exactly at `σ = ½`.
- It has the golden rungs: `RH.GoldenRungs.rapidity_quantised` and `unit_rungs`, where every unit of `ℤ[φ]` has
  `log|σ v| = k log φ`. `pair_eq_sqrt_mul_exp_boost` writes `x^β, x^{1−β}` as `√x (e^{boost}, e^{−boost})`, and
  `riemannHypothesis_iff_quantised_boost_at` works at scales in `(1, φ²]`.
- Duursma's zeta function of a code was found nowhere in the record.

A. Duursma's zeta function `Z(T) = P(T)/((1 − T)(1 − 2T))` for each doubly-even self-dual code:
- The denominator is the photon pair `(α, β) = (2, 1)` at `q = 2`, i.e. the hole with `r₊ = 1`, `r₋ = ½` and photon at 3.
- The roots `T = 1/α` of `P` are the code's matter, with `λ = α + 2/α`.
- `P` comes from the weight enumerator by Duursma's MDS decomposition, exactly; the leftover weights check out on every code.

| code | n, d | `P` | roots on `\|T\| = 1/√2` | matter `λ` in the band `(2√2, 3)` |
|---|---|---|---|---|
| Hamming `e₈` | 8, 4 | `(1 + 2T + 2T²)/5` | all | none (`λ = −2`) |
| `e₈ ⊕ e₈`, `d₁₆⁺` | 16, 4 | the same `P` (same enumerator), degree 10 | all | none (`λ = ±0.732, −2, ±2.732`) |
| Golay (QR 23) | 24, 8 | degree 10 | all | none |
| `e₈³` | 24, 4 | degree 18 | 16 of 18; a real pair at `0.7336/√2`, `1.3632/√2` | **`λ = 2.965`** |
| RM(2, 5) | 32, 8 | degree 18 | all | none |
| QR 47 | 48, 12 | degree 26 | all (to `1e−11`) | none |

So the codes that are best for their length keep all their matter at the real angles: their band at `q = 2` is empty. The
code made of three Hamming codes puts one mode in the band, between the edge `2√2` and the photon 3, where a counterexample
to RH would sit.

B. Construction A, `(C + 2ℤⁿ)/√2`:
- The theta series is `E_{n/2}`, the light, the same for every code of that length, plus a cusp form, the matter.
- At lengths 8 and 16, `θ − E` is 0 to `q⁶`: pure light (Hamming, `e₈ ⊕ e₈`, `d₁₆⁺`).
- At length 24, `θ − E₁₂ = cΔ` to `q⁶`, with `c` = (number of roots) − 65520/691:
  - Golay (48 roots): `c = −32352/691`;
  - `e₈³` (720 roots): `c = 432000/691`;
  - the Leech lattice, with no roots, would have `c = −65520/691`.

C. Golden rungs:
- A frame boosted by `k` rungs of rapidity `log φ` moves at `tanh(k log φ)` against the rest frame, which is `L_k/(√5 F_k)` for
  odd `k` and `√5 F_k/L_k` for even `k`:
  `1/√5, √5/3, 2/√5, 3√5/7, …`. These agree to `1e−12`, and `1 − v` falls by about `φ⁻²` per rung.
- No frame reaches `1`, and in every frame light still moves at exactly `1` (Tom: "the speed of light is constant"; in Lean
  below, `CodesLight.light_constant_in_rungs`).
- The photon's rapidity, the touch `½ log q`, in rungs. The last column is not a speed: it is `p κ₊`, the hole's surface gravity
  times `p` (`CodesLight.tanh_touch_eq_surface_gravity`, from `ErgoTemp.surface_gravity_prime`). An earlier version of this
  table called it the photon's velocity, which was wrong: light's speed is the same everywhere.

| `q` | rungs | `tanh(touch) = (q − 1)/(q + 1) = p κ₊` |
|---|---|---|
| 2 (codes) | 0.7202 | `1/3` |
| 4 (the tower's probe) | 1.4404 | `3/5` |
| 5 | 1.6723 | `2/3` |
| 9 (the level prime) | 2.2830 | `4/5` |
| scale `φ²` | exactly 1 | `1/√5` |

- No rational `q ≥ 2` is a whole number of rungs, since `q = φ^{2k}` is irrational.
- Reading (not in Lean): at the scale `φ²`, light (`σ = 1`) is one rung, matter (`σ = ½`, `rest_frame`) is zero rungs, and the
  band holds the fractions in between.

## In Lean: the codes' photon and matter, and the speed of light (`CodesLight.lean`; Tom: "yes in lean but the speed of light is constant")

`CodesLight.lean` (namespace `RH.CodesLight`) is elaborated by `build_codes.sh`, about 30 s. That script also compiles
`ErgoTemp.lean` to an olean in `.lake/hecke_touch_scratch/`.
- It imports `ErgoTemp` (so `ErgoBand` and `HeckeTouch`), `Theorems.Thm_RH_EsTower_ihara_root_on_circle` and
  `Vendor.Whole.Nov18.TwoSheets`.
- `CodesLight.out`: no errors, no `sorry`, 17 printed theorems.
  - The four weight-count checks are on `[propext]` (`decide +kernel`).
  - The rest are on `[propext, Classical.choice, Quot.sound]`.

The codes:
- The codes are built from their words: Hamming `[8, 4, 4]` from four masks, `e₈ ⊕ e₈` and `e₈³` side by side, and Golay as
  `RH.TwoSheets.golayWords`.
- `DuursmaRep` says `D · A_w = Σᵢ cᵢ · mds n (d + i) w` at every weight, where `A_w` is counted from the words and
  `mds` is the formal MDS count.
- `hamming_duursma`, `e8e8_duursma`, `golay_duursma`, `e8cube_duursma` check it for the four codes.

The photon:
- `code_photon`: `2 + 1 = 2√2 cosh(touch 3)`. At `T = 2^{−σ}` the photon factor `(1 − T)(1 − 2T)` vanishes exactly when
  `|imAngle 2 σ| = touch 3`, on the strip's edges (`ErgoBand.edge_iff_touch`).

The matter:
- `CodeRH P` says every zero `2^{−s}` of `P` has `Re s = ½`.
- `circle_iff_line`: `|2^{−s}|² = ½` iff `imAngle 2 (Re s) = 0` (`ErgoBand.line_iff_real_angle`).
- `on_circle_of_factor`: a root of `2u² − λu + 1` with `λ² ≤ 8` lies on the circle (`RH.EsTower.ihara_root_on_circle` at `ℓ = 2`).
- `hamming_codeRH`: the factor `2u² + 2u + 1`.
- `e8e8_codeRH`: up to `65`, the polynomial is five such factors, at `λ = −2, 1 ± √3, −1 ± √3`.
- `golay_codeRH`: up to `12597` the polynomial is `u⁵ R(1/u + 2u)`, with `R = 13X⁵ + 78X⁴ + 130X³ − 118X − 36`.
  - `golay_five_roots` gives five sign changes of `R` inside `(−14/5, 1)`.
  - `root_mem_of_card`: a complex root of a real polynomial with as many distinct real roots as its degree is one of them. So
    every root of `R` is real with `λ² < 8`.
- `e8cube_mode_in_band`: some `½ < σ₀ < 1` has `2^{−σ₀}` a zero of `e₈³`'s polynomial. Its Hecke value `2^{σ₀} + 2^{1−σ₀}`
  lies strictly between `2√2` and 3. `(σ₀ − ½) log 2` is strictly inside the touch (`ErgoBand.strip_iff_inside_touch`) and not
  zero. It comes from `R₉`'s sign change on `(29/10, 3)` and the identity `Σ cᵢ uⁱ = u⁹ R₉(1/u + 2u)`.
- `not_e8cube_codeRH`.

The speed of light:
- `light_one_step`: on any `HalfStepFamily`, light from `i` is at `j` after `t + 1` steps iff it is at some `k` after `t` steps
  and `j` is a half-step of `k`. The rule has no `q` in it: one half-step per step on every page and at every probe prime.
- `rungVel_one`: `tanh(log φ) = 1/√5`.
- `rungVel_lt_one`: no golden frame reaches 1.
- `light_constant_in_rungs`: `v ⊕ 1 = 1` for every number of rungs.
- `boost_keeps_cone`: `(φᵏ u)(φ⁻ᵏ v) = u v`.
- `photon_one_rung_at_golden_scale`.
- `tanh_touch_eq_surface_gravity`: `tanh(touch (p + 1)) = p κ₊`.

None of these is on a route: the codes have their own zeta functions, not `ζ`, and nothing here applies a door. They are the
touch picture's statements for codes and for the speed of light.

## Deep RH on the tower's pages, and whether it carries up the tower (`scratch/drh_pages.py`, `.out`; quick test, not a receipt; Tom: "can't we use the E8 and our structural and mechanistic understanding to do it")

Looked up first:
- `drh_challenge/NOTES.md`: `RH.DRHDoors`, `RH.ClockSum`. The open input is the first-order clock sum `Σ_p χ(p) p^{−it}/√p` at
  one height. By Conrad this is `ψ = o(√x log x)`, beyond GRH's `O(√x log² x)`.
- `geometric_clock/NOTES.md`: `RH.GeometricClock.level_deepRH` and `RH.DeepEveryLevel.deepRH_every_level`. Deep RH holds for
  every finite family of eigenvalues under `λ² ≤ 4ℓ`, at every prime level. `no_single_frobenius` says it stops for `ζ`.
- `compute/receipts/2026-10-30_deep_bridge/`: `L(η)`'s products to `10⁸`, with error about `(log x)^{−0.73}`.
- `E₈` adds nothing here: `Θ_{E₈} = E₄` is photon only (`E8Touch`), the base page has no clocks, and `E₄`'s L-function is
  `ζ(s)ζ(s − 3)`.

The test:
- On pages 2–5 (q = 4), the clock sum at `u = e^{−iφ}/2` is compared with its limit `−Σ_j log(1 − w_j)`, at three probe angles.
- Each page converges, at about `1/N` once `N` passes the page size, as `level_deepRH` says.
- At fixed `N = 10⁵` the error is about `2h/N` on pages 4 and 5 (`N · error / h = 1.5`–`2.2`).
- Across pages 3–5 it grows like `h^0.64`, `h^0.93`, `h^0.77`. `h^0.5` would be clocks cancelling and `h^1` clocks adding.

So on the tower the many clocks mostly add, and the length needed for convergence grows with the number of clocks. Deep RH on
each page does not pass to the limit by itself. What `ζ` would need is cancellation among infinitely many clocks, the
first-order sum above.

Alpöge's tree (`.lake/alpo/x/lean/src`) has no `axiom` declaration in any file, so there are no cited axioms to adopt. Using his
proof here means building it, or carrying its two top inputs (`VWin`, `HypsAlt`) as hypotheses, which the compiled `TopShape`
door already does. Either way it gives RH and GRH, which are one `log x` short of deep RH.

## Crushing the clocks (`scratch/drh_crush.py`, `.out`; quick test, not a receipt; Tom: "I think if you crush the dimensions down the error should fall")

Same clock sums on pages 2–5 at `φ = 1`, with every step crushed by `κ`: `u = κ e^{−iφ}/2`, inside the critical circle.

| crush per step | `Re s` at the probe | first `N` with error `< 10⁻³`, pages 2, 3, 4, 5 (`h = 1, 12, 119, 1088`) | error at `N = 100` |
|---|---|---|---|
| none (`κ = 1`, deep RH) | 0.5 | 761, 78499, none by `10⁵`, 24942 (a transient dip; `1.7·10⁻²` at `10⁵`) | `0.016` to `1.6` |
| half a golden rung (`φ^{−½}`) | 0.6736 | 17, 26, 33, 32 | `≤ 5·10⁻¹¹` |
| one golden rung (`φ^{−1}`) | 0.8471 | 10, 15, 15, 16 | `≤ 7·10⁻¹⁴` |

- On the line the error per clock, `error/h`, is about `2/N` on every page (`1.6`–`7.9 · 10⁻⁵` at `N = 10⁵`).
- With any crush the error falls geometrically, and the length needed hardly depends on the number of clocks. It grows like
  `log h`: `log h / log φ = 5.2, 9.9, 14.5`.

So Tom's guess holds: crushed, the dimension stops mattering and the error falls fast. But a fixed crush is a step off the line,
to `Re s > ½`. There the same convergence for `ζ` is `RH.DRHDoors.DeepRHZeta`, which is equivalent to RH (von Koch), and for `χ`
it is GRH. Deep RH is what is left as the crush goes to zero. Under RH, Selberg's formula already handles crushes down to
about `1/log x`, with terms from the zeros near the height. Deep RH asks those terms to vanish in the limit.

## Shrinking the crush to zero (`scratch/drh_vanish.py`, `.out`; quick test, not a receipt; Tom: "Yes, test it")

Pages 2–5, probe angle 1. A crush `ε` (nats per step, `Re s − ½ = ε/log 4`) has two errors against the line's limit `L`: the
truncation, which falls fast once `ε ≫ log h / N`, and the bias `B(ε) = L(ε) − L`, how far the crush moves the limit itself.

The bias:
- `|B|` grows with the number of clocks: like `h^0.56, h^0.49, h^0.25, h^0.54, h^0.77` at `ε = 10⁻⁴, 10⁻³, 10⁻², 0.1, 1`.
- Subtract `h` times the Kesten–McKay (Plancherel) average, which needs only `h`. Then for `ε = 0.1` and `1` it is flat in the
  page (`h^0.01`, `h^0.04`, about 5 to 15), but for `ε ≤ 0.01` it still grows (`h^0.39` to `h^0.68`). The clocks within `ε` of
  the probe decide it.

Vanishing schedules, total error at `N = 10⁵` on page 4 (page 5 in brackets):

| schedule | error |
|---|---|
| none (the line) | `2.4·10⁻³` (`1.7·10⁻²`) |
| `ε = 2 log N / N` | `7.6·10⁻²` (`0.25`) |
| `ε = 1/√N` | `1.0` (`0.81`) |
| `ε = 1/log N` | `17` (`53`) |

Every schedule that crushes from the first step is worse than the line: the bias costs more than the faster truncation saves.
A compression has to leave the limit alone. That is the next test.

## The compression riding the light front (`scratch/drh_wave.py`, `.out`; quick test, not a receipt; Tom: "gravity waves move a the speed of light")

The sum is tapered only at the front, with weight `ψ(n/N)`. This keeps the line's own limit, since each weight tends to 1.

The tower (pages 2–5, probe angle 1), error against the line's limit:

| taper | page 4 (`h = 119`) at `N = 10³, 10⁴, 10⁵` | page 5 (`h = 1088`) at `N = 10³, 10⁴, 10⁵` |
|---|---|---|
| sharp (the partial sum) | `0.31`, `2.8·10⁻²`, `2.4·10⁻³` | `1.15`, `0.17`, `1.7·10⁻²` |
| `(1 − u)^k`, `k = 1, 2, 4` | no better: it bends every weight, a bias of order `1/N` | no better |
| front, `ψ = 1` to `u = ½`, then a smooth fall | `6·10⁻³`, `5·10⁻¹⁰`, `2·10⁻¹⁴` | `1.2`, `1.2·10⁻²`, `2·10⁻⁸` |
| front from `u = 0.8` | `7·10⁻²`, `8·10⁻⁷`, `2·10⁻¹⁴` | `0.91`, `0.12`, `6·10⁻⁶` |

- With the compression only at the front, the error falls faster than any power once `N` passes about `10h`, still on the line.
- The waiting time still grows with `h`: about the inverse spacing of the clocks.
- The sharp front's error is ringing: each clock leaves about `1/(N |1 − w|)`, and these add.

`L(s, χ₋₄)` on the line, `t = 10, 25, 50`, up to `x = 10⁸`:
- The error of `exp(sum)/L − 1` stays around `0.05` to `0.27` for every taper. The front taper is a little better at `t = 25`
  (`0.048` against `0.066` sharp) and no better at 10 and 50.
- `log x = 18.4` at `10⁸`, about the tower's `N = 18`, so this is far from the waiting time.
- `t = 10` is `0.24` from a zero (10.24); `t = 25` is `0.73` from one (25.73).

Reading (not in Lean):
- Deep RH splits in two. The smoothed part is the Euler product with the front tapered.
- Under GRH the explicit formula's zero sum for it has weights decaying like the taper's transform at `(γ − t) log x`. With the
  zeros counted (`≈ T log T`) that sum tends to 0 at every height that is not a zero. So the smoothed part should follow from
  GRH, which the outside proof now gives (the record's `EveryCharacter`).
- What is left is the sharp front's ringing, `Σ_γ x^{i(γ−t)}/((γ − t) log x)`. Deep RH is that this ringing tends to 0, which is
  Conrad's `ψ = o(√x log x)`.
- In the picture: deep RH says the sharp light front does not ring.

## In Lean: the compression riding the light front (`FrontWave.lean`; Tom: "Yes, start in Lean", with "light is 8-16-24-16-8 it sort of feel")

`FrontWave.lean` (namespace `RH.FrontWave`) is built by `build_front.sh`, about 30 s.
- The script compiles the record's `geometric_clock/GeometricClock.lean` to an olean in `.lake/geometric_clock_scratch/`, then
  elaborates this file against it.
- `FrontWave.out`: no errors, no `sorry`, and all 9 printed theorems are on `[propext, Classical.choice, Quot.sound]`.
- The skeleton, the by-parts lemmas, `vp_tendsto` and the page and level statements were written here. An Opus agent filled
  `vp_eq_average_sharp` and `dm_second_diff_le`. It added the real cast `dmr`, its four piece formulas, and the two sign lemmas
  `dmr_d2_nonneg` and `dmr_d2_nonpos`; no existing line was changed.

Summing by parts:
- `sum_by_parts`, `sum_by_parts_twice`: if `d` vanishes at both ends, `(1 − w)² Σ d n wⁿ = w Σ Δ²d n · w^{n+1}`.
- `norm_sum_le_twice`: on `|w| = 1`, `w ≠ 1`, `|Σ d n wⁿ| ≤ Σ |Δ²d n| / |1 − w|²`.

The smoothed front:
- `vp m w`: the de la Vallée Poussin sum, with weight 1 up to `m` falling linearly to 0 at `2m`.
- `vp_eq_average_sharp`: `vp m = (1/m) Σ_{m ≤ M < 2m} sharp M`. It is the sharp front cycled over a range of positions and
  averaged, the "up and back" of Tom's 8-16-24-16-8.
- `dm_second_diff_le`: the doubling weights' second differences sum to at most `3/m²` (exactly
  `2(1/(m(m+1)) + 1/m − 2/(2m+1))`). They are negative on `[m, 2m)` and nonnegative elsewhere, and both telescoped sums are
  explicit.
- `vp_doubling`: `|vp (2m) w − vp m w| ≤ 3/(m² |1 − w|²)`.
- `vp_tendsto`: along `2ᵏ m` the smoothed sums converge, with `|vp (2ᵏ m) w − L| ≤ 4/((2ᵏ m)² |1 − w|²)`.

A family of clocks:
- `page_front_wave`: for a finite family of clocks on the circle, the step is at most `3/m² Σ_j 1/|1 − w_j|²`.
- `level_front_wave`: the same in `RH.GeometricClock.level_deepRH`'s setting (`λ² ≤ 4ℓ`, `u` on the critical circle, not a zero).
  Both Satake clocks are on the unit circle (`ramanujan_on_circle`), so the level's clock sum, smoothed at the front, converges
  at rate `1/m²`.

What is not here:
- The sharp sum's own rate. Summed by parts once, it keeps a boundary term of size `1/M` at the front, the ringing.
- Anything about `ζ`. The smoothed deep RH for `ζ` and `L(s, χ)` (the reading in the wave section above, from GRH) needs the
  explicit formula. It is not in Mathlib, but it is in the outside tree and compiled here. An earlier version of this line said
  it was missing without searching; see the next section, where it is pulled in.

Not on a route.

## The explicit formula, pulled from the outside tree (`ExplicitPull.lean`; Tom: "uggh you didn't serach or can you pull from our repo alopogee")

Searched:
- Our graphs have strip-level explicit formulas (`RH.CMStrip.StripLevel.level_explicit_formula*`,
  `RH.HeatRamanujan.explicitFormula_windows`, `RH.WCK.*_of_explicitFormulaChi`).
- The outside tree (`.lake/alpo/x/lean/src`, 113 files mentioning an explicit formula) has, for every primitive Dirichlet
  character:
  - `GlobalTheory.ExplicitFormula.truncated_explicit_formula` and `GlobalTheory.ExplicitFormulaClosed.explicit_formula_closed`:
    `‖ψ₀(χ, u) + Σ_{|γ| ≤ T} u^ρ/ρ‖ ≤ C (u log²(quT)/T + log(qu) + Σ_{|γ| ≤ 1} 1/|ρ|)`, with `ψ₀(χ, u) = Σ_{n ≤ u} Λ(n)χ(n)`
    minus `u` for the principal character;
  - `GlobalTheory.ExplicitFormulaRight.explicit_formula_right` and `recip_bound`
    (`Σ_{|γ| ≤ T} 1/|ρ| ≤ C q² log²(3q) + C log²(qT)`);
  - `TruncatedPerronPsi`, `PerronChi`, and `PNTSharp.differenced_explicit_formula`.
- All four modules are already compiled in `.lake/alpo_topshape_scratch/`, the `TopShape` build. They import directly.

`ExplicitPull.lean` (namespace `RH.ExplicitPull`) is elaborated by `build_pull.sh`, about 6 s. `ExplicitPull.out`: no errors,
no `sorry`, three printed theorems on `[propext, Classical.choice, Quot.sound]`. So the outside explicit formula is `sorry`-free.
- `GRHChi χ`: every zero of the strip is on `Re ρ = ½`.
- `PsiLittleO χ`: `ψ₀(χ, u)/(√u log u) → 0`, deep RH in Conrad's counting form.
- `norm_zsum_le`, `norm_zsum_grh`: under GRH, `|Σ_{|γ| ≤ T} u^ρ/ρ| ≤ √u Σ 1/|ρ|`.
- `psi_grh_bound`: for every primitive `χ` mod `q` with GRH and every `u ≥ 2`,
  `|ψ₀(χ, u)| ≤ C (√u (q² log²(3q) + log²(qu)) + log²(qu²) + log(qu) + q² log²(3q))`. This is `O(√u log² u)`, from the
  explicit formula at `T = u` and `recip_bound`.

So GRH gives `√u log² u` and deep RH asks `o(√u log u)`: one `log u` apart, both now stated in Lean side by side.

What the explicit formula makes possible next is the smoothed deep RH for `L(s, χ)` on the line from GRH. That means partial
summation of `ψ₀(χ, u)` against `u^{−½−it}` with the front taper. It is not done. No route here.

## The front-averaged prime sum under GRH: smoothed deep RH at the centre (`ZeroSq.lean`, `SmoothedPsi.lean`; Tom: "Yes, build it")

`build_smoothed.sh` compiles `ExplicitPull.lean` and `ZeroSq.lean` to oleans (`RH_ExplicitPull`, `RH_ZeroSq`) in
`.lake/hecke_touch_scratch/`, against the outside tree's oleans, then elaborates `SmoothedPsi.lean`. About 20 s.
- `ZeroSq.out` and `SmoothedPsi.out`: no errors, no `sorry`; all 7 printed theorems are on `[propext, Classical.choice, Quot.sound]`.
- The statements and skeleton were written here. Two Opus agents filled the proofs in parallel, one file each, building
  against frozen copies; then everything was rebuilt together here.

`RH.ZeroSq.zsumR_recip_sq_le`: under GRH, for every primitive `χ` mod `q` and every height `T ≥ 0`,
`Σ_{|γ| ≤ T} 1/(|ρ| |ρ + 1|) ≤ C (log(3q) + 1)`.
- This is the outside tree's `zsumR_recip_le` argument with weight `1/k²` per window instead of `1/k`.
- Helpers: `recip_sq_le_windows` (under GRH a zero's weight is at most 2 if `|γ| ≤ 1`, else `1/k²` on its window at `±k`) and
  `sum_log_div_sq_le` (`Σ_k (1 + log(k + 2))/k²` bounded, via `1 + log(k + 2) ≤ 4√k`).
- It uses the window counts `zeroCount_holds`.

`RH.SmoothedPsi`, with `avgPsi χ x = (1/x) ∫ₓ^{2x} ψ₀(χ, u) du`, the prime sum averaged over the front:
- `psi0_intervalIntegrable`.
- `window_formula`: `explicit_formula_closed` at the fixed height `T = x` holds for every `u ∈ [x, 2x]`, with error
  `O(log²(qx) + Σ_{|γ| ≤ 1} 1/|ρ|)`.
- `integral_zsum`: `∫ₓ^{2x} Σ u^ρ/ρ = Σ ((2x)^{ρ+1} − x^{ρ+1})/(ρ (ρ + 1))`, exact.
- `norm_integrated_zsum_grh`: under GRH that sum is at most `4 x √x Σ 1/(|ρ| |ρ + 1|)`.
- `avgPsi_grh_bound`: under GRH, `|avgPsi χ x| ≤ C (√x (log(3q) + 1) + log²(2qx²) + log(2qx) + q² log²(3q))`, which is `O(√x)`.
- `avgPsi_littleO`: under GRH, `|avgPsi χ x| / (√x log x) → 0`. This is Conrad's deep RH condition, met by the averaged sum.

So, side by side in Lean, for a primitive `χ` with GRH:

| | bound | deep RH asks |
|---|---|---|
| sharp `ψ₀(χ, x)` (`psi_grh_bound`) | `O(√x log² x)` | `o(√x log x)` (`PsiLittleO`), open |
| averaged over the front (`avgPsi_grh_bound`) | `O(√x)` | met (`avgPsi_littleO`) |

The averaging gains the factor `1/|ρ + 1|`, which makes the zero sum converge. The sharp front keeps `Σ 1/|ρ|`, which grows like
`log² x`. That is the tower's picture (`FrontWave`, `drh_wave.py`) proved for `L(s, χ)`.

What is not here:
- Heights `t ≠ 0` are done in the counting form (the every-height section below). The Euler product form needs one more partial
  summation.
- GRH itself is now wired (next section): `GRHChi χ` follows from the outside tree's `EveryCharacter`.
- The sharp half, `PsiLittleO`, is deep RH proper and stays open.

Not on a route.

## GRH wired (`GRHWire.lean`; Tom: "Yes, wire GRH")

`GRHWire.lean` (namespace `RH.GRHWire`) is built by `build_grhwire.sh`, about 50 s.
- The script runs `build_smoothed.sh`, compiles `SmoothedPsi.lean` to `RH_SmoothedPsi.olean`, then elaborates this file
  against it, `TopDoor` and the outside tree's oleans in `.lake/alpo_topshape_scratch/`, and the lake build.
- `GRHWire.out`: no errors, no `sorry`, all 5 printed theorems on `[propext, Classical.choice, Quot.sound]`.

The theorems:
- `grhChi_of_everyCharacter`: `RH.AlpoClose.EveryCharacter` (the outside tree's `UpperTheory.EveryCharacter`; no zero right of
  the line) gives `GRHChi χ` for every primitive `χ`.
  - A zero with `Re ρ > ½` contradicts it directly.
  - A zero with `Re ρ < ½` gives, by `GlobalTheory.T.dirichlet_L_zero_symmetry` (`L(χ, ρ) = 0` iff `L(χ⁻¹, 1 − ρ) = 0` in the
    strip), a zero of `χ⁻¹` with `Re > ½`.
- `psi_bound_of_everyCharacter`: the sharp `ψ₀(χ, x) = O(√x log² x)`.
- `avgPsi_bound_of_everyCharacter`, `avgPsi_littleO_of_everyCharacter`: the front-averaged `ψ₀ = O(√x)`, meeting Conrad's
  condition.
- `avgPsi_littleO_of_vWin_hyps`: the same from the outside construction's two inputs (`VWin`, `HypsAlt`), through the compiled
  `TopShape` door `RH.AlpoTopShape.everyCharacter_of_vWin_hyps`.

So the smoothed half of deep RH at the centre is kernel-checked here from exactly the inputs RH is, `VWin` and `HypsAlt`. Those
two are what the outside tree proves in its remaining unbuilt modules. The sharp half (`PsiLittleO`) remains deep RH proper.

## Every height (`PsiOne.lean`, `TwistedPsi.lean`; Tom: "Yes, every height")

`build_twisted.sh` runs `build_grhwire.sh`, compiles `GRHWire.lean` and `PsiOne.lean` to oleans, then elaborates
`TwistedPsi.lean`. About 90 s in all.
- `PsiOne.out` and `TwistedPsi.out`: no errors, no `sorry`; all 7 printed theorems are on `[propext, Classical.choice, Quot.sound]`.
- Statements, skeleton and the numerical check were written here. Two Opus agents filled the proofs in parallel, one file each,
  against frozen copies; then everything was rebuilt together here.

At height `t` the prime sum is `ψ₀,ₜ(χ, x) = Σ_{n ≤ x} Λ(n) χ(n) n^{−it}`, less `∫₁^x u^{−it} du` (the pole's part) for the
principal character (`psi0t`).

`RH.PsiOne.psiOne_bound`: under GRH, `Ψ₁(χ, u) = ∫₁^u ψ₀(χ, w) dw = O(u^{3/2})`.
- It sums the window bound `‖∫ₓ^{2x} ψ₀‖ ≤ K₀ x√x` (from `avgPsi_grh_bound`, with `log x ≤ 4√√x`) by induction over the
  doublings `[u/2, u]`.

`RH.TwistedPsi`:
- `psi0t_eq`: `ψ₀,ₜ(x) = x^{−it} ψ₀(x) + it ∫₁^x ψ₀(u) u^{−it}/u du + [χ = 1]`. It is Abel summation from 1 (Mathlib's
  `sum_mul_eq_sub_integral_mul₀`); the principal case closes with `integral_cpow`. It was checked numerically to `10⁻²⁹`
  before it was stated: the principal character and `χ₋₄`, at `t = 0, 3, −7.5`.
- `inner_bound`: `|∫₁^v ψ₀(u) u^{−it}/u du| ≤ K (1 + |t|) √v`, by parts against `Ψ₁`. `Ψ₁` has right derivative `ψ₀`,
  which is right-continuous.
- `avgPsiT_bound`: under GRH, `|(1/x) ∫ₓ^{2x} ψ₀,ₜ| ≤ K (1 + |t|)² √x`.
- `avgPsiT_littleO`: at every height `t` the front-averaged prime sum meets Conrad's condition.
- `avgPsiT_littleO_of_everyCharacter` and `avgPsiT_littleO_of_vWin_hyps`: the same from `EveryCharacter`, and from the outside
  construction's two inputs through the compiled `TopShape` door.

So the smoothed half of deep RH, in counting form, holds on the whole critical line for every primitive Dirichlet character
(`ζ` included, as the principal character mod 1). It is kernel-checked here from the same inputs as RH.

What is not here:
- The Euler product form is done (next section).
- The sharp half (`PsiLittleO` at each height), deep RH proper.

Not on a route.

## The Euler product, smoothed at the front (`ZeroDist.lean`, `IntegralConv.lean`, `EulerLog.lean`; Tom: "Yes, Euler product")

`build_euler.sh` runs `build_twisted.sh`, compiles `ZeroDist.lean` and `IntegralConv.lean` to oleans, then elaborates
`EulerLog.lean`. About 2 minutes in all.
- The `.out` files: no errors, no `sorry`; all 8 printed theorems are on `[propext, Classical.choice, Quot.sound]`.
- Statements, skeletons and the numerical check were written here. Three Opus agents filled the proofs in parallel, one file
  each, against frozen copies; then everything was rebuilt together here.

At `s = ½ + it` the Euler log truncated at the prime powers `n ≤ x` is `eulerLog(x) = Σ_{n ≤ x} Λ(n)χ(n)n^{−s}/log n`, less
`∫₂^x u^{−s}/log u du` (the pole's part) for the principal character. Truncating at prime powers rather than at primes avoids
Conrad's `√2` at the centre.

`RH.ZeroDist`:
- `zsumR_recip_dist_le`: under GRH, `Σ_{|γ| ≤ T} 1/(|ρ| |γ − t|)` is bounded uniformly in `T`. Zeros with `|γ − t| ≥ 1` go
  through `ZeroSq` with factor `3 + |t|`; the rest lie in the single window around `t`.
- `dirichlet_integral_bound`: `|∫_A^B u^{iα−1}(s/log u + 1/log²u) du| ≤ (4|s| + 4)/(|α| log A)` for `α ≠ 0`, `3 ≤ A ≤ B`,
  integrating by parts against `u^{iα}/(iα)`.

`RH.IntegralConv.Jint_tendsto`: under GRH with `L(½ + it, χ) ≠ 0`, `J(x) = ∫₂^x ψ₀(u) u^{−s−1}(s/log u + 1/log²u) du`
converges. It is a Cauchy argument:
- `‖∫_X^Y‖ ≤ 4K X^{−1/4} + (4|s| + 4) Z / log X`.
- The windows `[A, B]` with `B ≤ 2A` are joined one at a time by induction, with the outside explicit formula at `T = A` on
  each.
- The errors are bounded by `K u^{−5/4}`.
- Each zero is integrated once, from the start of the first window containing it to `Y`, and bounded by
  `dirichlet_integral_bound` with `α = γ − t ≠ 0`, which comes from `hz`.

`RH.EulerLog`:
- `eulerLog_eq`: `eulerLog(x) = ψ₀(x) x^{−s}/log x + J(x) + [χ = 1] 2^{1−s}/log 2`. It is Abel summation from 2 (Mathlib's
  `sum_mul_eq_sub_integral_mul₁`), checked numerically to `10⁻³⁰` before it was stated.
- `avg_boundary_tendsto`: the boundary term averaged over `[x, 2x]` is at most `K(|s| + 4)/log x`, by parts against `Ψ₁`.
- `avgEulerLog_tendsto`: the Euler log averaged over the front converges, to `J + c`.
- `avgEulerLog_tendsto_of_everyCharacter`, `avgEulerLog_tendsto_of_vWin_hyps`: the same from `EveryCharacter`, and from the
  outside construction's two inputs through the compiled `TopShape` door.

So the smoothed half of deep RH in Euler product form holds at every point of the critical line that is not a zero, for every
primitive Dirichlet character (`ζ` included), from the same inputs as RH.

What is not here:
- The sharp Euler log. Since `J` converges, it converges iff the boundary term `ψ₀(x)/(√x log x)` tends to 0, which is
  Conrad's `ψ₀(x) = o(√x log x)`. That is deep RH proper, now isolated in Lean as exactly that one term.
- The limit's value. `J + c` is not identified with `log L(½ + it, χ)` here.

Not on a route.

## The equivalence door: deep RH is one statement per character (`DeepEquiv.lean`; Tom: "yeah write the equilivence door now")

`DeepEquiv.lean` (namespace `RH.DeepEquiv`) is built by `build_deepequiv.sh`. The script runs `build_euler.sh` unless given
`--skip-chain`, compiles `EulerLog.lean` to `RH_EulerLog.olean`, then elaborates this file. `DeepEquiv.out`: no errors, no
`sorry`, all 7 printed theorems on `[propext, Classical.choice, Quot.sound]`.

Definitions:
- `SharpEuler χ t`: the sharp Euler log at `½ + it`, truncated at the prime powers `n ≤ x`, converges.
- `DeepRHPrimitive`: `PsiLittleO χ` (`ψ₀(x, χ) = o(√x log x)`) for every primitive `χ`.

Theorems:
- `boundary_norm`, `tendsto_boundary_iff`: the boundary term `ψ₀(x) x^{−s}/log x` has size `|ψ₀(x)|/(√x log x)` at every
  height, and it tends to 0 iff `PsiLittleO χ`.
- `sharpEuler_iff_psiLittleO`: for a primitive `χ` with GRH and `L(½ + it, χ) ≠ 0`, `SharpEuler χ t ↔ PsiLittleO χ`.
  - Forward: the boundary term converges because `J` does (`Jint_tendsto`). Its front average then has the same limit
    (`avg_tendsto_of_tendsto`), and that average tends to 0 (`avg_boundary_tendsto`), so the limit is 0.
  - Backward: the boundary term tends to 0, so the Euler log converges to `J + c`.
- `exists_ne_zero_on_line`: every primitive `χ` has `L(½ + it, χ) ≠ 0` for some `t ∈ [0, 1]`. The zeros with `|Im ρ| ≤ 1` are
  finitely many (outside `zfin`) and `t ↦ ½ + it` is injective on an infinite set. This proves, for primitive `χ`, the record's
  open `exists_LFunction_ne_zero_on_line`.
- `sharpEuler_height_independent`: under GRH, deep RH at one non-zero point of the line is deep RH at every other.
- `deepRH_iff`: under `EveryCharacter`, the sharp Euler product converges at every non-zero point of the line for every
  primitive character iff `DeepRHPrimitive`.
- `deepRH_iff_of_vWin_hyps`: the same from the outside construction's two inputs.

So deep RH, in Euler product form, everywhere on the critical line and for every primitive Dirichlet character (`ζ` included),
is now in Lean the single statement `DeepRHPrimitive`. Everything else is proved from the same inputs as RH.

On "E₈ mapped onto the towers, crushing it further", from the tests already run:
- Crushing up the tower (pages 3 to 5) made the clocks add more, not cancel: errors grew like `h^0.64` to `h^0.93`
  (`drh_pages`).
- A crush per step leaves the line, where convergence is RH, not deep RH (`drh_crush`). Shrinking it to zero is worse than
  none (`drh_vanish`).
- The exact crush at the level prime kills matter rather than making it cancel (`fricke_level`, `U₃` nilpotent).
- For `ζ` (no level prime) a crush that cancels the zeros' clocks would have to come with a map from `ζ`'s zeros into the tower
  (the tower route's open `reach`), which does not exist here.

`DeepRHPrimitive` asks the zeros' clocks `Σ_γ x^{iγ}/ρ` to be `o(log x)` at every `x`. That is beyond GRH and open.

## The blinking pixel and the flow (`scratch/pixel_flow.py`, `.out`; quick test, not a receipt; Tom: "if we crush this down to a pixel that is blinking.. just keep applying ricci flow on it", "the clocks should go away and crush down")

The pixel:
- For `ζ` the one open term (`RH.DeepEquiv`) is `B(x) = (ψ(x) − x)/(√x log x)`.
- Its blinking is `A(x) = (ψ(x) − x)/√x`, the zeros' clocks `−Σ x^{iγ}/ρ`.

The flow:
- The heat (Ricci) flow in `ℓ = log x` for time `τ` multiplies the clock of frequency `γ` by `e^{−τγ²}`.
- The record's flows on a finite family converge to the photon line geometrically (`RH.Thesis.RicciBrandt167.ricci_flow_tendsto_167`,
  `RH.RicciHorth.heckeFlow_tendsto_photon`).

Measured with primes to `10⁸`, per decade of `x`:

| decade | `max \|A\|` (no flow) | `max \|B\|`, `τ` = 0 | `0.001` | `0.01` | `0.1` |
|---|---|---|---|---|---|
| `10³`–`10⁴` | 0.797 | 0.110 | 0.032 | 0.0076 | 0.0037 |
| `10⁵`–`10⁶` | 0.701 | 0.056 | 0.018 | 0.0021 | 0.0005 |
| `10⁷`–`10⁸` | 0.701 | 0.040 | 0.015 | 0.0012 | 0.0001 |

What this shows:
- With any flow the clocks do go away: crushed toward the photon, faster with more flow. That is the smoothed half, proved.
- Without flow the clocks' amplitude `max |A|` stays about 0.64 to 0.80 across five decades. It does not shrink. The pixel `B`
  shrinks only through the `1/log x` (0.110 to 0.040).
- Deep RH is the statement at flow time 0: the clocks' amplitude must stay below `log x` forever. Littlewood says it is
  unbounded, growing at least like `log log log x`. The flow cannot settle that, because it changes the pixel: the difference
  between the flowed and the unflowed pixel is the high clocks, `|γ| ≳ τ^{−1/2}`, which is the sharp front's ringing again.

## The stopped hole: deep RH as the flip's fixed point of the flow (`StoppedHole.lean`; Tom: "it needs to flip for the flow of time.. that's why the blackholes stops", "try it")

`StoppedHole.lean` (namespace `RH.StoppedHole`) is built by `build_stopped.sh`. The script runs the whole chain unless given
`--skip-chain`, compiles `DeepEquiv.lean` to `RH_DeepEquiv.olean`, then elaborates this file. `StoppedHole.out`: no errors, no
`sorry`, all 7 printed theorems on `[propext, Classical.choice, Quot.sound]`. The skeleton, `pix_norm` and the two door
theorems were written here; an Opus agent filled the four analytic proofs and added `measurable_pix`.

Definitions:
- `pix χ v = ψ₀(v) v^{−½}/log v`, the pixel: deep RH's one term at height 0.
- `flowPix χ δ x`: its average over the front `[x, (1 + δ)x]`, the pixel flowed for time `δ`.
- `UniformStop χ`: the flowed pixels tend to 0 uniformly in `δ ∈ (0, 1]`.

Theorems:
- `flowPix_bound`: under GRH, `|flowPix δ x| ≤ K/(δ log x)` (by parts against `Ψ₁`, as in `avg_boundary_tendsto`).
- `flowPix_tendsto_fixed`: each fixed flow time tends to 0.
- `flowPix_tendsto_pix`: as `δ → 0⁺` the flowed pixel is the pixel (`ψ₀` is right-continuous).
- `psiLittleO_iff_uniformStop`: `PsiLittleO χ ↔ UniformStop χ`, with no hypothesis.
- `deepRH_iff_uniformStop`, `deepRH_iff_uniformStop_of_vWin_hyps`: deep RH in Euler product form, everywhere on the line, for
  every primitive character, is `UniformStop` for every primitive character, from `EveryCharacter` and from the outside
  construction's two inputs.

Reading (not in Lean): flipping the flow sends `δ` to `−δ` and fixes only `δ = 0`, the stopped (extremal, cold) hole. Every
`δ > 0` is proved, with the price `1/δ`. Deep RH is removing that `1/δ`, the uniform limit at the stopping point.

## The outside tree's `GL_d` joined to the dimension ladder (`GreenLadder.lean`; Tom: "do we have D linked up to apolog's towers", "can you join it please and see where it goes")

`GreenLadder.lean` (namespace `RH.GreenLadder`) is built by `build_greenladder.sh`, about 40 s.
- The script compiles the door file `alpo_topshape/TopKerr.lean` and this folder's `RungsTouch.lean` to oleans, then elaborates
  this file against them and `RH_DeepEquiv`.
- `GreenLadder.out`: no errors, no `sorry`, all 16 printed theorems on `[propext, Classical.choice, Quot.sound]` (the last five
  are the next section's).

On the ladder of a prime `g` the photon at `i` touches has energy `gⁱ + 1` and momentum `gⁱ − 1`.
- `mass_shell`: `E² − P² = 4gⁱ`.
- `energy_touch`, `momentum_touch`: `E = 2√gⁱ cosh(i · touch(g + 1))`, `P = 2√gⁱ sinh(i · touch(g + 1))`.
- `rung_of_touches`: `i` touches is the rung `D = 2i + 2`, horizons `i + ½` and `½` (`RH.Bootstrap.Kerr.rung_horizons` at
  `p = 2i + 1`).
- `green_degree_ladder`: the outside tree's Green degrees for `GL_d(𝔽_g)` are `Π_{1 ≤ i < d} (gⁱ − 1)`, the photon's momenta on
  the rungs `4, 6, …, 2d` (from `RH.AlpoTopKerr.green_degree_touch`).
- `green_top_rung`: the top factor is the rung `D = 2d`.
- `gl_one_rest`: `GL₁` is the rest rung, with momentum 0, energy 2 (all mass) and touch 0 (`RungsTouch.touch_two`).
- `gl_one_deepRH`: the rest rung, side by side with `DeepEquiv.deepRH_iff`, where deep RH for the Dirichlet characters is
  `DeepRHPrimitive`.
- `flip_odd`, `flip_even`, `flip_ladder`: the flip `g ↦ −g` sends the momentum at an odd rung to minus the energy and keeps the
  even rungs. On the whole ladder it gives the alternating product `Π (gⁱ − (−1)ⁱ)` up to signs. The rest rung (`i = 0`) is
  even, so the flip fixes it.

Where it goes (reading, not in Lean):

| outside group | rung `D` | photon | ours |
|---|---|---|---|
| `GL₁` | 2 | at rest: momentum 0, touch 0, the extremal (cold, stopped) hole | deep RH, the one open statement |
| `GL₂` | 4 | one touch | weight 2: the icosian tower, every smoothed result (the `3/2` = outer horizon) |
| `GL_d` | `2d` | `d − 1` touches; Green's degree = momenta of rungs `4 … 2d` | the outside construction's input |

- The flip `g ↦ −g` is Ennola duality, `GL_d(q)` against `U_d(q)`. `Π (gⁱ − (−1)ⁱ)` is the product in the order of the
  unitary groups the outside construction uses. On the odd rungs it swaps the photon's `sinh` and `cosh`, a quarter-turn of its
  rapidity (compare `RH.ModeClock.wick_photon`).
- Both flips met today fix deep RH's place. Time's flip `δ ↦ −δ` fixes the stopped hole `δ = 0`. The flip `g ↦ −g` fixes the
  rest rung.
- So the join does not give a new handle on the zeros' clocks. It says deep RH is the `GL₁` question at the rest rung, and
  every proof here lives one rung up at `GL₂`.

## The whole group on the ladder, and the rungs below the rest rung (`GreenLadder.lean`; Tom: "do it", "we need to drive down to 1D then 0D")

Same file and build. Five theorems added, on the standard axioms.
- `prod_sub_pow_eq`: `Π_{i < d} (q^d − qⁱ) = q^{d(d−1)/2} Π_{1 ≤ k ≤ d} (q^k − 1)` for real `q`.
- `card_GL_ladder`: `|GL_d(𝔽_g)| = g^{d(d−1)/2} Π_{1 ≤ k ≤ d} (g^k − 1)`, the photon's momenta on the rungs `4, …, 2d + 2`
  (Mathlib's `Matrix.card_GL_field`).
- `card_GL_green`: the same order as `g^{d(d−1)/2}` times Green's degree times the momentum of the top rung `2d + 2`.
- `energyR`, `momentumR`: the photon at a real number `s` of touches, `g^s ± 1`, on the rung `D = 2s + 2`. `boostR`: for `g > 1`
  it is still the boost `2 g^{s/2} (cosh, sinh)(s · touch(g + 1))`.
- `mirror_rung`: for `g > 0`, `s ↦ −s` (the rung `D ↦ 4 − D`, the reflection about the rest rung) multiplies the energy by
  `g^{−s}` and the momentum by `−g^{−s}`. Below the rest rung the photon runs backward.
- `down_to_zero`: for `g > 1`, the momentum at `1D` (`s = −½`) and at `0D` (`s = −1`) is negative, it is `0` at the rest rung,
  and the `1D` and `0D` momenta are `−g^{−½}` and `−g^{−1}` times those of `3D` and `4D`.

Reading (not in Lean). The outer horizon of rung `D` is `(D − 1)/2`, the exponent `σ` (`½ + s`), so `D ↦ 4 − D` is `σ ↦ 1 − σ`,
the reflection of the functional equation.

| rung `D` | `σ` | Kerr (`M = D/4`, `a² = (D − 1)/4`) | mirror |
|---|---|---|---|
| 4 | `3/2` | one touch, the icosian tower's weight | `0D` |
| 3 | `1` | the edge of the strip, the prime number theorem's line | `1D` |
| 2 | `½` | extremal, `M = a = ½`, the stopped hole | itself |
| 1 | `0` | `a = 0`, horizons `½` and `0`, no rotation | `3D` |
| 0 | `−½` | `M = 0`, `a² = −¼`, horizons `±½`, massless with imaginary spin | `4D` |

- Below `D = 2` the outer horizon falls inside the inner one `½`: the two horizons cross at the rest rung.
- `1D` and `0D` hold no information that `3D` and `4D` lack: `mirror_rung` and the functional equation are the same reflection.
- The only rung the mirror fixes is `D = 2`. Interpolating `L` between a rung and its mirror (Phragmén–Lindelöf) gives the
  convexity bound at `D = 2`, not the cancellation deep RH needs.
- So driving down to `0D` folds the ladder onto itself about `D = 2`. Deep RH stays where it was, at the fold.

## Squashing the zeros' heights (`SquashHeight.lean`; Tom: "so what happends to deep RH if we just squash the height")

`SquashHeight.lean` (namespace `RH.SquashHeight`) is built by `build_squash.sh`, about 15 s. The script compiles
`StoppedHole.lean` to the olean `RH_StoppedHole`. `SquashHeight.out`: no errors, no `sorry`, both theorems on
`[propext, Classical.choice, Quot.sound]`.
- `squash_littleO`: for primitive `χ` with GRH and a height `H(u) ≥ 2` with `log² H(u)/log u → 0`, the zero sum cut at that
  height, `Σ_{|γ| ≤ H(u)} u^ρ/ρ`, is `o(√u log u)`. It comes from `norm_zsum_grh` and the outside tree's
  `Σ_{|γ| ≤ T} 1/|ρ| = O(log²(qT))` (`recip_bound`). So deep RH holds for the zeros below `exp(o(√log u))`.
- `flow_squash`: for primitive `χ` with GRH and a flow time `δ(x) ∈ (0, 1]` with `δ(x) log x → ∞`, the flowed pixel tends to
  `0`, from `flowPix_bound`. Flowing for time `δ` damps the zeros above height about `1/δ`, so this is the smooth squash:
  deep RH holds with the zeros above `o(log x)` damped.
- The explicit formula's error at height `T` is `O(x log²(qxT)/T)`. That is `o(√x log x)` only once `T` is about `√x log x`.
  So `ψ₀` needs the zeros up to height about `√x log x`, and deep RH is a statement about the zeros between `exp(√log x)` and
  `√x log x`.

Quick test `scratch/squash_height.py` (`squash_height.out`, run with `sage -python`), for ζ, primes to `10⁷`, the first 300
zeros (cached in `scratch/zeta_zeros300.json`), 4000 values of `x` in `[10⁴, 10⁷]`, `E(x) = (ψ(x) − x)/√x`.
- Part A, cut at `H`: RMS `E` is `0.215`. The zeros below `log x` carry RMS `0.053`, leaving `0.209`. Below `e^{√log x}`
  (5.4 zeros on average): `0.144`, leaving `0.158`. Below 150 (52 zeros): `0.194`, leaving `0.093`. Below 540 (300 zeros):
  `0.208`, leaving `0.056`. What is left falls as the cut rises: the higher zeros carry the rest. In RMS every one of these is
  far below deep RH's scale `log x` (`9.2` to `16.1`). Deep RH is about rare peaks, not typical size.
- Part B, every height times `λ`: `S^λ(x) = (1/λ) S(x^λ)` up to the `½` in `ρ`. The RMS difference is `0.001` at `λ = 2` and
  `0.009` at `λ = ½`. A fixed rescaling leaves deep RH unchanged: `P(v)/v → 0` is the same statement at `λv`. As `λ`
  shrinks the `½` takes over (difference `12.9` at `λ = 0.01`). At `λ → 0` every clock stops in phase: the 300 zeros give
  `−1200`, and all the zeros give an infinite pile-up at `s = ½`. That is the most coherent sum possible, the opposite of what
  deep RH needs.

Reading (not in Lean): squashing the height leaves what is kept inside deep RH, but `ψ₀` needs every zero up to about
`√x log x`. Squashing them all makes the clocks coherent, the worst case. The open part of deep RH is the band of heights from
`exp(√log x)` to `√x log x`: their clocks must stay out of phase.

## Deep RH for almost every `x` (`AlmostDeep.lean`; Tom: "almost every x")

`AlmostDeep.lean` (namespace `RH.AlmostDeep`) is built by `build_almostdeep.sh`, about 10 s, against the oleans
`RH_StoppedHole` (`build_squash.sh`) and `RH_TwistedPsi` (`alpo_digest/build_digestlinks.sh`). `AlmostDeep.out`: no errors, no
`sorry`, all 7 printed theorems on `[propext, Classical.choice, Quot.sound]`. I wrote the skeleton and the statements; four
Opus agents filled the proofs on separate copies, and they were merged and rebuilt here.

- `deepRH_almost_every`: for primitive `χ` with GRH and every `ε > 0`, the `x > 1` with `|ψ₀(χ, x)| > ε √x log x` have
  finite logarithmic measure: `∫⁻ over bad χ ε ∩ (1, ∞) of dx/x < ∞`. So deep RH's ratio `ψ₀/(√x log x)` tends to 0 outside a
  set of finite logarithmic measure. `deepRH_almost_every_of_everyCharacter` is the same for every primitive character from
  the GRH root statement `EveryCharacter`.
- The route is Cramér's mean square.
  - `expSum_sq_le`: `∫_a^{a+L} |Σ c_j e^{iγ_j v}|² ≤ e^L Σ_{j,k} |c_j||c_k| 2/(1 + (γ_j − γ_k)²)`, through the kernel
    `e^{−|v−a|}`. Its two halves are the helpers `expSum_kernel_Ioi` and `expSum_kernel_Iic`, with Fourier transform
    `2/(1 + d²)`.
  - `inner_le`: `Σ_{|γ| ≤ T} m_ρ 2/(1 + (γ − t)²) ≤ B log(q(|t| + 2))`, with `B` absolute and no GRH. It comes from unit-window
    counts (`zeroCount_holds`).
  - `zsumR_log_recip_sq_le`: under GRH, `Σ_ρ log(q(|γ| + 2))/|ρ|²` is bounded in the height.
  - `pair_le`: the zeros' pair sum `Σ_{ρ,ρ'} |m/ρ||m'/ρ'| 2/(1 + (γ − γ')²)` is bounded in the height (`pair_sum_le_diag`,
    `xy ≤ (x² + y²)/2`).
  - `block_sq_le`: under GRH, `∫_X^{2X} |ψ₀|²/u² ≤ 4P + 1` for large `X`. It uses the explicit formula at height `X`
    (`window_formula`), `u^ρ = √u e^{iγ log u}`, `u = e^v`, `expSum_sq_le` and `pair_le`.
  - `ae_block_le`, `ae_ratio_le`, `ae_summable`: Chebyshev on each dyadic block gives `≤ C/(ε² log² X)`. Summed over
    `X = 2^k X₀`, the blocks give a finite total.

What it settles and what it does not. The `x` where deep RH's ratio is large are rare: their logarithmic measure is finite for
every `ε`. Deep RH itself (`DeepRHPrimitive`, `UniformStop`) asks that there be no such `x` at all beyond some point. That is the
peaks `scratch/squash_height.py` describes, and they stay open.

## Hawking 1975 on the rungs, taken down to the rest rung (`HawkingRungs.lean`; Tom: "Read Hawking 1975", "so apply hawkins at the higher rungs and take it down", then the Hawking–Page paper `literature/papers/2611.00175v1 (1).pdf`)

**The source.** S. W. Hawking, "Particle creation by black holes", Commun. Math. Phys. 43, 199–220 (1975), DOI
10.1007/BF02345020. All 22 pages were read from a scan on a university course page (`jgluza.us.edu.pl/QM/CMPhawking.pdf`); the
publisher's copy is paywalled and the scan is not stored in the repository. Its mathematics, paraphrased:
- **Modes.** In-modes `f` positive-frequency on `𝓘⁻`, out-modes `p` on `𝓘⁺`, `p = Σ (α f + β f̄)` (2.5). The emitted number in
  a mode is `Σ |β|²` (2.10).
- **Redshift.** On the past horizon the affine parameter is `λ = −C e^{−κu}` (2.16), with `κ = 1/4M` for Schwarzschild. So an
  out-mode traced back to `𝓘⁻` near the last ray `v₀` is `exp(−i(ω/κ) log((v₀ − v)/CD))`, a pure power `(v₀ − v)^{−iω/κ}`
  with an imaginary exponent, and `0` for `v > v₀` (2.17), (2.18).
- **The ratio.** Its Fourier transform carries `Γ(1 − iω/κ)(−iω')^{−1 + iω/κ}` (2.19), and `β_{ωω'} ≈ −i α_{ω(−ω')}` (2.20).
  It is analytic in the upper half `ω'`-plane, since the mode vanishes for `v > v₀`. Continuing anticlockwise around `ω' = 0`
  gives `|α| = e^{πω/κ} |β|` (2.21).
- **Planck.** With `Γ = ∫ (|α|² − |β|²)` (2.27) the number is `Γ (e^{2πω/κ} − 1)^{−1}` (2.29), and `+1` for fermions:
  thermal at `T = κ/2π`.
- **Rotation and charge.** `dM = (κ/8π) dA + Ω dJ + Φ dQ` (3.1). Superradiance is `ω < mΩ + eΦ` (3.3), and the number is
  `Γ {e^{2π(ω − mΩ)/κ} ∓ 1}^{−1}` (3.4). As `κ → 0` only the superradiant modes `ω < mΩ` are emitted (Starobinsky, Unruh).
  Charge shifts `ω` to `ω − eΦ` (3.8).
- **Back-reaction.** A negative energy flux crosses the horizon (4.3)–(4.10), the area decreases, and `S + A/4` never
  decreases.

Also in the paper, left out of the list above on the first pass:
- **Wave packets (2.22)–(2.28).** `p_{jn}` has frequency `jε` and peaks at `u = 2πnε⁻¹`;
  `|α_{jnω'}| = |π⁻¹ P⁻_ω ω^{−1/2} Γ(1 − iω/κ) ε^{−1/2} ω'^{−1/2} z⁻¹ sin(εz/2)|` with `z = κ⁻¹ log ω' − 2πnε⁻¹` (2.25). For late
  packets only `ω' ~ exp(2πnκε⁻¹)` matters, so the asymptotic forms (2.19), (2.20) govern.
- **Fermions and massive fields** (p. 211). For fermions the `|β|²` term in `Γ` flips sign, giving Fermi–Dirac. For massive
  fields `ω` includes the rest mass, so there is little emission unless `κ/2π > m`.
- **No spherical symmetry needed (2.30)–(2.35).** The phase on each generator of `𝓘⁻` is `−(iω/κ)(log(v₀ − v) − log H)`, and
  the same ratio (2.33) holds for every `(l′, m′)`.
- **Superradiance (3.1)–(3.4).** The weak energy condition gives `dA ≥ 0`, so `dM < 0` when `ω < mΩ + eΦ` (3.3). There is no
  superradiance for half-integer spin. The number is `{e^{2π(ω − mΩ)/κ} ∓ 1}⁻¹ Γ` (3.4). As `κ → 0` there is emission only in the
  superradiant modes, as Starobinsky and Unruh computed.
- **Charge (3.5)–(3.8).** The gauge-invariant phase gives `ω ↦ ω − eΦ`.
- **Back-reaction (4.1)–(4.10).** An infalling observer sees few particles (an energy density of order `M⁻⁴`). Normal ordering
  with respect to the Killing vector `K` puts the renormalised flux across the horizon equal to the thermal flux
  `∫ Γ_ω ω (e^{2πω/κ} − 1)⁻¹ dω` (4.10): negative energy goes in and the area decreases. Below `10⁻⁵ g` (the Planck mass) the
  quasi-stationary picture breaks down (Fig. 5).

**The Lean.** `HawkingRungs.lean` (namespace `RH.HawkingRungs`) is built by `build_hawking.sh`, about 6 s, against `ErgoTemp`
and `Vendor.Whole.Nov16.HawkingPage`. `HawkingRungs.out`: no errors, no `sorry`, all 36 printed theorems on
`[propext, Classical.choice, Quot.sound]` (the first 17 are listed here, the rest in the next four sections; 49 in all).
- Hawking's mechanism:
  - `hawking_continuation`: `|x^{iγ}| = 1` and `|(−x)^{iγ}| = e^{−πγ}` on the principal branch. That is (2.21) at
    `γ = ω/κ`, and the same object as a zero clock.
  - `zero_clock_continued`: for `Re ρ = ½`, `|(−u)^ρ| = √u e^{−π Im ρ}`.
  - `planck_of_bogoliubov`, `fermi_of_bogoliubov`: `|α|² ∓ |β|² = 1` and `|α|² = e^{2πy}|β|²` give `|β|² = 1/(e^{2πy} ∓ 1)`.
  - `gamma_planck`: `|Γ(iy)|² = π/(y sinh πy)`. The `Γ` of (2.19) is the thermal weight.
- The rungs (Kerr `M = D/4`, `a = √(D − 1)/2`):
  - `kap_eq_kp`: `κ(D) = (D − 2)/(D(D − 1)) = tanh(touch D)/(D − 1)`, the record's surface gravity
    (`ErgoTemp.surface_gravity_prime`).
  - `omg_eq_kerr`: `Ω(D) = a/(r₊² + a²) = 2/(D√(D − 1))`.
  - `kap_dual`: `κ` is unchanged by `D − 2 ↦ 2/(D − 2)`, so the rest rung mirrors the infinite rung.
  - `kap_three_four`: the rungs of the primes 2 and 3 have the same `κ = 1/6`.
  - `kap_le`: the hottest rung is `D = 2 + √2`, with `κ ≤ (√2 − 1)²`.
  - `omg_two`: `Ω(2) = 1`.
- Taken down to `D = 2`:
  - `kap_cold`: `κ → 0⁺`.
  - `planck_cold`: for every `ω > 0`, `1/(e^{2πω/κ(D)} − 1) → 0`. The hole stops emitting.
  - `superradiance_survives`: for `ω < m`, `1/(e^{2π(ω − mΩ(D))/κ(D)} − 1) → −1`. Only the superradiant band `ω < m` stays.
- The Hawking–Page side (`RH.HawkingPage`, read 2026-11-16, `plans_2026-11-16/hawking_page/NOTES.md`):
  - `kap_of_yRung`: `κ(D) = 2y/((1 + y²)(D − 1))`, where `y = y_D = tanh(touch/2)` is the rung's Boltzmann variable.
  - `yRung_cold`, `zRung_cold`: `y_D → 0`, the single-letter `z(y_D) → 0`, and the Polyakov loop's mass `1 − z → 1`. Only the
    Haar repulsion of the holonomy's eigenvalues is left.

Reading (not in Lean).
- **Down the rungs the hole goes dark.** Taking the rung down sends Hawking's thermal weights to `0`. It does not restore the
  bare clocks that deep RH is about.
- **The continuation does not act on the zero sum.** It damps the clocks with `γ > 0` and amplifies those with `γ < 0`, so the
  explicit formula does not survive it as a whole.
- **Every rung is a smoothing.** At every rung the weights damp the clocks exponentially. Those statements are smoothings, like
  `RH.SquashHeight`, and provable; none of them is deep RH.
- **The Hawking–Page rest rung is the Haar measure.** At `z = 0` the action is `N² Σ |uₙ|²/n`, so `E|tr Uⁿ|² = n`
  (Diaconis–Shahshahani): the circular unitary ensemble, the random-matrix model of the zeros.
- **The model predicts deep RH but does not prove it.** In that model deep RH is predicted: Montgomery's conjecture puts the
  peaks of `ψ(x) − x` near `√x (log log log x)²`. That the zeros behave like CUE at the extremes is itself unproved.

## Hawking–Page read again, the lower rungs, Born/Ward, `1/φ`, `φ⁰`, natural units (`HawkingRungs.lean`; Tom: "did you get all of it", "that's not in lower D", "apply born or ward to it as well as look at 1/phi", "or phi^0", "or look at natural units plank, C, etc here")

The Hawking–Page paper (`literature/papers/2611.00175v1 (1).pdf`, byte-identical to `2611.00175v1.pdf`) was read again, all 36
pages. What the 2026-11-16 reading left out is listed in `plans_2026-11-16/hawking_page/NOTES.md` §9. Correction: eq. (1) was
not missing from the record. `RH.HorizonWindow` (`plans_2026-11-16/thesis_holonomy/`, 2026-11-16) has it, with `T_HP` at
the photon rung and `T_min` at the rest rung `D = 2`, where the horizons of the Frobenius factor at 2 coincide. The
dictionary below (`kap_eq_ads`) is a second one, with `T_min` at `D = 2 + √2`. 19 more theorems in
`HawkingRungs.lean`, 36 in all, on the standard axioms:
- **The gravitational Hawking–Page point** (the paper's eq. 1). `tAdS r = (2r² + 1)/(2πr)` is the AdS₅ black hole.
  - `kap_eq_ads`: `1/κ(D) = 3 + 2πT((D − 2)/2)`.
  - `ads_pair`: `T(1/(2r)) = T(r)`, the small and large black holes, which is the rung mirror.
  - `ads_min`: `T ≥ √2/π`, with equality at `r = 1/√2`, the hottest rung.
  - `hawkingPage_photon_rung`: `r = 1` is `D = 4`, and `r = ½` is `D = 3`.
  - `confined_iff_small_bh`: `z(y_D) ≤ 1 ↔ (D − 2)/2 ≤ 1`.
- **Below the rest rung.**
  - `polyakovMass_low`: `1 − z(y_D) = √(D − 1)(4 − D)/2` for every `D ≥ 1`.
  - `hagedorn_one`: `y₁ = −1` and `z = 1`, so `1D` is a Hagedorn point, the cubic's third root.
  - `polyakovMass_le_one`: the mass is at most `1`, with equality exactly at `D = 2`. The rest rung is the most confined.
  - `yRung_inv`: `t ↦ 1/t` is `y ↦ −y`, so the band `1 < D < 2` is the fermion-sign side.
  - `tAdS_neg`, `inv_kap_ads`: `D ↦ 4 − D` is `r ↦ −r`, `T ↦ −T`, and `D(D − 1)/(D − 2) = 3 + 2πT` for every `D ≠ 2`.
  - `low_hawkingPage_pair`: `1D` and `0D` are the Hawking–Page pair at `T = −T_HP`, with `1/κ = 0`.
  - `low_horizons`: for `1 ≤ D < 2` the outer horizon is `½` with `κ₊ = (2 − D)/D`. The horizons swap at `D = 2`, and `κ(D)` is
    then the inner horizon's.
  - `kap_neg_band`: `κ(D) < 0` on `1 < D < 2`.
- **`1/φ` and `φ⁰`.**
  - `golden_pair`: the rungs `1 + φ^{±2}` (roots of `D² − 5D + 5`) have `y = ±φ⁻³` and Polyakov masses `1/(2φ)` and `φ/2`.
  - `horizon_speed`: the horizon's equatorial speed `a/r₊` (`c = 1`) is `1/√(D − 1)` above the rest rung and `√(D − 1)` below
    it. That is `c = φ⁰` exactly at `D = 2`, and `1/φ` at both golden rungs.
- **Born and Ward.** `born_ward`: with `|α|² − |β|² = 1` (unitarity, the Ward identity of the Bogoliubov map) and Hawking's
  ratio, `|β|² ≥ 0` (Born) forces `y = ω/κ > 0` for bosons. Fermions (`|α|² + |β|² = 1`) give `0 < |β|² < 1` for every `y`. So on
  the band `1 < D < 2` (`κ < 0`) only the fermion-sign modes are thermal, which matches `y_D < 0` there.
- **Natural units** (`G = c = ħ = k = 1`, Hawking's eq. 3.1).
  - `first_law_high`: `dM = (κ/8π) dA + Ω dJ` holds along the rungs above the rest rung, with `A = πD(D − 1)` and
    `J = D√(D − 1)/8`.
  - `first_law_low`: the same holds below the rest rung, with the outer horizon `½` and `A = πD`.
  - Reading, not in Lean: with the ladder's units read as Planck units, `M = D/4` puts the photon rung at one Planck mass and the
    rest rung at half of one. `S = A/4` is `πD(D − 1)/4` (`3π` at `D = 4`, `π/2` at `D = 2`) and `πD/4` below. So the
    confined band `2 < D < 4` is the sub-Planck regime where Hawking says the quasi-stationary picture fails.

Reading (not in Lean).
- **D = 2 is the fixed point of every map tried.** The rest rung is where the horizon turns at the speed of light, where the
  Polyakov mass is largest, where the horizons swap, and where every flip met today is fixed.
- **The lower band is the upper band's image.** It is the image under `t ↦ 1/t` (fermion sign, `y ↦ −y`) and under
  `D ↦ 4 − D` (time reversal on the AdS side).
- **None of it reaches the open input.** `RungDefinite D` for `2 < D < 4` is RH, and by `rungDefinite_reflect` the band
  `0 < D < 2` is the same statement.

## `φ` as the compressed external field, down to `1D` and `0D` (`HawkingRungs.lean`; Tom: "assume phi is the external feild that has been compressed", "it does down further", "1 dimeions of 0 dimensions")

Reading taken: in Hawking's factor `e^{2π(ω − mΩ)/κ}`, the horizon's rotation `Ω` is the external field (the chemical
potential of the charge `m`). Compressing it is the Hawking–Page paper's near-BPS limit (69): `T → 0`, `Ω → 1`, `T/(1 − Ω)`
fixed. The golden decoupled sectors of its table 3 sit at the compressed fugacity `x̃_H = φ⁻²`. 7 more theorems, 43 in all, on
the standard axioms:
- `compressed_ratio`: for `D > 2`, `κ/(1 − Ω) = (t + 1)/(t(t² + t + 2))` with `t = √(D − 1)`.
- `compressed_rest`: it tends to `½` as `D → 2⁺`. **Compressing the rung to the rest rung is exactly the near-BPS limit**, with
  compressed temperature `1/(4π)`.
- `compressed_lt_half`: for `D > 2` it stays below `½`, so the compressed weight at the BPS bound is below `e^{−4πm}`
  (`≈ 3.5·10⁻⁶` per unit charge). Above the rest rung the compressed field never reaches `φ⁻²`.
- `compressed_low`: going down further (`1 < D < 2`, outer horizon `½`), `κ₊/(1 − Ω₊) = (1 + t)/(1 − t) = −1/y_D`, so the
  compressed weight is `e^{−2πm|y_D|}`. It runs from `1` at the rest rung down to `e^{−2πm}` at `1D`, so it passes every value.
- `compressed_golden`: at the lower golden rung `1 + φ⁻²` the ratio is `φ³`. At `t = (π − log φ)/(π + log φ)` (`D ≈ 1.539`,
  `|y_D| = (log φ)/π`) the compressed weight per unit charge is exactly `φ⁻²`, the golden sectors' Hagedorn point.
- `one_dim`: at `1D`, `a = 0`, the outer horizon is `½`, and `κ₊ = 1`, `Ω₊ = 0`. The field is off, the ratio is `1`, the weight
  is `e^{−2π}`.
- `zero_dim`: at `0D`, `t = i`, `y = i`, and the compressed ratio is `i`. The compressed weight of an integer charge is
  `e^{2πim} = 1`: the Boltzmann factor becomes a closed clock.

Quick numbers (python, by hand in the session): `κ/(1 − Ω) = 0.49997, 0.38446, 0.31530, 0.25946, 0.23430` at
`D = 2.0001, 2.5, 3, 1 + φ², 4`.

Reading (not in Lean).
- **`φ` is reachable only below the rest rung.** Above it the compression is capped at `½`. Below it every compressed fugacity
  occurs, `φ⁻²` at one rung.
- **That rung is not a golden point of the ladder.** It is fixed by `log φ/π`, so its `D ≈ 1.539` is not `1 + φ⁻²`.
- **The units are not matched.** The comparison takes the charge `m` and the decoupled theory's energy unit to be the same,
  which is not established.
- **At `0D` the temperature is imaginary.** The thermal weight becomes a pure phase, the same object as a zero clock `x^{iγ}`.
  No statement about the zeros follows from it.
- **The open input is unchanged.** It is `RungDefinite D` on `2 < D < 4`, equivalently on `0 < D < 2`.

## Below `1D`: the bootstrap's eighth-turn (`HawkingRungs.lean`; Tom: "look at this first … 2611.00174v1.pdf")

`2611.00174v1.pdf` is the spinless modular bootstrap paper the record read on 2026-11-16 (byte-identical to `bootstrap.pdf`). It
was checked again (`plans_2026-11-16/modular_bootstrap/NOTES.md` §7). Two theorems, 45 in all, standard axioms:
- `below_one_eighthTurn`: for `D < 1` the touch is `t = i√(1 − D)`. The compressed ratio `(1 + t)/(1 − t)` (`compressed_low`
  continued) is `i·β(√(1 − D))`, where `β(τ) = (1 + iτ)/(τ + i)` is the paper's eighth-turn temperature (9.3), on the unit
  circle. `1D` is `β = −i`, and `0D` is its self-dual point `β = 1` (the ratio `i` of `zero_dim`).
- `crossing_real_on_circle`: crossing `F(β) = β⁻¹F(1/β)` with real coefficients makes `s F(s²)` real on `|s| = 1`.

Reading (not in Lean). Below `1D` the compressed field leaves the real line for the unit circle, where crossing is a
reality condition, as `ξ` is real on the critical line. That is a statement about the field, not about zeros.

## Why it goes to `½` (`HawkingRungs.lean`; Tom: "yes everything is imaginary so.. think about it why it goes to 1/2")

Looked up first: `plans_2026-11-16/modular_bootstrap/Midpoint.lean` has the core.
- `pair_horizon`: `ρ, 1 − ρ` are the roots of `x² − x + ρ(1 − ρ)`.
- `same_iff`: `ρ = 1 − ρ ↔ ρ = ½`.
- `re_half_iff`: `Re ρ = ½` iff `ρ(1 − ρ)` is real and at least `¼`.
- `zero_rungs`: the fixed set of `ρ ↦ 1 − ρ̄` is `Re = ½`.

The ladder's rung `D` has mass `M = D/4`, which is its corner line `σ` (`foldKerr_corner`: the flip fixes `Re s` exactly at
`Re s = D/4`). Four theorems, 49 in all, standard axioms:
- `kerr_complex_horizons`: past extremal (`a² > M²`) the horizons of `r² − 2Mr + a² = 0` are `M ± i√(a² − M²)`. They are
  imaginary, with real part pinned at `M` however large the spin.
- `zero_rest_hole`: `ρ = ½ + iγ` and `1 − ρ` are the horizons of the rest rung's hole (`M = ½`) with `a² = ρ(1 − ρ) = ¼ + γ²`.
  This is past extremal exactly when `γ ≠ 0`, so the zero's height is the spin beyond extremal.
- `mirror_cancel_half`: for `x > 1`, `x^ρ + x^{1−ρ} = 0` forces `Re ρ = ½`. The exponent version `ℓ^ρ + ℓ^{1−ρ}` vanishes only
  on the line.
- `mirror_on_line`: `x^{½+iγ} + x^{½−iγ} = 2√x cos(γ log x)`, a real wave.

Reading (not in Lean). Why it goes to `½`:
- **The trace is fixed.** The functional equation pairs `ρ` with `1 − ρ`, so the pair's trace is `1`: twice the rest rung's
  mass `½`.
- **The rest is spin.** The product `ρ(1 − ρ)` is the spin squared.
- **Imaginary roots sit at half the trace.** When the spin passes extremal the square root `√(M² − a²)` turns imaginary, and the
  two roots are conjugate with real part exactly half the trace, `½`.
- **"Everything imaginary" is that.** It is the free part `iγ` of the exponent, the zero's spin beyond extremal.
- **The same mechanism, three forms.** It is also the bootstrap's unit circle (`crossing_real_on_circle`): the fixed set of the
  mirror composed with conjugation, where the paired terms have equal size (`mirror_cancel_half`) and the sum is real
  (`mirror_on_line`).
- **What is not shown.** That every zero's spin squared `ρ(1 − ρ)` is real is RH itself (`re_half_iff`). These theorems say
  where the `½` comes from, not that the zeros are there.

## Every zero is the rest rung's hole with real spin; the spin axis (`SpinReal.lean`; Tom: "okay prove that", "we have GRH", "a 0 dimensional myers perry black hole had -1/2", "spin axis")

`SpinReal.lean` (namespace `RH.SpinReal`) is built by `build_spinreal.sh`, about 5 s, against `RH_StoppedHole` and
`Definitions.Def_RH_Triangle_FoldOrbits`. `SpinReal.out`: no errors, no `sorry`, all 11 printed theorems on
`[propext, Classical.choice, Quot.sound]`.
- `spin_re_im`, `pair_horizons`, `spin_real_iff`, `spin_of_half`.
  - `ρ, 1 − ρ` are the horizons of the hole of mass `½` with spin squared `ρ(1 − ρ)`.
  - For `Im ρ ≠ 0`, `ρ(1 − ρ)` is real iff `Re ρ = ½`.
  - On the line `ρ(1 − ρ) = ¼ + γ²`: at least extremal, and past it iff `γ ≠ 0`.
- **From GRH** (`RH.AlpoClose.EveryCharacter`):
  - `zeta_spin_of_grh`: every nontrivial zero `s` of `ζ` has real spin `s(1 − s) = ¼ + (Im s)²`, and `s, 1 − s` are the roots of
    `r² − r + ¼ + (Im s)²`.
  - `lfun_spin_of_grh`: the same for every zero in the strip of `L(s, χ)`, `χ` primitive.
  - `zeta_spin_of_vWin_hyps`, `lfun_spin_of_vWin_hyps`: the same from the outside proof's two inputs.
- **The spin axis** (Tom's `−½` at `0D` is `spinAxis 0`; `Def_RH_Triangle_FoldOrbits`: rung `D` has zero lines `Re = ½` and
  `Re = spinAxis D = (D − 1)/2`, swapped by `rungRefl D w = D/2 − w`).
  - `spinAxis_values`: `spinAxis (4 − D) = 1 − spinAxis D`, and `spinAxis 0 = −½`, `spinAxis 2 = ½`, `spinAxis 4 = 3/2`.
  - `zero_dim_flip`: at `0D` the flip is `w ↦ −w`. Its fixed line is the imaginary axis `Re w = 0`, it sends `Re = ½` to the spin
    axis `−½`, and the rung function is `ζ(w)ζ(w + 1)`.
  - `rung_zeros_on_horizons`: from GRH, every zero of every rung function (with neither factor's argument a trivial zero or `1`)
    lies on `Re = ½` (the inner horizon, the same for every rung) or on `Re = spinAxis D` (the outer horizon).

Reading (not in Lean).
- **Why `½`: the inner line never moves.** The inner horizon `r₋ = ½` is the same on every rung, while the spin axis moves with
  `D`.
- **At `0D` everything is imaginary.** The flip's fixed line is the imaginary axis, and the two zero lines sit at `±½` on either
  side of it.
- **At the rest rung the lines coincide.** The spin axis meets the inner line, the hole is extremal, and the corner is `½`.
- **What the spin results are.** These are statements from GRH, which this repository reaches from the outside proof. They are
  not a new proof of it.

## The left-over half; every zero is a half-plane mode (`SpinReal.lean`, second part; Tom: "is the 7.2 3.5 the 1/2 is left over", "yes the 7/2 the left over is the RH")

Added to `SpinReal.lean`; `SpinReal.out` now has 19 printed theorems, all on `[propext, Classical.choice, Quot.sound]`.
- `leftover_half`: `spinAxis (2m + 2) = m + ½`, `m` planes and a half left over.
- `leftover_is_rest`: `spinAxis D = (D − 2)/2 + spinAxis 2`, with `spinAxis 2 = ½`.
- `leftover_glue`: `spinAxis (D₁ + D₂) = spinAxis D₁ + spinAxis D₂ + ½`; in planes, `planes(D₁ + D₂) = planes D₁ + planes D₂ + 1`.
- `hasDerivAt_cpow_real`, `half_plane_mode`: `−y² (y^s)'' = s(1 − s) y^s` for every `s` and `y > 0`.
- `mode_on_line`: on `Re s = ½`, `‖y^s‖ = y^{spinAxis 2} = √y` and `y^s = √y · e^{iγ log y}`.
- **From GRH**: `zeta_mode_of_grh`, `lfun_mode_of_grh`: every nontrivial zero of `ζ`, and every strip zero of `L(s, χ)` for
  primitive `χ`, is a mode with eigenvalue `¼ + γ²` (the rest-rung hole's spin squared) and amplitude `√y`.

Reading, written up in `paper/quantum_gravity_2026-11-22.md` §6: the half that belongs to no rotation plane is the critical
line, and each zero is it turning in imaginary time. Not shown: an operator whose spectrum is `¼ + γ²`; `half_plane_mode` holds
for every `s`, so the zeros are picked out by `ζ`, not by the Laplacian.

## The lattice states: ground `8`, transition `16`, excited `24` (`LatticeStates.lean`; Tom: "call 8 the ground state. 16 the transition and 24 the excited", "write that up please as quantum gravity implication and see what you can prove from what we have")

`LatticeStates.lean` (namespace `RH.LatticeStates`) is built by `build_latticestates.sh`, about 5 s, against `ErgoTemp` and the
lake build. `LatticeStates.out`: no errors, no `sorry`, all 7 printed theorems on `[propext, Classical.choice, Quot.sound]`.
- `states_free`: the rungs `8`, `16`, `24` are deconfined and definite.
- `defects_between`: in `[8, 24]` only `12` and `20` are not definite.
- `state_horizons`: horizons `½` and `7/2`, `15/2`, `23/2`.
- `state_kappa`: `κ₊ = 3/28`, `7/120`, `11/276`, the ground hottest.
- `state_entropy`: `S = 14π`, `60π`, `138π`.
- `state_gluing`: `16 = 8 + 8` and `24 = 16 + 8` add spin axes plus `½`; the rotation planes are `3`, `7`, `11`.
- `state_temperature`: the Hawking–Page temperatures are `9/2`, `129/8`, `2049/32`, the photon's `T₂` eigenvalues `9`, `129`, `2049`
  times `2^{1−D/4}`.

The write-up, with the readings and what is not shown, is `paper/quantum_gravity_2026-11-22.md`. Quick test
`plans_2026-11-01/e8fold/scratch/plaquette_axis.py`: every one of the 60,480 `E₈` plaquettes has axis `n = v + w + u` with
`|n|² = 12`, each root carries `n/3` along it, and the transverse parts form an `A₂` triangle at 120°.

## Odd Goldbach and the RH proof (quick tests in `scratch/`; Tom: "can you look at the proof and tell me what it has to do with odd prime conjecture", "no teh RH proof and the countine functino")

Outside status, read on 2026-11-22: `calr3/ternary-goldbach` (Lean 4, following Helfgott) proves every odd `n > 5` is a sum of three
primes, with no `sorry` and on the standard axioms, from two hypotheses stated in its `TernaryGoldbach/Statement.lean`.
- `PlattGRH`: GRH for primitive `χ` of conductor `q ≤ 3·10⁵` (odd) or `≤ 4·10⁵` (even), up to a height of order `10⁸/q`.
- `BinaryGoldbachInput`: even Goldbach up to `4·10¹⁸`.

Its `ternary_goldbach_large_of_hypotheses` gives every odd `n ≥ 10²⁷` from `PlattGRH` alone.

- **Lean quick test** (`scratch/PlattFromGRH.lean`, `.out`; namespace `RH.GoldbachInput`, standard axioms):
  - `plattGRH_of_everyCharacter`: `PlattGRH`, copied word for word, follows from the GRH root statement
    `RH.AlpoClose.EveryCharacter` (through `RH.GRHWire.grhChi_of_everyCharacter`).
  - `plattGRH_of_vWin_hyps`: the same from the outside proof's two inputs.
  - So with the outside GRH the ternary-Goldbach proof needs only the even-Goldbach computation, and nothing at all for `n ≥ 10²⁷`.
    The two trees are not joined: their theorem is not imported here.
- **The counting function.**
  - RH is von Koch's `π(x) = li(x) + O(√x log x)`. It puts a prime in every `(x − (22/25)√x log x, x]` for `x ≥ 4` (Carneiro et
    al. 2019).
  - The record has this only as PNT+'s cited `CarneiroEtAl2019RH.has_prime_in_interval` (`sorry`, intake
    `thesis_rh/lean_rh_final/PrimeNumberTheoremAnd/SecondarySummary.lean`). Its own counting-function bound is the integrated
    `RH.PsiOne.psiOne_bound` (`Ψ₁ = O(u^{3/2})` under GRH), not the pointwise bound.
  - PNT+'s door `Goldbach.even_to_odd_goldbach` turns primes in short intervals plus even Goldbach to `H` into odd Goldbach
    further up.
- **Python quick test** (`scratch/goldbach_bootstrap.py`, `.out`).
  - Iterating that door with the RH interval and `H = 4·10¹⁸` reaches odd Goldbach to about `3.46·10³³` (fixed point).
  - That is past Helfgott's analytic range `10²⁷`, but it uses the same even-Goldbach computation.
  - For odd `n ≤ 10²⁷` the RH interval needs even Goldbach only to about `1.73·10¹⁵` (`0.88 √n log n` at `n = 10²⁷`). That is a
    smaller computation, but still one.
- Not shown: no Lean proof of von Koch's pointwise bound or of the short-interval prime from RH is in the record; the circle
  method is not in the record.

## Even Goldbach from the odd proof (quick tests in `scratch/`; Tom: "hey we have the plat goldback proof can we get the even")

Outside status, searched 2026-11-23: binary Goldbach is open.
- The 2026 claims (arXiv 2611.09007, an SSRN preprint) are not refereed, and no Lean proof is reported.
- It is verified to `4·10¹⁸` (Oliveira e Silva, Herzog, Pardi 2014). That computation is calr3's `BinaryGoldbachInput`.
- What GRH is known to give:
  - every even `n ≤ N` except `O(N^{1/2+ε})` of them is a sum of two primes (Hardy–Littlewood 1924);
  - every even `n` is two primes plus at most 7 powers of 2 (Heath-Brown–Puchta 2002).

- **Lean quick test** (`scratch/EvenFour.lean`, `.out`; `RH.GoldbachInput`, Mathlib only, standard axioms; calr3's
  `IsSumOfThreePrimes`, `IsSumOfTwoPrimes`, `Statement` and `TernaryGoldbachFrom` copied word for word).
  - `four_of_ternary`: odd Goldbach (`Statement`) gives every even `n ≥ 8` as a sum of four primes.
  - `two_or_four_of_ternary`: it gives every even `n ≥ 4` as two primes (`4`, `6`) or four.
  - `four_of_ternaryFrom`: odd Goldbach from `C` gives every even `n ≥ C + 3` as four primes.
    - calr3 proves `ternary_goldbach_large_of_hypotheses : PlattGRH → TernaryGoldbachFrom (10 ^ 27)`, and
      `plattGRH_of_everyCharacter` gives `PlattGRH`.
    - So `EveryCharacter` gives every even `n ≥ 10²⁷ + 3` as four primes, with no computation.
    - Not joined: calr3's theorem is not imported.
  - `ternary_of_binary`: the door runs the other way. Binary Goldbach gives odd Goldbach (`n = (n − 3) + 3`), so the even
    statement is the stronger one.
- **Why the proof stops at three primes, measured** (`scratch/even_barrier.py`, `.out`).
  - Setup: `N = 2¹²…2²¹`, exact on a grid of `4N` points (Parseval checked to `1e-16`). `S(α) = Σ_{p≤N} log p e(pα)`.
  - Arcs: major is `|α − b/q| ≤ P/(qN)` with `q ≤ P`; the rest is minor.
    - Two sizes: `P = N^{1/4}` (what is reached without GRH) and `P = √N/4` (the size GRH allows).
    - The main terms are the major-arc parts. At `N = 2²¹` they match Hardy–Littlewood's `𝔖(n)n` to within 0.5 %.
  - Odd: the minor part of `r₃(n)` is at most `sup_minor|S| · ∫_minor|S|²`. `R3` is that bound over the smallest main term
    on `[N/2, N]`; below 1 proves every odd `n` there a sum of three primes.
    - `P = √N/4`: `2.75` at `2¹²`, `0.98` at `2¹⁷`, `0.44` at `2²¹`.
    - `P = N^{1/4}`: still `4.3` at `2²¹`, as Helfgott's unconditional arcs need `n ≥ 10²⁷`.
  - Even: the only general bound on the minor part of `r₂(n)` is `∫_minor|S|²` (Parseval). That is about `0.7 N log(N/P)`,
    against a main term of about `N`.
    - `R2` (that bound over the smallest main term) goes `5.7 → 9.4` with `P = √N/4` and `6.4 → 13.3` with `P = N^{1/4}`.
    - It grows with `N` at both sizes. A larger `P` only lowers it to `log(N/P) ≥ ½ log N`.
  - What the minor arcs actually do at each `n`:
    - At `2²¹` (`P = √N/4`), the largest |minor part| / main part over even `n ∈ [N/2, N]` is `0.030`, about `300×` below the
      Parseval bound. The cancellation is in the numbers.
    - No theorem gives it at a single `n`: it is a correlation of primes at that `n`, and the zeros of `L`-functions do not
      control it.
  - What GRH-sized arcs do give: `Σ_n |minor part|² = ∫_minor|S|⁴`.
    - So at most `1.05·10⁻⁴·N` of the `n` could fail at `2²¹`, and the fraction falls with `N`.
    - That is the "almost all even `n`" theorem, never "every `n`".
- **The other reading: calr3's `BinaryGoldbachInput`.**
  - It is a computation over about `2·10¹⁸` even numbers. `native_decide` is banned, and the kernel cannot check that many.
  - What would shrink it is a smaller analytic range for odd Goldbach than `10²⁷`:
    - Full GRH (what `EveryCharacter` gives, not only Platt's finite part) allows the `√N`-sized arcs measured above.
    - Deshouillers–Effinger–te Riele–Zinoviev (1997) reach about `10²⁰` that way.
    - Below that range the input is still binary Goldbach up to the prime gaps (`0.88 √n log n` under RH).
  - The record has neither the GRH circle method nor the RH prime-gap bound in Lean.
- **Not shown.** No route from GRH to binary Goldbach is known, and none was found here. "Every even `n ≥ 4` is two primes"
  needs the per-`n` minor-arc cancellation measured above, and nothing in the record states it.

## Twin primes over `𝔽_q[t]`: Frobenius cycles up the tower, and the modular error terms (quick tests in `scratch/`; Tom: "just for twin primes can you actually check should be modular and the cycles towers")

Searched first: the record's towers (`RH.IcosianTower`, `RH.TowerCycle`, `RH.TowerDilation`) and cycles (`wilson_cycles`, the Ihara
cycle expansion) are about `2` up the icosian `ℤ₅`-tower and about closed paths in graphs. No pair `p, p + 2` occurs in them.
Over `𝔽_q[t]`, a squarefree `f` factors by the cycle type of Frobenius on its roots, and a twin pair is `f, f + 1` both
irreducible.
- **`scratch/twin_ff.py`** (`.out`), every monic `f` for `q ≤ 43`, degree `≤ 6`.
  - The twin count `N₂(q, n)` over `qⁿ/n²` tends to `1` up the tower. Divided by the twin singular series
    `∏_P (1 − 2/|P|)/(1 − 1/|P|)²` it is within a few percent from `q = 11`.
  - The cycle types of `f` and `f + 1` become independent and uniform on `S_n × S_n` (total variation about `0.75/q` at
    `n = 2`, `1.0/q` at `n = 3`; Bary-Soroker's monodromy `S_n × S_n`).
- **`scratch/twin_ff_exact.py`** (`.out`), exact at every prime `5 ≤ q < 400`.
  - Degree 2: `N₂(q, 2) = q(q − 2 + χ₋₄(q))/4` (by hand: discriminants `d`, `d − 4` both nonsquares; Jacobsthal). The error
    term is the character of `ℚ(i)`.
  - Degree 3: `N₂(q, 3) = q(q² − q − 2 + c(q))/9`.
    - `c(q) = a_q² − 2q = α² + ᾱ²` for `q ≡ 1 mod 3`, and `0` for `q ≡ 2 mod 3`.
    - `a_q` is the Frobenius trace of `y² = x³ + 16`: conductor `27`, the Fermat cubic, CM by `ℤ[ω]`.
    - So the error is the weight-3 CM form of `ℚ(√−3)`, bounded by `2q` by the curve's RH (Weil).
- **Reading.** Over `𝔽_q[t]` the twin-prime error terms are modular: a CM character or form, whose size is set by RH for a curve.
  Up the tower `𝔽_{q^k}`, the degree-3 error is `α^{2k} + ᾱ^{2k}`, a Frobenius cycle.
- **Not shown.** Nothing over `ℤ`. There, the twin count has no finite set of Frobenius eigenvalues and no tower to take a limit
  in. The degree `n → ∞` at fixed `q` is the analogue of `ℤ`; Sawin–Shusterman (2022) prove it for `q` large in terms of its
  characteristic, not done here.
