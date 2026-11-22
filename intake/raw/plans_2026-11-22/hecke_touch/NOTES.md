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
