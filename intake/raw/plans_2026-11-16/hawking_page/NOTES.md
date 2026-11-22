# hawking_page — notes (2026-11-16)

Tom: the link `https://hexagonmath.org/2611.00175v1`; "since our RH is based on tiny blackholes in dimensions and phase seems
to mimic here"; "D4 s3 D8 s7"; "its not a coinciendece lelts get it in you are missing the so what"; "the operator is here";
"don't forget the twist from d4->d8 s3 -> s7"; "make sure to explain on this write it down don't compress of flatten insights"; "keep proving"; "Primes as a trace", "d-1/2?";
"tested with the conformal three-form isn't this 6 form?"; "yeah but s7 is two copies of s3 glued"; "Yes, glue them"; "what are you missing
from the paper or in the lean"; "s7 = e8"; "E₈ lattice letters"; "Prove all shells"; "deploy an opus
worker to do that"; "lets keep exploring the paper adn the math please"; "what is most excisting";
"Test the duality".

Each statement below is tagged: **[Lean]** = a theorem of `HawkingPage.lean` (name given), **[sealed]** = a statement already in
the build, **[by hand]** = computed here and not in Lean, **[reading]** = an interpretation, not tested.

`HawkingPage.lean`: namespace `RH.HawkingPage`, 112 theorems, no `sorry`, standard axioms; sealed whole as
`Vendor.Whole.Nov16.HawkingPage` (`scripts/seal_whole.py seal HawkingPage`, in `lake build Vendor`). `HawkingPageTests.lean`
(same namespace, imports the sealed module, 23 theorems, standard axioms, `lake env lean`; intake, not built, no route) holds
the tests no door applies: the single three-form on `S⁷` (`z8…`, §5), the scalar's gluing rule (`glued…`, `cap_join`, §5b),
the near-BPS sector functions (`sectors_…`, `golden_sector_kerr`, `su2_quartic`, `sector_rungs`, §5d), the six shell counts
(`e8_glue_counts_…`) and `z4_parity_split` (§5c). A **[Lean]** tag on one of those names means the tests file. The route file imports the sealed `Vendor.Whole.Nov07.KerrComplexTime`,
`Definitions.Def_RH_Triangle_HornWick`, the two sealed D-ladder zero-set theorems, the sealed `rungDefinite_four`, and the
sealed `rh_iff_floor_ge_flips` and `archKernel_eq_two_thetaDeriv`.

---------------------------------------------------------------------------------------------------------------------------------

## 0. The source

hexagon:2611.00175v1, "The Hawking–Page transition at weak coupling" (author line: Claude, Anthropic; 36 pages; PDF at
`literature/papers/2611.00175v1.pdf`, untracked). Read end to end, every page.

What it is: a perturbative physics computation, not a theorem. `N = 4` super Yang–Mills with gauge group `SU(N)` on `S³ × ℝ`,
large `N`, small 't Hooft coupling `λ`. The objects:

* `U` = the holonomy of the gauge field around the thermal circle; `uₙ = tr Uⁿ / N` its moments; `u₁` is the Polyakov loop.
  The `uₙ` are the Fourier coefficients of the eigenvalue density `ρ(θ) ≥ 0` of `U` on the circle (eq. 12).
* Free theory (eq. 13): `S_eff = N² Σₙ (1 − zₙ(x))/n · |uₙ|²`, `x = e^{−β}`. The `1` is the repulsion of the eigenvalues (the
  Haar measure), the `−zₙ` is the attraction produced by the matter; "the repulsion is fixed and the attraction grows with
  temperature". `zₙ(x) = z_B(xⁿ) + (−1)^{n+1} z_F(xⁿ)` (eq. 11).
* Hagedorn temperature: the first mode to go soft is `n = 1`, at `z(x) = 1`. The confined partition function `∏ₙ (1 − zₙ)⁻¹`
  has a pole there.
* With interaction the action near the transition is `m₁² |u₁|² + b |u₁|⁴` (eq. 3), `m₁² = 1 − z + O(λ)`. The sign of `b`
  decides the order of the transition. The paper's result: `b = −36.94(1) g⁴ = −1.481·10⁻³ λ²`, negative, so one first-order
  transition at `T_c` slightly below `T_H`.
* Three saddles and three temperatures (table 2, eq. 67): the confined one `u₁ = 0` (thermal AdS); an unstable one at
  `u_s = √(m₁²/2|b|)` (the small black hole); a gapped one at `|u₁| ≃ ½ + √|b|/4` (the large black hole).
  `T_min < T_c < T_H`: below `T_min` only the confined saddle; at `T_min` the small and large black holes are born together
  at `|u₁| = ½`; at `T_c` the large one takes over; at `T_H` the small one merges with the confined saddle (`u_s → 0` as
  `m₁² → 0`), which then stops being a minimum. `T_H = T_H⁽⁰⁾(1 + 2g² − 11.50 g⁴)`, `T_c = …(− 13.84 g⁴)`,
  `T_min = …(− 16.18 g⁴)`.
* The operator: on `ℝ × S³` the Hamiltonian is the dilatation operator `D = D₀ + g² D₂ + g⁴ D₄ + …`, and the partition
  function at fixed holonomy is `Z[U] = Tr(x^D Û)` (eq. 27). `D₂` is known completely (Beisert): on two letters it is
  `Σ_j 2h(j) P_j`, `h(j) = Σ_{k ≤ j} 1/k` the harmonic numbers, `P_j` the projector onto the module `V_j` of `psu(2,2|4)`
  (eqs. 31–33).

The paper's own caveats: the coefficients of one series (piece (b) from `y⁷` on) come from a single code; one class of pure
Yang–Mills three-loop diagrams disagrees with the 2005 computation of Aharony et al. (unresolved; too small to change the
sign); the two-loop Hagedorn check was not blind. `ζ` enters the paper only as `ζ₃` in self-energies. There is no statement
about zeros anywhere in it.

---------------------------------------------------------------------------------------------------------------------------------

## 1. The numbers that started it: the Hagedorn point is the photon rung

**The paper's side.** In `y = √x = e^{−β/2}` the single-letter partition function is `z(y) = 2y²(3 − y)/(1 − y)³` (eq. 9). The
Hagedorn condition `z = 1` is the cubic `y³ − 3y² − 3y + 1 = (y + 1)(y² − 4y + 1) = 0`, root `y_H = 2 − √3` (eq. 14).
**[Lean]** `z_yH : z yH = 1`, `yH_quad : yH² − 4 yH + 1 = 0`.

**Our side.** Fold rung `D` is the Kerr black hole with `M = D/4`, `a = √(D − 1)/2`: horizons `r₋ = ½` and `r₊ = (D − 1)/2`,
surface gravities `κ₋ = (D − 2)/D`, `κ₊ = (D − 2)/(D(D − 1))`, ratio `κ₋/κ₊ = r₊/r₋ = D − 1`. **[sealed]**
`RH.KerrComplexTime.foldKerr_horizons`, `foldKerr_kappa`, `foldKerr_ratio`. The photon rung is `D = 4`: `κ₋ = ½`, `κ₊ = 1/6`,
ratio `3` (`foldKerr_photon_rung`).

**The match.**
* `((1 + y_H)/(1 − y_H))² = 3 = κ₋/κ₊` at `D = 4`. **[Lean]** `hagedorn_eq_rung_ratio`. It holds because `y² − 4y + 1 = 0`
  gives `(1 + y)² = 6y` and `(1 − y)² = 2y`, quotient `3`.
* `y_H + 1/y_H = 4 = 2/κ₋` at `D = 4`, i.e. `cosh(β₀/2) = 2`, `sech(β₀/2) = ½ = κ₋`. **[Lean]** `yRung_add_inv` at `D = 4`
  with `yRung_four`. The `½` is the same `½` the kerr notes call "the rate of the pole weight `cosh(t/2)`".

**Why it is not a coincidence of small numbers: it is one case of a rule that holds on every rung.** Put
`t = (1 + y)/(1 − y) = coth(β/4)`. Then **[by hand; the consequence is Lean]**

    z = (t − 1)²(t + 2)/2 = (t³ − 3t + 2)/2,        z − 1 = t (t² − 3)/2.

So the Hagedorn condition is `t² = 3`, or `t = 0` (`y = −1`, the root of the cubic the paper sets aside; on the ladder it is
`D = 1`, `RH.HawkingRungs.hagedorn_one`, 2026-11-22). On rung `D` the natural value is `t = √(D − 1) = √(r₊/r₋) = e^{touch_D}`
(§2), and then

    1 − z = √(D − 1) · (4 − D)/2          **[Lean]** `polyakovMass_rung`.

Two more forms of the same formula, both **[Lean]**:

* `polyakovMass_cap`: `1 − z(y_D) = ∫₀^{√(D−1)} (1 − s²) ds / ∫₀¹ (1 − s²) ds`. The mass of the Polyakov loop is a normalised
  cap integral: it is `1` when the upper limit is `1` (zero temperature); beyond `s = 1` the integrand is negative, and the
  mass falls back to `0` at `√3`. `(1 − s²) ds` is the measure of a sphere projected on an axis (`s = cos θ`), and `s > 1` is
  the imaginary angle `s = cosh u`: the cap continued past the pole of the sphere **[reading]** for the last clause.
* `polyakovMass_cos`: with `√(D − 1) = 2 cos φ`, `1 − z(y_D) = −cos 3φ` (`z − 1 = T₃(√(D − 1)/2)`, Chebyshev). Zero
  temperature is `φ = π/3` (`−cos π = 1`), the Hagedorn point is `φ = π/6` (`−cos(π/2) = 0`): the mass of the Polyakov loop
  is a triple-angle cosine, and the confined phase is `π/6 < φ < π/3`.

The `3` in `t² = 3` is `D − 1` at `D = 4`: the horizon ratio of the photon rung, and also the dimension of `S³`, the sphere
the theory lives on. Tom's dictionary "D4 s3, D8 s7" is rung `D` ↔ the sphere `S^{D−1}` in `ℝ^D`: `D − 1 = 3` for `S³`,
`D − 1 = 7` for `S⁷`. **[reading]** for the sphere-dimension clause; the rung clause is Lean.

**Where the cubic comes from: the letter count.** **[Lean]** `letters_hasSum`: for `|y| < 1`,
`z(y) = Σ_{k ≥ 2} 2(k² − 1) y^k` (the `k = 1` term is zero): there are `2(k² − 1)` letters at energy `k/2`. (Proof: `2(k² − 1)` at
`k = n + 2` is `4·C(n + 2, 2) + 2·C(n + 1, 1)`, and Mathlib's binomial–geometric series.) Field by field, from the paper's
table 1 **[by hand]**:
* scalars: `6 n²` at energy `n`; gauge field: `2(n² − 1)` at energy `n`; together at `k = 2n`: `6(k/2)² + 2((k/2)² − 1) =
  2(k² − 1)`. Bosons sit at even `k`.
* fermions: `8(m + 1)(m + 2)` at energy `m + 3/2`; at `k = 2m + 3`: `(m + 1)(m + 2) = (k² − 1)/4`, so `2(k² − 1)`.
  Fermions sit at odd `k`.

So the count is the same function `2(k² − 1)` on both parities: supersymmetry makes the letter count uniform in `k`. And it
is the pure-gluon count `2(n² − 1)` with `n` replaced by `k`: `z_{N=4}(x) = z_{glue}(√x)`. That is why the paper's pure
Yang–Mills Hagedorn point is `x_c = 2 − √3` and the `N = 4` one is `y_H = √x_H = 2 − √3`: the same number, one in `x`, one
in `√x`. `k²` is the dimension of the degree-`(k − 1)` harmonics on `S³` (the representation `(j, j)` of
`SU(2) × SU(2)` with `2j + 1 = k`), the `2` is the two transverse polarisations, the `−1` removes the constant mode. With a
general count `c(k² − 1)` the condition is `c (t − 1)²(t + 2) = 4`; only `c = 2` gives `t² = 3`.

---------------------------------------------------------------------------------------------------------------------------------

## 2. Temperature is the angle at which the ergospheres touch

For every rung `D > 2`, define the rung's Boltzmann variable

    yRung D = (√(D − 1) − 1)/(√(D − 1) + 1).

* **[Lean]** `yRung_eq_tanh_touch`: `yRung D = tanh(touch_D / 2)`, where `touch_D = ½ log(r₊/r₋) = ½ log(D − 1)` is the
  imaginary polar angle at which the rung's two ergosurfaces meet (**[sealed]** `ergo_touch`, `foldKerr_touch`: at `θ = i·touch`
  both ergosurfaces sit at `r = M`, the fixed point of the flip `r ↦ 2M − r`). So `e^{−β_D/2} = tanh(touch_D/2)`: the paper's
  inverse temperature and our touching angle are one variable.
* **[Lean]** `yRung_add_inv`: `y_D + 1/y_D = 2/κ₋(D) = 2D/(D − 2)`, i.e. **`sech(β_D/2) = κ₋(D)`**: the inner horizon's
  surface gravity is the hyperbolic secant of half the inverse temperature of the gauge theory.
* **[Lean]** `sech_betaRung`, `tanh_betaRung`: with `betaRung D = −2 log(yRung D)` (so `y_D = e^{−β_D/2}`),
  **`κ₋ = sech(β_D/2)` and `Ω₋ = tanh(β_D/2)`**: the inner horizon's surface gravity and angular velocity are the hyperbolic
  secant and tangent of half the inverse temperature. The sealed `foldKerr_phase` says `κ₋ + iΩ₋` is a pure phase `e^{iθ_D}`,
  `D = csc²(θ_D/2)`; so `cos θ_D = sech(β_D/2)`, `sin θ_D = tanh(β_D/2)`: the rung's phase angle is the Gudermannian of half
  the inverse temperature, `θ_D = gd(β_D/2)` (the last identification is the definition of `gd`, by hand). Photon rung: `θ = π/3`,
  `β₀/2 = gd⁻¹(π/3) = log(2 + √3)`, which is the paper's `β₀ = log(7 + 4√3) = 2.6339158` (eq. 15).
* The two temperatures run the same way: the Kerr inner temperature is `κ₋/(2π)`, the gauge temperature is `1/β`, and
  `sech(β/2) = κ₋` is increasing in both. Extremal rung `D → 2`: `κ₋ → 0`, `β → ∞`, `y → 0`: zero temperature on both sides
  (`rung_temp_tendsto_extremal` in `flip_temperature`: "extremal, no flips"). `D → ∞`: `κ₋ → 1`, `β → 0`.
* **[Lean]** `yRung_four : yRung 4 = yH`. The photon rung is the Hagedorn point.

---------------------------------------------------------------------------------------------------------------------------------

## 3. The mass of the Polyakov loop along the ladder, and what RH is in this language

**[Lean]** `polyakovMass_rung`: `m₁²(D) = 1 − z(yRung D) = √(D − 1)·(4 − D)/2`.

Read it on the corner line. The rung's corner line is `Re w = σ = D/4` (**[sealed]** `foldKerr_corner`), and
`RungDefinite D` says `rungM D (D/4 + it) = ζ(D/4 + it)·ζ(1 − D/4 + it) ≠ 0` for all `t` (definitions in
`Def_RH_Triangle_FoldOrbits`; the second argument is `w − D/2 + 1` at `w = D/4 + it`). So for `½ < σ < 1` the rung is definite
exactly when `ζ` has no zero on `Re = σ` (and its mirror `1 − σ`). In `σ`:

    m₁² = 2 √(4σ − 1) · (1 − σ).

| | `D` | corner `σ` | `y` | `m₁²` | gauge theory | Kerr rung |
|---|---|---|---|---|---|---|
| bottom | `→ 2` | `→ ½`, the critical line | `→ 0` | `→ 1` | zero temperature | extremal, `κ₋ → 0` |
| inside | `2 < D < 4` | `½ < σ < 1`, the critical strip's right half | `0 < y < 2 − √3` | `> 0` | confined, below Hagedorn | cooler than the photon rung |
| edge | `4` | `1`, the line of the pole | `2 − √3` | `0` | the Hagedorn point | the photon rung |
| above | `> 4` | `> 1` | `> 2 − √3` | `< 0` | deconfined (free theory) | hotter than the photon rung |

* **[Lean]** `confined_iff : z(yRung D) ≤ 1 ↔ D ≤ 4`, `confined_strict_iff : z(yRung D) < 1 ↔ D < 4`,
  `hagedorn_iff_photon_rung : z(yRung D) = 1 ↔ D = 4`, and in the rung's own temperature `confined_iff_temp` (on the sealed
  `foldKerr_temp_le_photon_iff`).
* **The mass of the Polyakov loop vanishes exactly where the corner line reaches `Re w = 1`.** **[Lean]** for the formula.
  **[reading]** The Hagedorn pole of the confined partition function `∏(1 − zₙ)⁻¹` and the pole of `ζ` at `w = 1` are the same
  point of the ladder: the record's "photon = pole" is the paper's "the mode `u₁` goes massless". On the paper's side the
  pole means the number of single-trace states grows like `e^{β₀E}`; on ours the pole of `ζ` is the density of primes.
* **The Hagedorn rung itself is already proved.** **[Lean]** `hagedorn_rung_definite`, from the **[sealed]**
  `RH.FoldOrbits.rungDefinite_four`: at `D = 4` the corner line is `Re w = 1`, and `ζ` has no zero there (the prime number
  theorem's fact). So the edge of the confined phase is known.
* **The door.** **[Lean]**
  - `riemannHypothesis_of_confined_rungs`: if every rung with `z(yRung D) ≤ 1` is definite, then RH.
  - `rh_iff_confined_rungs`: RH iff every confined rung is definite.
  - `rh_iff_strictly_confined_rungs`: **RH iff every rung on which the Polyakov loop's mass is strictly positive is
    definite.** The boundary case is `hagedorn_rung_definite`.
  All three stand on the sealed `RH.KerrComplexTime.rh_iff_corner` (RH iff `RungDefinite D` for `2 < D ≤ 4`).
* **What RH says in the paper's words.** RH is a statement about the interior of the confined phase and nothing else: on
  every rung where `u₁` is massive (`m₁² > 0`), the corner line carries no zero. The edge (`m₁² = 0`) is a theorem. The
  deconfined side (`m₁² < 0`) is outside RH and is decided: the lattice rungs `D = 8k` are definite and `D = 8n + 12` are not
  (**[sealed]** `lattice_rungs`, `rungDefinite_of_gt_four`, `not_rungDefinite_twelve_add`; **[Lean]** `deconfined_iff`:
  `1 < z(yRung D) ↔ 4 < D`, and `lattice_rungs_deconfined`: every lattice rung is deconfined, with its definiteness as sealed). The zeros themselves live at the
  zero-temperature end, `σ = ½`, `m₁² = 1`, the extremal rung `D = 2` (excluded from the statement: `rungM 2 = ζ²` has its
  zeros on its own corner line). Sweeping from the Hagedorn point down to zero temperature is the kerr notes' "cooling the
  photon black hole to extremal sweeps the corner from `Re w = 1` down to `½`, and RH is that the sweep meets no zero".
* **What is open is unchanged.** `RungDefinite D` for `2 < D < 4` is RH itself (the same content as `rh_iff_corner`,
  `FoldStep`, `widen_core`). The door renames the range as a phase of a gauge theory on `S³` and identifies its edge with the
  Hagedorn point; it proves no new rung definite.

**What the paper's actual result would mean here.** **[reading, not tested, no Lean]** The paper's new number is `b < 0`: with
interaction the confined saddle stays a local minimum all the way to `T_H` (as long as `m₁² > 0`) but stops being the dominant
one at `T_c < T_H`, in a window `(T_H − T_c)/T_H = |b|/(6β₀)` just below the Hagedorn point; the small black hole `u_s` exists
exactly in the window and merges into the confined saddle at `T_H`. In the dictionary of this section the window sits just
left of `σ = 1`, where the classical zero-free region of `ζ` also sits, and "the small black hole shrinks to nothing at the
Hagedorn point" is `u_s → 0` as the corner reaches the pole's line. To turn that into a statement one needs the counterpart
of the coupling `λ` on our side (what deforms the free letter count), and none is identified. Without it, `b < 0` is used by
no Lean statement here. This is the piece that would make the paper's computation, and not only its free theory, bear on the
rungs.

**The free action against the record's floor − flips.** **[reading, not tested]** The paper's free action
`Σ (1 − zₙ)/n |uₙ|²` is a Fourier-diagonal quadratic form on the moments of a non-negative density, a fixed positive part
(`1`, the Haar repulsion) minus a part that grows with temperature (`zₙ`, the matter). The record's
`rh_iff_floor_ge_flips` (sealed) is RH as `flipTerm x g ≤ floorTerm g` on pole-free windows: a fixed archimedean floor against
prime flips that grow with the level. The shape is the same, with `u₁` in the role of the pole moment (the one direction that
does go negative). No map between the two forms is written.

---------------------------------------------------------------------------------------------------------------------------------

## 4. The operator

The paper's Hamiltonian on `ℝ × S³` is the dilatation operator `D = D₀ + g²D₂ + g⁴D₄`, and everything in §1–§3 is the
thermal trace `Tr(x^D Û)` of its free part. Two facts tie its two known pieces to objects of the record.

**Free part `D₀`: its spectral zeta is made of `ζ`.** `D₀` on the single letters has eigenvalue `k/2` with multiplicity
`2(k² − 1)` (§1, by hand). **[Lean]** `letters_dirichlet`: for `Re s > 3`,

    Tr D₀^{−s} = Σ_k 2(k² − 1)·(k/2)^{−s} = 2^{s+1} (ζ(s − 2) − ζ(s)).

Termwise this is `letter_term`. Note what it is and is not: it is a difference of two zetas, shifted by `2`; the rung
function is a product, `rungM D w = ζ(w)ζ(w − D/2 + 1)`. The pair `{ζ(s), ζ(s − 2)}` is the pair of rung 6
(`ζ(w)ζ(w − 2)`), not of rung 4 (`ζ(w)ζ(w − 1)`). Zeros of the difference are not zeros of `ζ`. So `D₀` is an explicit
self-adjoint operator whose spectral zeta is built from `ζ`, but its spectrum is `{k/2}`, not the zeros.

**One-loop part `D₂`: its eigenvalue function is the archimedean kernel.** On the two-letter module `V_j` the complete
one-loop operator has eigenvalue `2h(j)` (paper eq. 32; e.g. Konishi: `j = 2`, two links, `2·2h(2)·λ/8π² = 3λ/4π²`).
* **[Lean]** `digamma_nat_add_one`: `ψ(j + 1) = h(j) − γ` (induction on Mathlib's `digamma_apply_add_one`, `digamma_one`).
* Define the continuation in the spin `oneLoop j = 2(ψ(j + 1) + γ)`; **[Lean]** `oneLoop_nat`: at integer `j` it is the
  paper's `2h(j)`.
* **[Lean]** `archKernel_eq_oneLoop`: the record's archimedean kernel `k(τ) = Re ψ(¼ + iτ/2) − log π`
  (`RH.HornWick.Arch.archKernel`; `k = 2θ′`, the Riemann–Siegel phase derivative, sealed `archKernel_eq_two_thetaDeriv`)
  satisfies

      k(τ) = ½ Re oneLoop(−¾ + iτ/2) − γ − log π.

So the same function `h` gives the paper's operator at integer spin and the record's floor on the line
`j = −¾ + iτ/2`. In the spectral variable `s = ½ + iτ` the line is `j + 1 = s/2`: the spin plus one is half the spectral
parameter. **[by hand]** At a zero `ρ` that is `j + 1 = ρ/2`, the scattering resonance of the modular surface (sealed
`isPole_phi_iff`: `ζ`'s zeros are the resonances `s = ρ/2`, on `Re = ¼` under RH): the one-loop spin sits at the resonance.
This is why "the operator is here" is a concrete statement and not an analogy: the floor term of `rh_iff_floor_ge_flips`
(`floorTerm = (2/π)∫ĝ²θ′`) is the one-loop dilatation eigenvalue read at complex spin, and the Hagedorn condition of the free
part is the photon rung.

**The operator in a door.** **[Lean]** `floorTerm_eq_oneLoopFloor`: the sealed thermal floor
`floorTerm g = (2/π)∫₀^∞ ĝ² θ′` equals

    oneLoopFloor g = (1/π) ∫₀^∞ ĝ(τ)² · (½ Re oneLoop(−¾ + iτ/2) − γ − log π) dτ,

the window's pairing with the one-loop eigenvalue at complex spin (through the sealed `archKernel_eq_two_thetaDeriv` and
`thesis_archKernel_eq_oneLoop`, the same identity for `RH.Thesis.archKernel`). **[Lean]** `rh_iff_flips_le_oneLoopFloor`:
**RH iff on every window with zero pole moment, at every level, the prime flips are at most that pairing**,
`flipTerm x g ≤ oneLoopFloor g` (on the sealed `rh_iff_floor_ge_flips`). So the operator is now inside a statement equivalent
to RH: one side is the one-loop dilatation operator's eigenvalue function, the other is the primes. The open input is
unchanged (it is `rh_iff_floor_ge_flips`'s); what is new is that the floor is named as an operator's eigenvalue.

What this does not do: `archKernel_eq_oneLoop` is an identity between two definitions through `ψ`; no operator on a Hilbert
space is built in Lean, the modules `V_j` and the projectors `P_j` are not formalised, the continuation from integer `j` to
the line is ours (the paper uses integer `j` only), and nothing here is a self-adjoint operator with the zeros as its
spectrum (row 4 of the hypotheses table in `dag/STATE.md` still stands). What it adds: a candidate with all three pieces
explicit, where before the record had the floor only as a kernel: the free part (letters on `S³`, `Tr D₀^{−s}` above), the
one-loop part (the harmonic-number operator, equal to the floor at complex spin), and the two-loop part `D₄` whose
double-trace piece is what the paper computes (`q₄ = −2.234(3)`). Not tested: whether the prime side (`flipTerm`, the comb
`Σ Λ(n) n^{−1/2} cos(τ log n)`) is any trace of this operator.

---------------------------------------------------------------------------------------------------------------------------------

## 4b. The primes as a trace, and the line `(D − 1)/2`

§4 put the operator on the floor side of `rh_iff_floor_ge_flips`. This is the other side.

**The prime letters.** Take the primes as letters, the letter `p` with energy `log p`; the state `n = p^m` is the letter `p`
wound `m` times around the thermal circle, exactly as the paper's `zₙ(x) = z(xⁿ)` is a letter wound `n` times.
* **[Lean]** `zeta_confined` (Mathlib's Euler product): for `Re s > 1`, `ζ(s) = ∏_p (1 − p^{−s})⁻¹`. This is the paper's
  confined partition function `∏ₙ (1 − zₙ)⁻¹`, with one mode per prime and attraction `z_p = p^{−s}`: **`ζ` is the confined
  phase of the prime letters at inverse temperature `s`.** Every mode is massive for real `s > 0` (`1 − p^{−s} > 0`); the
  pole at `s = 1` is not one mode going soft, it is the product over all modes diverging (the density of primes) **[reading]**
  for the last sentence.
* **[Lean]** `primeEnergy` (Mathlib): `Σ Λ(n) n^{−s} = −ζ′(s)/ζ(s)`: the von Mangoldt series is `−d/ds log` of that partition
  function, the energy of the prime letters at inverse temperature `s`.
* **[Lean]** `vonMangoldt_prime_pow`: `Λ(p^m) = log p`: the letter wound `m` times carries the energy of the letter, `log p`,
  not `m log p`. This is the trace of `H e^{−m s H}` over the letters (`H p = log p`), one term per winding `m`, which is how
  `−d/ds` of `Σ_m (1/m) Tr e^{−msH}` reads **[by hand]** for the last identification.

**The record's flips are that trace, cut at the level.**
* **[Lean]** `primeTrace x τ = Σ_{n ≤ x} Λ(n) n^{−(½ + iτ)}`, and `primeSym_eq_re`: the sealed flip kernel
  `P_x(τ) = Σ_{n ≤ x} Λ(n) n^{−1/2} cos(τ log n)` is `Re primeTrace x τ` (through `prime_weight`: the Boltzmann weight of the
  state `n` at inverse temperature `½ + iτ` has real part `cos(τ log n)/√n`). `primeTrace_primePowers`: only wound prime
  letters (`n = p^m ≤ x`) contribute.
* So the flips are the energy of the prime letters at the **complex inverse temperature `½ + iτ`**: the critical line is
  inverse temperature `½`. In the paper's variable `y = e^{−β/2}` the weight `n^{−1/2} = e^{−(log n)/2}` is `y^E` at `β = 1`,
  `E = log n`: the same half-unit Boltzmann factor the paper introduces for the fermions **[reading]** for this sentence.
* The series itself does not converge at `Re s = ½`; only the truncation at level `x` exists there. That truncation is the
  record's level. `primeEnergy` and `zeta_confined` are statements in `Re s > 1`; nothing here continues the trace to the line.

**The door with a trace on one side and the operator on the other.** **[Lean]** `flipTerm_eq_primeFlips` and
`rh_iff_primeTrace_le_oneLoop`: **RH iff on every window with zero pole moment, at every level,**

    (2/π) ∫₀^∞ ĝ(τ)² · Re primeTrace x τ dτ  ≤  (1/π) ∫₀^∞ ĝ(τ)² · (½ Re oneLoop(−¾ + iτ/2) − γ − log π) dτ.

Left: the energy trace of the prime letters at inverse temperature `½ + iτ`, cut at the level. Right: the eigenvalue of the
one-loop dilatation operator at spin `−¾ + iτ/2`. The open input is unchanged (it is `rh_iff_floor_ge_flips`'s). What is
not shown: that the two sides are traces of one operator on one space. The prime letters (energies `log p`) and the letters
of `S³` (energies `k/2`, §4) are different spectra; the only bridge written is that both `Tr D₀^{−s}` and `ζ` are built
from the integers.

**`(D − 1)/2`: the second copy of the primes.** On rung `D` the function is `ζ(w)ζ(w − D/2 + 1)`.
* **[Lean]** `rung_logDeriv`: for `Re w > 1` and `Re(w − D/2 + 1) > 1`,
  `−(rungM D)′/rungM D (w) = Σ Λ(n) n^{−w} + Σ Λ(n) n^{−(w − D/2 + 1)}`: **on rung `D` the prime letters come in two copies,
  the second shifted by `D/2 − 1`**, the same number as the degree of the form and the exponent of the cap integral (§5).
* **[Lean]** `prime_weight_norm`, `shifted_prime_weight_norm`: the first copy has the weight `n^{−1/2}` on `Re w = ½`, and
  **the shifted copy has the weight `n^{−1/2}` on `Re w = (D − 1)/2`** (`spinAxis D`). The rung's two lines are its two
  horizons (`r₋ = ½`, `r₊ = (D − 1)/2`, sealed `foldKerr_horizons`): each horizon is the line on which one copy of the primes
  is at inverse temperature `½`. That is the `(d − 1)/2`: `3/2` on rung 4, `7/2` on rung 8.

---------------------------------------------------------------------------------------------------------------------------------

## 5. The twist

**In the paper.** The letters split by parity of `k`: bosons at even `k` (integer energy), fermions at odd `k` (half-integer
energy), `2(k² − 1)` of each (§1). A letter winding `n` times around the thermal circle carries the sign `(−1)^{n+1}` if it is
a fermion (eq. 11). So the first moment `u₁` sees the letters untwisted, `z₁ = z_B + z_F = z(y)`, and the second moment `u₂`
sees them twisted by the fermion sign, at doubled `β`:

    z₂(x) = z_B(x²) − z_F(x²) = Σ_k (−1)^k 2(k² − 1) (y²)^k = z(−y²)          **[Lean]** `letters_twisted_hasSum`

(the identification of the sign `(−1)^k` with bosons/fermions is the parity split of §1, by hand).

Check against the paper: at the Hagedorn point `A₂ = 1 − z(−y_H²) = 0.974279`, the paper's `A₂ = 0.9742786` (eq. 46 and
table 7). `u₂`'s mass is `m₂² = ½A₂`, and exchanging `u₂` is the term `−κ²/m₂²` of `b` (eq. 18), negative whatever the sign
of `κ`: the twist enters the order of the transition through the exchange of the second winding.

**On the zeta side.** **[Lean]** `tsum_alternating`: `Σ (−1)^k k^{−p} = (2^{1−p} − 1)ζ(p)` for `Re p > 1` (from
`tsum_alternating_general`: an alternating sum is twice its even part less the whole). **[Lean]**
`letters_dirichlet_twisted`: for `Re s > 3`,

    Str D₀^{−s} = Σ_k (−1)^k 2(k² − 1)(k/2)^{−s} = 2^{s+1} ((1 − 2^{1−s}) ζ(s) − (1 − 2^{3−s}) ζ(s − 2)).

Each zeta picks up its factor at the prime 2, `1 − 2^{1−u}` at its own argument `u`. The untwisted sum (§4) has no such
factor: summing both parities with the same sign removes it.

**On the ladder.** The record's two rungs show the same thing.
* `D = 4`, `ℤ⁴`: **[sealed]** `mellin_P4reg_eq_zero_iff_zeta`: the spectrum vanishes iff `ζ(s/2) = 0` or `ζ(s/2 − 1) = 0` or
  `4^{1−s/2} = 1`. **[Lean]** `d4_twist_zeros`: off the zeros of the two zetas, the zeros are exactly the family
  `4^{1−s/2} = 1` (on `Re s = 2`). That family is the factor at 2 of Jacobi's four-square formula,
  `Σ r₄(n) n^{−w} = 8(1 − 4^{1−w})ζ(w)ζ(w − 1)` **[by hand]**.
* `D = 8`, `E₈`: **[sealed]** `mellin_P8reg_eq_zero_iff_zeta`: zeros iff `ζ(s/2) = 0` or `ζ(s/2 − 3) = 0`. **[Lean]**
  `e8_no_twist`: off those, no zero. `Σ r_{E₈}(n) n^{−w} = 240 ζ(w)ζ(w − 3)`, no factor at 2 **[by hand]**.

So going `D4 → D8` on the ladder two things happen: the shift goes `1 → 3` (`D/2 − 1`), and the factor at 2 disappears. In
the paper's letters the same factor at 2 is exactly the fermion sign.

**[reading, not tested]** `E₈ = D₈ ∪ (D₈ + spinor)`: the lattice is completed to an even unimodular one by adding the
half-integer coset to the integer one. The `N = 4` letters are completed the same way: integer energies (bosons) plus
half-integer energies (fermions), with the same count `2(k² − 1)` on both, and the sum over both has no factor at 2. On this
reading the twist `D4 → D8`, `S³ → S⁷` is the fermion sign `(−1)^F`, the thing the second winding `u₂` measures. Whether this
is the twist Tom means (as against the Hopf fibration `S³ → S⁷ → S⁴`, or the twisted trace form that makes the icosians
`E₈`, `LIVE_PROOF.md` §"The icosian ring") is not settled here.

**`S⁷`: a three-form potential, tested, and it was the wrong object.** What was tested is one field on `S⁷`: the conformal
gauge field whose potential is a three-form and whose field strength is a four-form (the middle degree `D/2` in eight
dimensions, as the two-form `F` is in four). Tom: "isn't this 6 form?", "s7 is two copies of s3 glued". The photon's `F`
can be carried up two ways that agree only at `D = 4`: the middle degree `D/2` (a four-form at `D = 8`), or `D − 2` (a
six-form at `D = 8`); and the six-form on `S⁷` is the product of the volume three-forms of the two `S³` of which `S⁷` is
the join. The test below is of the first; the gluing is the next block. **[by hand]** Its
letters come from the character `x⁴(70 − 112x + 56x² − 16x³ + 2x⁴)/(1 − x)⁸` (the four-forms, less `dF = 0` and `d*F = 0`,
plus the relations among them; the same pattern gives the gluon's `x²(6 − 8x + 2x²)/(1 − x)⁴`), which reduces to
`z₈(x) = 2x⁴(35 − 21x + 7x² − x³)/(1 − x)⁷`, against the gluon's `2x²(3 − x)/(1 − x)³`: the coefficients are
`C(7,3), C(7,2), C(7,1), C(7,0)` against `C(3,1), C(3,0)`.

* **[Lean]** `z8_t`: in `t = (1 + x)/(1 − x)`, `1 − z₈ = −t(5t⁶ − 21t⁴ + 35t² − 35)/16`: the constant cancels and an odd
  polynomial is left, exactly as `t(t² − 3)/2` on `S³`.
* **[Lean]** `z8_cap`: `1 − z₈ = ∫₀ᵗ (1 − s²)³ ds / ∫₀¹ (1 − s²)³ ds`. **The same cap integral with the exponent `3` in
  place of `1`.** The exponent is `D/2 − 1`: `1` on `S³`, `3` on `S⁷`, which is the shift of the rung function
  `rungM D w = ζ(w)ζ(w − D/2 + 1)` and the shift in the `ℤ⁴` and `E₈` spectra (`ζ(s/2 − 1)`, `ζ(s/2 − 3)`). So `D4 → D8`,
  `S³ → S⁷` is one parameter moving `1 → 3` in three places: the degree of the gauge form, the exponent of the cap
  integral that gives the mass of the Polyakov loop, and the shift of the second zeta. (By hand: the two-form on `S⁵` gives
  the exponent `2`, `z₆ = 2x³(10 − 5x + x²)/(1 − x)⁵`, `dz/dt = (15/8)(t² − 1)²`; the general rule
  `1 − z = ∫₀ᵗ(1 − s²)^p / ∫₀¹(1 − s²)^p`, `p = D/2 − 1`, is checked for `p = 1, 2, 3` and not proved in general.)
* **[Lean]** `z8_rung`, `z8_rung_values`: on rung `D` the three-form's mass is
  `−√(D − 1)(5(D − 1)³ − 21(D − 1)² + 35(D − 1) − 35)/16`. **Its Hagedorn point is not rung 8**: there `1 − z₈ = −56√7`
  (`56 = C(8,3)`, the number of three-forms). It is `−√3` at rung 4, positive at rung `7/2` and negative at rung `71/20`:
  the three-form on `S⁷` deconfines on a rung between `3.5` and `3.55`, below the photon rung. (By hand: the two-form on
  `S⁵` deconfines near rung `3.69`; the sequence is `4, 3.69, 3.53` for `S³, S⁵, S⁷`.)

So with the dictionary of §2 (the letter function's argument is `yRung D`), **the statement "the Hagedorn point of `S^{D−1}`
is rung `D`" is true for `S³` and false for this single field on `S⁷`**, which says only that this field is not the
counterpart. What does carry from `D4` to `D8` is the exponent
`D/2 − 1`. What an `S⁷` counterpart with its Hagedorn point at rung 8 would need: `t² = 7`, `y₈ = (4 − √7)/3`,
`y₈ + 1/y₈ = 8/3`, `sech(β/2) = κ₋(8) = ¾`. On `S³` the supersymmetric completion (`N = 4`) kept the gluon's function and
only changed its argument from `x` to `√x` (§1); there is no superconformal theory in eight dimensions to do the same on
`S⁷`, and no other candidate was tried. This is the open half of "D4 s3 D8 s7", now with one candidate ruled out.

**`S⁷` is two copies of `S³` glued.** `ℝ⁸ = ℝ⁴ ⊕ ℝ⁴`, and `S⁷` is the join of the two unit `S³`.
* **[Lean]** `harmonics_join`: `(1 + x)/(1 − x)⁷ = ((1 + x)/(1 − x)³)² · 1/(1 − x²)`: the harmonics of `S⁷` are pairs of
  harmonics of `S³`, with a radial tower of step two (the join coordinate) as the glue.
* **[Lean]** `scalar_join`: `x³(1 + x)/(1 − x)⁷ = (x(1 + x)/(1 − x)³)² · x/(1 − x²)`: **the conformal scalar on `S⁷` is the
  square of the conformal scalar on `S³` times the glue `x/(1 − x²) = 1/(2 sinh β)`.**
* **[Lean]** `rung_join`: for rungs `D₁, D₂`: the horizon ratio of rung `D₁ + D₂` is `(D₁ − 1) + (D₂ − 1) + 1`, the
  dimension of the join of `S^{D₁−1}` and `S^{D₂−1}`; its second line is `spinAxis D₁ + spinAxis D₂ + ½`; its shift is
  `(D₁/2 − 1) + (D₂/2 − 1) + 1`. For `4 + 4 = 8`: ratio `7 = 3 + 3 + 1`, line `7/2 = 3/2 + 3/2 + 1/2`, shift
  `3 = 1 + 1 + 1`. `cap_join`: the cap integrand `(1 − s²)³` of `S⁷` is two copies of `S³`'s and one glue factor.
  In every one of these the two copies add and the gluing contributes one more unit.
* Not done: the letter function of "two copies of the `S³` theory glued" is not written down. The scalar's rule (square
  times `x/(1 − x²)`) applied to the full `N = 4` letter function does not put the Hagedorn point at rung 8 (by hand:
  `z(y₈)² · y₈/(1 − y₈²) ≈ 22`, not `1`), and the three-form potential's function is not of that form
  (`z₈/z₄²` is not the glue). What the six-form (the product of the two volume forms) contributes as letters is not
  worked out. On the lattice side the same gluing is `E₈` from two copies of `D₄` (§5, the twist).

---------------------------------------------------------------------------------------------------------------------------------

## 5b. Gluing two `S³` into `S⁷`: what glues, what the twist is, and what is still missing

Tom: "Yes, glue them". What was done: every quantity of the rung was put in the variable in which gluing is addition, the
twist was identified, and the one gluing rule that is proved from the geometry was applied to the `S³` letters and tested on
rung 8.

**The rung is a count, and the count is what adds.** Put `u = y/(1 − y)²`.
* **[Lean]** `rung_count`: on rung `D`, `u = (D − 2)/4 = Σ_k k y_D^k`. So `(D − 2)/4`, which is the half horizon gap
  `(r₊ − r₋)/2 = √(M² − a²)` of the rung's Kerr hole (sealed `foldKerr_horizons`), is a thermal count: a tower with `k` states
  at level `k`, at the rung's temperature.
* **[Lean]** `hagedorn_iff_count`: for `0 < y < 1`, `z(y) = 1 ↔ y/(1 − y)² = ½`. **The Hagedorn point of the theory on `S³`
  is `Σ_k k y^k = ½`**, i.e. `u = ½`, i.e. `D − 2 = 2`. In `u` and `t = √(1 + 4u)` the letter function is `z = 1 + t(2u − 1)`
  (`middle_form_count`).
* Gluing in this variable (`rung_join`, §5): `u₁ + u₂ + ½`; the Kerr mass `M = D/4` adds with no glue; the horizon ratio adds
  `+ 1`; the second line adds `+ ½`; the shift adds `+ 1`. Rung 8 is `u = 3/2 = ½ + ½ + ½`: **two copies each at their own
  Hagedorn count `½`, plus `½` for the glue.** So "the Hagedorn point of two glued `S³` theories is rung 8" is the statement
  that the glued letter function equals `1` at `u = 3/2`; that is what a candidate has to satisfy.

**The twist is the exchange of the two horizons.**
* **[Lean]** `twist_dual_rung`: for `D > 1`, `−yRung D = yRung(D/(D − 1))`, `1/D + 1/D′ = 1` with `D′ = D/(D − 1)`, and
  `√(D′ − 1) = 1/√(D − 1)`. The fermion sign `y ↦ −y` of §5 is `t ↦ 1/t` in `t = √(r₊/r₋)`: **it exchanges the two
  horizons, and sends rung `D` to the dual rung `D′`, the conjugate exponent of `D`.** Rung 4 ↔ rung `4/3`, rung 8 ↔ rung
  `8/7`; the extremal rung `D = 2` is the fixed point. (By hand: for `D′ < 2` the rung's Kerr hole has `r₊ = ½` and
  `r₋ = (D′ − 1)/2`, the same horizon ratio with the fixed line `½` now outside; the sealed `foldKerr_horizons` is stated
  for `D > 2` only.) This is the record's flip `r ↦ 2M − r` and sheet swap, which exchange the horizons
  (`kerr_complex_time`): the twist `D4 → D8` and the flip are one operation **[reading]** for this last identification.
* **[Lean]** `polyakovMass_twisted`: in the twisted sector the mass of the Polyakov loop on rung `D` is
  `1 − z(−y_D) = (3D − 4)/(2(D − 1)√(D − 1))`, the untwisted `t(3 − t²)/2` at `t ↦ 1/t`. It is positive on every rung
  `D > 4/3`: the twisted sector never goes soft where the untwisted one does (rung 4: `8/(6√3)`; rung 8: `20/(14√7)`).
* On the count: `u ↦ −u/(1 + 4u)` under the twist **[by hand]**.

**The glue.**
* **[Lean]** `scalar_rung`: the conformal scalar on `S³` and on `S⁷` at rung `D` is `√(D − 1)·u^p`, `p = 1` and `p = 3`. With
  `scalar_join`: the glue between two copies is `u/√(D − 1)`, the half horizon gap over the root of the horizon ratio
  (`= ½ sinh(touch_D)`, by hand).
* **[Lean]** `middle_form_count`: the single middle-degree field: `1 − z = −√(D − 1)(2u − 1)` on `S³`,
  `1 − z₈ = −√(D − 1)(20u³ − 6u² + 2u − 1)` on `S⁷`. The coefficients `1, 2, 6, 20` are the central binomials, the Taylor
  coefficients of `(1 + 4u)^{−1/2} = 1/√(D − 1)`: `1 − z` is `√(D − 1)` times the Taylor polynomial of `1/√(D − 1)` in `u`,
  cut at degree `D/2 − 1` (checked for degrees 1 and 3; by hand for the pattern).

**The scalar's gluing rule applied to the `S³` letters, tested.** The only gluing rule proved from the geometry is the
scalar's (`scalar_join`): a pair of letters of energies `E₁, E₂` gives letters of energies `E₁ + E₂ + 1 + 2j`, `j ≥ 0`.
* **[Lean]** `glued y = z(y)² · y²/(1 − y⁴)`, and `glued_rung`: on rung `D`,
  `glued = (1 + √(D − 1)(D − 4)/2)² · u²/(√(D − 1)·2M)`.
* **[Lean]** `glued_rung_values`: `glued < 1` at rung 4 and `glued > 1` at rung 8. **This rule does not put the Hagedorn
  point at rung 8**: it lies between (by hand, near rung `5.6`).
* By hand, also failing at rung 8: the `E₈`-type gluing, pairs in the same class with the twisted sector,
  `½(z(y)² + z(−y)²)` (about `19.9` before any glue factor); and the product `z(y)·z(−y)` (about `2.9`).

**Where this leaves "D4 s3, D8 s7".** Proved: every rung quantity glues by addition with one unit of glue (`rung_join`), the
harmonics and the conformal scalar of `S⁷` are the square of `S³`'s times a glue factor, the twist is the exchange of the
horizons, and rung 8 is exactly "two Hagedorn counts and the glue" in the count `u`. Not found: a letter function for the
glued theory whose value at `u = 3/2` is `1`. Three candidates fail: the single middle-degree field (§5), the scalar's rule
on the `S³` letters, and the `E₈`-type pairing with the twisted sector. What none of them uses is the six-form: the product of
the two `S³` volume forms is not a letter of either copy, and its contribution is not worked out. That is the next thing to
compute.

---------------------------------------------------------------------------------------------------------------------------------

## 5c. Lattice letters: `S⁷ = E₈`, `S³ = D₄`

Tom: "s7 = e8". This corrects §5 and §5b. There `S⁷` was treated as a sphere carrying fields, and three field-type letter
functions were tested on rung 8 and failed. The record's rung 8 is the lattice `E₈`, whose 240 roots sit on `S⁷`; rung 4 is
`ℤ⁴` / `D₄` (the Hurwitz quaternions), whose 24 units sit on `S³`. The letters of a rung are the lattice vectors, shell by
shell. All of this was already sealed and was not used: `RH.DLadder.Four.ZZ4_eq_zeta`, `jacobi_four_squares`, `card_S_eq`,
`RH.DLadder.ZE8_eq_zeta`, `rE8_eq`, `thetaE8MF_eq_E4`, `hasSum_theta_q`, `RH.DimensionCollapse.e8Lines_iff_d4Lines`, and the
two-copies map `RH.DLadderMap` (`copy1 ρ = 2ρ`, `copy2 D ρ = 2ρ + (D − 2)`, `copies_centered_iff`).

**The rung function is the spectral zeta of the lattice letters.**
* **[Lean]** `rung_four_is_Z4`: for `Re s > 2`, `Σ_{v ∈ ℤ⁴, v ≠ 0} |v|^{−2s} = 8(1 − 4^{1−s}) · rungM 4 s`.
* **[Lean]** `rung_eight_is_E8`: for `Re s > 4`, `Σ_{v ∈ E₈, v ≠ 0} (vᵀE₈v)^{−s} = 240 · 2^{−s} · rungM 8 s`.
* This is the statement §4 did not have. For the field letters of the paper, `Tr D₀^{−s} = 2^{s+1}(ζ(s − 2) − ζ(s))` is a
  difference, and its zeros are not `ζ`'s. For the lattice letters the trace of `N^{−s}` over the letters **is** the rung
  function `ζ(s)ζ(s − D/2 + 1)`, a product, whose zeros on the corner line are what `RungDefinite` is about. So on the
  lattice side the operator is simply "norm of the lattice vector", and the rung is its spectral zeta.
* **[Lean]** `first_shells`: 24 Hurwitz units on `S³`, 240 roots of `E₈` on `S⁷` (from the sealed `card_S_eq`, `rE8_eq`).

**Two copies, again.**
* **[Lean]** `e8_two_copies`: `−(rungM 8)′/rungM 8 (w) = Σ Λ(n) n^{−w} + Σ Λ(n) n^{−(w − 3)}` for `Re w > 4`: on `E₈` the prime
  letters come in two copies, the second shifted by `3` (§4b at `D = 8`).
* **[Lean]** `copies_offset_is_count`: the sealed two copies of a zero, `copy2 D ρ − copy1 ρ = D − 2`, are offset by
  `4·y_D/(1 − y_D)² = 4 Σ_k k y_D^k`: four times the rung's thermal count (§5b). The sealed `copies_centered_iff` (the two
  copies are centred on `D/2` iff `Re ρ = ½`) is RH in this picture; `copies_merge_at_two` is the extremal rung.

**`E₈` is two copies of `D₄` glued, shell by shell.** With `r₀(0) = 1`, `r₀(j) = 24·Fo(j)` (the `D₄` shell count, `Fo` = the
sum of the odd divisors) and `8σ(a)` vectors of odd norm `a` in each of the three cosets of `D₄` in its dual:

    240 σ₃(n) = Σ_{j + k = n} r₀(j) r₀(k) + 3 · 64 · Σ_{a + b = 2n, a, b odd} σ(a) σ(b).

* **[Lean]** `e8_glue_counts_one … six`: this holds on the first six shells (`decide`). Shell 1: `240 = 24 + 24 + 192`: the
  roots of the two `D₄` and `3 · 8 · 8` glue vectors. Shell 2: `2160 = 48 + 576 + 1536`.
* **All shells at once.** Tom: "Prove all shells". The record already defines the theta function of `E₈` in Jacobi form,
  `thetaE8 t = ½(θ₃⁸ + θ₄⁸ + θ₂⁸)` (Mathlib's `evenKernel 0`, `cosKernel half`, `evenKernel half`), and proves it is the sum over
  the lattice (`RH.E8Absorption.hasSum_E8ind`, `theta_E8_eq_jacobi`, in the definitions bundle). On that:
  - **[Lean]** `hasSum_D4`: the vectors of `ℤ⁴` with even coordinate sum (`D₄`) have theta function
    `thD4 = ½(θ₃⁴ + θ₄⁴)`; `hasSum_V`: the vector coset (odd sum) has `thV = ½(θ₃⁴ − θ₄⁴)`; `hasSum_S`: each of the two
    spinor cosets (half-integer vectors, by the parity of the sum) has `thS = ½θ₂⁴` (with the record's `hasSum_pi_prod`,
    `hasSum_th2/3/4`, `hasSum_th2_alt`). `z4_split`: `θ₃⁴ = thD4 + thV` and the twisted `θ₄⁴ = thD4 − thV`.
  - **[Lean]** `e8_glue_all_shells`: **for every `t > 0`,
    `Σ_{v ∈ E₈} e^{−πt·vᵀE₈v} = thD4(t)² + thV(t)² + thS(t)² + thS(t)²`**: the pairs from `D₄ × D₄` and the pairs of each of
    the three glue classes with itself. `hasSum_E8_glue` is the same as a sum over the coordinate model. This is the
    gluing on every shell at once, as an identity of theta functions; it is not a statement about one shell count.
  - **[Lean]** `e8_glue_triality`: if the three glue classes have one theta function (`thV t = thS t`), then
    `Θ_{E₈} = thD4² + 3·thV²`, the form whose shell counts are the displayed `192 = 3 · 64` identity.
  - **[Lean]** `triality`: **`thV t = thS t` for every `t > 0`**: the vector coset and the spinor coset of `D₄` have one theta
    function, which is Jacobi's `θ₃⁴ − θ₄⁴ = θ₂⁴` (`jacobi_theta_identity`, in Mathlib's kernels). Proof (an Opus worker's,
    read end to end, recompiled and its axioms printed before it was wired in): the triality isometry
    `½[[1,1,1,1],[1,1,−1,−1],[1,−1,1,−1],[1,−1,−1,1]]` carries the odd-sum vectors of `ℤ⁴` onto the even-sum vectors of
    `(ℤ + ½)⁴`, norm for norm. In coordinates: `trialP (a,b,c,m) = (a, b, c, 2m + 1 − a − b − c)` runs once over the odd-sum
    vectors, `trialQ (a,b,c,m) = (m, a + b − m − 1, a + c − m − 1, m − b − c)` once over the even-sum half-integer ones, and
    the two Gaussian weights agree (`trial_weights`, by `ring`). No port and no divisor counting were needed; the
    SpherePacking `jacobi_identity` was not used.
  - **[Lean]** `e8_glue_three`: **for every `t > 0`, `Σ_{v ∈ E₈} e^{−πt·vᵀE₈v} = Θ_{D₄}(t)² + 3·Θ_{D₄+v}(t)²`**, with no
    hypothesis. `E₈` is two copies of `D₄` and three times the glue, on every shell at once.
  - Also not done: passing from the identity of theta functions to each shell count (uniqueness of the coefficients).
* So the pairing that failed for sphere letters in §5b ("pairs in the same class, with the twisted sector") is exactly
  right for lattice letters: the first sum is the untwisted-with-untwisted pairs, the second is the glue classes.

**The twist on the lattice.**
* **[Lean]** `z4_parity_split` (shells up to norm 12, `decide`): the vectors of `ℤ⁴` of even norm `2m` are the `24·Fo(m)`
  vectors of `D₄`, and those of odd norm `a` are the `8σ(a)` vectors of the coset (counts from the sealed Jacobi formula).
  So `ℤ⁴ = D₄ ⊔ (D₄ + v)` by the parity of the norm: `D₄ = ½(untwisted + twisted)`, coset `= ½(untwisted − twisted)`, the
  twist being the sign `(−1)^{norm}`. This is the lattice's fermion sign: the paper's letters split the same way by the
  parity of `k` (bosons even, fermions odd, §1). General `m`: not proved here.
* **[Lean]** `twist_zeros_on_hagedorn_line`: `4^{1−w} = 1` forces `Re w = 1`. The factor at 2 of `ℤ⁴` (the twist) has its
  zeros exactly on the corner line of the photon rung, the Hagedorn line `σ = 1` of §3; `E₈` has no such factor
  (`e8_no_twist`). **Going from `D₄` to `E₈` removes the zeros that the twist put on the Hagedorn line.**

**What is still not connected.**
* The paper's field letters on `S³` (`2(k² − 1)` at energy `k/2`) and the lattice letters of `D₄` (`24·Fo(n)` on shell `n`)
  are different sequences. What they share is proved separately: the field theory's Hagedorn point is rung 4 (§1–§3), and
  the lattice's spectral zeta is rung 4 (here). No map between the two sets of letters is written.
* The lattice letter function's own Hagedorn point (`Θ − 1 = 1`) against the rungs is not tested: it needs a registered
  run (a root of a theta series), not a by-hand number.
* The passage from the identity of theta functions to each shell count, and the parity split of the Jacobi counts for
  all norms.

---------------------------------------------------------------------------------------------------------------------------------

## 5d. More from the paper: every winding, the exchange of `u₂`, the sectors of table 3, the two-loop shift

Tom: "lets keep exploring the paper adn the math please".

**Every winding mode below the Hagedorn point** (paper §2.3).
* The mode `uₙ` sees the letters wound `n` times, with the fermion sign when `n` is even: `zₙ = z(−(−y)ⁿ)` (`z(yⁿ)` for odd
  `n`, `z(−yⁿ)` for even `n`; by hand from eq. 11, extending `letters_twisted_hasSum`).
* **[Lean]** `z_twisted_lt_one`: `z(−w) < 1` for `0 ≤ w < 1`: a mode with the fermion sign never goes soft
  (`(1 − w)(w² + 4w + 1) > 0`). `z_mono`: `z` increases on `[0, 1)`.
* **[Lean]** `confined_all_windings`: if `z(y) < 1` then `zₙ < 1` for every `n ≥ 1`. **Below the Hagedorn point every
  winding mode is massive; the first to go soft is `n = 1`, and the even windings never do.** With §3: on every rung
  `2 < D < 4` the confined saddle is a minimum in every direction.

**The exchange of the second winding** (paper eq. 18).
* **[Lean]** `exchange_complete_square`: `m|u₂|² + 2κ Re(u₁² ū₂) = m|u₂ + (κ/m)u₁²|² − (κ²/m)|u₁|⁴` for `m > 0`, real `κ`.
  `exchange_lower_bound`: so the exchange can only lower the quartic term, by exactly `(κ²/m)|u₁|⁴`, whatever the sign of
  `κ`. This is the paper's "exchange of a massive mode always produces an attraction" (the term `−2c₃²/A₂` of `b`). It is a
  Schur complement: the same algebra as removing a direction from a quadratic form. **[reading, not tested]** The record
  removes the pole direction the same way (the `2·poleMoment²` term of the Bost–Connes dominance inequality).

**The near-BPS sectors of table 3.** The letter functions are inferred from the sector names (scalars at `y²`, fermions at
`y³`, a derivative tower `1/(1 − y²)`), and each reproduces the table's `x̃_H` and `A₂`; the paper does not print them.
`su(1,2|3)` (`x̃_H = 0.145898 = φ⁻⁴`) is not done: its letters were not identified.
* **[Lean]** `sectors_rational`: `su(2)` (`2y²`) and bosonic `su(1,1)` (`y²/(1 − y²)`) have `x̃_H = ½`; `su(2|3)`
  (`3y² + 2y³`) and `su(1,1|2)` have `x̃_H = ¼`. `sectors_A2`: `A₂ = 1 − z(−y_H²)` gives the table's `½`, `27/32 = 0.84375`,
  `2/3`, `9/10`.
* **[Lean]** `sectors_golden`: **`su(1|2)` (`2y² + y³`) and `su(1,1|1)` have their Hagedorn point at `y = 1/φ`**,
  `x̃_H = φ⁻² = 0.381966`: both conditions are `(y + 1)(y² + y − 1) = 0`.
* **[Lean]** `sectors_plastic`: `su(1|1)` (`y² + y³`) and fermionic `su(1,1)` have theirs at the root of `y³ + y² = 1`
  (`x̃_H = 0.569840`, the reciprocal of the plastic number squared).
* **[Lean]** `su2_quartic`: the paper's exact `su(2)` functions `Q₄ = 4x³ + 8x⁴`, `c₃ = 2x³` at `x̃_H = ½`, `A₂ = ½` give
  `b/G̃² = −(½Q₄ + 2c₃²/A₂) = −¾`, the table's value.
* **[Lean]** `golden_sector_kerr`: **the golden sectors' `x̃_H = φ⁻²` is `κ₊/κ₋` of the golden Kerr hole** (sealed
  `golden_kerr`: `κ₋/κ₊ = φ²`) **and `1/(D − 1)` on the golden rung** `D² − 5D + 5 = 0` (sealed `foldKerr_golden`).

**One dictionary, and a duality.** For the theory on `S³` the rule was `y = tanh(touch/2)` (§2); for the golden sectors the
match above is `y = e^{−touch}` (`x̃ = r₋/r₊`). These are not two rules.
* **[Lean]** `kw_duality`: for `t = e^τ > 1` put `t* = (t + 1)/(t − 1)` (`e^{τ*} = coth(τ/2)`); it is an involution and
  **`sinh τ · sinh τ* = 1`**. `yRung_eq_dual`: `y_D = 1/t*`: **the rung's Boltzmann variable is always `e^{−τ*}`, the dual of
  its touching angle.** So `tanh(touch/2)` on a rung is `e^{−touch}` on the dual rung.
* **[Lean]** `sector_rungs`: in the theory's own dictionary `su(2|3)` and `su(1,1|2)` (`y_H = ½`) sit on **rung 10**, and
  the golden sectors (`y_H = 1/φ`) on rung `φ⁶ + 1`, the dual of the golden rung `φ² + 1`. (By hand: the theory itself, at
  rung 4, has dual rung `8 + 4√3`; `su(2)` sits on `18 + 12√2`, dual rung 3; the self-dual rung is `4 + 2√2`, `t = 1 + √2`.)
* **[reading, not tested]** `sinh τ sinh τ* = 1` is the form of the Kramers–Wannier duality of the two-dimensional Ising
  model (`sinh 2K sinh 2K* = 1`), and the record has Ising and Lee–Yang doors (`rh_of_leeYang_ising_diagonal`); no link to
  them is written.

**The Hagedorn temperature and its two-loop shift** (paper eqs. 15, 42, 43).
* **[Lean]** `beta0_eq`: `β₀ = −log x_H = 2 log(2 + √3)`.
* **[Lean]** `hagedorn_two_loop_closed`: the paper's two-loop coefficient
  `(1/T_H⁽⁰⁾)(−86/√3 + 24 log 12/log(2 + √3))` equals `48 log 12 − (172/√3) log(2 + √3)`, and `log 12 = 2 log 2 + log 3`:
  the shift of the Hagedorn point is built from `log 2`, `log 3` and the Hagedorn point's own `log(2 + √3)`.
* **[by hand]** With the interaction the Hagedorn rung moves: `T_H = T_H⁽⁰⁾(1 + 2g² + …)` gives
  `D_H = 4 + 2√3 β₀ g² + …` (from `D = 1 + coth²(β/4)`, `dD/dβ = −√3` at rung 4): the pole's line moves to the right of
  `σ = 1`, and rung 4 lies strictly inside the confined phase once `λ > 0`. Not in Lean, and no counterpart of `λ` on our
  side is identified (§3).

---------------------------------------------------------------------------------------------------------------------------------

## 5e. The duality tested against rung definiteness

Tom: "Test the duality". The question: the duality `t ↦ t* = (t + 1)/(t − 1)` of §5d is a symmetry of the rung variable;
does it do anything to `RungDefinite`?

**What it does to the range.** `dualRung D = 1 + ((√(D − 1) + 1)/(√(D − 1) − 1))²`.
* **[Lean]** `dualRung_involutive`: `dualRung (dualRung D) = D` for `D > 2`. `yRung_dualRung`: `y_{D*} = 1/√(D − 1)`.
* **[Lean]** `dualRung_gt_twelve`: for `2 < D < 4`, `D* > 12` (by hand: `D* > 8 + 4√3`, the dual of rung 4). **The open range
  of RH is sent into the deconfined rungs, where definiteness is already sealed.**
* **[Lean]** `dual_definite_iff`: for `2 < D < 4`, rung `D*` is definite iff `D*` is not a lattice rung `8n + 12` (sealed
  `rungDefinite_of_gt_four`, `not_rungDefinite_twelve_add`). On the dual side the only obstruction is a trivial zero of `ζ`
  (`ζ(−2n − 2) = 0` on the mirror of the corner line); on the original side it is a non-trivial zero.

**The result: the duality does not carry definiteness.**
* **[Lean]** `duality_preserving_refutes_rh`: **if rung `D` were definite exactly when its dual is, for every `2 < D < 4`,
  the Riemann hypothesis would be false.** The dual of rung 20 lies in `(2, 4)` (`dualRung_exceptional_range`), rung 20 is
  not definite, and RH makes its dual definite. So the duality is a symmetry of the temperature variable and of the
  dictionary, and is not a symmetry of the zeros.
* **[Lean]** `rungDefinite_reflect`: the reflection `D ↦ 4 − D` (corner line `σ ↦ 1 − σ`) does carry definiteness: the rung
  function on the corner line is the same product. That is the functional equation's symmetry, and the duality is a
  different map.

**What is left of it: the lines it singles out.**
* **[Lean]** `dualRung_exceptional_range`: for `n ≥ 1` the dual of the lattice rung `8n + 12` lies in `(2, 4)`.
  `exceptional_line`: its corner line is at distance `√(8n + 11)/(√(8n + 11) − 1)²` from the critical line
  (`σ − ½ = (D − 2)/4`, the count of §5b). By hand: `σ₁ ≈ 0.886` (the dual of rung 20), `σ₂ ≈ 0.795`, and
  `σₙ − ½ ≈ 1/√(8n + 11)`: the lines accumulate at the critical line. They are the dual images of the trivial zeros
  `−4, −6, −8, …`.
* **[Lean]** `rh_iff_pullback_and_exceptional`: RH iff (a) for `2 < D < 4`, definiteness of the dual rung implies
  definiteness of the rung, and (b) the rungs `(8n + 12)*`, `n ≥ 1`, are definite. This is a regrouping, not a reduction:
  (a) is RH on every corner line except the `σₙ`, (b) is RH on the `σₙ`; neither half is easier. What it records is which
  lines the duality singles out.

**Verdict.** Negative for the hope stated before the test (that the duality might carry something across from the decided
side): it carries the range and not the zeros, and it cannot, by `duality_preserving_refutes_rh`. Positive only as
bookkeeping: the trivial zeros have named images `σₙ → ½` inside the critical strip. Not tested: the twist
`D ↦ D/(D − 1)` composed with the reflection, `D ↦ (3D − 4)/(D − 1)`, which maps `(2, 4)` into `(2, 8/3)` (by hand).

---------------------------------------------------------------------------------------------------------------------------------

## 6. The gap at `|u₁| = ½` and the three saddles (the paper's own formulas, checked)

* **[Lean]** `density_nonneg_iff`: `1 + 2u cos θ ≥ 0` for all `θ` iff `|u| ≤ ½` (eq. 16). The `uₙ` are Fourier coefficients of
  a density, and a density cannot be negative: this is what stops the run-away above the Hagedorn point and puts the
  large-black-hole saddle at `|u₁| ≃ ½`. It is the first case of the Carathéodory–Toeplitz condition, the same kind of
  constraint as the record's Toeplitz doors (`rh_of_toeplitz_kernels`; receipt `weil_levinson`: positivity as reflection
  coefficients in `(−1, 1)`). **[reading]** for the last sentence.
* **[Lean]** `gww_join`: the two branches of the Gross–Witten–Wadia potential (eq. 19), `u²` and `¼ − ½ log(2(1 − u))`, agree
  at `u = ½` in value, first derivative and second derivative; the third derivative of the gapped branch there is `8`, so
  `V − u² = (8/6)ε³ = (4/3)ε³` (eq. 20): the transition at the gap is third order.
* **[Lean]** `landau_thresholds`: with `b < 0`, `B = |b|`: the barrier top `u_s² = m/(2B)` is below the gap iff `m < B/2`
  (`T_min`: the small and large black holes are born together at `u = ½`), and the action `¼m − B/16` at the new minimum
  changes sign at `m = B/4` (`T_c`).
* **[Lean]** `landau_barrier`: `u_s = √(m/2B)` is a critical point of `m u² − B u⁴` and the barrier's height is `m²/(4B)`.
  `transition_windows`: with `m₁² = (3/2)β₀ δ`, `δ = (T_H − T)/T_H` (eq. 24), the transition is at `δ = B/(6β₀)` and the black
  holes are born at `δ = B/(3β₀)` (eq. 25); the latent heat is `(3/2)·(½)² = 3/8` (eq. 26).
* **[Lean]** `z_hasDerivAt` (`dz/dy = 12y/(1 − y)⁴`), `slope_yH` (`x z′(x) = 3/2` at the Hagedorn point, which converts ranges
  of `m₁²` into temperatures, eq. 24), `d1_yH` (`d₁(x_H) = 3/2`, eq. 37: the logarithm in the one-loop shift is multiplied by
  the square of the Hagedorn polynomial `1 − 4y + y²` and drops out, so the two factors `3/2` cancel and
  `T_H = T_H⁽⁰⁾(1 + 2g²)`).

---------------------------------------------------------------------------------------------------------------------------------

## 7. What is not done

* No rung with `2 < D < 4` is proved definite; the open input of every door here is RH's.
* The paper's result `b < 0` is used by no Lean statement (§3, last block): the counterpart of `λ` is not identified.
* No `S⁷` letter count with its Hagedorn point at rung 8; the single three-form potential is ruled out and the
  "two copies of `S³` glued" letter function is not written down (§5).
* The prime trace is proved as a trace only for `Re s > 1` and as a finite truncation on the critical line; the two sides
  of `rh_iff_primeTrace_le_oneLoop` are not shown to be traces of one operator (§4b). The general cap-integral rule
  (`p = D/2 − 1`) is proved for `p = 1` and `p = 3` only.
* The field-by-field split of the letters (bosons even `k`, fermions odd `k`) and the three-form's character are by hand.
* The operator is not constructed in Lean; the prime side is not shown to be a trace of it (§4). The door
  `rh_iff_flips_le_oneLoopFloor` has the operator's eigenvalue function in it, not the operator.
* The three saddles against the rung's two horizons and corner, and the free action against floor − flips, are readings (§3).
* The glued letter function with its Hagedorn point at rung 8 is not found; three candidates fail (§5b); the six-form's
  letters are not worked out.
* §5 and §5b tested sphere/field letters on `S⁷`; §5c replaces that with the lattice letters. The `E₈` gluing is proved for all
  shells as an identity of theta functions, `Θ_{E₈} = Θ_{D₄}² + 3Θ_{D₄+v}²`, with triality proved.
* The source has not been compared door by door with `dag/ROUTES.md` §2 and the open statements; Table 3's ninth sector (`su(1,2|3)`,
  `φ⁻⁴`) is not done; the file is not on the map
  (`dag/intake_graph.jsonl`), `scripts/dupscan.py` has not been run on it, and the by-hand numbers in §5 and §5b have no receipt.
* Sealed (Tom: "Prepare and seal"): the route file, 112 theorems with its six doors, is `Vendor.Whole.Nov16.HawkingPage`; the 23
  tests are in `HawkingPageTests.lean`, `no route` in `dag/backlog.tsv`. Each door's open input is unchanged by the seal:
  `RungDefinite D` for `2 < D < 4` (the three confined-rung doors), the floor/flip inequality on every pole-free window (the
  two one-loop doors), and RH itself regrouped (`rh_iff_pullback_and_exceptional`).

## 8. Record searched

`dag/STATE.md`, `compute/INDEX.md`, `LIVE_PROOF.md`, `dag/INVENTORY.md`, `dag/ROUTES.md`: no earlier entry on Hagedorn,
Polyakov loop, Hawking–Page, Gross–Witten or deconfinement. Related and read: `plans_2026-11-07/kerr_complex_time/NOTES.md`,
`plans_2026-11-08/flip_temperature/NOTES.md`, the sealed D-ladder statements (`Def_RH_Tower_DimensionCollapse`,
`mellin_P4reg_eq_zero_iff_zeta`, `mellin_P8reg_eq_zero_iff_zeta`), `Def_RH_Triangle_FoldOrbits`, `Def_RH_Triangle_HornWick`.
Related runs (not rerun): `2026-10-31_kerr_235`, `2026-11-15_kerr_orbital_235`, `2026-11-15_mp_orbital_235`,
`2026-11-15_mp_orbital_235_v2`, `2026-11-15_slot_rule`, `2026-11-15_kerr_ecc_111`, `2026-11-04_weil_levinson`. Not read:
`LIVE_PROOF.md` beyond the search hits, the viewer data, `dag/triage/`, `plans_2026-11-03/attack_thermal/LOG.md`,
`plans_2026-11-01/bostconnes/BOSTCONNES_NOTES.md`, `plans_2026-11-08/kerr_superradiance/NOTES.md`.

## 9. Read again, end to end (2026-11-22)

Tom: "did you get all of it … or just assume", "that's not in lower D", "apply born or ward to it as well as look at 1/phi",
"or phi^0", "or look at natural units plank, C, etc here". All 36 pages were read again against §0–§8. §0–§6 cover the
paper's §§1–4, §7.3 (table 3) and the Landau formulas of §3 faithfully. What this folder's 2026-11-16 reading left out (eq. 1 was brought in the same day by `thesis_holonomy`, see the first item):
- **Eq. (1), the gravity side.** In AdS₅ the black holes exist above `T_min = √2/πR`, and the transition is at `T_HP = 3/2πR`.
  **Correction (2026-11-22, later the same day):** this folder's reading did not cite eq. (1), but the record had it from
  2026-11-16 15:29 (`2ce763fcc`). `plans_2026-11-16/thesis_holonomy/HorizonWindow.lean`, `RH.HorizonWindow`:
  - `hecke_factor_split`: the AdS horizon equation is the Hecke (Frobenius) factor at 2.
  - `rungTemp D = 2^{D/4} + 2^{1−D/4}`, with the Hawking–Page temperature `3` at the photon rung (`rungTemp_four`).
  - The minimum temperature `2√2` sits at the rest rung `D = 2`, `Re s = ½`, where the two horizons coincide
    (`minTemp_lt_rungTemp_iff`, `window_iff`).
  - `rh_iff_zero_horizons_coincide`: RH iff every zero's two horizons at 2 have equal modulus.
  The 2026-11-22 reread searched only this folder and wrongly reported eq. (1) as missing from the record. Below is a second
  dictionary from 2026-11-22, `RH.HawkingRungs.kap_eq_ads`: `1/κ(D) = 3 + 2πT(r)` with `r = (D − 2)/2` and
  `T(r) = (2r² + 1)/(2πr)`. It puts `T_min` at `D = 2 + √2`, where `HorizonWindow` puts it at `D = 2`; both put `T_HP` at `D = 4`.
  - `hawkingPage_photon_rung`: the Hawking–Page point `r = R` is the photon rung `D = 4`, and its small partner is `D = 3`.
  - `ads_min`: `T_min` is the hottest rung, `D = 2 + √2`.
  - `ads_pair`: the small and large black holes pair as the rung mirror `D − 2 ↦ 2/(D − 2)`.
  - `confined_iff_small_bh`: confined (`z ≤ 1`) exactly when `r ≤ R`.
  So the free Hagedorn point (§1) and the gravitational Hawking–Page point are the same rung.
- **The root `t = 0` of `z − 1 = t(t² − 3)/2`** (corrected in §1). This is `D = 1`, a second Hagedorn point. The band `1 ≤ D ≤ 4` is
  confined, with the Polyakov mass `√(D − 1)(4 − D)/2` largest (`= 1`) at the rest rung `D = 2`.
- **The Haar measure as a Gaussian, `exp(−N² Σ|uₙ|²/n)`** (§2.2). At `z = 0` this gives `E|tr Uⁿ|² = n`, the random-matrix
  form factor. Quick test `scratch/haar_zeros.py` (`haar_zeros.out`, `sage -python`):
  - Haar `U(40)`: `E|tr Uⁿ|² = min(n, 40)` to sampling error.
  - The zeta zeros to height 5000 (4520 zeros, PARI), unfolded, tapered and window-averaged: `K(τ) = 0.06, 0.15, 0.32, 0.42,
    0.63` at `τ = 0.1, 0.2, 0.3, 0.5, 0.7` (Haar: `τ`), and `1.20, 1.15, 1.08, 0.66, 0.77` at `τ = 1.1, 1.3, 1.5, 2, 3`
    (Haar: `1`). There is a spike `2.75` at `τ = 1` that is not explained.
  - With `log T` in place of the local density (Montgomery's normalisation) the plateau sits at `0.69`. That is
    `N(T)/(T log T/2π) = 4520/6778`.
  - For `|α| < 1` the zeros' form factor is a theorem under RH (Montgomery), so it does not bear on RH's proof.
- **§9.4, §10.3: the `4/3` Coulomb counterterm.** The paper reads it as "the cut-off renormalises the speed of light": a
  relative renormalisation `(4/3)g²` between time and space derivatives, which restores the broken boosts. Not used here.
- **§6.5: the `6 : 2 : −8` cancellation** of the `log J` coefficients (scalars, gauge, fermions; `n_B = n_F = 8`), which removes
  the double-trace counterterm in `N = 4`. Also §8.3 `(72)`: `c₄(Z) = 2ζ₃ − 1`, `c₄(ψ) = 2ζ₃ − 9`, `c₄(DZ) = 2ζ₃ − 105/8`; and
  §9.3: the plane-wave matrix model gives `−51/32` and the singlet `−114`. None of these is used here.
- **Still not done:** table 3's ninth sector, `su(1,2|3)` (`x̃_H = φ⁻⁴`).

The Lean for all of this, with Born/Ward, `1/φ`, `φ⁰` and natural units, is `hecke_touch/HawkingRungs.lean` (36 theorems,
standard axioms; `hecke_touch/NOTES.md`). None of it proves a rung definite. `RungDefinite D` for `2 < D < 4` is still RH, and by
`rungDefinite_reflect` the band `0 < D < 2` is the same statement.

