# One-sided readers: the Riesz door (2026-11-15)

Tom: "seth wants ideas for 305", "can you try it here", "don't we have stuff in our repo on this", "could the smoothness
come from doing to higher dimensions", "Yes, Riesz door".

Seth Schultz's V305 (`intake/raw/lattice_collab/`) proves: one fixed sign of his sharp block reader of `Λ − 1`, bounded by
`C x^ε`, gives RH. This folder is the same statement for the classical prime sum and its Riesz smoothings, built on what the
DAG already had sealed from his Mellin door.

## What is proved (`lake env lean` through `test.sh`, no errors, no warnings; every theorem on `[propext, Classical.choice, Quot.sound]`)

| file | statement |
|---|---|
| `OneSidedDoor.lean` | `zetaReg_ne_zero_of_oneSided`: a reader `r` with `D(s) · zetaReg(s) · ∫₁^∞ x^(−s−½) r(x) dx = −zetaReg′(s) − zetaSing(s) zetaReg(s)` on `Re s > r1` (`D` entire, nonzero at real points right of `½`) and `σ · r(x) ≤ C x^ε` for one sign and all `x > 1` has `zetaReg ≠ 0` on `Re s > ½ + ε` |
| `RieszReader.lean` | `err0 x = Σ_{n ≤ x} (Λ(n) − 1)`, `errK k` its `k`-fold integral from 1, `reader k x = errK k x / x^(k+½)`; `reader_rel_zero` (order 0); `riemannHypothesis_of_oneSided_of_rel`; **`riemannHypothesis_of_oneSided_sharp`: `σ · (ψ(x) − ⌊x⌋) ≤ C x^(½+ε)` for one sign and every `ε` gives RH** |
| `TailPrimitive.lean` | `tail_primitive`: `∫₁^∞ x^(−(w+1)) (∫₁^x e) dx = w⁻¹ ∫₁^∞ t^(−w) e(t) dt` for measurable `e` with `\|e t\| ≤ t^m`, `m + 1 < Re w` (Fubini; Mathlib only) |
| `RieszDoor.lean` | `reader_rel` (every order: multiplier `1/(s(s+1)⋯(s+k))`); **`riemannHypothesis_of_oneSided_riesz`: for any `k`, `σ · errK k x ≤ C x^(k+½+ε)` for one sign and every `ε` gives RH**; `errK_one_eq`: `errK 1 x = Σ_{n ≤ x} (x − n)(Λ(n) − 1)`, the first Riesz mean |

## What it uses

- Landau's theorem on Mellin transforms of nonnegative functions: Seth Schultz's
  `nonnegative_mellin_integrable_of_entire_relation` and `differentiableOn_tailMellin_of_integrable`
  (`lattice_collab/src/research/candidates/v305-one-sided-projected-rh-bridge/NonnegativeMellinBoundary.lean`, Mathlib only,
  read end to end, compiled unchanged at the pin into `.lake/intake_build_riesz/` by `test.sh --deps`).
- Sealed, from his Mellin door (`RH.Collab.Mellin`): `LSeries_eq_mellinCont` (Abel summation), `zetaReg`, `zetaSing`,
  `deriv_zetaReg`, `eventually_eq_zero_of_deriv_eq_mul`; sealed `RH.Shot.riemannZeta_ne_zero_of_real` and
  `RH.riemann_hypothesis_of_zeta_ne_zero`.

## How it goes

`h(x) = C x^ε − σ r(x) ≥ 0`. With `P = (s − ½ − ε) · D · zetaReg` and an entire `Q`, `P · (Mellin transform of h) = Q` on a
right half-plane; `P` has no real zero right of `½ + ε` (no real zero of `ζ` in `(0, 1)`), so Landau's theorem pushes the
transform's convergence to `Re s > ½ + ε`. There `zetaReg′ = q · zetaReg` with `q` continuous wherever `Re s > ½ + ε`, so a
zero of `zetaReg` would make it vanish identically. The multiplier of order `k` has no zeros, so one reader is enough: no
second kernel is needed (his "two widths").

## What is not proved

- The open input: the one-sided bound itself, for any sign and any order. It is RH-strength. That RH gives it is classical
  and not in Lean here.
- The closed form of `errK k` for `k ≥ 2` (`Σ (x − n)^k (Λ(n) − 1)/k!` minus nothing: the base point is 1 and `Λ(1) − 1 = −1`
  is in the sum); only `k = 1` is proved.
- Tom's question whether the smoothing comes from higher dimensions: classically a sharp ball in `d + 2k` dimensions summed
  over the `2k` extra coordinates is the Riesz weight of order `k` on the `d`-dimensional norms. That is a reading; nothing
  here is about lattices. The sealed `RH.DLadder` statements are the theta (Gaussian) reader of `E₈`, a different kernel.
- The same door for the cross-pairing kernels of `lattice_collab/pin/SethCrossReader.lean` (smooth bumps): not built; it
  would need a hypothesis that two multipliers have no common zero.

## Before this, in the record

`plans_2026-11-08/fold_step/` (`rh_iff_abscissa`: RH iff the zero-free abscissa can always be lowered; the same shape with
no reader); sealed `RH.Collab.Mellin.riemannHypothesis_of_twisted_bound` (two-sided); sealed
`RH.Thesis.MoebiusDoor.rh_of_mertensSqrt` (two-sided, Mertens). No one-sided statement of ours before this folder.

## What it feeds (Tom: "does it open other stuff widen core is not the only thing we have", "keep and mark in the dag the useful stuff")

Built (`OneSidedWire.lean`, compiled against `.lake/intake_build`, no errors, standard axioms; and
`RieszDoor.zeta_ne_zero_of_oneSided_exponent`):

| statement | what it feeds |
|---|---|
| `zeta_ne_zero_of_oneSided_exponent`: one sign, one exponent `e > 0`, any order: `σ · errK k x ≤ C x^(k+½+e)` for large `x` ⇒ `ζ ≠ 0` on `Re s > ½ + e` | every statement whose hypothesis is a zero-free half-plane |
| `zeroFreeAbove_of_oneSided`, `foldStepAt_four_of_oneSided` (`e < ½`), `rungs_definite_of_oneSided` (rungs `(2 + 4e, 4]`) | the fold route (`plans_2026-11-08/fold_step/`, sealed `rh_of_foldStep`): the exponent of the bound is the rung, `D = 2 + 4e` |
| `realRooted_of_oneSided`: the bound at `e = 3/8` ⇒ `H_t` real-rooted for every `t ≥ 9/128` | the sealed de Bruijn statements `realRooted_of_sevenEighths`, `lambdaT_le_of_sevenEighths` |

Not built (readings, each named in `dag/STATE.md`):

- **`WeilCriterionK`, `WeilCriterionE` without the explicit formula** (the `ℚ(i)` and `ℚ(√−3)` routes' classical input):
  positivity on even photon-free windows made of a piece and its mirror image far apart is a one-sided bound on the
  far cross pairing; Landau's theorem then gives zero-freeness. Needs the far pairing of `weilFormChi` in kernel form
  (the `ζ` case is `RH.CrossPairing.weilSB_of_disjoint_kernel`), the door for bump kernels, and no real zero of
  `L(·, χ)` in `(½, 1)`.
- **One-sided forms of the sealed two-sided doors**: `RH.Collab.Mellin.riemannHypothesis_of_twisted_bound` and
  `RH.Thesis.MoebiusDoor.rh_of_mertensSqrt` (for Mertens the relation is `s ζ(s) · transform = 1`, so no ODE step).
- **The even sector by this route**: the sealed `riemannHypothesis_of_evenSector'` says one sector suffices; even windows
  give only one side of the far pairing, and one side is what Landau's theorem needs.

## Second pass (Tom: "keep working on it")

| file | statement |
|---|---|
| `OneSidedGeneral.lean` | `landau_core`: the Landau step for any entire right-hand side `R` (`D · zetaReg · transform = R`); `zetaReg_ne_zero_of_oneSided_general`: relation `−N · zetaReg′ + E · zetaReg`, no zero where the multiplier's numerator `N ≠ 0` (readers of `Λ` against any kernel); `zetaReg_ne_zero_of_oneSided_inverse`: relation `= G`, no zero where `G ≠ 0` (readers of `μ`; no differential equation) |
| `MertensOneSided.lean` | `mertensReader_rel` (`s · zetaReg(s) · ∫₁^∞ x^(−s−1) M(x) dx = s − 1`); `zeta_ne_zero_of_oneSided_mertens_exponent`; **`riemannHypothesis_of_oneSided_mertens`: `σ · M(x) ≤ C x^(½+ε)` for one sign and every `ε` gives RH**: the sealed `RH.Thesis.MoebiusDoor.rh_of_mertensSqrt` with its two-sided bound replaced by one sign |

| `OneSidedZ.lean` | `landau_core_Z`, `ne_zero_of_oneSided_general_Z`: the same Landau step and general door for any entire `Z` with no zero at real points right of `½` in place of `zetaReg` (the form the `χ` routes need, `Z = zetaReg · L(·, χ)`) |

| `DilationAverage.lean` | `dilate_transform`: for `1 < u < 2`, `Re s > 3`, `∫₁^∞ x^(−(s+1)) err0(x u) dx = u^s ∫₁^∞ v^(−(s+1)) err0(v) dv + (u^s − 1)/s` (the transform of one dilate of the sharp error; `err0 = −1` on `[1, 2)` gives the boundary term) |

Still not built: the door for smooth (bump) kernels, which `zetaReg_ne_zero_of_oneSided_general` is ready for (it needs the
Mellin relation of a smooth reader, with `N` the kernel's transform); the one-sided twisted bound; the `χ` routes.

### Third pass (Tom: "Continue"): step 1 of the plan, built

`DilationDoor.lean` (no errors, no warnings, standard axioms): `dilAvg k w x = ∫₁^w err0(x u) k(u) du`,
`dilMult k w s = ∫₁^w k(u) u^s du`; `differentiable_dilMult` (the multiplier is entire); `measurable_dilAvg`, `abs_dilAvg_le`;
`dilReader_rel` (Fubini with `dilate_transform`: `s · transform = K(s) · s · (transform of err0) + K(s) − K(0)`);
**`zeta_ne_zero_of_oneSided_dilAvg`**: for a continuous weight `k`, `1 < w < 2`, one sign and one exponent `e > 0`,
`σ · dilAvg k w x ≤ C x^(½+e)` for large `x` gives `ζ(s) ≠ 0` wherever `Re s > ½ + e` and `dilMult k w s ≠ 0`.

### Fourth pass (Tom: "Go on"): the pole-compensated reader and the Abel bridge, built

The Weil form's far pairing is primes minus pole, and that is exactly a reader of `ψ(t) − t` (no Euler–Maclaurin term), so
this pass is for `errP x = ψ(x) − x` rather than for the `−1`-compensated smooth sums of the old step 2.

- `PoleReader.lean` (no errors, no warnings, standard axioms): `errP`, `errP_eq` (`errP = err0 −` fractional part),
  `dilAvgP`, `abs_dilAvgP_sub_le` (the two dilation averages differ by at most a constant),
  **`zeta_ne_zero_of_oneSided_dilAvgP`** (the dilation-average door for `ψ(x) − x`).
- `AbelBridge.lean`: **`sum_vonMangoldt_sub_integral`**: for `F` of class `C¹` vanishing outside `[c, d]`, `1 < c ≤ d`,
  `Σ_{n ≤ d+1} F(n) Λ(n) − ∫₁^{d+1} F = −∫₁^{d+1} errP(t) F′(t) dt` (Abel summation and one integration by parts).

### Fifth pass (Tom: "Go on"): toward the far pairing

- `CrossSmooth.lean` (compiled against `.lake/intake_build`; it imports the intake module `CrossPairing`):
  `hasDerivAt_crossCorr` (the cross-correlation of a continuous and a `C¹` compactly supported function has derivative the
  cross-correlation with the derivative), `continuous_crossCorr`, `continuous_crossCorr_deriv`,
  `contDiff_one_deriv_of_smooth`.
- `AbelBridge.lean`: `sum_vonMangoldt_sub_integral_of_hasDerivAt`, the bridge for `F` with an explicit derivative on
  `[1, D]` and `F(1) = F(D) = 0` (the kernel `t^(-1/2) X(log t)` is only differentiable for `t > 0`).

### Sixth pass (Tom: "Go on"): the far pairing is a dilation average, its door, and positivity as the one side

All three files are compiled against `.lake/intake_build` (they import the intake module `CrossPairing` through
`CrossSmooth`); no errors, no warnings, standard axioms.

- `FarPairing.lean`: `isBump_deriv` (the derivative of a piece is a piece), `crossCorr_shift` (translating the right piece
  translates the cross-correlation), the kernel `Fk X T t = t^(-1/2) X(log t − T)` with its derivative `Fk'`
  (`hasDerivAt_Fk`, continuity, measurability), `tsum_primes_eq` (the primes read on `X(log n − T)` are a finite sum),
  `integral_pole_eq` (the pole integral in the variable `t = e^y`).
- `FarPairingDoor.lean`: the weight `kap X X′ c U = U^(-3/2) (X′(log U − c) − X(log U − c)/2)` (clamped at `U = 1`),
  `integral_errP_Fk'_eq` (the change of variable `t = x U`), the trivial-zero kernel `triv` with `crossK = e^{y/2} − triv`
  and its bound right of `δ/2`, and
  **`weilSB_far_eq`**: for smooth pieces `u` on `[0, a]`, `v` on `[0, b]`, a margin `δ > 0` and `x ≥ 1`,
  `weilSB u (shift (log x + a + δ) v) = x^(-1/2) · dilAvgP kap e^{a+b+2δ} x − ∫ triv · X`, with `X = crossCorr u v` and
  `kap` built from `X` and `crossCorr u v′`. So the far pairing **is** a dilation average of `ψ(x) − x`, up to a bounded
  trivial-zero term (`abs_tau_le`). Hence the door **`zeta_ne_zero_of_oneSided_far`**: for `a + b + 2δ < log 2`, one sign
  `σ` and an exponent `e > 0`, `σ · weilSB u (shift (log x + a + δ) v) ≤ C x^e` for large `x` gives `ζ(s) ≠ 0` wherever
  `Re s > ½ + e` and the pair's multiplier `dilMult kap e^{a+b+2δ} s` is not zero.
- `PositivityDoor.lean`: `neg_weilSB_le_of_statPos` (the two-piece function `u + v_T` is one test function, so
  nonnegativity of the form gives `−weilSB u v_T ≤ (weilS u + weilS v)/2`: one side, with a constant), and
  **`zeta_ne_zero_of_statPos_pair`**: stationary positivity at every length gives `ζ(s) ≠ 0` at every `s` with
  `Re s > ½` where the multiplier of some pair of short pieces does not vanish.

What this is and is not. For `ζ` the implication "positivity ⇒ RH" is already in the record through the explicit formula
(`RH.LevinsonEquiv.rh_iff_statPos`); this chain reaches the same conclusion from the form's definition, Abel summation and
Landau's theorem, with no explicit formula, which is what the `χ` routes lack. With the seventh pass the multiplier
hypothesis is gone and the chain is "positivity ⇒ RH" on this path.

### Seventh pass (Tom: "Go on"): every point is seen by some pair; positivity ⇒ RH with no explicit formula

`MultiplierCover.lean` (compiled against `.lake/intake_build`; no errors, no warnings, standard axioms):

- **`dilMult_kap_eq`**: if `X` has derivative `X′` and vanishes at `−c` and `L − c`, then
  `dilMult (kap X X′ c) e^L s = −s · ∫₀^L e^{y(s−½)} X(y − c) dy` (the substitution `U = e^y`, `dilMult_kap_exp`, and one
  integration by parts, `integral_cexp_deriv_eq`). The multiplier hypothesis of the far-pairing door in terms of `X` alone.
- **`integral_cexp_ne_zero`**: for `X ≥ 0` continuous with `X(0) > 0`, vanishing outside `[−ρ, ρ]`, and `ρ · |Im z| ≤ 1`,
  that integral is not zero: after removing the phase `e^{cz}` the integrand's real part is
  `e^{(y−c) Re z} cos((y−c) Im z) X(y − c) ≥ 0`, positive at `y = c`. No product formula was needed: the piece is paired
  with itself, so `X = crossCorr φ φ ≥ 0` and `X(0) = ∫ φ² > 0` (`crossCorr_nonneg`, `crossCorr_self_pos`).
- `exists_nonneg_bump`: a nonnegative smooth piece on `[0, a]` for every `a > 0` (Mathlib's `ContDiffBump`). The record's
  earlier nonnegative bump, `RH.RealisationNoGo.symBump` (`plans_2026-11-07/natural_hodge/`), is symmetric about 0 and
  not an `IsBump 0 a`; it was not reused.
- **`zeta_ne_zero_of_statPos`**, **`riemannHypothesis_of_statPos`**: `(∀ L > 0, StatPos L) → RiemannHypothesis`. For a
  given `s`, the piece has length `a = min(1/8, 1/(|Im s| + 1))` and the margin is `δ = 1/8`.

Dependency check (the transitive closure of `riemannHypothesis_of_statPos`, by module, read from Lean): the Weil form's
definition and its archimedean Lévy form (`Def_RH_Thesis_WeilForm`, `LevyEnergy`, `ArchLevy`, `Thesis.CC`), `LevinsonStep`,
`CrossPairing`, `OddPrimeTwo`, `OddSectorTwo`, `Prop41`, the sealed `Collab.Mellin` and `DigammaSeries` statements,
`Shot.riemannZeta_ne_zero_of_real`, Seth Schultz's `NonnegativeMellinBoundary`, this folder's modules, and the sealed door
`riemann_hypothesis_of_zeta_ne_zero`. No module of the explicit formula (zeros side), of `TheSwing`, or of
`LevinsonEquiv` is in it.

What it is not: a proof of anything unconditional. The hypothesis is RH-equivalent (`rh_iff_statPos`), and for `ζ` the
statement itself was already in the record; what is new is the proof, which does not use the zeros.

### The plan from here (steps 1 to 4 are built; 5 is not)

1. **Dilation averages** (built: `DilationDoor.lean`, `PoleReader.lean`).
2. **The far pairing as a dilation average of `errP`** (built: `weilSB_far_eq`).
3. **Positivity gives one side of it** (built: `zeta_ne_zero_of_statPos_pair`).
4. **Every point is seen by some pair** (built: `MultiplierCover.lean`).
5. **The `χ` versions**: the same with `Λ(n)(1 + χ(n))`, `Z = zetaReg · L(·, χ)` (`OneSidedZ.lean`), the far pairing of
   `weilFormChi` (its Lévy form is in `plans_2026-11-12/qi_ground_state_door/`), and no zero of `L(·, χ₋₄)` at real points
   of `(½, 1)` (not in the record). The end of this line is `WeilCriterionK` without `ExplicitFormulaChi`.
