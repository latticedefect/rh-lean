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
| `rungs_all_of_oneSided`: the bound at every `e > 0` ⇒ every rung `2 < D ≤ 4` definite (rung `D` from `e = (D − 2)/8`); its doors **`widen_core_of_oneSided`** (the widening step at every level `n ≥ 2`, the live path's open statement, through the frozen `widen_core_iff_rungDefinite_all`) and **`riemannHypothesis_of_oneSided_rungs`** (through the frozen `rh_of_rungDefinite`) (2026-11-19) | the live path and the fold route's door: one sign of Riesz's error at every exponent closes both |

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

### Eighth pass (Tom: "Go on"): even windows of zero pole moment; the statement of `WeilCriterionK` for `ℚ`

`WeilCriterionK` and `WeilCriterionE` ask, for each off-line zero, for an **even** window with **zero pole moment** and
negative form. The seventh pass used pieces that are neither. This pass does the same argument inside that class, for the
form of `ℚ`, where the far pairing already exists. Before this, in the record: the sealed
`RH.Thesis.PhotonFree.PhotonFreePositivity`, `zeta_ne_zero_of_photonFree`, `exists_photonFree_window_neg`,
`photonFree_iff_rh` (all through the explicit formula); `RH.LevinsonStep.weilS_eq_weilForm`, `weilS_shift`.

- `PieceTransform.lean` (no errors, no warnings, standard axioms): the two-sided transform `lap u z = ∫ e^{wz} u(w) dw`
  with `lap_add`, `lap_const_mul`, `lap_shift`, `lap_reflect`, `lap_deriv` (integration by parts on the line);
  **`lap_crossCorr`**: `lap (crossCorr u v) z = lap u (−z) · lap v z` (Fubini), the product formula of the earlier plan;
  `integral_cexp_shift_eq_lap` (the multiplier's integral is `e^{cz} · lap X z`); the pole-free piece
  `polePiece φ = φ″ − φ/4` with **`lap_polePiece`**: `lap (polePiece φ) z = (z² − ¼) · lap φ z`; `ofReal_poleMoment` (the
  pole moment is the transform at `−½`); **`lap_ne_zero`** (the transform of a nonnegative piece with `a · |Im z| ≤ 1` is
  not zero).
- `PhotonFreeDoor.lean`: `mirrorWin a S p`, the piece `p` and its mirror image, centred: an even window at level `e^{S+a}`
  (`isWindow_mirrorWin`) with zero pole moment when `p = polePiece φ` (`poleMoment_mirrorWin`); after a translation it is
  the two-piece function `p(a − ·) + p(· − S)`, so
  **`neg_weilSB_le_of_photonFree`**: `PhotonFreePositivity` gives `−weilSB (p(a − ·)) (shift S p) ≤ const` for every
  `S > a`. The pair's multiplier is `−s · e^{(c−a)(s−½)} · ((s−½)² − ¼)² · (lap φ (s−½))²`, zero only at `s = 0, 1` for a
  short nonnegative `φ`. Hence **`zeta_ne_zero_of_photonFreePos`**, `riemannHypothesis_of_photonFreePos`
  (`PhotonFreePositivity → RH`, `s = 1` by Mathlib's `riemannZeta_one_ne_zero`), and
  **`exists_photonFree_window_neg_of_offLine`**: for `ξ(ρ) = 0` with `Re ρ ≠ ½` there are `x > 1` and a window `G` with
  `poleMoment G = 0` and `weilForm x G < 0`: the body of `WeilCriterionK` with `weilForm` in place of `weilFormK` (by
  contraposition, with the sealed `xi_zero_iff` and `leaf_iff_thesisRH`).

Dependency check (closure by module, read from Lean): as in the seventh pass, plus `Def_RH_Thesis_PhotonFree`,
`Hammer.WeilCohnElkies.autocorr_eq_zero_of_far`, and for the last theorem `Hub.leaf_iff_thesisRH`, `Xi.xi_zero_iff`,
`Window.leaf_of_thesisRH`. No module of the explicit formula; the one constant taken from the sealed knife's solution
module is `xi`'s unfolding equation.

What it is not: the three statements were sealed already, through the explicit formula. The hypothesis is RH-equivalent.

### Ninth pass (Tom: "Go on"): the `ℚ(i)` form on mirror windows, one side of its far pairing

Before this, in the record: `RH.Plans.DedekindGaussian` (`weilFormK = weilForm + weilFormChi`, `PFLevelK`, and
`archKernelChi_sub_archKernel`: `k_χ − k = π sech(πτ) + log 4`); `RH.QiChain.weilFormK_three_ge` (the split of the `χ`
kernel with Plancherel, at level 3) and `WeilCriterionK`; `RH.CrossPairing.autocorr_add`, `crossCorr_right_zero`,
`RH.LevinsonStep.IsBump.autocorr_far`, `autocorr_shift`. Also `RH.CrossPairing.integral_crossCorr_exp`, the real form of
the product formula: the eighth pass rebuilt it over `ℂ` as `lap_crossCorr` without having found it (the multiplier needs
the complex form).

- `KFarPairing.lean` (compiled against `.lake/intake_build`, imports `PhotonFreeDoor` and `QiChain`; no errors, no
  warnings, standard axioms):
  `psiChi t = Σ_{n ≤ t} Λ(n) χ₋₄(n)` and its dilation average `dilAvgChi`;
  `sum_weight_eq_neg_integral` (Abel summation with general weights against a kernel vanishing at the right end) and
  `integral_gen_Fk'_eq` (the change of variable `t = x U` for a general reader);
  **`weilFormK_le_of_poleFree`**: on an even window of zero pole moment, at every level,
  `weilFormK ≤ 2 weilForm + 2 (primeComb − primeCombChi) + (π + log 4) ∫ g²`;
  `autocorr_mirrorWin`, `comb_mirrorWin` (a weighted prime comb of the mirror window is a finite sum of the kernel `Fk`
  read on the cross-correlation), `integral_pole_mirror_eq_zero` (the pole integral of a pole-free pair vanishes);
  **`pfK_far_bound`**: if `PFLevelK x` holds for every `x > 1`, then for the pair `(p(a − ·), p)`, `p = φ″ − φ/4`, there is
  `C` with `−x^(-1/2) · (dilAvgP kap w x + dilAvgChi kap w x) ≤ C` for all `x ≥ 1`: one side of the dilation average of
  `ψ(x) − x + ψ(x, χ₋₄)`.
- The planned stationary form of `weilFormChi` (step 6a below) was not needed: mirror windows are even, so the sealed
  even-window statements apply, and the `χ` archimedean term is handled by the kernel identity and Plancherel, with no
  Lévy form.

What it is not: the door. `pfK_far_bound` is the hypothesis of a Landau door for the reader `ψ(x) − x + ψ(x, χ₋₄)`; that
door, the real non-vanishing of `L(·, χ₋₄)` and the assembly are not built.

### Tenth pass (Tom: "we have new information", "Yes, write it"): the one-sided far-range door as one theorem

What the route needs of Levinson's cross term, stated once. Before this the pieces were assembled only under full
positivity (`riemannHypothesis_of_statPos`).

- `OneSidedFarDoor.lean` (compiled against `.lake/intake_build`, imports `MultiplierCover`; no errors, no warnings,
  standard axioms):
  `dilMult_self_ne_zero` (the multiplier of a nonnegative piece paired with itself is not zero at `s ≠ 0` when
  `a · |Im s| ≤ 1`; the argument of `zeta_ne_zero_of_statPos`, stated once for every margin `δ`);
  `zeta_ne_zero_of_oneSided_far_self` (one sign, one exponent `e`: `ζ ≠ 0` on `Re s > ½ + e`);
  **`riemannHypothesis_of_oneSided_far`**: if for one sign `σ`, every nonnegative piece `φ` on `[0, a]`, `a ≤ 1/8`, and
  every `e > 0`, `σ · weilSB φ (shift (log x + a + 1/8) φ) ≤ C x^e` for all large `x`, then RH.
- Against the Levinson door (`Cross (log n) (log (n + 1))` for every `n ≥ 2`, the step in both sectors, exact and
  two-sided, between copies that overlap): this hypothesis has copies that do not overlap, one sign, growth `x^e`
  allowed, and no level. Stationary positivity at every length gives it with a constant (`neg_weilSB_le_of_statPos`).
  By `weilSB_far_eq` it is a one-sided bound on a dilation average of `ψ(x) − x` at exponent `½ + e`.
- It is not a proof of any level and it is RH-strength (RH gives it through `statPos_of_rh`, in another module).

### The plan from here (steps 1 to 5 and 6b are built; 6a is not needed; 6c, 6d, 6e are not built)

1. **Dilation averages** (built: `DilationDoor.lean`, `PoleReader.lean`).
2. **The far pairing as a dilation average of `errP`** (built: `weilSB_far_eq`).
3. **Positivity gives one side of it** (built: `zeta_ne_zero_of_statPos_pair`).
4. **Every point is seen by some pair** (built: `MultiplierCover.lean`).
5. **The same inside even windows of zero pole moment, for `ℚ`** (built: `PhotonFreeDoor.lean`).
6. **The field's form** (not built). For `ℚ(i)`, in the order the `ℚ` chain used them:
   a. a stationary form `weilSK` on functions that need not be even, with `weilSK = weilFormK` on even windows and
      translation invariance (the analogue of `LevinsonStep`'s `weilS`; the Lévy form of `weilFormChi` is in
      `plans_2026-11-12/qi_ground_state_door/`);
   b. its far pairing in kernel form (the analogue of `weilSB_of_disjoint_kernel`): the primes enter as
      `Λ(n)(1 + χ₋₄(n))`, the pole is the pole of `ζ` alone;
   c. the reader relation for `Σ Λ(n)(1 + χ₋₄(n)) − x` with `Z = zetaReg · L(·, χ₋₄)` (`OneSidedZ.lean`,
      `ne_zero_of_oneSided_general_Z`), and the dilation and Abel steps, which do not depend on the weights;
   d. no zero of `L(·, χ₋₄)` at real points of `(½, 1)` (not in the record);
   e. the assembly: positivity of `weilFormK` on even pole-free windows gives `ζ(s) · L(s, χ₋₄) ≠ 0`, hence `ζ(s) ≠ 0`,
      right of the critical line, and by contraposition `WeilCriterionK` without `ExplicitFormulaChi`.
   The pieces, the mirror window, the multiplier and its non-vanishing (`PieceTransform.lean`, `MultiplierCover.lean`,
   `mirrorWin`) are independent of the field and are reused as they are.
