# heat_step: each zero pair pays its heat with its own cold (2026-11-19)

Tom, 2026-11-19: "okay but this could tie in", "okay write that down and wire it in please", "connes also has a thermo route to
Rh now all lelves should be good also there shoul dbe other doors that need positivty = ramajaun bound at all levels".

## The reading

ym_gap `YMGap/ZeroPair.lean` (new-physics, read-only here): with time `t = log x` a zero `β + iγ` and its mirror grow like
`x^β`, `x^{1−β}`; their velocity is `tanh((β − ½) log x)`, zero exactly on the line, where the pair is the extremal hole of
temperature zero (`velocity_eq_hawking`: velocity `= 4π r₊ T`); for a family of half-steps the bound of Ramanujan is exactly
that one averaged half-step gives up at least the squared velocity of its pair times its square norm
(`HalfStepFamily.ramanujan_iff_heat`, `heat_per_flip`; at level 167, norm 2, with no hypothesis, `level167_two_heat`).

On the `ζ` side the same split is the record's: a zero `ρ` of `ξ` pays `coshPart g ρ² − sinhPart g ρ²` into the Weil form of a
window `g` (`RH.EFBridge.offLineSum_eq`, sealed), `sinhPart` carrying `sinh((Re ρ − ½) t)`. The cold of the pair is
`coshPart²`, its heat `sinhPart²`; on the line the heat is zero.

## In Lean: `HeatStep.lean` (`RH.HeatStep`)

Compiled with `lake env lean` (imports only built modules); no errors, no warnings; the three printed theorems on
`[propext, Classical.choice, Quot.sound]`.

* `heat g ρ = sinhPart g ρ²`, `cold g ρ = coshPart g ρ²`; `PaysHeatAt x`: on every window of level `x` with pole moment zero,
  every zero of `ξ` off the line has heat at most its cold.
* `weilForm_nonneg_of_paysHeat` (through the sealed `weilForm_eq_onLine_add_offLine`, `offLineSum_eq` and the frozen
  `RH.RungRoute.xiDivisor_nonneg`): then the Weil form is nonnegative there; `pfLevel_of_paysHeat`.
* **`riemannHypothesis_of_paysHeat`**: `PaysHeatAt n` at every integer `n ≥ 4` gives RH (through the frozen
  `riemannHypothesis_of_pfLevel_ge_four`); `paysHeat_of_rh`; **`rh_iff_paysHeat`**.

Open input: `PaysHeatAt n` for `n ≥ 4`, every off-line pair paying its heat with its own cold at every level.

## What it ties to in the record

* The detection tests (`plans_2026-11-19/detection_height/scratch/velocity.py`): a hot pair (`δ = β − ½ ≠ 0`) is seen at its
  height band, at a velocity at detection that falls with `δ` (0.62 at `δ = 0.4` to 0.010 at `δ = 0.005`, height 46.2): the
  ladder reads any pair hotter than a threshold that falls about tenfold every two levels.
* The Ramanujan bound at every level is already the input of sealed doors:
  - `RH.Companion.RamanujanBound` (`Definitions/Def_RH_Triangle_Companion.lean`): at every prime `p` and level `y`,
    `weilForm y (heckeW p v) ≤ 4p · weilForm y v` on photon-free windows `v` (with `heckeW p v` a window); doors
    `RH.WiringAuto.door_68`, `door_72`, `door_316` (with `PhotonFreePositivity` and `WeilTriangle`). In the walk's words,
    `4p·W(v) − W(T_p v) ≥ 0` is the heat a Hecke step at `p` gives up.
  - `RH.OneSided.DilationRamanujan` (`Vendor/Whole/Nov18/RamanujanDoor.lean`): `weilForm y (dilSym t v) ≤ 4 · weilForm y v`
    at every dilation; door `riemannHypothesis_of_dilationRamanujan`.
  - Brandt-tower doors (a `BrandtTower` with a Gram realisation of the Weil form): `RH.PencilGaps.riemannHypothesis_of_eichlerGram_sectors`
    and its `Wire` variant, `RH.WiringAuto.door_505`, `door_506`, `door_521`, `door_522`, `TestA.rh_of_eichlerGram_even`,
    `RH.WiringPass.riemannHypothesis_of_brandt_hilbertPolya`.
* Not in Lean: the Brandt doors' Gram realisation (the record's `2026-11-14_linear_gram`, NEG; this day's `twisted_gram/` tests, a Gram multiplies over
  primes where the form adds); Connes's thermodynamic route (named by Tom, not read here for a door).

## The join with the Ramanujan bound: `HeatRamanujan.lean` (`RH.HeatRamanujan`)

Tom, 2026-11-19: "okay join it prove it", "make it public". Compiled with `lake env lean`; no errors, no warnings; sealed whole
(`Vendor/Whole/Nov19/HeatRamanujan.lean`, 7 theorems, none outside `[propext, Classical.choice, Quot.sound]`); it loads with the
other 173 whole-file modules.

* `explicitFormula_windows`: EFBridge's explicit formula (`RH.Thesis.Assembly.explicit_formula_windows_weighted`, private in
  the sealed file) restated publicly here through `open private … from Vendor.Whole.Nov05.EFBridge`; the sealed file is unchanged.
  `summable_onLine`: the zeros on the line, `m_ρ ĝ(γ)²`, are summable on every window.
* **Window join.** `ramanujanBound_of_rh`: under RH every zero pays `ĝ(γ)²`, and the Hecke step multiplies it by
  `4p cos²(γ log p) ≤ 4p` (`cosTransform_heckeW`), so `W(T_p v) ≤ 4p · W(v)` at every prime `p` and level `y > 1`: this is
  `RH.Companion.RamanujanBound`. **`ramanujanBound_of_paysHeat`**: `PaysHeatAt n` at every `n ≥ 4` gives it (through
  `riemannHypothesis_of_paysHeat`). It is the input of `WiringAuto.door_68`, `72`, `316`, which also take `PhotonFreePositivity`
  and `WeilTriangle`.
* **Zero-level join.** `pairSum q β = q^β + q^{1−β}`; `pairSum_sq_le_iff`: for `q > 0`, `q ≠ 1`,
  `(q^β + q^{1−β})² ≤ 4q ↔ β = ½`, from `(q^β + q^{1−β})² = 4q + (q^β − q^{1−β})²`; `heat_eq_zero_of_onLine`; **`rh_iff_ramanujan_pairs`**:
  RH holds exactly when every zero's pair is within the bound at every prime.
* The way back and the zero level with every prime are `BoundGivesHeat.lean` (next section). The real-pair door
  `rh_iff_ramanujan_pairs` is decided by one prime (its `⇐` uses only `p = 2`).

## The bound gives the heat back: `BoundGivesHeat.lean` (`RH.BoundGivesHeat`)

Tom, 2026-11-19: "fix this", "its pretty obvious how it bring the heat back", "thats what I thought". Compiled with
`lake env lean`; no errors, no warnings; sealed whole (`Vendor/Whole/Nov19/BoundGivesHeat.lean`, 47 theorems, none outside
`[propext, Classical.choice, Quot.sound]`); it loads with the other 174 whole-file modules.

* The deficit of a Hecke step is the heat: `4q·W(v) − W(T_q v) = q·W(v(·+L) − v(·−L))`, `L = log q`, and on a zero the
  odd difference carries `2 sinh((ρ − ½)L)`.
* **Window door.** `RamanujanAt q`: `W(T_q v) ≤ 4q·W(v)` on pole-free windows, at the one prime `q`. Applied to
  `v = c(·+S/2) + c(·−S/2)` (`c` a centred pole-free piece), whose Hecke image is four translates of `c`, the Gram identity
  (`weilS_two`, `weilSB_two_two`) gives `pairAt_secondDiff_le`: `Q(S + 2L) + Q(S − 2L) − 2Q(S) ≤ 2(Q(0) − Q(2L))` for the
  pairing `Q(S)` of `c` with its translate, at every `S`. A second difference bounded along `2L` keeps `Q` below a quadratic
  (`seq_le_quadratic`), from its values on one compact range (`pairAt_bounded`, the sealed `weilSB_far_eq` with
  `|ψ(t) − t| ≤ t² + t`): `pairAt_le_sq`, `Q(log x + a + 1/8) ≤ A(log x / 2L + 1)²`, so `≤ C x^e` at every `e > 0`
  (`pairAt_le_rpow`). That is the one-sided bound of the sealed far-pairing door with `σ = 1`, applied as the dilation
  door applies it: **`riemannHypothesis_of_ramanujanAt`**. The dilation door used every dilation `S/2` to reach every
  distance; here one dilation `log q` and every separation of the two copies reach them.
* Joins: `rh_iff_ramanujanAt` (every prime `q`), `riemannHypothesis_of_ramanujanBound` (through `q = 2`),
  `rh_iff_ramanujanBound`, **`paysHeat_of_ramanujanBound`** (the bound gives every pair's heat paid at every level),
  `paysHeat_iff_ramanujanBound`, **`dilationRamanujan_iff_ramanujanBound`**, `dilationRamanujan_iff_ramanujanAt`. The
  Companion doors `door_68`, `72`, `316` ask `PhotonFreePositivity` and `WeilTriangle` beside `RamanujanBound`; the bound
  alone is now a door.
* **Zero level, every prime.** `lap_heckeW`: the Hecke step multiplies the transform of a piece at `ρ − ½` by
  `q^ρ + q^{1−ρ}`, the complex pair with the zero's height in it. `normSq_heckePair`:
  `|q^ρ + q^{1−ρ}|² = 4q(sinh²((β − ½) log q) + cos²(γ log q))`; `pairWithin_iff`: within the bound exactly when
  `sinh²((β − ½) log q) ≤ sin²(γ log q)`, the pair's heat at the step `log q` paid by its turn. `not_pairWithin_of_band`: the
  prime `q` clears every zero with `|β − ½| ≥ 1/log q`; `exists_offLine_pairWithin`: at every `q` some point off the line
  passes (`β − ½ = arsinh 1 / log q`, `γ = π/(2 log q)`), so no single prime decides; **`rh_iff_pairsWithin`**: RH exactly
  when every zero is within the bound at every prime (the `⇐` takes a prime past `e^{1/(β − ½)}`).
* What it is: an equivalence. The open input of the window door is `RamanujanAt q` at one prime, RH-strength
  (`rh_iff_ramanujanAt`); at the zero level any infinite set of primes decides, and the bands `1/log p` shrink with `p`.

## Quick test: the finite side of the one-prime door (not a receipt)

`scratch/stein_inertia.py` (`.out` beside it): on the Brandt modules of levels 23, 37, 101, 103, 131, 199, `B(2)/√8` has
one eigenvalue outside the unit disk (the photon, `3/√8`; the largest cusp eigenvalue is 1.618 … 2.782 against
`2√2 = 2.828`), and every form `G` with `8G − B(2)ᵀ G B(2)` positive definite (5 random right sides per level) has exactly
one negative direction. This is the Stein inertia theorem (classical, not in Lean): with Ramanujan at 2, a Brandt form whose
`T₂`-deficit is positive has the Hodge shape, one negative direction. So the deficit forms of `RamanujanAt 2` and the
no-negative-plane forms of the Hodge-index limit doors are, at each Brandt level, the same forms; what neither door has is
their convergence to `ζ`'s Weil form on windows.

## The Brandt latch: `BrandtLatch.lean` (`RH.BrandtLatch`)

Tom, 2026-11-19: "brand rmamajunan is new it works it sjust a heavy load but proven", and the latch paragraph pasted back.
Compiled with `lake env lean`; no errors, no warnings; sealed whole (`Vendor/Whole/Nov19/BrandtLatch.lean`, 5 theorems, none
outside `[propext, Classical.choice, Quot.sound]`); it loads with the other 175 whole-file modules.

* `zetaDeficit q y v = 4q·W(v) − W(T_q v)`, the input of `riemannHypothesis_of_ramanujanAt`. Its Brandt counterpart is the
  record's pencil `RH.BrandtTower.pen q u v = 4q⟪u, v⟫ − ⟪T_q u, T_q v⟫` (`pencil_eq_deficit`), nonnegative on cusp vectors
  by the tower's Ramanujan field (`pen_cusp_nonneg`) and with exactly one negative direction, the photon (`pen_noNegPlane`).
* `ramanujanAt_of_deficit_limit`, `riemannHypothesis_of_deficit_limit`: forms nonnegative on pole-free windows converging
  to `ζ`'s deficit give `RamanujanAt q`, so RH.
* **`riemannHypothesis_of_pencil_limit`**: Brandt towers at levels prime to `q`, maps sending pole-free windows to cusp
  vectors, and the towers' pencils there converging to `ζ`'s deficit: RH. The Ramanujan field is where FLT's bound enters
  (proved at every level on the FLT tree; here the towers carry it as their field, as every `RH.BrandtTower` does).
* `riemannHypothesis_of_intertwining_limit`: realisations at one prime, `Φ(T_q v) = T_q Φ(v)`, cusp-valued on pole-free
  windows, with `Re⟪Φv, Φv⟫ → W(v)` on windows, give the pencils and so RH.
* Open input: the convergence. The general Stein lemma of the quick test above is `PinnedReading.stein_cusp_nonneg`.

## The latch with its map pinned: `PinnedLatch.lean` (`RH.PinnedLatch`)

Tom, 2026-11-19: "Yes, pin it"; "every odd prime is all of the except 2" (with the Hecke prime `q = 2`, FLT's levels, every
odd prime, are every level the latch can use). Compiled with `lake env lean`; no errors, no warnings; sealed whole
(`Vendor/Whole/Nov19/PinnedLatch.lean`, 8 theorems, none outside `[propext, Classical.choice, Quot.sound]`); it loads with the
other 176 whole-file modules.

* **The map free is RH.** `exists_free_pencil_limit_of_rh`: under RH, one cusp vector `u` with a positive pencil, scaled
  by `√(max(deficit, 0)/pen(u))` for each window, meets the hypotheses of `riemannHypothesis_of_pencil_limit` exactly;
  `free_pencil_limit_iff_rh`. The Ramanujan bound is then used on one vector only. The other session's
  `flt_ramanujan/FLTDeficitLatch.lean` (`rh_of_flt_deficit_limit`, standard axioms, committed by it as 005824475) has its map
  free in the same way.
* **Pinned.** `heckeL q`, the Hecke step as an `ℝ`-linear map; `Pinned B q`: an `ℝ`-linear map to the tower with
  `Φ(T_q v) = T_q Φ(v)`; `Pinned.form v = Re⟪Φ v, Φ v⟫`; `pinned_pencil`: the pencil on the image is
  `4q·form(v) − form(T_q v)`; **`riemannHypothesis_of_pinned_limit`**: those deficits converging to `ζ`'s deficit at `q` on
  pole-free windows give RH, the Ramanujan bound used on the whole image.
* **What a pinned map reads.** `pinned_pow`, `pinned_aeval`: it carries a real polynomial in the Hecke step to the same
  polynomial in `T q`; `pinned_kills`: it vanishes on the image of `minpoly ℝ (T q)` in the Hecke step. The reading at the
  Satake points is in `PinnedReading.lean` (next section); not in Lean: that the image of `minpoly(T_q)` on windows is
  exactly the windows whose transform vanishes at those points (a Paley–Wiener division). So a pinned map reads a window only through its transform at the
  Satake points, the reading of the Brandt-sites route (row "Brandt sites and couplings"): the pinned latch's open input is
  that route's, the Satake points and weights approaching `ζ`'s zero heights, chosen without the zeros.

## The finite side in Lean: `PinnedReading.lean` (`RH.PinnedReading`)

Tom, 2026-11-19: "bring it in", "we have the satake angle". Compiled with `lake env lean`; no errors, no warnings; sealed whole
(`Vendor/Whole/Nov19/PinnedReading.lean`, 19 theorems, none outside `[propext, Classical.choice, Quot.sound]`); it loads with
the other 177 whole-file modules.

* **Stein** (`stein_cusp_nonneg`): on a Brandt tower at a prime `q` prime to the level, a function `G` with
  `|G x| ≤ K‖x‖²` and `c‖x‖² ≤ 4q·G(x) − G(T_q x)` on the cusp space (`c > 0`) is nonnegative there. Proof: iterate
  `T_q`, `‖T_q x‖² ≤ 4q‖x‖²` on the cusp space (`T_cusp_sq_le`, from the record's `cusp_norm_bound`), and sum the deficits;
  past `k ≥ K·4q/c` steps the sum beats the bound. The finite counterpart of `RamanujanAt q ⇒ RH`, and the quick test
  `scratch/stein_inertia.py` as a theorem (cusp positivity, so at most the photon negative).
* **The Satake reading.** `heckeL_cos`: `T_q cos(τ·) = 2√q cos(τ log q)·cos(τ·)`; `heckeL_cosh_half`:
  `T_q cosh(·/2) = (q + 1)·cosh(·/2)`. `pinned_eigen`: a pinned map sends eigenfunctions to eigenvectors; `eigen_cusp`: an
  eigenvalue other than `q + 1` has its eigenvector off the photon; `eigen_le`: a cusp eigenvalue has `|μ| ≤ 2√q` (the
  Ramanujan field). Hence `pinned_reads_satake` (`Φ(cos(τ·))` is a cusp eigenvector with eigenvalue `2√q cos(τ log q)`, or
  zero), **`pinned_reads_at_satakeAngle`** (if it is not zero, `τ log q = ±satakeAngle q μ + 2πk`, the record's
  `RH.BornFloor.satakeAngle`), **`pinned_reads_pole`** (`Φ(cosh(·/2))` is a multiple of the photon).
* **Where the points sit.** `heckePair_line`: `q^{½+iz} + q^{½−iz} = 2√q cos(z log q)`; `im_heckePair`; **`satake_on_line`**:
  a real pair within the bound puts `ρ` on the line; **`photon_point_iff`**: `q^β + q^{1−β} = q + 1` exactly at `β = 0, 1`, the
  pole. On the finite side every Satake point is on the line and the photon sits at the pole.
* Not in Lean: the Paley–Wiener step (a pinned map's values on windows from its values at the Satake points), which needs
  a continuity of the map the door does not assume.

## One step, no prime: `SecondDiffDoor.lean` (`RH.SecondDiffDoor`)

Tom, 2026-11-19: "okay keep going". Compiled with `lake env lean`; no errors, no warnings; sealed whole
(`Vendor/Whole/Nov19/SecondDiffDoor.lean`, 8 theorems, none outside `[propext, Classical.choice, Quot.sound]`); it loads with
the other 178 whole-file modules.

The proof of `riemannHypothesis_of_ramanujanAt` used the prime only to produce one step `2 log q` along which the far
pairing `Q(S)` (of a short symmetric pole-free piece with its translate by `S`) has a bounded second difference.
`SecondDiffBounded h`: for every such piece, `Q(S + h) + Q(S − h) − 2Q(S) ≤ D` beyond some distance.

* `pairAt_le_sq_of_secondDiff`, `pairAt_le_rpow_of_secondDiff`: a bounded second difference along `h` keeps `Q` below
  `A(log x / h + 1)²`, so below `C x^e` at every `e > 0`; `zeta_ne_zero_of_secondDiff`; **`riemannHypothesis_of_secondDiff`**:
  any one step `h > 0` gives RH.
* `abs_pairAt_le_of_rh`: under RH `|Q(S)| ≤ (weilS p + weilS p)/2` beyond the piece's width (above by the dilation door's
  `weilSB_le_of_dilationRamanujan`, below by the photon-free door's `neg_weilSB_le_of_photonFree`); `secondDiff_of_rh`;
  **`rh_iff_secondDiff`**: RH holds exactly when the second difference along one step is bounded above.
* `secondDiff_of_ramanujanAt`: the one-prime door is the step `2 log q`.
* On the zero side (by hand): the second difference along `h` multiplies a zero's term `e^{(ρ − ½)S}` by
  `4 sinh²((ρ − ½)h/2)`, the heat at the step `h/2`; an off-line zero makes it grow like `e^{(β − ½)S}` with a turning sign,
  an on-line zero keeps it bounded. By the far-pairing formula `Q(S)` is a localized `x^{−1/2}(ψ(x) − x)` near `x = e^S`, so
  the input is a one-sided bound on second differences of that prime count along the multiplicative step `e^h`.

## Quick test: the second-difference input on primes (repeated as receipt `2026-11-19_secondDiff_primes`)

Repeated under the receipt (run a equal to this test at every printed digit; runs to `10⁸` and a second piece `a = 1/16`; a planted
off-line control): verdict inconclusive by its registered rule (every ratio at most 0.29, no band growth; the control grew
the step-`2 log 2` maximum 1.58 times, below the registered factor 2). The control rerun `2026-11-19_secondDiff_control` is
positive: the planted term shows as band growth (`G > 1`) wherever it grows at least 2.5 times on its own (`δ ≥ 0.10`, `γ = 20, 30`),
not at `δ = 0`, and is hidden by `ζ`'s background at `δ = 0.05`. The numbers below are the quick test's.

Tom, 2026-11-19: "Measure on primes". `scratch/secondDiff_primes.py` (`.out` beside it): one piece,
`φ(w) = exp(1 − (a/2)²/(w(a − w)))` on `[0, a]`, `a = 1/8`, `p = φ″ − φ/4` (pole moments of `p` at `1.7·10⁻¹¹`,
`∫A e^{r/2} = −4.6·10⁻¹³`); `Q(S)` from the sealed kernel formula (trivial-zero term and the prime-power sum) with every prime
power up to `3·10⁷`, so `S ≤ 14.88` (`x` up to about `3·10⁶`); `Q(0) = weilS p = (1/π)∫|p̂|²k` from the archimedean integral
(`1.058·10⁶`, the scale of `p`). As measured:

* `max |Q(S)|/Q(0)` (RH bound 1): 0.221 on `S ∈ [0.15, 2)`, 0.286 on `[2, 5)`, 0.173 on `[5, 8)`, 0.169 on `[8, 11)`, 0.145 on
  `[11, 14)`, 0.156 on `[14, 14.88)`.
* Step `2 log 2`: `max (Q(S + 2L) + Q(S − 2L) − 2Q(S)) / D = 0.288` (at `S = 2.95`), `D = 2(Q(0) − Q(2 log 2))`; by band
  0.288, 0.199, 0.173 on `[0, 6)`, `[6, 11)`, `[11, ·)`. `Q(2 log 2)` has the prime power 4 at its centre.
* Steps `2 log 3`, 1, 0.5, 0.1: `max / 4Q(0)` = 0.148, 0.121, 0.153, 0.168, every one largest near `S = 2.84 … 2.95`
  (`x ≈ 17 … 19`) and falling by band (0.106, 0.082, 0.086, 0.094 past `S = 11`).
* Reading (by hand): under RH `Q(S) = Σ_γ m_γ |p̂(γ)|² cos(γS)` up to the trivial-zero term, an almost periodic function, so
  its sup over all `S` is `Q(0)` (approached only over very long ranges) and the band maxima above do not mean a uniform
  margin. What the data show is no growth in `S` up to `3·10⁶`: an off-line zero would show as `e^{(β − ½)S}` growth.

## Quick test: the Born witness's difference version (not a receipt)

Tom, 2026-11-19: "born neg for what? diff did you try it". `2026-11-12_born_exact` (negative) tested the Born witness
`B = 2Σ ĝ(θᵢ/log 2)²` over the cusp Satake angles against `W`: it grows with the Brandt dimension. `scratch/born_deficit.py`
(`.out`, `.json`; imports `compute/sage/born_exact/born_exact.py` unchanged; same windows `x = 2, 3, 5, 11` and levels
`p = 101 … 3001`) tests the deficit at `q = 2`, the input of the one-prime door and the latch: `ζ`'s
`D_ζ = 8W(g) − W(T₂g)` against `D_exact = 2Σ_cusp (8 − tᵢ²) ĝ(θᵢ/log 2)²` and `D_per` (every lift `(±θᵢ + 2πk)/log 2`). As
measured:
* `D_ζ` = `1.350·10⁴`, `2.540·10³`, `386.6`, `81.77` at `x = 2, 3, 5, 11` (positive; `D_ζ/W` = 4.63, 4.47, 3.54, 4.14).
* `D_B/D_ζ` grows linearly with the dimension (`D_exact/D_ζ/dim` at `x = 2`: 0.0052 from `p = 263` to 3001).
* The shape is frozen: the spread `max/min` of `D_B/D_ζ` over the four windows is 279 (exact angles) and 4.5 (all lifts) at every
  level from `p = 263` to 3001. One scale per level (what the pencil latch allows) would need the spread to fall to 1.
* Reading: normalized by the dimension the Brandt deficit tends to the Plancherel average of `(8 − t²)ĝ²`, a fixed functional
  of the window with no zeros in it, as the Born witness itself does. The difference version fails like the witness.

## Quick test: the Born floor redone in Sage, rigorous (not a receipt)

Tom, 2026-11-19: "retest the born floor now in sage", "Yes, rerun it". `scratch/born_floor_sage.py` (`.out`, `.json`): the
Hecke-2 eigenvalues of `BrandtModule(p)` from its characteristic polynomial factored over `ℤ`, roots isolated in
`RealIntervalField(300)` (multiplicities kept, the photon the root 3); `ĝ` at each Satake point by arb's integrator with the
bump's end segments bounded (`≈ e^{−99}`); same windows and levels as `born_exact` and `born_deficit`; 11 s on 15 processes.
Every printed ratio equals the float64 runs': `B/W` at `x = 2` from 0.05756 (`p = 101`) to 1.565 (`p = 3001`), `B/W/dim` 0.0063
throughout; `D/D_ζ` spread over the four windows 328 → 279, frozen from `p = 263`; ball radii at most `6·10⁻³²`. The largest cusp
eigenvalue is 2.8209 against `2√2 = 2.8284` at every level (Ramanujan, from the balls). The negative of `2026-11-12_born_exact`
and of the difference version stands with rigorous arithmetic.
