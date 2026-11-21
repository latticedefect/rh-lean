# windowed_landau (2026-11-21): the windowed Landau step on our objects, and N3 of alpo_skeleton

`WindowedLandau.lean` (namespace `RH.WindowedLandau`, no `sorry`, 1,196 lines) proves Landau's one-sided step with the
bound only on windows `[Y, Y^{1+δ}]`, for `RH.FamilyDoor.Gm`, following the outside tree's argument
(`.lake/alpo/x/lean/src/Development/AutomorphicArithmetic/DedekindLFunctions/`, read as text only; cited below as
`LT/<file>:line` for `LandauTheorems/<file>`). `alpo_skeleton/Skeleton.lean` imports it and proves N3,
`formB_strip_cyc`, from `lFunction_ne_zero_of_windows`. After this pass `RH.AlpoSkeleton.everyCharacter` (the GRH root's
statement) depends on `sorryAx` only through `stepanov_on_windows` (N4s): the door
`RH.AlpoSkeleton.everyCharacter_of_stepanov` (in Skeleton; first checked as `scratch/axioms_check.lean`) proves
`EveryCharacter` from `∀ ψ, StepanovOnWindows ψ` on the standard axioms.

## Is the statement true as written

Yes. `FormBStrip (3/2)` at `Level.cyc ψ`: for `½ < θ < 1`, if `{x | Gm x ≤ x^θ}` has windows `[Y, Y^{3/2}]` beyond every
point, no `L(φ.χ, s)` with `φ ∈ KEPT` vanishes on `θ < Re s < 1`. The outside tree's step (`LT/ZeroFreeOfRpowWindow.lean:11`)
needs `0 < θ < 1`, `δ > 0` and `Gm ≤ C y^θ` on the windows; ours is `δ = ½`, `C = 1` for the level's `Gm`, i.e.
`C = 6o + 2` for `RH.FamilyDoor.Gm` (`famGm_eq`). `½ < θ` is used only as `0 < θ`; the conclusion holds on all of
`Re s > θ` (the strip is what `FormBStrip` asks). No hypothesis was missing; no statement was changed.

## The correspondence (theirs → ours)

| theirs | ours |
|---|---|
| `CharFamily` (`CharFamily.lean:24`): `ι`, `N`, `χ`, real weights `a i > 0`, `N i = 1 ∨ χ i ≠ 1` | `RH.FamilyDoor` family: `ι`, `N`, `χ` with every `χ i ≠ 1`, natural weights `a₀` (on `Gz`) and `a i` |
| `Gchi`, `G`, `Gm F = Σ aᵢ Re Gchi(χᵢ)` (`CharFamily.lean:10–36`) | `RH.FamilyDoor.Gm χ a₀ a = a₀ Gz + Σ aᵢ · 2 Re gChi(χᵢ)`; their `G` is our `Gz` (`ramp` over `range(⌊y⌋+1)` with `max(y/n − 1, 0)` against `Icc 1 ⌊y⌋` with `y/n − 1`: the `n = 0` term is `0` and `n ≤ y`) |
| the level's `Gm` (`ExplicitFormulaErrorOfHostConditions.lean:24–38`, transliterated as `Level.Gm`) | `Level.Gm = Gz + Σ_{Nt} (3o+1)⁻¹ Re gChiL`; `famGm_eq`: `FamilyDoor.Gm (Nt, a₀ = 6o+2, aᵢ = 1) = (6o+2) · Level.Gm` for `x ≥ 0` |
| `zeroSet F` (`LandauZeroFreeCriterion.lean:11`): `Re ρ > 0` and some `L(χᵢ, ρ) = 0` or `L(χᵢ, ρ̄) = 0` | `zfamZeros`: `Re ρ > 0` and `Zfam ρ = 0`, `Zfam = zetaReg^{a₀} Πᵢ (L(χᵢ) L(χᵢ⁻¹))^{aᵢ}` (the same set when all weights are positive, `L(χ⁻¹, ρ) = conj L(χ, ρ̄)`) |
| `Φ = Σ aᵢ/2 (Φ1ᵢ + Φ2ᵢ)`, one transform per character and its conjugate (`LT/poleData.lean:248`) | `famPhi = RZ/(s · Zfam)`, one transform for the family, from `RH.FamilyDoor.rel_rC` (`s Z(s) tailMellin(rC)(s) = RZ(s)` on `Re s > 2`) |
| residue `Σ aᵢ/2 (m1ᵢ + m2ᵢ) · (−1/(ρ(ρ−1)))` | `m · (−1/(ρ(ρ−1)))`, `m` the order of `Zfam` at `ρ` |
| `WindowHyp` (in `y`, `CharFamily.lean:41`) → `WindowHypU` (in `u`) by a change of variables | `WindowHypU` directly from the windows in `y` (`windowHypU_of_rpow`): majorant `|C| e^{θu}`, weighted mass `|C| δ U` |

Not ported (replaced by `RH.FamilyDoor`'s Mellin relation): `LT/poleData.lean:22,91,137,241,248` (`poleData_abstract`,
`poleData_integrable`, `poleData_char`, `poleData_inv_zero`, `poleData`), `LT/mellinGchiOfNeOne.lean`,
`LT/mellinGchiModOne.lean`, `LT/MellinRamp.lean`, `LT/measurableGchi.lean`, `LT/GchiGrowth.lean`, `LT/GchiConj.lean`,
`LT/LFunctionConj.lean`, `LT/CharFamilyLFunctionNeZeroOfOneLeRe.lean`, `LT/WindowHypOfRpow.lean`,
`LT/WindowHypUOfWindowHyp.lean`, `LT/lemmaL.lean`, `LT/ZeroFreeOfRpowWindow.lean` (all read end to end).

## What was proved (`RH.WindowedLandau`, all on `[propext, Classical.choice, Quot.sound]`)

Abstract step (from their file:line; proofs follow theirs, two unused hypotheses dropped):
- `PoleData g Φ Z`, `WindowHypU g θ δ` — the structure and the window hypothesis in `u` (`LandauZeroFreeCriterion.lean:15,25`).
- `growth_contra` — `d < e` ⇒ `∃ η > 0`, `C e^{ηU}/e^k < c/d^k` for large `U`, `k ≥ U` (`LT/LandauGrowthContra.lean:9`).
- `kernel_max` — `u^k e^{−au}/k! ≤ a^{−k}` (`LT/LandauKernelMax.lean:9`); `kernel_integral` — `∫₀^∞ u^k e^{−au}/k! = a^{−(k+1)}` (`LT/kernelIntegral.lean:9`).
- `kernel_integrable`, `kernel_chernoff`, `tails_pow`, `tails` — some `σ > 2`, `C` with: every `U ≥ 1` has `k ≥ U` with the kernel's mass off `[U, (1+δ)U]` `≤ C σ^{−k}` (`LT/landauTails.lean:10,18,62,80`).
- `laplace_pow_integrable`, `laplace_meas`, `laplace_bound`, `laplace_hasDerivAt`, `iteratedDeriv_laplace` — `Φ^{(k)}` of a Laplace transform is the transform of `(−u)^k g` on `Re s > 2` (`LT/IteratedDerivLaplace.lean:9,16,22,48,84`).
- `coeff_eq` — `(−1)^k Φ^{(k)}(s)/k! = ∫ g u^k e^{−su}/k!` (`LT/LandauCoeff.lean:10`).
- `cauchy_coeff` — Cauchy's estimate `‖Φ^{(k)}(z)/k!‖ ≤ M r'^{−k}` (`LT/LandauCauchy.lean:9`).
- `iteratedDeriv_simple_pole`, `pole_coeff` — near a simple pole the `k`-th coefficient is `c/(z−ρ)^{k+1} + O(r'^{−k})` (`LT/LandauPoleAsym.lean:10,19`; their `ρ ∈ ball z r` hypothesis was unused and is dropped).
- `pole_re_le_two` — every pole has `Re ρ ≤ 2` (`LT/LandauPoleReLe.lean:9,29`, merged).
- `finite_inter_closedBall` — finitely many poles in a closed disc in `Re > 0` (`LT/LandauFinite.lean:9`).
- `eq_of_equidistant`, `nearest_pole` — a point `σ + iγ` with a unique nearest pole, isolated in a disc of radius `≤ D` (`LT/LandauNearest.lean:10,36`).
- `eq_ofReal_of_dist_le`, `dichotomy` — a pole-free disc about `σ` with a pole closer in real part, or a real nearest pole `β > θ` (`LT/LandauDichotomy.lean:10,24`; unused `hle`, `hθσ` dropped).
- `window_ineq_integrable`, `window_ineq` — `|a_k(σ+iγ)| + Re a_k(σ) ≤ 2(σ−θ)^{−k}∫_U^V R e^{−θu} + 2C₀ ∫_{off} …` (`LT/landauWindowIneq.lean:10,27`).
- `window_contra`, `window_key`, `re_pos_of_mem_ball` (`LT/landauWindow.lean:20,40,75`).
- **`re_le_of_window`** — `PoleData g Φ Z`, `0 < θ < 1`, `δ > 0`, `WindowHypU g θ δ` ⇒ `∀ ρ ∈ Z, Re ρ ≤ θ` (`LT/landauWindow.lean:83`).

Windows and the family (written here on our objects):
- **`windowHypU_of_rpow`** — `G y ≤ C y^θ` on windows `[Y, Y^{1+δ}]` beyond every point ⇒ `WindowHypU (u ↦ G(e^u)) θ δ` (replaces `LT/WindowHypOfRpow.lean:27` and `LT/WindowHypUOfWindowHyp.lean:29`).
- `analyticAt_dslope` (`LT/poleData.lean:17`), `logDeriv_local` — `f′/f = m/(s−ρ) + h` near `ρ` (`LT/LogDerivLocal.lean:9`), `integral_exp_change` — `∫₀^∞ G(e^u)e^{−su} = ∫₁^∞ G(y) y^{−s−1}` (`LT/poleData.lean:114`).
- `zfamZeros`, `famPhi` (definitions); `measurable_SC`, `measurable_Gm`; `Gm_eq_GintC` (`Gm = GintC` for `x ≥ 1`); `FZ_one`; `zfam_ne_zero_of_one_le_re`; `zfam_not_eventually_zero`.
- `famPhi_eq_tailMellin` — `famPhi = tailMellin (rC …)` on `Re s > 2` (from `rel_rC`, `Zfam_rel`, `Zfam_one`); `tailMellin_rC_eq` — `tailMellin (rC …) s = ∫₁^∞ Gm(y) y^{−s−1}`; `famPhi_laplace` — `famPhi s = ∫₀^∞ Gm(e^u) e^{−su}` on `Re s > 2`.
- `famPhi_eq` — `famPhi = (−Zfam′/Zfam + A s − a₀)/(s(s−1))` off `0, 1` and the zeros; `famPhi_pole` — at a zero of order `m`, `famPhi = c/(s−ρ) + h`, `c = −m/(ρ(ρ−1)) ≠ 0`, real positive at a real zero (`0 < ρ < 1`).
- **`poleData_family`** — `PoleData (u ↦ Gm χ a₀ a (e^u)) (famPhi χ a₀ a) (zfamZeros χ a₀ a)` for `∀ i, χ i ≠ 1`.
- **`zfam_ne_zero_of_windows`** — `Gm ≤ C y^θ` on windows `[Y, Y^{1+δ}]` beyond every point, `0 < θ < 1`, `δ > 0` ⇒ `Zfam s ≠ 0` on `Re s > θ`.
- **`lFunction_ne_zero_of_windows`** — the same hypotheses ⇒ `ζ(s) ≠ 0` (`a₀ ≠ 0`, `s ≠ 1`) and `L(χᵢ, s) ≠ 0` (`aᵢ ≠ 0`) on `Re s > θ`.

In `Skeleton.lean`: `formB_strip_cyc` proved (the windows of `Level.Gm` give windows of `FamilyDoor.Gm` with
`C = 6o + 2` by `famGm_eq`; `lFunction_ne_zero_of_windows` with `δ = ½`; the trivial character through
`LFunction_modOne_eq`, the others as members of `Nt`). `gChiL_eq` and `famGm_eq` were moved, unchanged, from the
"Our door" section to just above `formB_strip_cyc` (they were declared after it). The module docstring's list of
`sorry` nodes was corrected; `#print axioms RH.AlpoSkeleton.formB_strip_cyc` was added to the print list.

## Build (repository root) and times

- `lake env sh -c "LEAN_PATH=$PWD/.lake/alpo_skeleton_scratch:\$LEAN_PATH lean --root=intake/raw/plans_2026-11-21/windowed_landau -o .lake/alpo_skeleton_scratch/WindowedLandau.olean -i .lake/alpo_skeleton_scratch/WindowedLandau.ilean intake/raw/plans_2026-11-21/windowed_landau/WindowedLandau.lean"`: 9 s, no warning.
- `sh intake/raw/plans_2026-11-20/alpo_skeleton/build.sh deps` (now seven modules; WindowedLandau added after FamilyJoin, and `one` takes the folder path): UpperLandau 6 s, FamilyDoor 6 s, FamilyUpper 5 s, StepanovWindows 10 s, HeckeTwoTrace 12 s, FamilyJoin 5 s, WindowedLandau 9 s, Skeleton 7 s; 60 s in all. `Skeleton.out`: no error; `declaration uses sorry` at 370 (`stepanov_on_windows`) and 482 (`pairEx`) only.
- `sh intake/raw/plans_2026-11-20/alpo_skeleton/build_core.sh`: 14 s in all (Core 6 s); `Core.out` unchanged, no error.
- `sh scripts/forbidden-scan.sh`: clean.

## `#print axioms`, as printed

`WindowedLandau.lean`:

    'RH.WindowedLandau.re_le_of_window' depends on axioms: [propext, Classical.choice, Quot.sound]
    'RH.WindowedLandau.windowHypU_of_rpow' depends on axioms: [propext, Classical.choice, Quot.sound]
    'RH.WindowedLandau.poleData_family' depends on axioms: [propext, Classical.choice, Quot.sound]
    'RH.WindowedLandau.zfam_ne_zero_of_windows' depends on axioms: [propext, Classical.choice, Quot.sound]
    'RH.WindowedLandau.lFunction_ne_zero_of_windows' depends on axioms: [propext, Classical.choice, Quot.sound]

`Skeleton.out` (the lines for the path):

    'RH.AlpoSkeleton.riemannHypothesis' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
    'RH.AlpoSkeleton.everyCharacter' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
    'RH.AlpoSkeleton.zeroFreeAll' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
    'RH.AlpoSkeleton.windowBound' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
    'RH.AlpoSkeleton.zeroFreeAll_of_windows' depends on axioms: [propext, Classical.choice, Quot.sound]
    'RH.AlpoSkeleton.formB_strip_cyc' depends on axioms: [propext, Classical.choice, Quot.sound]

`scratch/axioms_check.lean` (`lake env lean` on the compiled `Skeleton`; output in `scratch/axioms_check.out`):

    'everyCharacter_of_stepanov' depends on axioms: [propext, Classical.choice, Quot.sound]

`everyCharacter_of_stepanov : (∀ ψ, StepanovOnWindows ψ) → RH.AlpoClose.EveryCharacter` is
`imprimitive (zeroFreeAll_of_windows formB_strip_cyc (windowBound_of_stepanov h))`.

## Not read

`LT/ChBalance.lean`, `LT/ChCore.lean`, `LT/ChTop.lean`, `LT/mertensUpper.lean` (outside the cone of
`zeroFree_of_rpow_window`). The open input of the route is unchanged: N4s, `stepanov_on_windows` (the bound on windows at
every cyclic level, `windowBound_iff_stepanov`).
