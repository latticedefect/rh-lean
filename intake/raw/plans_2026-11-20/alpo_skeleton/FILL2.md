# alpo_skeleton, fill pass 2 (2026-11-20): what of our record fills the three `sorry`s

`Skeleton.lean` (`RH.AlpoSkeleton`) after this pass: 3 `sorry` (before: 3). Build: `sh intake/raw/plans_2026-11-20/alpo_skeleton/build.sh deps`
(six imported intake modules, now also `HeckeTwoTrace` and `FamilyJoin` from `level_join/`, 49 s) or `build.sh` (Skeleton only,
6–7 s). `Skeleton.out`: no error; three `declaration uses sorry` warnings; `sorryAx` only on the five top nodes (`riemannHypothesis`,
`everyCharacter`, `widen_core_ge_three`, `zeroFreeAll`, `windowBound`); every new theorem prints `[propext, Classical.choice, Quot.sound]`.
New imports: `Vendor.Whole.Nov20.StepanovM5` (sealed), `FamilyJoin` (intake, compiled into `.lake/alpo_skeleton_scratch/`).

| node | before | after |
|---|---|---|
| N3 | `formB_cyc : FormBAt (3/2)`, `0 < θ < 1`, conclusion `Re s > θ` | `formB_strip_cyc : FormBStrip (3/2)`, `½ < θ < 1`, conclusion `θ < Re s < 1` (strictly smaller; their statement kept as the `Prop` `FormBCyc`, `formBStrip_of_formBCyc`) |
| N4s | `stepanov_on_windows`, `sorry` | still `sorry` for the general `ψ`; proved equivalent to N4 (`windowBound_iff_stepanov`); filled at `χ₋₄`, `χ₋₃` from three smaller nodes (below) |
| N4b | `pairEx`, `sorry` | unchanged; not consumed by any door (no theorem in the file uses `pairEx`) |

---

## 1. N4s from the Brandt side and the coin flips (Tom's priority: "fill the stepanov node from the brandt side and use the cyclic code for the bound with coin flips adding up")

### 1a. The Stepanov count carries no content beyond the bound

`StepanovAt o C ε x G` is an existential over the size-window numbers. `stepanovAt_of_le_mult` chooses them explicitly, for **any**
multiplicity `m` in the window `MultWindow ε x m : x^{1/2−ε} ≤ m ≤ x^{1/2+ε/2}` (the hook for a constructed `m`, e.g. the cyclic
code's in `plans_2026-11-20/cyclic_code/`):

    n = nT = nT2 = ⌈x m⌉,  b = 1,  k = x m,  aE = 0,  Err = 0,  S = 4 o x^{1/2+ε}

(conditions: `0 ≤ C`, `0 < ε ≤ ½`, `x ≥ 3`, `x^{3ε/8} ≥ 26`). With these the count inequality reads exactly
`G ≤ 4(o + 1) x^{1/2+ε} + 4/x`, so `G ≤ 4(o + 1) x^{1/2+ε}` gives `StepanovAt`. `exists_multWindow` supplies `m = ⌈x^{1/2−ε}⌉`.
Then `stepanovOnWindows_of_le`, `stepanov_on_windows_of_windowBound`, and **`windowBound_iff_stepanov : WindowBound ↔ ∀ ψ, StepanovOnWindows ψ`**
(with the first pass's `windowBound_of_stepanov`). So N4s is N4 up to constants.

Plainly: in `StepanovAt` as transliterated, the multiplicity enters only through the size windows; every `m` in the window works with
the witnesses above. A constructed multiplicity (the cyclic code's square-root bound) changes nothing in N4s unless the error `Err` is
a computed quantity rather than a free number. In the outside tree `Err` comes from `ch_core`'s construction (`hW`), which neither
pass read; that is where a code's bound would have to enter.

### 1b. The cyclic level of a real coin, in heads and tails

- `sq_eq_one_of_values`: a character with values in `{0, ±1}` has square 1.
- `Level.cyc_of_sq`: for `ψ² = 1`, `ψ ≠ 1`: `Nt = {ψ}` and `o = 2`.
- `Level.Gm_cyc_of_sq`: **`(Level.cyc ψ).Gm x = Gz x + (1/7) Re gChiL ψ x`** (`wt = 1/7`).
- `tailsF ψ = Gz − Re gChi(ψ)` (the Riesz sum of `Λ(n)(1 − ψ(n)) ≥ 0` less its main terms; for `x ≥ 0` the same as
  `alpo_formalism/TailsLandau.lean`'s `tailsFluct`, `tailsFluct_eq`), `headsF ψ = Gz + Re gChi(ψ)`.
- `Level.Gm_cyc_coin`: **`Gm = (8/7) Gz − (1/7) tails = (6/7) Gz + (1/7) heads`, `tails + heads = 2 Gz`.**
- `stepanovOnWindows_coin`: windows of `{Gz ≤ 7 x^{1/2+ε}} ∩ {tails ≥ −28 x^{1/2+ε}}` give `StepanovOnWindows ψ` (then
  `Gm ≤ 12 x^{1/2+ε} = 4(o + 1) x^{1/2+ε}`).

### 1c. The Brandt side

- `χ4D_isPrimitive`, `χ3D_isPrimitive` (proved here: conductor `| 4`, not 1, not 2 since `χ₋₄(3) = −1`; conductor `| 3` prime, not 1);
  `coin4 = ⟨4, χ₋₄⟩`, `coin3 = ⟨3, χ₋₃⟩` as `PChar`; `coin4_sq`, `coin3_sq`, `coin4_ne_one`, `coin3_ne_one`.
- **`levelFluct_eq_tails`**: `levelFluct = ¼ tails(χ₋₄) + ⅓ tails(χ₋₃)` (from `RH.LevelJoin.Family.Gm_eq_level 0` and `Gm_chi2 0`), where
  `levelFluct` is, by `levelFluct_eq` / `levelTails_eq`, the Riesz-weighted sum over the prime levels `p ≤ x` of the Brandt module's
  `dim − mass` (`levelSum x (rieszW x) dimSubMass`, Eichler `ssCount_sub_mass_prime`) plus the proper prime powers, less
  `(7/12)(x log x − (1+γ)x) + (ℓ₄/4 + ℓ₃/3)x`.
- So `tails(χ₋₄) = 4 levelFluct − (4/3) tails(χ₋₃)` and `tails(χ₋₃) = 3 levelFluct − (3/4) tails(χ₋₄)`.
- **Doors** `stepanovOnWindows_coin4`, `stepanovOnWindows_coin3`: windows of `{Gz ≤ x^{1/2+ε}, levelFluct ≥ −x^{1/2+ε}, tails(other coin) ≤ x^{1/2+ε}}`
  give N4s at that coin.
- **N4s at the two coins from named smaller nodes** (`stepanovOnWindows_coin4_of_nodes`, `stepanovOnWindows_coin3_of_nodes`):
  - `GzOnWindows`: `{Gz ≤ x^{1/2+ε}}` has windows (trivial level, from above);
  - `BrandtCountLower`: `levelFluct x ≥ −x^{1/2+ε}` at all large `x` (a lower bound on sums over the prime levels of the nonnegative
    Brandt data `dim − mass`, against their main term);
  - `CoinTailsUpper (other coin)`: `tails ≤ x^{1/2+ε}` at all large `x`.

  Three nodes, not two: the Brandt count holds both coins' tails, `¼ tails₄ + ⅓ tails₃`, and a lower bound on the sum is a lower bound on
  one coin's tails only with an upper bound on the other's. The two "all large x" nodes are stated that way because windows of three
  separate sets need not intersect in windows; `HasWindows.mono` joins one windowed set with eventual ones.
- **Door with two nodes, at all large `x`** (`zeroFree_coins_of_gz_brandt`): `Gz ≤ x^{1/2+ε}` at all large `x` and `BrandtCountLower`
  give RH and `L(χ₋₄)`, `L(χ₋₃)` zero-free on `Re s > ½`, through `RH.LevelJoin.Family.zeroFree_of_level_bound` with `a₀ = 1`
  (`15 Gz − 24 levelFluct = Gz + 6 Re gChi₄ + 8 Re gChi₃`). The family `{χ₋₄, χ₋₃}` is not a cyclic level, so this does not go through
  the skeleton's N3/N4s; it is a parallel door to N0 and to two characters of N2.

### 1d. Directions (exact)

- Needed for an upper bound on the coin's `Gm`: **`Gz` from above and the coin's tails from below**; through the Brandt count:
  **`levelFluct` from below**, plus **the other coin's tails from above**.
- Nonnegativity gives the lower side, at the wrong size. `levelFluct_ge_main` (proved): every term of the level count is `≥ 0`
  (`(1 − χ₋₄(n))/4 + (1 − χ₋₃(n))/3 ∈ {0, ¼, ⅓, 7/12}`), so `levelFluct ≥ −(7/12)(x log x − (1+γ)x) − (ℓ₄/4 + ℓ₃/3)x`: a lower bound of
  size `x log x`, not `x^{1/2+ε}`. The same for the tails of one coin (`tails ≥ −x log x + O(x)`) and, for `Gz` from above,
  `RH.GzAuxiliary.Gz_le_factorial`: `Gz x ≤ γx + log x + 1` (exponent 1; `factorialAuxM` gives the same `E/m` at every multiplicity).
  The traces `trB ≥ 0` and the pencil `pencilTrace_nonneg_q` are lower bounds on the same side, also of main-term size.
- The third node (the other coin's tails from above) is the side nonnegativity does not give at all: from `tails ≥ 0` nothing bounds
  the tails from above except `tails ≤ 2 Sz` (size `x log x`).
- The coin flips adding up (`letters_characters/LettersCharacters.lean`: `four_pairCount`, `Gsig_eq`): for two coins of one modulus
  the four pair counts `(±,±)` are `≥ 0` and add to the full sum, which gives `tails₃ ≤ tails₄ + tails₁₂` (count `(−,+)`) and
  `tails₄ + tails₃ + tails₁₂ ≤ 4·Sz` (count `(+,+)`). At the fluctuation scale these are again of main-term size; they move the third
  node to upper bounds on `tails(χ₋₄)` and `tails(χ₋₁₂)`, not to the Brandt side. Not composed in Lean (the moduli `4`, `3` differ;
  `four_pairCount` needs one modulus).

### 1e. Which characters the Brandt side reaches

Real coins that occur in a Brandt trace: `χ₋₄`, `χ₋₃` (`dim − mass`, `ssCount_sub_mass_prime`), and `χ₋₈`, `χ₋₇`, `χ₋₄` (`tr B₂`:
`traceTwo_q` on the 58 certificates, `levelSum_traceTwo_riesz`, `Gm_eq_trace : Gm = (a₀ + 8) Gz − 4 traceFluct`, weights `½, 1, ½`).
The `T₂` family is not done in Lean here: the door for `χ₋₈` would need the tails of `χ₋₇` and `χ₋₄` from above (two extra nodes),
and `χ₋₈`, `χ₋₇` were not made `PChar`s. Not reached: every complex character (no Brandt trace has a complex character's tails), and
every real character outside those trace formulas.

---

## 2. N3 (windowed Landau)

Searched for any statement that needs a bound only on a sparse set of scales or on `[Y, Y^{c}]`: the indexes `dag/intake_graph.jsonl`,
`dag/graph.jsonl` (by name and conclusion, the ideas landau, window, dilation, riesz, oscillation, sign, tails, second, far), `dag/STATE.md`
rows "Widening step", "One-sided readers", "The coin", "Heat per step"; Lean text for `∃ᶠ`, `Frequently`, `HasWindows`, windows of
scales. Candidates and why none applies:

| candidate | file | what it proves | applies? |
|---|---|---|---|
| `RH.OneSided.landau_core` | `plans_2026-11-15/one_sided_riesz/OneSidedGeneral.lean` | one-sided bound `σ r(x) ≤ C x^ε` for **all** `x > 1` ⇒ continuation | no: all `x` |
| `RH.UpperLandau.ne_zero_of_upper`, `RH.FamilyUpper.ne_zero_of_coeff_upper`, `riemannHypothesis_of_Gm_upper` | `real_zeros/`, `family_upper/` | Landau from above, all large `x` | no: all large `x` (used for `zeroFreeAll_of_allLarge`) |
| `RH.GzBar.riemannHypothesis_of_quadrature`, `riemannHypothesis_of_Gzbar_bound` | `alpo_formalism/GzbarQuadrature.lean` | bound on `Gz` sampled on `[x/2, x]` at every large `x` | no: every large `x`, trivial character |
| `RH.TailsLandau.oc_step`, `riemannHypothesis_of_tails_lower` | `alpo_formalism/TailsLandau.lean` | lower bound on tails at all large `x` | no: all large `x` |
| `RH.OneSided.DilationRamanujan`, `RH.BoundGivesHeat.RamanujanAt`, `RH.SecondDiffDoor.rh_iff_secondDiff`, `RH.Flips.riemannHypothesis_of_dilation_galerkin` | `ramanujan_door/`, sealed Nov18/19 | "windows" there are test functions `IsWindow y g`, dilations of a test function | no: Weil-form windows, not scale windows |
| `rieszContour_single_zero_rectangle` | new-physics `OAI/NumberTheory/Ostmann/ZeroDensity/RieszSingleZeroRectangle.lean` | residue of `−L′/L · weight` at one zero in a rectangle | ingredient of a localized Ω-theorem, not one |
| `principalRieszMean_rectangle_bound` | same folder, `PrincipalRieszBound.lean` | zero-free rectangle ⇒ Riesz mean bound | the converse direction |

Reduction done in Lean: the path uses N3 only for `θ > ½` and only off `Re s ≥ 1`. `FormBStrip` (`½ < θ < 1`, conclusion on
`θ < Re s < 1`) is strictly smaller than their `FormBAt` (`FormBAt.strip`); `PChar.ne_zero_of_one_le_re` (Mathlib's
`LFunction_ne_zero_of_one_le_re`, and `ζ(1) ≠ 0`) covers `Re s ≥ 1`; `zeroFreeAll_of_windows` now takes `FormBStrip`. Their part
for `θ ≤ ½` (an Ω-statement: `{Gm ≤ x^θ}` has no windows) is not needed. No windowed or localized Landau/Ω theorem exists in our
record or in `new-physics`; the bypass stays `riemannHypothesis_of_allLarge` (bound at all large `x`).

## 3. N4s: other candidates

| candidate | file | proves | status for N4s |
|---|---|---|---|
| `RH.StepanovM5.Auxiliary`, `weilForm_nonneg_of_auxiliary`, `nonempty_auxiliary_of_margin`, `sum_mult_log_le_log_abs` | sealed `Vendor/Whole/Nov20/StepanovM5.lean` | count against size for the Weil form | `sum_mult_log_le_log_abs` used in `Gm_le_of_levelAuxM` |
| `GzAux`, `GzAuxM`, `factorialAux`, `Gz_le_factorial`, `exists_aux_rounding_once`, `riemannHypothesis_of_gzAuxM` | `gz_auxiliary/GzAuxiliary.lean`, `NOTES.md` | the multiplicity door for `Gz`; the factorial gives `Gz ≤ γx + log x + 1` | shape carried to the level: `LevelAuxM` |
| Gross–Zagier `J(d₁,d₂)²` as auxiliaries | `gz_auxiliary/NOTES.md`, `scratch/cm_integers.py` (quick test) | excess per unit grows with `D` | no |
| `RH.StepanovWindows.size_bound`, `riemannHypothesis_of_stepanov_windows` | `stepanov_windows/` | size bound | used (`le_of_stepanovAt`) |
| `plans_2026-11-03/stepanov_chase`, `RH.StepanovChase` | graph.jsonl | Stepanov chase over finite fields | not this node (point counts over `F_q`) |
| `FamilyJoin`, `HeckeTwoTrace`, `LevelJoin` | `level_join/` | Brandt counts = coins' tails | used, §1 |
| `FirstRung`, `LatchClose`, `LevinsonEnergy`, `Phi4Cert`, `IcosianJoin` | `level_join/` | Weil-form deficits at a prime `q` on test-function windows, golden sectors of Brandt matrices, Burnside counts | no: Weil-form side, not the level's `Gm` |
| `golden_rungs/GoldenRungs.lean` | | compression in nats on the rungs, `fold_form_le_seven_halves` | no: levels `≤ 7/2` of the Weil form |

Doors added for the auxiliary shape (proved): `levelCount ψ x` (`Σ Λ(n) c(n)(x/n − 1)`, `c = (6o+2) + Σ 2 Re χ`), `levelMain ψ x`,
**`LevelAuxM ψ x m E`** (nonzero integer, divisibility `p^{mult p}`, count `m·levelCount ≤ Σ mult p log p`, size
`log|Z| ≤ m·levelMain + E`), `Gm_le_of_levelAuxM : Gm x ≤ E/(m(6o+2))`, **`windowBound_of_levelAux`**: auxiliaries with
`E = m x^{1/2+ε}` on windows give N4, hence N4s. The `sorry` was not moved onto the auxiliary's existence: that statement implies N4s
and is not smaller. At the trivial level (`ψ = 1`, `Nt = ∅`) the factorial is such an auxiliary with excess `γx + log x + 1` per unit
of `m`: exponent `1` against the `½ + ε` needed.

## 4. N4b (`pairEx`)

Searched: our Lean for large sieve, zero density, mean square, `WeakPNT` (only `intake/raw/thesis_rh/.../PrimeNumberTheoremAnd/`,
PNT-type, not mean values of characters); `new-physics`.

| candidate | file | status | bearing |
|---|---|---|---|
| `publishedComplexZeroDensity : PublishedComplexZeroDensity actualCharacterZeros` (Montgomery: zeros with `Re ≥ σ`, conductor `≤ Q`, height `≤ T` number `≪ (Q²T)^{3(1−σ)/(2−σ)} log¹³`) | new-physics `openai-math-theta48000/lean/OAI/NumberTheory/Ostmann/ZeroDensity/ComplexDensityProof.lean:28` | **proved** there (no `sorry`/`axiom` in `OAI/NumberTheory/Ostmann`; only `OAI/Computability/MaxCut/Machines/Printer.lean` has one in the whole tree; not checked by `#print axioms`, not built) | could give `PairGood.boxes` by choosing `(q, d)` outside a sparse bad set; not `PairGood.bounds` |
| `publishedSiegelBound` | same folder, `SiegelBoundProof.lean:15` | proved there | real-zero side of `boxes` |
| `nonexceptional_character_riesz_bound`, `character_riesz_local_bound` | `NonexceptionalRieszBound.lean`, `CharacterRieszLocalBound.lean` | proved there | `X^{1−c/H}`, `H ≈ log conductor ≈ Y^{ε/5} log² Y`: far from `y^{1/2+ε/2}` |
| `eventually_totalPrimitiveError_supply` | `SupplyPrimeError.lean:16` | proved there | sum over all primitive characters of conductor up to a cutoff, smoothed: an average, not the pointwise `bounds` |
| `PublishedComplexZeroRegion` | `PublishedComplexZeroDensity.lean:67` | a `Prop` there | region `c/log(QT)`, narrower than `1/400` |

None proves `PairEx`; `bounds` (every nontrivial twist with `‖gChi‖ ≤ y^{1/2+ε/2}` on `[Y, Y^A]`) is a square-root bound for specific
characters of conductor `e^{Y^{ε/5} log² Y}`, which no candidate gives. Nothing imported.

## 5. What was searched and what was not

Searched: `dag/intake_graph.jsonl`, `dag/graph.jsonl` (doors and open statements, by idea), `dag/STATE.md` (Widening step, One-sided
readers, Coin, Heat, Level certificates rows), `compute/INDEX.md` (no run on Stepanov, windowed Landau, zero density or the level's
`Gm`), Lean text of `intake/`, `Vendor/`; `level_join/` (all eight files' declarations, `FamilyJoin` and `LevelJoin` read),
`gz_auxiliary/NOTES.md`, `golden_rungs/` declarations, `letters_characters/` (four statements), new-physics `Ostmann/ZeroDensity`
headers. Not read: `dag/routes.jsonl`, `dag/ROUTES.md` and `dag/INVENTORY.md` line by line (searched by grep only); the bodies of
`HeckeTwoTrace` beyond its statement list; `intake/raw/thesis_rh/` beyond a grep for Landau/Stepanov/oscillation names; new-physics
outside `Ostmann` (`ym_gap`, thesis); the outside tree's `ch_core` construction of `hW` and `lemmaL`.
