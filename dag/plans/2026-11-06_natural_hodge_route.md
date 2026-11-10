> History (2026-11-10): the current state is `dag/STATE.md`; this plan is kept as the record.

# The natural Hodge route: p ≡ 3 (mod 4) Brandt levels, Eichler Gram realisations, Hardy (2026-11-06)

Tom: "my natural hodge", "p ≡ 3 (mod 4) and the classes", "can connect to gram matrices as well", "lets write down the
proof path as a route". Read the Lean, not this page, when they disagree; `dag/ROUTES.md` and `dag/viewer/` are generated
from Lean and are the authority on what is sealed, open and live.
Status: **SEALED** (a frozen statement with its proof), **TO STATE** (a bridge statement to add, provable from sealed work),
**OPEN** (no proof; the RH-strength input).

## The route in one line

maximal Brandt order at p ≡ 3 (mod 4) → a Brandt level → its pencil Gram has one negative direction (the Hodge
hypothesis) → no finite level hosts every window (rank obstruction) → a tower of levels (167·N, FLT laws) → an Eichler
Gram realisation of the windows at every level (OPEN) → a natural Hodge realisation → RH.

## The two doors at the end (both SEALED)

| door | statement | file |
|---|---|---|
| natural Hodge | `RH.NaturalHodge.rh_of_natural (R : NaturalHodgeRealisation) : RiemannHypothesis` | `Theorems/Thm_RH_NaturalHodge_rh_of_natural.lean` |
| even half suffices | `RH.NaturalHodge.rh_of_natural_even (E : EvenNaturalRealisation) : RiemannHypothesis` | `Theorems/Thm_RH_NaturalHodge_rh_of_natural_even.lean` |
| Eichler Gram, two sectors | `RH.PencilGaps.riemannHypothesis_of_eichlerGram_sectors` (an even Gram realisation on a Brandt tower `B`, an odd one on `B'`, the Weil criterion) | `Theorems/Thm_RH_PencilGaps_riemannHypothesis_of_eichlerGram_sectors.lean` |

A `NaturalHodgeRealisation` (`Definitions/Def_RH_NaturalHodge.lean`) is, at every level `x > 1`, a space `N x`, a symmetric
form `B x`, a photon `H x` with `B(H, H) > 0`, a linear window map `U x` with `weilForm x g = −B(Ug, Ug)` on photon-free
windows, the Hodge hypothesis `HodgeHyp (B x) (H x)`, and naturality: a Fricke involution `F`, Hecke operators `T p`
(self-adjoint, photon eigenvalue `p + 1`, intertwining `U` with the prime translation `heckeW`), scaling maps `ι x y`.

## The steps

| # | step | Lean | status |
|---|---|---|---|
| 1 | `Lam1 m` is a maximal (Eichler level 1) order of `ℍ[ℚ, −1, −(4m+3)]` for every prime `p = 4m + 3` | `RH.MaximalLam1.isMaximalOrder_Lam1`, `isEichlerOrder_Lam1` (unit 33) | SEALED |
| 2 | Hecke law of FLT's forgetful map, fibre masses, class weight = half the units | `RH.FLTLaws.heckeIncidence_forget_eichler`, `fibre_mass`, `classWeight_eq` (unit 33) | SEALED |
| 3 | the Brandt data of `Lam1 m` is a `RH.BrandtTower p` (class set, mass form, Brandt matrices, photon) | `brandtTower_of_Lam1` | TO STATE; needs FLT's class set finite (open in FLT: taken as a hypothesis) |
| 4 | Hodge index on a Brandt level: the pencil Gram matrix has at most one negative eigenvalue; no negative plane; Hecke-orbit Gram positive semidefinite on photon-free vectors | `RH.PencilGaps.pencilGram_card_negEigen_le_one`, `RH.BrandtTower.pen_gram_noNegPlane`, `RH.LocalWeil.orbitGram_posSemidef_of_photonFree` | SEALED (for every `BrandtTower`) |
| 5 | step 4 is natural Hodge's `HodgeHyp` at that level | `brandtLevel_hodgeHyp` | TO STATE (from step 4) |
| 6 | the level-167 instance, explicitly: even sector Hodge, odd sector negative | `RH.NaturalHodge.finite167_even_hodge`, `finite167_odd_neg` | SEALED |
| 7 | the Hodge hypothesis splits along Fricke into an even (photon) half and an odd half; only the even half is used | `RH.NaturalHodge.NatData.hodgeHyp_iff_split`, `natural_iff_even_odd`, `rh_of_natural_even` | SEALED |
| 8 | Gram matrices are the window map: window positivity holds iff there is `v` into a Brandt level with `weil(g ∗ g) = ⟨v g, v g⟩`; the same per sector | `RH.PencilGaps.windowPositive_iff_exists_eichlerGram`, `evenSectorPositive_iff_exists_eichlerGram`, `oddSectorPositive_iff_exists_eichlerGram` | SEALED |
| 9 | an Eichler Gram realisation on Brandt levels is a natural Hodge level (`U := v`, `B := ip`, `H := photon`, `T := Brandt matrices`, `F := Atkin–Lehner`) | `eichlerGram_gives_naturalHodge` | TO STATE |
| 10 | rank obstruction: `m` windows with positive definite Weil Gram need `dim N x ≥ m + 1`; a finite level carries at most `n − 1` Weil-positive windows; the tower is unbounded | `RH.HodgeRealisation.rank_obstruction_gram`, `RH.CascadeBridge.window_rank_bound`, `RH.CascadeBridge.CascadeBridge.dimension_unbounded`, `RH.CascadeBridge.level167_window_rank_le_14` | SEALED |
| 11 | scaling between levels: degeneracy maps of the 167·N tower are Hecke- and mass-compatible (between distinct prime levels they are not: `weight_eq_of_hecke`, the 67 → 107 negative) | `RH.FLTLaws.heckeIncidence_forget_eichler` + `fibre_mass` (general); `RH.FillM8.*` 167·3, 167·5 maps (certificates of Sage data) | PARTLY SEALED; the tower as `NatData.ι` is TO STATE |
| 12 | Hecke self-adjointness of the Weil form under the prime translation | `RH.NaturalHodge.NatData.B_U_heckeW` (from naturality); the unconditional version in `fill/FillM3M7.lean` (B1, not yet filed) | SEALED / intake |
| 13 | Hardy: infinitely many zeros on the line; the on-line boundary measure; a positive measure gives a natural realisation | `RH.Hardy.hardy_zeta`, `RH.LineCount.N₀_unbounded`, `RH.Wire.integral_boundaryMeasure`, `RH.NaturalOfMeasure.naturalHodge_of_measure` | SEALED |
| 14 | the gap of step 13: the Weil form equals the on-line part exactly when the off-line zeros contribute nothing, which is RH | `RH.Wire.riemannHypothesis_of_weil_eq_onLine`; `EFBridge.riemannHypothesis_iff_offLine_zero` (intake, deferred: needs a private explicit-formula theorem promoted) | SEALED / deferred |
| 15 | the ℤ[ω] classes: at levels p ≡ 2 (mod 3) the cusp space splits by Cl(ℤ[6ω]) ≅ ℤ/3; shells spread evenly vanish; truncated forms positive at every level and class tested | receipts `diagonal_shells`, `positive_chase` (`compute/receipts/2026-10-26_*`, `2026-10-27_*`) | NUMERICS only, not Lean |
| 16 | **the open input: an Eichler Gram realisation `v` of the photon-free windows at every level of the tower, compatible with scaling** | `windowRealisation_tower` | **OPEN, RH-strength** (by step 8 it is window positivity at every level) |

## What closes and what does not

Steps 1–2, 4, 6–8, 10, 12–13 are sealed. Steps 3, 5, 9, 11 are bridges to state and prove from them (3 with FLT's
class-set finiteness as a hypothesis). Step 16 is the whole difficulty: by step 8 it is equivalent to window positivity,
i.e. RH. The route makes the shape of a proof precise (a Hodge index structure on a tower of Brandt levels, with
unbounded dimension forced by step 10) but does not by itself supply step 16. Hardy (13) supplies the on-line part of the
realisation; the off-line part (14) is RH.

## Next (after the filing queue: units 40, 38, 42, 41)

1. State steps 3, 5, 9, 11 and the open node 16 in Lean, check each with `lean_run_code` against the built modules.
2. Prove 5 from 4, and 9 from the definitions; 3 and 11 as far as the FLT laws reach.
3. File as one unit, with `windowRealisation_tower` as an open statement wired to `rh_of_natural`, so `ROUTES.md` shows
   this route with its one open input.
