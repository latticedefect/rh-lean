# Tower limit: the corrected realisation statement

The tower-limit route (`dag/STATE.md` §4: open input "a window map into the direct limit of Brandt levels (a corrected
realisation statement)"). Three things: why the frozen `RH.NaturalHodgeWiring.windowRealisation_tower` is false, the
corrected statement with its door to RH, and its strength. Every `.lean` file compiled at the pin (`test.sh`), each
with its `.out`; every axiom line printed below is `[propext, Classical.choice, Quot.sound]`.

## 1. The frozen statement is false, twice

Both refutations compile at the pin as they stand, in place, no import changes (`recheck_RealisationNoGo.out` is
empty: no errors, no warnings, no `sorry`; `recheck_WindowTowerRefuted.out` prints its two axiom lines). Axioms of the
built modules: `RecheckAxioms.out`. Both are unconditional (no RH, no open input). Each uses different fields of
`WindowRealisationTower` (`Definitions/Def_RH_NaturalHodgeWiring.lean`), and each alone kills it.

| refutation | fields it uses | the impossible requirement |
|---|---|---|
| `RH.RealisationNoGo.windowRealisation_tower_false` (`plans_2026-11-07/natural_hodge/RealisationNoGo.lean`; `plans_2026-11-10/wire_rungs/` holds only `WireRungs.lean`, the limit door, no refutation) | `hecke` at `ℓ = p`, `fricke_fixed`, `weil_eq` | `hecke` quantifies over **every** prime `ℓ`, so it includes the level prime `p`, where it pairs `heckeW p` (photon eigenvalue `p + 1`, Fourier multiplier `2√p cos(τ log p)`) with the Brandt `T p`, the Atkin–Lehner involution; `fricke_fixed` makes `T p` the identity on every window image. Together `v (heckeW p g − g) = 0`, so `weilForm x (heckeW p g − g) = 0`; `frickeVisible` gives, for every prime `p`, a narrow photon-free bump with that value `> 0`. |
| `RH.Connections.WindowTower.not_windowRealisation_tower` (`plans_2026-11-08/loogle_connections/WindowTowerRefuted.lean`) | `weil_eq` at `x = 2`, finiteness of `(B 2).H` | the realisation of level `x` lands in **one finite** Brandt level `Fin (B x).H → ℂ` (real dimension `2H`), while `weilForm 2` is positive on every nonzero photon-free window of level `2` (`weilForm_pos_le_two`, the sealed base certificate `2617545074263/256000000000` read with its constant). `2H + 2` bumps give a nonzero photon-free window in the kernel of `(v 2, poleMoment)`, where `weil_eq` says the Weil form is `0`. |

```
RH.RealisationNoGo.frickeVisible                         [propext, Classical.choice, Quot.sound]
RH.RealisationNoGo.weilForm_fricke_defect                [propext, Classical.choice, Quot.sound]
RH.RealisationNoGo.windowRealisation_tower_false         [propext, Classical.choice, Quot.sound]
RH.Connections.WindowTower.weilForm_pos_le_two           [propext, Classical.choice, Quot.sound]
RH.Connections.WindowTower.not_windowRealisation_tower   [propext, Classical.choice, Quot.sound]
```

## 2. The corrected statement and its door

`TowerLimitRealisation.lean` (module `TowerLimitRealisation`, built into `.lake/intake_build_tower/`), namespace
`RH.TowerLimitRealisation`. The finite level of each scale is replaced by the direct limit `S.Lim` of a directed system
`S : RH.TowerLimit.BrandtSystem p I` (Brandt levels joined by fibre maps, `plans_2026-11-07/natural_hodge/TowerLimit.lean`),
and only the fields a Hodge realisation reads are kept; `hecke`, `fricke_fixed`, `v_cusp` and the per-scale maps `ι`
are dropped. Verbatim:

```lean
structure LimitWindowRealisation where
  p : ℕ
  I : Type
  [pre : Preorder I]
  [dec : DecidableEq I]
  [dir : IsDirectedOrder I]
  [nonempty : Nonempty I]
  S : BrandtSystem p I
  U : ℝ → (ℝ → ℝ) →ₗ[ℝ] S.Lim
  orth : ∀ x : ℝ, 1 < x → ∀ g : ℝ → ℝ, IsWindow x g → poleMoment g = 0 →
    S.limForm (U x g) S.photonLim = 0
  weil_eq : ∀ x : ℝ, 1 < x → ∀ g : ℝ → ℝ, IsWindow x g → poleMoment g = 0 →
    weilForm x g = -(S.limForm (U x g) (U x g))

def limitWindowRealisation_statement : Prop := Nonempty LimitWindowRealisation
```

Its fields are exactly the hypotheses of the intake door `RH.TowerLimit.Wire.rh_of_brandtSystem_windowMap`
(`plans_2026-11-10/wire_rungs/WireRungs.lean`).

| statement | what it says | axioms |
|---|---|---|
| `LimitWindowRealisation.toHodgeRealisation` (def) | `N x = S.Lim`, `B x = S.limForm`, `H x = S.photonLim`, `U`; `symm`, `pos`, `hodge` from `limForm_symm`, `photonLim_pos`, `limit_hodgeHyp` (TowerLimit) | — |
| `riemannHypothesis_of_limitWindowRealisation` | `limitWindowRealisation_statement → RiemannHypothesis`, through the sealed `RH.HodgeRealisation.rh_of_hodgeRealisation` | `[propext, Classical.choice, Quot.sound]` |
| `riemannHypothesis_of_limitWindowRealisation_wire` | the same, through `RH.TowerLimit.Wire.rh_of_brandtSystem_windowMap` | `[propext, Classical.choice, Quot.sound]` |
| `nonempty_hodgeRealisation_of_limitWindowRealisation` | `limitWindowRealisation_statement → Nonempty HodgeRealisation` | `[propext, Classical.choice, Quot.sound]` |

The chain: `limitWindowRealisation_statement` ⇒ `HodgeRealisation` (the door's hypothesis) ⇒ `RiemannHypothesis`
(sealed). Not via `rh_of_natural` / `rh_of_natural_even`: those need `NatData` on top of the Hodge core (an operator
`T x ℓ` intertwining `heckeW ℓ` at every prime `ℓ`, the level prime included, a Fricke involution, scaling maps), and
`LimitWindowRealisation` asks no Hecke equivariance. With the Brandt operator at the level prime (the frozen wiring's
`heckeHat`, which is the Atkin–Lehner `T p`, an isometry, on photon-orthogonal vectors), `T_U` at `p` would force
`weilForm x (heckeW p g) = weilForm x g`; the narrow-bump estimate behind `frickeVisible` points against that (a factor
near `2p`), but this is not proved in Lean here.

## 3. Not refuted by the same arguments

`TowerLimitResidue.lean` runs both arguments on the corrected statement and proves exactly what they still give.

| statement | what it says | axioms |
|---|---|---|
| `no_window_map_fixing_level_hecke` | for a prime `p`, any `N x`, bilinear `B x`, linear `U x` with `weilForm x g = -B x (U x g) (U x g)` on photon-free windows: **not** `U x (heckeW p g) = U x g` for all photon-free `g` with `heckeW p g` a window | `[propext, Classical.choice, Quot.sound]` |
| `LimitWindowRealisation.not_level_hecke_and_fixed` | for every linear `T` on `S.Lim`: not both `U x (heckeW p g) = T (U x g)` and `T (U x g) = U x g` | `[propext, Classical.choice, Quot.sound]` |
| `kfam_linearIndependent` | `kfam t` (`1/10 < t < 3/10`: the symmetrised bump of radius `t` minus a multiple of the bump of radius `1/20`), photon-free windows of level `2`, is linearly independent (`kfam_window`, `kfam_pole`) | `[propext, Classical.choice, Quot.sound]` |
| `LimitWindowRealisation.eq_zero_of_U_two` | `g ∈ pf2` (photon-free, level `2`) and `U 2 g = 0` ⇒ `g = 0` (`weilForm_pos_le_two`) | `[propext, Classical.choice, Quot.sound]` |
| `LimitWindowRealisation.not_mem_of_rank_le_aleph0` | for a subspace `E ≤ S.Lim` with `Module.rank ℝ E ≤ ℵ₀`: not every photon-free level-2 window maps into `E` | `[propext, Classical.choice, Quot.sound]` |
| `LimitWindowRealisation.rank_iSup_range_le` | a countable set `C` of levels spans rank `≤ ℵ₀` in `S.Lim` | `[propext, Classical.choice, Quot.sound]` |
| `LimitWindowRealisation.not_countable_levels` | for countable `C`, some photon-free level-2 window has `U 2 g` in the image of no level of `C` | `[propext, Classical.choice, Quot.sound]` |
| `LimitWindowRealisation.not_factor_through_level` | for every level `i`, `U 2` does not factor through level `i` | `[propext, Classical.choice, Quot.sound]` |
| `LimitWindowRealisation.not_finiteDimensional` | `¬ FiniteDimensional ℝ S.Lim` | `[propext, Classical.choice, Quot.sound]` |
| `LimitWindowRealisation.not_countable_index` | `¬ Countable I` | `[propext, Classical.choice, Quot.sound]` |

So the Fricke argument does not touch `LimitWindowRealisation` (it has neither field, and `not_level_hecke_and_fixed`
shows they cannot be added on the limit). The rank argument does not refute it either: on the limit it only shows the
window map at level `2` is injective on a space of dimension at least `𝔠` (`kfam`), so `S.Lim` must be infinite-dimensional and, more
sharply, **the index type `I` must be uncountable**, and no countable set of Brandt levels carries `U 2`. Neither is a
contradiction: `I : Type` is arbitrary.

## 4. Strength

- **At least RH**: `riemannHypothesis_of_limitWindowRealisation` (Lean). With the sealed
  `RH.HodgeRealisation.rh_iff_nonempty_hodgeRealisation`, `nonempty_hodgeRealisation_of_limitWindowRealisation` puts it
  above an RH-equivalent statement.
- **RH-equivalent? Not known; no equivalence is claimed.** RH ⇒ `limitWindowRealisation_statement` is not proved.
  It would need (i) a `BrandtSystem` at all: the repository has no `BrandtTower` instance, let alone a directed system
  of them; and (ii) by `not_countable_index`, an **uncountable** one, whose limit contains, for every `x`, an isometric
  copy of the photon-free windows of level `x` with the Weil form (dimension at least `𝔠`, `kfam`). Informally, the
  limit of a system of fibre pullbacks is a space of locally constant functions on a profinite set with an `L²` form;
  whether such a space can hold that copy is not settled here.
- **Strictly stronger than RH? Not known either.** Nothing here proves RH does not imply it.
- **Consequence for the route, from Lean**: no countable tower of Brandt levels (in particular none indexed by levels
  `N ∈ ℕ`) realises the Weil form this way (`not_countable_index`, `not_countable_levels`). A realisation by the
  arithmetic Brandt modules would have to restrict the windows (a countable-dimensional dense family), which reaches the
  door only with continuity of `weilForm x` in the window topology; not built.

## Open inputs

| open input | where | strength |
|---|---|---|
| `RH.TowerLimitRealisation.limitWindowRealisation_statement` | `TowerLimitRealisation.lean` | implies RH; its index type must be uncountable; RH ⇒ it not known |

## Files

| file | what it holds |
|---|---|
| `test.sh` | `sh test.sh <File>` compiles `<File>.lean` against `.lake/intake_build/` and `.lake/intake_build_tower/`; `sh test.sh <File> build` also writes the module; `sh test.sh recheck <path>` compiles an intake file in place |
| `recheck_RealisationNoGo.out`, `recheck_WindowTowerRefuted.out` | the two refutations compiled in place |
| `RecheckAxioms.lean` / `.out` | their axioms |
| `TowerLimitRealisation.lean` / `.out` | the corrected statement, `toHodgeRealisation`, the two doors to RH, the strength bound (3 theorems, 3 definitions) |
| `TowerLimitResidue.lean` / `.out` | the two refutations read on the limit (19 theorems, 5 definitions) |

Imports: the intake modules `TowerLimit`, `WireRungs`, `RealisationNoGo`, `WindowTowerRefuted` (prebuilt in
`.lake/intake_build/`) and `TowerLimitRealisation` (`sh test.sh TowerLimitRealisation build`). Not frozen; not filed.
