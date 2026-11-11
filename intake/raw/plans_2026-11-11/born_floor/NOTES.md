# The photon floor of the thesis's Born witness

Tom 2026-11-11: "Port Born witness", "aren't these already ported", "like in intake", "Yes, prove it".

## Already done before this folder

`intake/raw/plans_2026-11-01/span/SPAN_AUDIT.md` item T13 audits the thesis's tower scaffolds, including
`FiniteBornPositivity.scaffold_born_tower_transfer`, as RH-STRENGTH: each gives `TowerLimitIdentity x`, which is
`weilForm x g ≥ 0`; the sealed `RH.Span.free_scale_match_iff` ("the Hecke data drop out") is the certificate, and
`RH.Span.scaffold_Tm167` proves the thesis's `scaffold_Tm167`. The Born witness itself was not ported anywhere.

## What this folder adds

`BornFloor.lean` (imports Mathlib and the sealed `Definitions.Def_RH_Thesis_WeilForm`; `BornFloor.out`: no errors, no
warnings, 7 axiom lines `[propext, Classical.choice, Quot.sound]`). The thesis's `BrandtLevel` (`BrandtTowerWitness.lean`
l.182–195), `satakeAngle`, `finiteZeroSide`, `bornWitness` (`FiniteBornPositivity.lean` l.144, 173–174, 189–191) are
copied unchanged except the namespace (checked by `diff`); the thesis's `cosTransform`, `weilForm`, `IsWindow` have the
text of our sealed `RH.Thesis` definitions.

| statement | what it says |
|---|---|
| `photon_eigenvalue` | the photon eigenvalue `qp1` (field `ward`) is one of the Hecke-2 eigenvalues |
| `satakeAngle_photon` | for `qp1 > 1`, the photon's Satake angle is `0` (`qp1 ≥ 2√(qp1 − 1)`, `arccos` of a number `≥ 1`) |
| **`bornWitness_photon_floor`** | for `qp1 > 1`: `2 (∫ g)² ≤ bornWitness bl g` |
| `bornWitness_degenerate` | for `qp1 ≤ 1`: every angle is `π/2` and `bornWitness bl g = 2 · dim · ĝ(π/2)²` |
| `born_tower_floor` | Born witnesses of levels eventually with `qp1 > 1` converging to `L` force `2 (∫ g)² ≤ L` |
| **`weilForm_ge_of_born_tower`** | if they converge to `weilForm x g`, then `2 (∫ g)² ≤ weilForm x g` |

## What it means for `scaffold_born_tower_transfer`

Every real Brandt level has `qp1 = ℓ + 1 > 1` at its Hecke prime, so along real Brandt towers the thesis's transfer
axiom forces `weilForm x g ≥ 2 (∫ g)²` at every window of every level `x ≥ bathtubThreshold`. Under RH the Weil form of a
window is `2 Σ_{γ > 0} ĝ(γ)²` over the zeros (`γ ≥ 14.13…`; the thesis's own `TowerLimitClosed.zeroSide`), so for a broad
window (support near `[−log x/2, log x/2]`, `ĝ` concentrated near `0`) the floor `2 ĝ(0)²` is expected to exceed it, which
would make the axiom false along real towers. That expectation is not computed: it needs a numerical evaluation of
`weilForm x g` and `∫ g` for a concrete broad window at a level `x ≥ bathtubThreshold`, registered before the run. The
thesis's axiom also allows abstract levels with `qp1 ≤ 1`, where the witness is `2 · dim · ĝ(π/2)²`
(`bornWitness_degenerate`); a tower of those reaches only a discrete set of values, which is not treated here.

Not frozen; filed in `dag/backlog.tsv`.
