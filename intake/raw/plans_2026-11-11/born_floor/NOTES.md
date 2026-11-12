# The photon floor of the thesis's Born witness

Tom 2026-11-11: "Port Born witness", "aren't these already ported", "like in intake", "Yes, prove it".

## Already done before this folder

`intake/raw/plans_2026-11-01/span/SPAN_AUDIT.md` item T13 audits the thesis's tower scaffolds, including
`FiniteBornPositivity.scaffold_born_tower_transfer`, as RH-STRENGTH: each gives `TowerLimitIdentity x`, which is
`weilForm x g ≥ 0`; the sealed `RH.Span.free_scale_match_iff` ("the Hecke data drop out") is the certificate, and
`RH.Span.scaffold_Tm167` proves the thesis's `scaffold_Tm167`. The Born witness itself was not ported anywhere.

The thesis measured both sides itself, in `intake/raw/thesis_rh/sage/` (outputs in `sage/_out/`; the thesis's runs, not
rh-lean receipts), on the bump window `g(w) = exp(1 − 1/(1 − (w/L)²))`, `L = log x / 2`:
- `307b_transfer_negative_verification.sage` (2026-09-11), part (b), the photon floor against the Weil form:
  `weilForm = 0.003322`, `2 ĝ(0)² = 0.3499` at `x = 2` (ratio 105); `weilForm = 0.00020988`, `2 ĝ(0)² = 4.188` at `x = 11`
  (ratio 19,953); `weilForm` stable to the 8th digit as the `τ`-cutoff goes from 60 to 3000 (part (a)). Part (c):
  `bornWitness / dim` is level-independent (equidistribution, to Serre's `μ₂`, not Sato–Tate: `breathing_ladder_2` Part B), so `bornWitness` grows with the level.
- `307_born_witness_vs_weilform_transfer.sage`: `x = 2, 3, 5, 11` against Brandt levels `167 … 701`: `bornWitness / weilForm`
  from 1.5·10³ to 6.6·10⁵.
- `376_born_witness_vs_weilform.sage`, `377_born_periodized.sage` (2026-09-21): `x = 3, 10, 50` at level 167, with the
  Satake angle rescaled by `log 2` and periodised: still `bornWitness / weilForm` 10²–10³. Their arch term is a
  right-endpoint Riemann sum from `τ = 0.05` (it drops about half a bin of `k(0) < 0`); at `x = 3` their `weilForm`,
  rescaled to 307's window, is 6 times 307's, and the photon terms agree.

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
window the floor `2 ĝ(0)²` exceeds it; the thesis's 307b measured exactly this (above): the floor is 105 and 19,953 times
the Weil form at `x = 2` and `11`. So along real Brandt towers the axiom fails at those windows, on the thesis's numbers.

Two points the thesis's runs do not settle (derivations, not in Lean):
- `bathtubThreshold` is a `choose` (307 quotes ≈ 1.1925). A window supported in `[−a, a]` is a window at every
  `x ≥ e^{2a}` with the same `weilForm` (its autocorrelation vanishes beyond `log n > 2a`), so one window settles every
  level `≥ e^{2a}`, whatever the threshold is.
- The axiom also allows abstract levels with `qp1 ≤ 1`, where the witness is `2 · dim · ĝ(π/2)²`
  (`bornWitness_degenerate`), `dim ≥ 1` (the photon is nonzero). So every Born witness is at least
  `min(2 ĝ(0)², 2 ĝ(π/2)²)`, and a window with `weilForm` below both refutes the axiom as stated. `ĝ(π/2)` is not
  recorded in the thesis's outputs.

Not frozen; filed in `dag/backlog.tsv`.

## Correction (2026-11-12): the floor is the photon at the wrong angle

The floor above is a fact about the thesis's witness as written, not about Brandt data. The photon's Satake parameter is
`(q + 1)/(2√q) = cosh(½ log q) > 1`; `arccos` clamps it to `0`, so the thesis counts the photon at frequency `0`. At its
exact (imaginary) angle the photon contributes `2 M₀(g)²`, the Weil form's own pole term, and `0` on pole-free windows:
`../../plans_2026-11-12/born_photon/` (`RH.BornPhoton.bornWitnessExact_photon`, standard axioms). So the 10²–10⁶ ratios
of the thesis's runs do not bear on the Born–Brandt route; the fixed witness has not been measured.
