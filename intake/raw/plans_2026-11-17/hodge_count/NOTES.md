# hodge_count (2026-11-17)

Tom: "okay so should we retry the hodge index route now", "the blocks in our stuff and ymgap is hodge", "Yes, begin".

The Hodge index route in its count form (the pole-free Weil form has at most one negative direction), taken up from
Door 1 of 2026-11-01 (`plans_2026-11-01/doors/door1/Door1.lean`), starting with its ghost half.

| file | what |
|---|---|
| `GhostHalf.lean` | namespace `RH.Door1`, 12 theorems and 2 definitions, no `sorry`; imports `Door1` and sealed statements |
| `GhostHalf.out` | Lean's output: 12 `#print axioms` lines, each `[propext, Classical.choice, Quot.sound]`; no error, no warning |
| `test.sh` | `sh intake/raw/plans_2026-11-17/hodge_count/test.sh GhostHalf` (needs `Door1` in `.lake/intake_build/`) |

## 1. What Door 1 had

`Aq x g = weilForm x g − 2 M₀(g)²` (the pole-free form) with bilinear form `Bq`.
- `NoNegPlane x y`: every two windows of level `y` have a nontrivial combination with `Aq x ≥ 0` (at most one negative
  direction).
- `GhostApprox x y`: one `δ > 0` such that for every pole-free window `w` of level `y` and every `ε` there is a window
  `e` of level `y` with `Aq x e ≤ −δ` and `|Bq x e w| < ε`.
- Filled there: `NoNegPlane n (n+1) → GhostApprox n (n+1) → WidenCore n`, and `WidenCore n → NoNegPlane n (n+1)`.
- Open there (`sorry`): `noNegPlane_step` (shown RH-strength) and `ghost_approx` ("no zero-location information enters, so
  not RH-strength by its appearance; unproved").

## 2. What the ghost half says (Lean, this folder)

`PFAt x y`: `0 ≤ weilForm x g` on pole-free windows of level `y`.

| theorem | statement |
|---|---|
| `Aq_lin3`, `Bq_lin_left` | `Aq` on three windows; `Bq` linear in its first argument |
| `false_of_noNegPlane_of_ghostAt` | Door 1's 2 × 2 argument for one window and one ghost, any cut and level |
| `pf_of_noNegPlane_of_ghost` | `NoNegPlane x y → GhostApprox x y → PFAt x y` |
| `ghostApprox_of_negPlane` | `¬ NoNegPlane x y → GhostApprox x y`: inside a negative plane one vector is `Bq`-orthogonal to `w` |
| `ghostApprox_of_pf` | `PFAt x y` and one window with `Aq x < 0` give `GhostApprox x y` |
| `ghostApprox_iff` | given one window with `Aq x < 0`: `GhostApprox x y ↔ (NoNegPlane x y → PFAt x y)` |

So at a fixed level the ghost statement is exactly the implication it is used for. It holds whenever positivity holds,
and whenever there are two negative directions; it fails only if there is exactly one negative direction and that
direction is pole-free. Door 1's split into an index half and a ghost half therefore does not divide the step: proving
`ghost_approx` at level `n + 1` is proving "one negative direction implies positivity" there. It is not RH-strength
(with two negative directions it is true for free), and it is not a lemma that can be had without knowing where the
negative direction points.

In linear-algebra terms (by hand): for a form with one negative direction, a negative vector `Bq`-orthogonal to `w`
exists iff `w` is not itself negative (two negative vectors of such a form are never orthogonal).

## 3. The door: the ghost moved up the ladder

`FarGhost`: for every pole-free window `w` of a level `x > 1` and every `ε` there are `y ≥ x` and a window `e` of level
`y` with `Aq y e ≤ −1` and `|Bq y e w| < ε`.

| theorem | statement |
|---|---|
| `Aq_eq_of_level` | on a window of level `x`, `Aq y = Aq x` for `y ≥ x` (sealed `weilForm_eq_of_le`) |
| `photonFree_of_noNegPlane_of_farGhost` | `FarGhost` and `NoNegPlane y y` at every `y > 1` give `PhotonFreePositivity` |
| `riemannHypothesis_of_noNegPlane_of_farGhost` | the same give Mathlib's `RiemannHypothesis` |
| `noNegPlane_of_riemannHypothesis` | RH gives `NoNegPlane y y` at every `y > 1` (no hypothesis) |
| `riemannHypothesis_iff_noNegPlane_of_farGhost` | given `FarGhost`: RH ⟺ no negative plane at any level |

Wiring: the door lands on Mathlib's `RiemannHypothesis` through the sealed `zeta_ne_zero_of_photonFree` and
`riemann_hypothesis_of_zeta_ne_zero`; the converse through the sealed `photonFree_iff_rh`, `thesisRH_iff_rh` and Door 1's
`noNegPlane_of_pf`. Applied besides: the sealed `RH.EisChain.isWindow_mono`.

Open inputs of the door:
1. `NoNegPlane y y` at every level: the count. RH-strength (it is RH, given `FarGhost`).
2. `FarGhost`. Not proved in Lean. A sketch by hand (this session; not checked in Lean or by a run), using no zero
   location:
   - For windows `g, h` at a cut at or above their level, the explicit formula gives
     `Bq(g, h) = Σ_ρ ĝ(ρ) ĥ(ρ) − 2 M₀(g) M₀(h)`, the sum over all nontrivial zeros, on or off the line.
   - Take `φ` smooth with compact support in `(0, ∞)` and `P(u) = Σ_{n ≥ 1} φ(nu)`, Mellin transform `ζ(s) φ̃(s)`;
     subtract the pole part `(∫φ) χ(u)/u` (`χ` a cutoff, `1` near `0`). The Mellin transform of the difference `H` is
     entire, and at a zero `ρ` it is `−(∫φ) X(ρ)`, where `X` depends only on `χ` and `Σ_ρ |X(ρ)|² < ∞`.
   - With `φ = ψ(·/b)`: the pole moment of the window made from `H` (symmetrised, its far tail cut off) is
     `b ∫ψ · (log b + O(1))`, while its values at the zeros are `b ∫ψ · (X(ρ) + X(1 − ρ))`. Normalised to `M₀(e) = 1`:
     `Σ_ρ |ê(ρ)|² = O(1/log² b)`, at level `y ≈ 4b²`.
   - Then `Aq(e) = Σ_ρ ê(ρ)² − 2 ≤ −1` for large `b`, and for a pole-free `w`,
     `|Bq(e, w)| ≤ (Σ_ρ |ê(ρ)|²)^{1/2} (Σ_ρ |ŵ(ρ)|²)^{1/2} → 0`.
   Measured, far smaller than this bound: the full form's least value over the pole moment squared of its minimiser is
   `5.6·10⁻⁸ / 0.652 = 8.6·10⁻⁸` at level 3 and `8.0·10⁻¹³ / 0.689 = 1.2·10⁻¹²` at level 4
   (`compute/receipts/2026-11-15_photon_inheritance`, its table of levels).

## 4. What was looked up (2026-11-17)

`dag/routes.jsonl` and `dag/intake_graph.jsonl`, for the idea under its names (Hodge, realisation, signature, negative
plane, `negEigen`, Born–height, definite double, construction):
- The statement is RH: sealed `rh_iff_weilHodgeIndex`, `rh_iff_nonempty_hodgeRealisation`, `leaf_iff_definite_double`,
  `nonempty_construction_iff`, `photonFree_iff_hodgeHyp`.
- The realisation form: the frozen `windowRealisation_tower` is false as stated; four Gram runs negative
  (`hecke_generator`, `fricke_parity_v2`, `born_exact`, `linear_gram`; `dag/STATE.md` §7 asks for no fifth without a new
  reason); `gross_keating` negative (2026-11-17).
- The count at the finite side, sealed: `pencilGram_card_negEigen_le_one`, `kernel_card_negEigen_le_one`,
  `limit_card_negEigen_le_one` (the Brandt tower limit), `card_negEigen_le_one_of_hodgeHyp`, `offline_pair_negPlane`
  (an off-line pair gives a negative plane, for finitely many functionals).
- The matrix form of the ghost, sealed: `pf_iff_index_le_one` and `pfSpan_iff_index_le_one_vendored` (given `A x₀ = c`
  with `c·x₀ < 0`, positivity on `c⊥` is "no negative plane").
- No door in either index has a count or a negative plane as its hypothesis. `RH.Door1.riemannHypothesis_door1` (two
  `sorry`) is the only earlier attempt at one.
Not read: the `natural_hodge` and `tower_limit` notes in full; intake committed after 15:20 on 2026-11-17.

## 5. Not established, and what is next

- Nothing about `ζ`'s zeros. The door's first input is RH itself.
- `FarGhost` in Lean. It needs the explicit formula for the bilinear form on windows and the section estimate of §3;
  the record has the explicit formula (`RH.P2M.ConnesRZ.explicit_formula`, sealed) and sections (`RH.Sections`).
- What would move the count: carrying "at most one negative direction" from the Brandt tower limit, where it is sealed,
  to the window form. That is the missing link of the tower-limit and Yang–Mills rows of `dag/STATE.md`.
