# hodge_count (2026-11-17)

Tom: "okay so should we retry the hodge index route now", "the blocks in our stuff and ymgap is hodge", "Yes, begin".

The Hodge index route in its count form (the pole-free Weil form has at most one negative direction), taken up from
Door 1 of 2026-11-01 (`plans_2026-11-01/doors/door1/Door1.lean`), starting with its ghost half.

| file | what |
|---|---|
| `GhostHalf.lean` | namespace `RH.Door1`, 12 theorems and 2 definitions, no `sorry`; imports `Door1` and sealed statements |
| `GhostHalf.out` | Lean's output: 12 `#print axioms` lines, each `[propext, Classical.choice, Quot.sound]`; no error, no warning |
| `FarGhost.lean` | namespace `RH.Door1`, 18 theorems, no `sorry`; imports `GhostHalf`, the sealed `Vendor/Whole/Nov17/CutOverlap` and `xi_zero_ne_zero` |
| `FarGhost.out` | Lean's output: 8 `#print axioms` lines, each `[propext, Classical.choice, Quot.sound]`; no error, no warning |
| `CountLimit.lean` | namespace `RH.Door1`, 10 theorems and 1 definition, no `sorry`; imports `FarGhost` (§6) |
| `CountLimit.out` | Lean's output: 7 `#print axioms` lines, each `[propext, Classical.choice, Quot.sound]`; no error, no warning |
| `test.sh` | `sh intake/raw/plans_2026-11-17/hodge_count/test.sh GhostHalf`, then `… FarGhost` (needs `Door1` in `.lake/intake_build/` and `Vendor/Whole/Nov17/` built) |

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

`FarGhost` is proved (`FarGhost.lean`, `farGhost`), so the door has one hypothesis left:

| theorem | statement |
|---|---|
| `farGhost` | `FarGhost` |
| `riemannHypothesis_of_noNegPlane` | no negative plane at any level `y > 1` gives Mathlib's `RiemannHypothesis` |
| `riemannHypothesis_iff_noNegPlane` | RH ⟺ no negative plane at any level `y > 1` (no hypothesis) |

How `farGhost` is proved: the ghost is the kernel of `ξ`. The sealed kernel-overlap files (`Vendor/Whole/Nov17/`,
from `plans_2026-11-17/real_axis_door/`) give the kernel `Φ` with transform `ξ` (`kernelTransform`), its cut `Φ_X`
(`xiCut X`, a window of level `e^{2(X+1)}`), the whole-line form `weilBInf`, `weilBInf (xiCut X) h → 0` for every window
`h`, convolution by a window moving across the form (`weilBInf_mol`), and the near-nullity of the mollified cuts with a
rate (`nearNull_mol_xiCut`). With `g_X = ρ ⋆ Φ_X` for one bump `ρ` of positive pole moment:

| theorem | statement |
|---|---|
| `weilBilin_eq_weilB`, `Bq_eq_weilBInf` | on windows of a level `Y > 1`: `Bq Y g h = weilBInf g h − 2 M₀(g) M₀(h)` |
| `exists_window_poleMoment_pos` | a window of a level `≥ 1` with positive pole moment (a normalised bump) |
| `poleMoment_xiKernel_ne_zero` | `M₀(Φ) ≠ 0`: it is `ξ(0)` (`kernelTransform` at `−½`, sealed `xi_zero_ne_zero`) |
| `isWindow_molCut`, `poleMoment_molCut`, `poleMoment_molCut_tendsto` | `g_X` is a window of level `yρ e^{2(X+1)}`; `M₀(g_X) → M₀(ρ) M₀(Φ)` |
| `weilBInf_molCut_tendsto_zero` | `weilBInf g_X w → 0` for every window `w` |
| `abs_weilBInf_self_le_of_nearNull` | a window null up to `ε` at its own level has `\|weilBInf g g\| ≤ ε (∫ g²)^{1/2}` |
| `integral_sq_pos_of_poleMoment_ne_zero`, `integral_sq_le_of_bound` | `∫ g² > 0` when `M₀(g) ≠ 0`; `∫ g² ≤ B² log y` for a window bounded by `B` |
| `weilBInf_molCut_self_tendsto_zero` | `weilBInf g_X g_X → 0` (the rate `(2X + c)² e^{−X}`) |

Then `Aq(g_X) = weilBInf g_X g_X − 2 M₀(g_X)² → −2 (M₀(ρ) M₀(Φ))² < 0` and `Bq(g_X, w) = weilBInf g_X w → 0` for a
pole-free `w`; a fixed multiple of `g_X`, far enough up, is the ghost. In the kernel's own terms (by hand): `Φ` is null
for the whole-line form and its pole moment is `ξ(0) = ½`, so `Aq(Φ) = −2 · ¼ = −½`; this is the `R = −½` of Door 1's
docstring and of the sealed `posSpan_iff_pfMat_of_R_eq`.

The one input left is `NoNegPlane y y` at every level: the count. It is RH itself.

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

- Nothing about `ζ`'s zeros. `riemannHypothesis_iff_noNegPlane` is an equivalence: the count is RH in another form.
- What would move the count: carrying "at most one negative direction" from the Brandt tower limit, where it is sealed
  (`limit_card_negEigen_le_one`), to the window form. That is the missing link of the tower-limit and Yang–Mills rows of
  `dag/STATE.md`.
- Door 1's own `ghost_approx` (the ghost at the fixed level `n + 1`) stays as §2 describes it; it is not needed.

## 6. The count through a limit (`CountLimit.lean`, 2026-11-18)

Tom: "can we stop fuckign around and attack rh", "are we attacking via hodge and retrying there", "Yes, build it".

§5's missing link, made a door: the count is asked of approximating forms, and a limit carries it to the windows.

`NoNegPlaneForm B`: a bilinear form on any real vector space such that every two vectors have a nontrivial
combination of nonnegative square.

| theorem | statement |
|---|---|
| `Aq_comb` | on two windows, `Aq(a g + b h) = a² Aq g + 2ab Bq g h + b² Aq h` |
| `negdef_of_forall`, `neg_of_negdef` | a binary form is negative on every nonzero vector iff `A < 0` and `AC − B² > 0`: a negative plane is an open condition on three numbers |
| `exists_nonneg_comb_of_tendsto` | binary forms that each have a nontrivial vector of nonnegative square, converging coefficientwise: the limit has one |
| `bilin_comb` | the square of `a u + b v` under a symmetric bilinear form |
| `NoNegPlaneForm.comp` | the count is pulled back by any linear map |
| `noNegPlaneForm_of_psd_sub_sq` | a form nonnegative on every vector, minus the square of one linear functional, has no negative plane |
| `noNegPlane_of_limit` | symmetric bilinear forms on functions, each with no negative plane, converging to `Bq x` on every pair of windows of level `y`, give `NoNegPlane x y` |
| `riemannHypothesis_of_count_limit` | such forms at every level `y > 1` (with `x = y`) give Mathlib's `RiemannHypothesis` |
| `riemannHypothesis_of_spectrum_limit` | the same with forms `P_k − ℓ_k ⊗ ℓ_k`, `P_k` symmetric and nonnegative, `ℓ_k` one functional |

Wiring: both doors apply `riemannHypothesis_of_noNegPlane` (§3), which lands on Mathlib's `RiemannHypothesis` through
`farGhost` and the sealed `zeta_ne_zero_of_photonFree`, `riemann_hypothesis_of_zeta_ne_zero`.

What the door asks, and what it does not. The convergence is pointwise on fixed windows, with no rate and no
uniformity; the approximating forms may live on any spaces (pull back by `NoNegPlaneForm.comp`); nothing is asked at
a finite stage except the count. The earlier realisation statements asked for equality at a finite stage (the frozen
`windowRealisation_tower`, false as stated; the four Gram runs of §4). By hand, not in Lean: if RH holds the pole-free
form is itself "a nonnegative sum over the zeros minus the square of the pole moment", so the hypothesis of
`riemannHypothesis_of_spectrum_limit` is then met by constant sequences; the door is an equivalent form of the count,
not a weaker statement.

Not established: any approximating family.

**The Brandt tower as the family: already measured, negative (looked up 2026-11-18, nothing run; Tom: "Yes, run it").**
The test "do the tower's forms, pulled back to windows by a linear map, converge to `Bq`" is `2026-11-14_linear_gram`:
level vectors assigned linearly to the window (`v_g = Σ_n g(log n − a − L/2) n^{−σ} B(n)P`), the Gram in the Eichler
metric, its Fricke sectors and the pencil metric, at three levels. Its distance to the pole-free form after the best
scalar rises with the level: `0.527`, `0.654`, `0.736` at `p = 5003, 20021, 50021` (cosine span, `σ = ½`, `a = 0`), no
candidate below `0.44`. `2026-11-12_born_exact`: the Born witness grows with the Brandt dimension and does not converge
to the Weil form. The register's reason (`dag/STATE.md` §7): a Gram of level vectors gives values of `L`, the smooth
weight, and the Weil form is point masses at the zeros. So the tower with linear window maps does not supply the
hypothesis of `riemannHypothesis_of_count_limit`, and no fifth Gram run is made.

One part does come from the tower: in `linear_gram`'s post hoc the photon's Gram tends to the pole term (distance
`0.39`, `0.18`, `0.08`; intake `RH.PhotonPole.tendsto_photonFunctional`). In `riemannHypothesis_of_spectrum_limit` that
is the subtracted square `ℓ_k ⊗ ℓ_k`; what is missing is the nonnegative part `P_k`, forms converging on windows to the
whole Weil form.

What kind of `P_k` the reason above allows: sums of squares of evaluations of the window's transform at real
frequencies (point masses). That is the Connes–van Suijlekom side (sealed `rh_iff_realRooted_approximants`; the
ground-state door with `hconv` open), and the sealed `RH.Thesis.BanachWiden.riemannHypothesis_of_banach_approx` is
already a door of this kind for positivity (`hpos`, `hbanach`). Approximants built from finitely many primes agree
with the Weil form on a window once every prime below the level is in, so their count at a level is the count itself.

Not read on 2026-11-18: the ground-state receipts (`2026-11-12_door_ground_states`, `rung_minus3`,
`breathing_ladder_2`), `2026-11-16_grassmann_banach`, the `tower_limit` and `natural_hodge` notes.
