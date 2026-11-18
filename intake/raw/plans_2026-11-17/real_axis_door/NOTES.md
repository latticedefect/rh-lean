# real_axis_door — the ground-state door with its analytic inputs on the real axis (2026-11-17)

Tom, after hexagon:2611.00175v1 was read again: "we missed someting we could apply here", then "Yes, take it further".

What was missed on the first read of that paper (`plans_2026-11-16/hawking_page/NOTES.md` has no line on it): its §9, the
mode cut-off and its counterterms. A sharp cut-off on modes keeps only some symmetries; what it breaks comes back as a few
finite terms, and each is fixed by exact conditions on protected quantities, not by extrapolating in the cut-off. The
level `x` of the Connes–van Suijlekom doors is a cut-off of that kind, and the place where everything is exact and nothing
vanishes is the real axis.

## 1. The file

`RealAxisDoor.lean`: namespace `RH.ConnesVSQuad.GroundLimit` (already in `scripts/viewer.py`'s `AREA_OF_PREFIX`), 18
theorems, 2 definitions, four doors, `lake env lean` exit 0, every theorem within `[propext, Classical.choice,
Quot.sound]` (`RealAxisDoor.out`, 18 lines). Imports the sealed `Vendor.Whole.Nov12.GroundStateDoor` and the frozen
statements `riemannHypothesis_of_zeroFree_limit_vitali`, `tendstoLocallyUniformlyOn_of_segment`, `hurwitz_ne_zero`,
`riemannZeta_ne_zero_of_real`, `rh_iff_strip`, `Reflection.xi_one_sub`. Intake, not sealed.

* `hbd_of_real_axis`: a family on `Re s > ½` with `‖F k s‖ ≤ ‖F k (Re s)‖`, bounded on every real interval `[a, b]`,
  `½ < a`, is locally bounded at every point of the half plane. This is the `hbd` of the sealed Vitali door.
* `riemannHypothesis_of_zeroFree_limit_real_axis`: the sealed
  `RH.VitaliLeeYang.riemannHypothesis_of_zeroFree_limit_vitali` with `hbd` replaced by that majorant and the bound on real
  intervals. Both analytic inputs (the bound, the convergence on a segment) are then statements at real points.
* `ftOn01_laplace`: `ĝ(σ · (−i (s − ½))) = ∫₀¹ g(t) e^{−σ (s − ½) t} dt`.
* `norm_ftOn01_le_re`: if `g t` is a non-negative real on `(0, 1]`, the norm of that transform at `s` is at most its norm
  at `Re s`.
* `norm_expLin_le_re`, `norm_gauss_le_re`: the prefactors `exp(α (s − ½))`, `α` real, and `exp(β (s − ½)²)`, `β ≥ 0`,
  have norm at `s` at most their norm at `Re s`.
* **Door** `riemannHypothesis_of_weil_ground_states_real_axis`: H2, H3, even ground states (the sealed
  `ftOn01_zero_real` makes each transform zero-free off the line), the ground states non-negative functions (`hpos`), a
  prefactor analytic and zero-free with `‖c k s‖ ≤ ‖c k (Re s)‖` (`hcmaj`), the functions
  `c k t · ĝ_k(σ_k · (−i (t − ½)))` bounded on real intervals (`hbdR`) and convergent at the real points of one segment
  `(u, v)`, `½ < u` (`hseg`), to an analytic `L` with `L 2 ≠ 0` vanishing at the zeros of `ζ`: Mathlib's
  `RiemannHypothesis`.
* **Door** `riemannHypothesis_of_weil_ground_states_real_axis_envelope`: the same with `L = E · ξ`.
* `ftOn01_real_point`, `realMoment` (definition: `∫₀¹ ‖g u‖ e^{(α − σ u)(t − ½)} du`), `norm_centred_real`,
  `norm_pinned_real`: for a non-negative `g` the norm of `C e^{α (t − ½)} ĝ(σ · (−i (t − ½)))` at a real `t` is
  `|C| · realMoment g α σ t`, an exponential moment of the ground state.
* `realMoment_integrable`, `realMoment_le_endpoints`: for `a ≤ t ≤ b` the moment at `t` is at most the sum of the
  moments at `a` and `b` (`e^{c t} ≤ e^{c a} + e^{c b}` under the integral).
* **Door** `riemannHypothesis_of_weil_ground_states_real_points`: with the pinned prefactor `C_k e^{α_k (s − ½)}`
  (`α_k = σ_k/2` is the centred transform), `hbdR` is replaced by a bound at each single real `t > ½` (`hpt`).
* `rightStrip` (definition: `½ < Re s < 1`), `isOpen_rightStrip`, `isPreconnected_rightStrip`,
  `rh_of_xi_ne_zero_rightStrip`: the half strip and the last step, from sealed statements. These repeat `halfStrip`,
  `isOpen_halfStrip`, `isPreconnected_halfStrip`, `rh_of_xi_ne_zero_halfStrip` of the intake
  `plans_2026-11-16/thesis_holonomy/LetterConvergence.lean`, which this file cannot import; one copy has to go when
  either is sealed.
* **Door** `riemannHypothesis_of_weil_ground_states_two_points`: H2, H3, even non-negative ground states, the pinned
  prefactor, the moments `|C_k| · realMoment (g k) (α k) (σ k) t` bounded at the two points `t = ½` and `t = 1`
  (`hhalf`, `hone`), and convergence to `ξ(t)` at the real points of one segment `(u, v)`, `½ < u < v < 1`: Mathlib's
  `RiemannHypothesis`. On the sealed `tendstoLocallyUniformlyOn_of_segment` and `hurwitz_ne_zero` on the half strip.

## 2. What the door changes and what it does not

* Against `riemannHypothesis_of_weil_ground_states_limit_cfun` (`plans_2026-11-17/door_repairs/`): that door asks
  `hconv`, locally uniform convergence on all of `Re s > ½`, every height. Here the same conclusion is reached from
  `hbdR` and `hseg`, which mention only real `t`: Laplace transforms of non-negative functions at real points against the
  real values of the limit. The price is `hpos` and `hcmaj`.
* Open inputs: H2, H3 (unchanged), `hpos`, `hbdR`, `hseg`; for the last door H2, H3, `hpos`, `hhalf`, `hone`, `hseg`.
  Together they are of RH's strength; nothing here proves any of them.
* What the last door's inputs are. With `hpos` the ground state, divided by its integral, is a probability density, and
  `realMoment` at `t` is its moment generating function at `t − ½` (for `α = σ/2`, in the centred variable). With
  `C_k = ξ(½)/∫g_k`, `hhalf` holds with equality, `hone` is a bound on one moment (the mean of `cosh` of half the centred
  variable, by evenness), and `hseg` says the moment generating functions converge to `ξ(t)/ξ(½)` on a real segment
  inside the critical strip. No height, no zero and no complex value of `ζ` enters the inputs after H2, H3.
* The prefactor. As in `door_repairs/NOTES.md` §2, a free prefactor makes a half-plane door hold exactly when RH does;
  the content is in a pinned family. Pinned families that satisfy `hcmaj` by the two lemmas above:
  `c_k e^{σ_k (s − ½)/2}` (the centred transform) and `c_k e^{σ_k (s − ½)/2 + β_k (s − ½)²}`, `β_k ≥ 0`.
* By hand, not in Lean: on the half plane a bound at large real `t` is not implied by `hseg` (mass near the edge of the
  window is invisible on a bounded segment); the half-strip door needs no real point right of 1.
* By hand, not in Lean: for an even transform with real zeros `γ_n(x)` and `Ξ` under RH, the envelope
  `E_x = Tθ_x/Ξ` (normalised) is the ratio of the two products over zeros, so the coefficients of `log E_x` in
  `z² = (s − ½)²` are differences of power sums of zeros, `Σ γ_n(x)^{−2j} − Σ γ_n^{−2j}`, and equally differences of
  cumulants of the two densities (the `z²` coefficient is half the difference of the variances). The record has a
  product for `ξ` (`RH.Thesis.Xi.xi_eq_exp_mul_xiProduct`, frozen; not read here); nothing in the file uses any of this.

## 3. Quick tests (scratch; no proposal, no receipt, not cited as results)

In `plans_2026-11-16/hawking_page/scratch/`: `cutoff_counterterm.py`, `envelope_gaussian.py`, `ground_state_sign.py`,
`real_axis_inputs.py`, on the stored data of `2026-11-12_door_ground_states`, `2026-11-16_letter_envelope_reach` and
`2026-11-17_centred_envelope`. They ask whether the stored ground states are of one sign (the door's `hpos`), whether
the envelope is an even Gaussian fixed by real-axis values, whether its leading number is the difference of the
variances, how the envelope behaves at real points as the level rises (`hseg`, `hbdR`), and whether the sum of
`1/γ²` over the zeros found on the line equals half the variance. Their numbers were reported to Tom in the session and are
not written here; a registered run is needed before any of them is cited.

In this folder's `scratch/`: `offline_control.py` (data `offline_control.jsonl`), the test of §5 on functions with
off-line zeros (Tom: "Yes, test it"). Its numbers are disclosed in the proposal
`compute/receipts/2026-11-17_edge_state_control/proposal.md` (Tom: "Yes, register it"); the registered run (Tom: "Yes,
run it") is the receipt `compute/receipts/2026-11-17_edge_state_control/`, verdict positive, and §5 cites it.

## 4. Record searched

`dag/STATE.md`, `LIVE_PROOF.md`, `dag/backlog.tsv`, `dag/INVENTORY.md`, `dag/ROUTES.md`, `compute/INDEX.md`, the three
`dag/*.jsonl` for: Vitali, Montel, Lindwart, Laguerre–Pólya, one sign, Perron, non-negative ground state, real axis.
Found: the sealed Vitali doors of unit 63 (`Vendor/Nov11/VitaliLeeYang.lean`; row "Lee–Yang / Ruelle" of `dag/STATE.md`,
inputs `hbd` and `hseg`), `wardConvergence_iff_bounded` (`LIVE_PROOF.md`), the repaired ground-state doors. Not found: a
Vitali form of any ground-state door, a reduction of `hbd` to real points, or the sign of the ground state as a
hypothesis. Not read: `dag/triage/`, the viewer data beyond the search, `LIVE_PROOF.md` beyond the hits,
`plans_2026-11-12/ground_state_door/` beyond its Lean file; `scripts/dupscan.py` not run.

## 5. By hand: localisation in place of convergence (not in Lean; Tom: "take a step back and think")

The doors of §1 ask for more than the route needs. By hand:

1. Each ground state `θ_k` satisfies the eigen-equation of the form on its window `[−a_k, a_k]`: for every test
   function `h` supported in the window, the form's pairing of `θ_k` with `h` is `λ_k ⟨θ_k, h⟩`, `λ_k` the bottom
   eigenvalue.
2. Suppose the `θ_k`, normalised, are exponentially localised at one rate above `½`, uniformly in `k`, and do not
   vanish in the limit (for non-negative ground states: tightness with one exponential moment above rate `½` bounded).
   A subsequence converges; the pairing with a fixed `h` grows at most like `e^{|w|/2}` times a power, so both sides
   pass to the limit: first `λ_k` is bounded, hence convergent (it does not increase with the window), then the limit
   `p` satisfies the eigen-equation on the whole line with eigenvalue `λ_∞`.
3. On the whole line the form's kernel, by the explicit formula, is the sum of the exponentials `e^{(ρ−½)(w−w′)}` over
   the zeros of `ζ`. So `Σ_ρ F(ρ − ½) e^{(ρ−½)w} = λ_∞ p(w)`, `F` the transform of `p`. The one-sided Laplace transform
   of the left side has a pole at every `ρ − ½` with residue `F(ρ − ½)`; that of the right side is analytic past all of
   them, because `p` decays faster than `e^{−|w|/2}`. So every residue vanishes, the left side is 0, and `λ_∞ = 0`
   since `p ≠ 0`.
4. The bottom eigenvalue does not increase with the window and tends to 0, so it is `≥ 0` at every level: Weil
   positivity, which the record has as RH (`RH.Connections.allLevels_iff_rh`, sealed).

So on this route the content is one bound, the uniform localisation of the ground states; H2, H3, `hpos` and `hseg` are
not used. What this is and is not:

* It is of RH's strength, and its conclusion passes through a hypothesis the record already has a sealed door for
  (positivity at every level). Its only difference is its kind: a decay bound on eigenfunctions.
* Steps 2 and 3 are sketches (the prime sum against a sequence of functions; uniqueness for the exponential sum).
  Nothing is in Lean.
* Step 3 is the link the null-vector route names as missing (`RH.Connections.NullWindow.riemannHypothesis_of_no_null_vector`,
  row of `dag/STATE.md` §4: a failure forcing an off-line zero into the null vector's transform), but only in the limit
  of infinite level: on a finite window the exponentials are not independent.
* The argument applies to any localised sequence of eigenfunctions, not only ground states, and the kernel of the
  completed function is a null vector whatever the zeros. So a localised state with eigenvalue tending to 0 is expected
  in every function, and RH for a function says that state is never overtaken by another.
* At one level, a localised ground state does not give a non-negative eigenvalue; the statement is about the limit.

Measured (`2026-11-17_edge_state_control`, registered after a disclosed quick test; positive, five controls pass): the
door's form in both parities, 80 basis functions, levels 2 to 70, on `F_c = ((1+c)/2) ζ_K + ((1−c)/2) L(χ₋₄)L(χ₅)`,
`K = ℚ(√−5)`.

* The Euler products `ζ_K` and `L(χ₋₄)L(χ₅)`: the bottom is positive at all 33 levels (down to `2.6·10⁻¹¹` and
  `6.1·10⁻¹⁷`), its state even and of one sign, with `2.5·10⁻⁴` and `1.6·10⁻⁷` of its `L²` mass in the outer fifth of the
  window at level 70.
* `c = ½` (off-line pairs from `0.834 + 15.407i`), `c = 3`, `c = 2`: the bottom turns negative at levels 29, 4, 5. From
  1.3 times that level on, at every ladder level, it is negative and carried by a state with at least 32%, 36%, 47% of
  its mass in the outer fifth and a moment above that of a flat profile; it falls to `−1.27`, `−727`, `−124` at level 70.
* `c = ½`: a localised even state of one sign persists as the second even state at levels 40 to 60, eigenvalue
  `7.3·10⁻⁶`, `1.2·10⁻⁶`, `2.3·10⁻⁷`, `6.3·10⁻⁸`, `2.5·10⁻⁸`, `3.9·10⁻⁹`, `−3.1·10⁻¹¹`.
* Post hoc: split by the stored zeros, the negative part of `c = ½`'s bottom is the first off-line pair (`−1.196` of
  `−1.216` at level 60). Below their critical levels the combinations match the Euler products on every measure of the
  run. At levels 29 to 32 of `c = ½` the bottom is still the localised state, with eigenvalue `−8·10⁻⁶` to `−7·10⁻⁵`.
  `L(χ₋₄)L(χ₅)` has 10 negative coefficients of `−F′/F` below 70, so the sign of the coefficients is not what separates
  the groups.
* What it does not say: anything about `ζ` (its stored levels stop at 4), or that the argument is proved.

## 6. The chain in Lean (`LocalisedLimit.lean`; Tom: "Yes, try it")

`LocalisedLimit.lean`: namespace `RH.Connections.NullWindow` (area `RH.Connections` in `scripts/viewer.py`), 35 theorems,
14 definitions, seven doors (this section and §7), `lake env lean` exit 0, every theorem within `[propext,
Classical.choice, Quot.sound]` (`LocalisedLimit.out`, 35 reports). Imports the frozen `Def_RH_Connections_NullWindow` and the frozen statements
`weilForm_eq_of_le`, `allLevels_iff_rh`, `stability_iff_rh`, `thesisRH_iff_rh`. Sealed whole
(`Vendor/Whole/Nov17/LocalisedLimit.lean`; the end of §8). It is §5 over the
record's form `RH.Thesis.weilForm` (pole term included, every window of the level).

Proved:

* `LowerAt x m` (definition: `m ∫ g² ≤ W_x(g)` on every window of level `x`), `lowerAt_mono` (a lower bound at level
  `x` is one at every level `1 < y ≤ x`), `weilForm_nonneg_of_lowerAt_tendsto`.
* **Door** `riemannHypothesis_of_lowerAt_tendsto` (step 4): lower bounds at levels tending to infinity that tend to 0
  give Mathlib's `RiemannHypothesis`. `riemannHypothesis_iff_lowerAt_tendsto`: such bounds exist exactly when RH holds.
  So the input of step 4 is RH said as "the bottom tends to 0"; negative bottoms are allowed along the way.
* `weilB_self`: the sealed polarised form on the diagonal is the form.
* `weilBInf` (definition: the polarised form with every `n` in the comb), `crossAutocorr_eq_zero_of_support`,
  `comb_term_eq_zero`, `weilBInf_eq_weilB`: on a function vanishing outside the window of level `x` and a window of
  level `y ≤ x`, the whole-line form is the sealed `weilB x`. This ties the new definition to the record's.
* `IsGroundState x m θ` (definition: `LowerAt x m` and an even unit `L²` function in the window with the weak
  eigen-equation `B_x(θ, h) = m ∫ θ h` against every window of the level), `groundState_wholeLine`: a ground state
  satisfies the whole-line eigen-equation against every window of level `y ≤ x`. This is the start of step 2.

Stated, not proved (definitions of type `Prop`, taken as hypotheses by the doors):

* `IsLocalisedEigen m p`: an even `p`, not zero in `L²`, with `∫ p² e^{2c|w|} < ∞` for some `c > ½`, satisfying the
  whole-line weak eigen-equation with eigenvalue `m` against every window of every level (summability of the comb and
  integrability of the archimedean pairing are part of the predicate, so no default value of an integral or a sum can
  satisfy it by accident).
* `UniformlyLocalised θ`: `∫ θ_k² e^{2c|w|} ≤ C` for one `c > ½` and every `k`.
* `LocalisedCompactness` (step 2): uniformly localised ground states at levels tending to infinity have a subsequence
  whose bottoms converge to some `m_∞` for which a localised eigenfunction exists.
* `WholeLineUniqueness` (step 3): `IsLocalisedEigen m p → m = 0`.

Doors on them:

* `riemannHypothesis_of_localised_limit`: `WholeLineUniqueness`, lower bounds at levels tending to infinity converging
  to `m_∞`, and a localised eigenfunction with eigenvalue `m_∞`, give RH.
* `riemannHypothesis_of_localised_ground_states`: `LocalisedCompactness`, `WholeLineUniqueness`, and uniformly
  localised ground states at levels tending to infinity, give RH.

What the Lean does and does not contain:

* Inside Lean: step 4, the composition of the four steps, and the first move of step 2. Not inside Lean: steps 2 and 3
  themselves. The last door is a theorem with two unproved analytic statements among its hypotheses; it is not a
  reduction of RH to the localisation bound until they are proved.
* By hand, both statements are independent of RH. Step 2 is a compactness argument: the bottoms are bounded above by
  `lowerAt_mono`; the comb of a function localised at rate `c > ½` is bounded by `Σ Λ(n) n^{−½−c}`, so the archimedean
  energy of the ground states is bounded, which with the localisation gives a subsequence converging in `L²`; the
  bottoms are then bounded below through the eigen-equation against one window, and every term of the equation passes
  to the limit. Step 3 is §5's step 3. Neither has been checked beyond that sketch; if either is false as stated the
  last door is empty.
* Step 3 needs Weil's explicit formula for the pair (a localised function, a window) and a uniqueness statement for the
  sum of exponentials over the zeros. Corrected (§8): the record does have the explicit formula for
  `RH.Thesis.weilForm` on windows as a sum over the zeros of `ζ`, sealed in `Vendor/Whole/Nov05/EFBridge.lean`; what it
  does not have is that formula for a pair in which one function is not a window. (An earlier version of this line
  said the record had no such formula; it had been searched by file name only.)
* The localised eigenfunction with eigenvalue 0 that the argument expects in every case is the kernel of `ξ`; that it
  satisfies `IsLocalisedEigen 0` is not proved here either.
* Record searched for this file: `Theorems/` by name (weilForm, PFLevel, lamStar, stability, thesisRH, explicit, zero
  sum, null vector), `plans_2026-11-17/widen_core_attempt/WidenCoreAttempt.lean` (`PFCofinal`: photon-free positivity
  at unboundedly many integer levels is RH; the lower-bound form here allows negative bottoms tending to 0 and uses
  every window). `scripts/dupscan.py` not run.

## 7. The overlap (same file; Tom: "take your shot it should be obvious")

What was obvious and missed in §5 and §6: the form is symmetric, so eigenvectors with different eigenvalues are
orthogonal; and the kernel of `ξ` is a null vector of the whole-line form whatever the zeros are (its transform is `ξ`,
which vanishes at every zero). Nothing has to be passed to a limit and no sum over zeros is needed.

Proved (in `LocalisedLimit.lean`):

* `weilBInf_comm`: `B_∞(g, h) = B_∞(h, g)`.
* `groundState_pairing`: for a ground state `θ` of level `x` with bottom `m` and every window `h` of a level `y ≤ x`,
  `m ∫ θ h = B_∞(h, θ)`. The bottom times the overlap with a window is the form's pairing of that window with the
  ground state. If `h` is nearly null the right side is small: the bottom is small, or the ground state is nearly
  orthogonal to `h`.
* `eigen_orthogonal`, `eigenvalue_eq_zero_of_null`: two functions satisfying each other's whole-line eigen-equation
  with eigenvalues `m`, `m′` have `(m − m′) ∫ p q = 0`; a function null against `p` and not orthogonal to it forces
  `m = 0`.
* `NullWitness` (definition, a `Prop`) and `wholeLineUniqueness_of_nullWitness`: step 3 of §5 is orthogonality to a
  null vector. The Laplace transform and the sum over zeros of §5's step 3 are not needed for it.
* `NearNull x ε h` (definition): `|B_∞(h, θ)| ≤ ε` for every even unit `L²` function `θ` in the window of level `x`.
* **Doors** `riemannHypothesis_of_overlap`, `riemannHypothesis_of_nearNull_overlap`, and with rates
  `riemannHypothesis_of_overlap_rate`, `riemannHypothesis_of_nearNull_overlap_rate`: ground states `θ_k` at levels
  tending to infinity, windows `h_k` of the levels null up to `ε_k`, and `0 < δ_k ≤ |∫ θ_k h_k|` with `ε_k/δ_k → 0`,
  give Mathlib's `RiemannHypothesis`. Each proof is `groundState_pairing`, a squeeze, and the door of step 4.

What these doors ask, and what they no longer ask:

* Not asked: localisation of the ground states, a limit of them, `LocalisedCompactness`, `WholeLineUniqueness`. The two
  doors of §6 that take those remain in the file; this route does not use them.
* Asked, and by hand independent of RH: windows null up to `ε_k → 0`. By hand they are the kernel of `ξ`,
  `Φ(u) = 2 Σ_n (2π²n⁴e^{9|u|/2} − 3πn²e^{5|u|/2}) e^{−πn²e^{2|u|}}` (`ξ(½ + z) = ∫ Φ e^{zu}`), cut smoothly to the window:
  `B_∞(Φ, h) = 0` for every window `h`, and the cut leaves a defect of the size of `Φ` where the cut begins, which falls
  like `e^{−π x^θ}` in the level. Why `Φ` is null, by hand: in the proof of the explicit formula for the pair `(Φ, h)`
  the integrand carries `ξ · ζ′/ζ`, which is `ξ′` minus `ξ` times the logarithmic derivative of the gamma factor and
  of `s(s − 1)`: no pole at a zero, so the contour moves freely; the term with `ξ′` is odd about the centre and drops;
  the rest is the pole and archimedean terms. Not in Lean: it needs Mellin inversion for `Φ ∗ h` and the decay of `ξ`
  on vertical lines. This is the one statement left on this route that does not depend on RH.
* Asked, of RH's strength: the ground states exist and their overlap with those windows stays above `ε_k`. In words:
  the ground state of the level's form is not orthogonal to the kernel of `ξ`. If RH fails, the receipt
  `2026-11-17_edge_state_control` shows what happens in the family it ran: the bottom is taken over by an edge state,
  and an eigenvector with a different eigenvalue is orthogonal to the localised one.
* The identity `m = B_∞(h, θ)/∫ θ h` holds for every window `h` of the level with `∫ θ h ≠ 0`; it is exact at each
  level.

Quick tests (this folder's `scratch/`, float64, no proposal, no receipt; numbers reported to Tom in the session, not
written here): `null_vector_check.py` (is `B_∞(Φ, h) = 0` in the normalisation of the Lean definitions, for three
windows, and what does a cut of `Φ` leave), `overlap_check.py` (on the stored ground states of `ζ`: the overlap with the
cut kernel, and `m ∫ θ h` against `B_∞(h, θ)`). Registered (Tom: "Yes, register it") and run (Tom: "Yes, add and
run", with the LMFDB zero lists as a control): `compute/receipts/2026-11-17_kernel_null_overlap/`, verdict inconclusive
by its registered rule.

Measured there (the proposal, its two amendments and `RUN.md` say what was seen beforehand):

* The kernel of `ξ` is null in the normalisation of the Lean definitions: for six windows, at 45 digits, the pairing is
  `10⁻³⁵` to `2·10⁻⁴¹` of the sum of its three parts.
* The defect of its cut on the outer quarter of the window (a sup over unit functions in the span of 80 basis functions
  of the level's window): 0.145, 0.0256, 0.0059, `1.3·10⁻⁴`, `6.4·10⁻⁶`, `1.2·10⁻⁸`, `4.3·10⁻¹¹`, `1.1·10⁻¹⁵` at levels
  2, 3, 4, 6, 8, 12, 16, 24.
* The overlap of the bottom state with the cut kernel: `ζ`, at least 0.988 on the 201 stored levels; `ℚ(i)`, at least
  0.995 from level 5; `L(χ₋₄)L(χ₅)`, at least 0.9907 from level 10; `ζ_K`, 0.941 at levels 10 and 12, at least 0.959 from
  14, 0.999 at 70. For the combinations with off-line zeros: at most 0.039, 0.118, 0.125 after their critical level
  (0 by parity when the bottom is odd), at least 0.846 before it; the localised even state of `c = ½` keeps 0.995.
* The pairing identity's bound `|∫ θ h|/√∫h² ≤ ε/|m|` holds in every row measured, and is nearly attained by the edge
  states at level 70.
* What missed its threshold: `ζ_K`'s overlap at levels 10 and 12 (0.95 asked); the stored matrices against the Lean
  definitions by quadrature at level 10 (`1.3·10⁻¹¹` relative, `10⁻¹²` asked; `7·10⁻¹⁶` at level 3); the 40-function
  basis at level 24. Nothing was refuted.
* What it does not say: that nearly null windows exist at every level (eight levels of one cut on a finite basis), or
  anything about `ζ` beyond level 4.

Record searched for this section: `Theorems/` by name (explicit formula, zero sum, null vector, kernel);
`RH.CMStrip.StripLevel.level_explicit_formula` and its six companions (frozen; a rectangle formula for another completed
function, statements read) and `RH.Bridge.KappaRH.QΞVf_eq_zero_sum`; `Def_RH_Connections_NullWindow` (`IsNullVector`,
finite level). Not found: the kernel of `ξ` as a null vector of `weilForm`, or the pairing identity. Not read: the
proofs of those frozen statements; `LIVE_PROOF.md` beyond earlier hits. `scripts/dupscan.py` not run.

## 8. A Lean proof that the kernel of `ξ` is null: the start (Tom: "Yes, start it")

Target: `KernelNull`, `B_∞(Φ, h) = 0` for every window `h`, with `Φ = xiKernel`. It is the statement behind the
"nearly null windows" input of §7's doors, and it does not depend on RH.

**What the record already has** (found on this pass; §6 said otherwise and is corrected):

* The explicit formula on windows, proved: `RH.Thesis.Assembly.explicit_formula_windows_weighted`, private inside the
  sealed `Vendor/Whole/Nov05/EFBridge.lean` (the solution of `stability_of_rh`), with public forms
  `RH.EFBridge.weilForm_eq_onLine_add_offLine` and `offLineSum_eq`: for a window `g` of level `x`,
  `W_x(g) = Σ_{on the line} m_ρ ĝ(γ)² + Σ_{off the line} m_ρ (A_g(ρ)² − B_g(ρ)²)`, `A`, `B` the public `coshPart`,
  `sinhPart`. Restated in public names: `weilForm_eq_zeroSide` (`ZeroSidePolar.lean`).
* `RH.Thesis.Xi.xiZeros_summable_divisor_inv_sq` (`Σ m_ρ/‖ρ‖² < ∞`, frozen), `RH.ConnectWeil.cosTransform_decay`,
  `RH.EFBridge.integrable_boundaryMeasure` (the on-line sum converges), `abs_sinhPart_le`;
  `RH.ConnectWeil.weilForm_combo_all` (the form on finite combinations of windows, which gives the polarisation).
* Not public: the summability of the off-line part (`zeroSum_summable` is private in the sealed file). Re-derived in
  step 1 below (`offLineSummable_window`).
* Riemann's formula for the kernel, proved and sealed since unit 26 (found on the step-2 pass; an earlier version of
  this section called it "the longest step; not started" and "several sessions of work", which was wrong: the record
  had not been searched for the kernel before the route was written). `RH.Thesis.Polya.Phi` is the same series (from
  `n = 0`, without the factor 2, with `u` in place of `|u|`); `RH.Thesis.Polya.H_zero`:
  `∫_{u>0} Phi(u) cos(zu) du = ¼ ξ(½ + iz)` for every complex `z`; `RH.Thesis.Polya.HZero.polya_even`:
  `Phi(−u) = Phi(u)`; in `Vendor/Nov01/Polya.lean` the public `Phi_bound`, `Phi_measurable`,
  `integrableOn_gauss_dexp`. Also on the record, not used yet: `RH.Hardy.PhiC`, `PhiC_eq_Phi`, `analyticOnNhd_PhiC`
  (`Phi` is the restriction to the line of a function analytic on `|Im w| < π/4`),
  `RH.Hammer.JensenClosed.RH.Jensen.hasDerivAt_Phi`, `integrableOn_pow_mul_Phi`.

**Proved in the first pass** (`LocalisedLimit.lean`, last section):

* `xiKernelTerm`, `xiKernel` (definitions): Riemann's kernel as a series.
* `xiKernel_even`; `xiKernelTerm_abs_le`, `xiKernelTerm_summable`: the series converges at every `u`.
* `xiKernelConst`, `xiKernelConst_summable`, `xiKernelTerm_abs_le_decay`, `xiKernel_abs_le`: the kernel decays doubly
  exponentially, `|Φ(u)| ≤ 2 (2π² e^{9|u|/2} + 3π e^{5|u|/2}) e^{−π e^{2|u|}} · Σ_n (n+1)⁴ e^{−πn}`.
* Stated: `KernelTransform` (`∫ Φ(u) e^{zu} du = ξ(½ + z)`; proved in step 2 below), `KernelNull` (not proved).

**The route, by hand, and what each step still needs:**

1. *Polarise the sealed formula.* For windows `g`, `h` of a level: `B_x(g, h) = Σ m_ρ ĝ(γ) ĥ(γ)` on the line plus
   `Σ m_ρ (A_g A_h − B_g B_h)` off it. **Proved** (`ZeroSidePolar.lean`, below), with no hypothesis beyond `1 < x` and
   the two windows.
2. *The kernel.* Decay, integrability against every exponential, and `KernelTransform`. **Proved**
   (`LocalisedLimit.lean`, below), from the sealed `RH.Thesis.Polya.H_zero`.
3. *Cut the kernel.* `Φ_X = Φ · (smooth cutoff)` is a window, and the zero side of `B(Φ_X, h)` tends to 0.
   **Proved** (`KernelCut.lean`, below).
4. *The other side.* `B_∞(Φ_X, h) → B_∞(Φ, h)`: the pole moment, the archimedean pairing, the comb as an infinite
   sum. **Proved** (`KernelLimit.lean`, below).
5. *Conclude.* `KernelNull`: **proved** (`kernelNull`, same file). Then `NearNull` for the cut with an explicit `ε`,
   which asks the pairing of the kernel and of its tail against `L²` functions and not only windows: not done.

Steps 1 to 4 are proved, and the first half of step 5: the kernel of `ξ` is a null vector of the whole-line form
(`kernelNull`). The second half of step 5 (`NearNull` for the cuts) is not. The measured side of the same statement is `2026-11-17_kernel_null_overlap` (HN, to 35
digits).

**Step 1, proved** (`ZeroSidePolar.lean`; Tom: "Yes, continue"). Namespace `RH.Connections.NullWindow`, 20 theorems,
2 definitions, no door, `lake env lean` exit 0, every theorem within `[propext, Classical.choice, Quot.sound]`
(`ZeroSidePolar.out`, 20 lines). Imports the frozen `Def_RH_Connections_NullWindow`, `Def_RH_Thesis_Hadamard`, the
sealed `Vendor.Whole.Nov05.EFBridge` and the frozen statements `xiZeros_summable_divisor_inv_sq`, `xiDivisor_nonneg`,
`xi_zero_iff`. Sealed whole (`Vendor/Whole/Nov17/ZeroSidePolar.lean`; the end of this section).

* `weilForm_eq_zeroSide` (moved here from `LocalisedLimit.lean`): the sealed formula for one window, in public names.
* `isWindow_sub_fun`, `cosTransform_sub_fun`, `coshPart_add_fun`, `coshPart_sub_fun`, `sinhPart_add_fun`,
  `sinhPart_sub_fun`: differences of windows are windows, and the transform and its two parts are additive on them.
* `weilForm_polar`: `W_x(g + h) − W_x(g − h) = 4 B_x(g, h)` for windows, `B_x` the sealed `RH.ConnectWeil.weilBilin`
  (from the vendored `weilForm_combo_all_vendored` on the pair). `weilB_eq_weilBilin`: on even functions the form of
  §6, `NullWindow.weilB`, is `weilBilin`.
* `onLine_summable`: the on-line sum of a window converges (from the sealed `integrable_boundaryMeasure`).
* `OffLineSummable g` (definition: the off-line sum of `g` converges), `offLineSummable_of_bound` (it does when the
  off-line term is at most `K/‖ρ‖²`, by the frozen `Σ m_ρ/‖ρ‖² < ∞`), `weilBilin_eq_zeroSide_of_summable` (the
  polarised formula given the off-line convergence for `g + h` and `g − h`).
* The off-line convergence, re-derived: `cTransform f z = ∫ f(t) e^{zt} dt` (definition), `deriv_zero_of_support`,
  `norm_cTransform_le` (`‖cTransform f z‖ ≤ e^{a/2} ∫|f|` for `f` continuous with support in `[−a, a]` and
  `|Re z| ≤ ½`), `cTransform_eq_deriv` (one integration by parts), `cTransform_eq_deriv2`
  (`cTransform g z = z⁻² cTransform g'' z` for a window), `parts_decay` (for a window of level `x` there is `K` with
  `|A_g(ρ)² − B_g(ρ)²| ≤ K/‖ρ‖²` at every zero of `ξ`), `offLineSummable_window`.
* `weilBilin_eq_zeroSide`, `weilB_eq_zeroSide`: the polarised explicit formula for two windows of a level `x > 1`,
  `B_x(g, h) = Σ_{on the line} m_ρ ĝ(γ) ĥ(γ) + Σ_{off the line} m_ρ (A_g(ρ) A_h(ρ) − B_g(ρ) B_h(ρ))`.

What step 1 does not give: anything for a pair in which one function is not a window (the kernel of `ξ` is not one;
that is steps 3 and 4), and no bound on `K` in `parts_decay` in terms of the window. (The route asked for that bound
uniform in the cut `X`; step 3 did not need it, see below.)

**Step 2, proved** (`LocalisedLimit.lean`, the kernel section; Tom: "Yes, start step 2"). Nine theorems, standard
axioms; the file imports in addition the frozen `Thm_RH_Thesis_Polya_H_zero`, `Thm_RH_Thesis_Polya_HZero_polya_even`
and the vendored `Vendor.Nov01.Polya`.

* `xiKernel_eq_two_mul_Phi_abs`, `xiKernel_eq_two_mul_Phi`: `Φ(u) = 2 Phi(|u|) = 2 Phi(u)`, `Phi` the record's
  `RH.Thesis.Polya.Phi` (the second by the sealed `polya_even`). `xiKernel_measurable`.
* `xiKernel_abs_le_dexp` (`|Φ(u)| ≤ C e^{9|u|/2 − π e^{2|u|}}` on the line, from the vendored `Phi_bound`),
  `integrable_dexp_abs` (`e^{L|u| − π e^{2|u|}}` is integrable on the line for every `L`),
  `xiKernel_integrable_mul_exp_abs` (`Φ(u) e^{c|u|}` is integrable for every real `c`), `xiKernel_integrable_cexp`
  (`Φ(u) e^{zu}` is integrable for every complex `z`).
* `kernelTransform : KernelTransform`: `∫ Φ(u) e^{zu} du = ξ(½ + z)` for every complex `z`. The integral over the
  line is the sum of the two half-lines; by evenness that is `4 ∫_{u>0} Phi(u) cos(−izu) du`, which is the sealed
  `H_zero` at `−iz`.
* `kernelTransform_eq_zero`: `∫ Φ(u) e^{(ρ − ½)u} du = 0` at every zero `ρ` of `ξ`.

What step 2 does not give: the smoothness of `Φ`, which step 3 needs for the cut `Φ · (cutoff)` to be a window
(`IsWindow` asks `C^∞`). The record has it in another form: `Phi` is the restriction of the analytic
`RH.Hardy.PhiC` (`PhiC_eq_Phi`, `analyticOnNhd_PhiC`); applied in step 3 (`xiKernel_contDiff`). The transform needs
only measurability.

**Step 3, proved** (`KernelCut.lean`; Tom: "Yes, step 3"). Namespace `RH.Connections.NullWindow`, 24 theorems,
2 definitions, no door, exit 0, every theorem within `[propext, Classical.choice, Quot.sound]` (`KernelCut.out`,
24 reports). It imports `LocalisedLimit` and `ZeroSidePolar` by stem, so the folder's files are compiled as modules:
`sh intake/raw/plans_2026-11-17/real_axis_door/test.sh <Module>` builds one into `.lake/intake_build/` (the folder
`scripts/intake_graph.py` uses), in the order `LocalisedLimit`, `ZeroSidePolar`, `KernelCut`; the three have rows in
`scripts/intake_modules.tsv`. It imports also the sealed `Vendor.Whole.Nov08.Cutoff` and the frozen
`Thm_RH_Hardy_analyticOnNhd_PhiC`, `Thm_RH_Hardy_PhiC_eq_Phi`.

* `xiKernel_contDiff`: the kernel is `C^∞` (twice the real part, on the line, of the sealed analytic `RH.Hardy.PhiC`).
* `xiCut X` (definition): `Φ_X(u) = Φ(u) χ(u)`, `χ = RH.LevelThree.cutoff (X + 1) X`, the record's sealed cutoff.
  `xiCut_isWindow` (a window of level `e^{2(X+1)}` for `X ≥ 0`, by the sealed `isWindow_mul_cutoff`), `xiCut_eq`
  (`Φ_X = Φ` on `|u| ≤ X`), `abs_xiCut_le` (`|Φ_X| ≤ |Φ|`), `xiCut_measurable`, `xiCut_tendsto`.
* The transforms of the cuts: `xiKernel_abs_integrable`, `xiKernelMass` (definition: `∫ |Φ(u)| e^{|u|/2} du`),
  `xiKernelMass_nonneg`, `norm_cut_term_le`, `cTransform_xiCut_tendsto` (the transform of the cut tends to that of the
  kernel at every complex `z`; dominated convergence), `norm_cTransform_xiCut_le` (on `|Re z| ≤ ½` it is at most
  `xiKernelMass`, for every `X`).
* At the zeros: `coshPart_eq_re`, `sinhPart_eq_im` (for a window the two parts are the real and imaginary parts of the
  transform at `ρ − ½`; the sealed `mellinWindow_re`, `mellinWindow_im`), `cosTransform_eq_coshPart` (on the line),
  `xiZero_re_abs`, `transform_decay` (for a window, `‖transform at ρ − ½‖ ≤ K/‖ρ‖²` at every zero of `ξ`),
  `cTransform_xiCut_zero_tendsto` (the cut's transform at a zero tends to 0, by step 2), `coshPart_xiCut_tendsto`,
  `sinhPart_xiCut_tendsto`, `abs_coshPart_xiCut_le`, `abs_sinhPart_xiCut_le`.
* `tsum_tendsto_zero_of_dominated`: Mathlib's dominated convergence for sums, over the zeros, with limit 0.
* `weilB_xiCut_tendsto_zero`: for every window `h`, `B_x(Φ_X, h) → 0` as `X → ∞`, `x = e^{2(X+1)}`. Each term of the
  two sums of step 1's formula tends to 0 and is at most `2 · xiKernelMass · K_h · m_ρ/‖ρ‖²`, summable by the frozen
  `xiZeros_summable_divisor_inv_sq`.
* `weilBInf_xiCut_tendsto_zero`: for every window `h` of a level `y > 1`, `B_∞(Φ_X, h) → 0` as `X → ∞` (the previous
  line with `weilBInf_eq_weilB`).

What step 3 did not need: a decay constant for the cut uniform in `X`. The cut's transform is only bounded on the
strip, uniformly in `X`; the decay `1/‖ρ‖²` is taken from the window `h`.

**Step 4 and the nullity, proved** (`KernelLimit.lean`; Tom: "Yes, step 4"). Namespace `RH.Connections.NullWindow`,
16 theorems, no definition, no door, exit 0, every theorem within `[propext, Classical.choice, Quot.sound]`
(`KernelLimit.out`, 16 reports). It imports `KernelCut` by stem (build order in `test.sh`: `LocalisedLimit`,
`ZeroSidePolar`, `KernelCut`, `KernelLimit`; all four have rows in `scripts/intake_modules.tsv`) and the frozen
`Thm_RH_OddPrimeTwo_isWindow_deriv2`, `Thm_RH_Thesis_CC_window_hasCompactSupport`.

* `xiKernel_integrable`; `integral_xiCut_mul_tendsto`: the integral of the cut against a measurable weight of size
  at most `B e^{c|w|}` tends to that of the kernel (dominated convergence).
* The pole moment: `poleMoment_xiCut_tendsto`.
* The archimedean pairing: `cosTransform_xiCut_tendsto`, `abs_cosTransform_xiCut_le` (`|Φ̂_X(τ)| ≤ ∫ |Φ|` for every
  `X`), `cosTransform_eq_re`, `cosTransform_decay4` (for a window, `|ĥ(τ)| (1 + τ⁴) ≤ D`: four integrations by parts,
  through the sealed `isWindow_deriv2`), `window_cos_arch_integrable` (for a window, `ĥ · k` is integrable on
  `(0, ∞)`; with the vendored `RH.ConnectWeil.archKernel_abs_le`, `archKernel_measurable`, `cosTransform_continuous`),
  `arch_xiCut_tendsto`. Record searched for this part: the record's decay `RH.ConnectWeil.cosTransform_decay` is `τ⁻²`
  and its bound for `k` is linear, which makes the product of two windows' transforms with `k` integrable
  (`archWin_all`) but not one window's transform with `k`; hence the `τ⁻⁴` decay here. The sharper bounds for `k` on
  the record (`abs_archKernel_sub_log_le`, logarithmic) were not needed.
* The comb: `crossAutocorr_swap` (`∫ h(w) g(w + t) dw = ∫ g(w) h(w − t) dw`), `window_bounded`,
  `crossAutocorr_xiCut_tendsto`, `abs_crossAutocorr_le` (for `|g| ≤ |Φ|` and a window `h` of level `y` bounded by
  `H`: `|∫ g(w) h(w + s) dw| ≤ H e^{c (log y)/2} e^{−c|s|} ∫ |Φ| e^{c|w|}`, for every `c ≥ 0`), `comb_xiCut_tendsto`
  (each term of the comb is at most `2K/n²` for every `X`; dominated convergence for sums).
* `weilBInf_xiCut_tendsto`: `B_∞(Φ_X, h) → B_∞(Φ, h)` as `X → ∞`, for every window `h`.
* `kernelNull : KernelNull`: `B_∞(Φ, h) = 0` for every window `h` of every level `y > 1`. The two limits of
  `B_∞(Φ_X, h)`, step 3's and step 4's, are equal. No hypothesis; nothing in it depends on where the zeros are.

What `kernelNull` does not give. The doors of §7 ask `NearNull x ε h`: `|B_∞(h, θ)| ≤ ε` for every even unit `L²`
function `θ` in the window of level `x`, with `ε → 0` along the levels. `kernelNull` pairs the kernel with windows
(smooth functions), one at a time. `NearNull` for the cuts needs in addition the nullity against the `L²` functions
of a level (an extension from windows, by continuity of `θ ↦ B_∞(Φ, θ)` in `L²`) and a bound
`|B_∞(Φ − Φ_X, θ)| ≤ ε_X ‖θ‖₂` with `ε_X → 0` (the three parts of the form on the tail). Neither is written. The
overlap input of the doors, the one of RH's strength, is untouched: `kernelNull` is the RH-independent half.

**The near-nullity of the cuts: what is proved, the obstacle, and two ways on** (Tom: "Yes, go on").

Target: `NearNull x ε (xiCut X)` with `ε → 0` along the levels: `|B_∞(Φ_X, θ)| ≤ ε` for every even unit `L²`
function `θ` vanishing outside `[−a, a]`, `a = (log x)/2`, with `X + 1 ≤ a` (the cut has to be a window of the level,
so the tail `Φ − Φ_X` and `θ` overlap on `X ≤ |w| ≤ a`).

Proved (`KernelTail.lean`, 8 theorems, no door, exit 0, standard axioms; imports `KernelLimit` by stem; row in
`scripts/intake_modules.tsv`). The part that does not depend on the way on:

* `abs_sub_xiCut_le`, `sub_xiCut_eq_zero`: `|Φ − Φ_X| ≤ |Φ|`, and `Φ − Φ_X = 0` on `[−X, X]`.
* `xiKernel_tail_le`: `∫ |Φ − Φ_X| e^{c|u|} ≤ e^{−bX} ∫ |Φ| e^{(c+b)|u|}` for every `c` and every `b ≥ 0`.
* `integrable_mul_of_abs_le_xiKernel`, `abs_integral_sub_xiCut_le`: for a measurable weight `|φ(w)| ≤ B e^{c|w|}`,
  `|∫ Φ φ − ∫ Φ_X φ| ≤ B ∫ |Φ − Φ_X| e^{c|u|}`. `abs_poleMoment_sub_xiCut_le`, `abs_cosTransform_sub_xiCut_le`: the
  pole moments differ by at most the tail in the weight `e^{|u|/2}`, the cosine transforms by at most the tail's
  `L¹` norm, at every `τ`.
* `integral_abs_le_of_unit`: a unit `L²` function vanishing outside `[−a, a]` has `∫ |θ| ≤ a + ½`.

By hand, the three parts of `B_∞(Φ_X, θ)` against an `L²` function `θ`:

* The pole moment and the comb need nothing more: both are bounded by the tail's weighted `L¹` norms and `∫ |θ|`,
  which gives `e^{O(a)} e^{−bX}` with `b` free, so they tend to 0 with `X = a − 1`.
* The archimedean pairing is the obstacle. It is `(1/π) ∫ (Φ̂_X − Φ̂)(τ) θ̂(τ) k(τ) dτ` once the nullity is used.
  `θ̂` is only bounded (by `∫ |θ|`) and `k` grows, so `(Φ̂_X − Φ̂) k` has to be integrable on `(0, ∞)` with a small
  integral: the tail's transform has to be small and to decay faster than `1/τ`. Its smallness is proved
  (`abs_cosTransform_sub_xiCut_le`); its decay is not on the record.
* Record searched for the decay. `RH.LevelThree.abs_cosTransform_mul_cutoff_le`: `|(p χ)^(τ)| ≤ (∫|p′| + 2 sup|p|)/|τ|`
  for every cutoff, a decay `1/τ`, not enough against `k`. `RH.Hardy.norm_fourier_PhiC_le`: the kernel's own
  transform decays exponentially (so `Φ̂ k` is integrable). `RH.Hardy.PhiC_decay`: on `|Im w| ≤ y₁ < π/4`,
  `‖Φ(w)‖ ≤ K e^{−|Re w|}`; with `analyticOnNhd_PhiC` it gives bounds for the derivatives of the kernel on the line
  by Cauchy estimates, which are not on the record as statements. `RH.Hammer.JensenClosed.RH.Jensen.hasDerivAt_Phi`
  and `integrableOn_pow_mul_deriv_Phi` cover the first derivative on `u > 0` only.
* The nullity itself is against windows (`kernelNull`); against an `L²` function it needs an extension.

Two ways on, neither started:

* **A, the plain cuts.** Prove `NearNull` for `xiCut X` as stated. It needs: the derivatives of the kernel up to
  order three bounded by `C e^{−|u|}` on the line (Cauchy estimates from the two sealed statements); the derivatives
  of the cutoff up to order three bounded uniformly in `X`; from these `|Φ̂_X(τ)| ≤ D/τ³` with `D` independent of `X`,
  so that `|Φ̂_X − Φ̂|` is at most the smaller of the tail and a fixed integrable function; and the nullity extended
  to `L²` functions by density of windows. The door's remaining hypothesis is then the overlap of the ground states
  with the cut kernel itself.
* **B, mollified cuts.** Take the nearly null windows to be `ρ ⋆ Φ_X` for one fixed even window `ρ`. The form moves
  the mollifier across, `B_∞(ρ ⋆ Φ_X, θ) = B_∞(Φ_X, ρ ⋆ θ)` (three identities: the pole moment and the cosine
  transform of a convolution, and the cross-correlations), and `ρ ⋆ θ` is a window, so `kernelNull` applies to it as
  it is and the archimedean pairing is bounded by the tail times `∫ |ρ̂ k|`, finite by `window_cos_arch_integrable`.
  No derivative of the kernel and no extension of the nullity is needed. The door's remaining hypothesis is then the
  overlap of the ground states with the mollified cut `ρ ⋆ Φ_X`.

B is built (Tom: "Yes, build it"; the last block of this section). A is not.

**Quick tests on the two ways** (Tom: "we have mcp and lfmdb fyi", "we have the lfmdb mcp"). Scratch, no proposal, no
receipt; numbers as measured, not to be cited before a registered run.

*Mathlib, searched through the Lean MCP* (`lean_leansearch`, checked at the pin): `MeasureTheory.integral_convolution`
(the integral of a convolution is the product of the integrals), `MeasureTheory.convolution_assoc`,
`HasCompactSupport.contDiff_convolution_left`, `Real.fourier_mul_convolution_eq` (both functions continuous, so not
for an `L²` function); for way A, `Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le` (Cauchy estimates),
`Real.fourier_iteratedDeriv`, `MeasureTheory.MemLp.exist_eLpNorm_sub_le` (smooth compactly supported functions approximate in
`L^p`). So neither way lacks a Mathlib lemma; they differ in length.

*Way B's identities, in Lean* (`scratch/MolQuick.lean`, first run through `lean_run_code`, then `lake env lean`, exit 0,
standard axioms): with `mol ρ f` the convolution, `poleMoment_mol` (`M₀(ρ ⋆ f) = M₀(ρ) M₀(f)` when the two weighted
functions are integrable) and `mol_adjoint` (`∫ (ρ ⋆ g) F = ∫ g (ρ ⋆ F)` for `ρ` even, continuous with compact
support, `g` continuous with compact support and `F` only locally integrable; one use of `convolution_assoc`). The
second gives the cross-correlation identity of way B; the first compiled on the first run, the second on the third.
Not written: the cosine transform of `ρ ⋆ f`, the windows `ρ ⋆ θ`, the tail bound, the door.

*The overlap to level 10, for `ζ`* (`scratch/overlap_zero_model.py`, data `overlap_zero_model.jsonl`; 9 levels, 5 s
each). It uses the level matrices that `plans_2026-11-17/zero_model` built on its LMFDB test (its `scratch/mats80`, not
in git: prime side, basis `P_{2i}(u/a)`, `J = 80`, 60 digits), with the pole term added (`F + 2ccᵀ`, the door's form).
`cos` is the overlap of the ground state with the kernel of `ξ` cut to the window: plain, cut of `KernelCut.lean`'s
shape, `1` on `|w| ≤ a/2` (or `3a/4`), `0` from `a` on; mollified, the plain cut ending at `7a/8` convolved with a
bump of radius `a/8`.

| level | bottom of the form | next eigenvalue | cos, plain (a/2) | cos, plain (3a/4) | cos, mollified | mass in `P_{2i}`, i ≥ 20 |
|---|---|---|---|---|---|---|
| 2 | 1.33e-3 | 0.661 | 0.995888 | 0.993405 | 0.991364 | 8.9e-9 |
| 3 | 5.54e-8 | 1.46e-3 | 0.995487 | 0.993569 | 0.996418 | 1.5e-10 |
| 4 | 7.55e-13 | 1.54e-7 | 0.996832 | 0.996522 | 0.996617 | 1.9e-14 |
| 5 | 9.25e-18 | 4.89e-12 | 0.997991 | 0.997944 | 0.997347 | below 1e-15 |
| 6 | 7.28e-23 | 1.28e-16 | 0.998652 | 0.998644 | 0.997877 | below 1e-15 |
| 7 | 6.71e-28 | 1.65e-21 | 0.999043 | 0.999042 | 0.998215 | below 1e-15 |
| 8 | 4.14e-33 | 2.14e-26 | 0.999282 | 0.999282 | 0.998418 | below 1e-15 |
| 9 | 2.68e-38 | 2.00e-31 | 0.999444 | 0.999444 | 0.998550 | below 1e-15 |
| 10 | 1.62e-43 | 2.21e-36 | 0.999557 | 0.999557 | 0.998634 | below 1e-15 |

As measured: the overlap does not fall between levels 2 and 10; from level 3 it rises at every level, to 0.99956
(plain) and 0.99863 (mollified) at level 10. Mollifying costs about 0.001 at this bump radius. The bottom falls by
about five decimal places per level, and the next eigenvalue is five places above it at every level. The ground state
has less than `10⁻⁸` of its mass in the modes `P_{2i}`, `i ≥ 20`, at level 2 and less than the float noise from level
5: inside its window it is a smooth function, and what makes it rough as a function on the line is only its edge.
Not checked: `J` other than 80; the cut of `KernelCut.lean` itself (its ramp has width 1 and does not fit a window
with `a ≤ 1.16`); levels above 10; any function other than `ζ`. The earlier measurement of this overlap for `ζ`
(`2026-11-17_kernel_null_overlap`, at least 0.988) stopped at level 4.

**Way B, built: the mollified cuts are nearly null, and the door** (Tom: "Yes, build it"). Two files, both
`RH.Connections.NullWindow`, exit 0, every theorem within `[propext, Classical.choice, Quot.sound]`; build order in
`test.sh`: …, `KernelTail`, `Mollify`, `MollifiedCut`; rows in `scripts/intake_modules.tsv`.

`Mollify.lean` (16 theorems, 1 definition, no door; `Mollify.out`, 16 reports; imports `KernelTail` by stem). The
generic lemmas were first run through the Lean MCP's `lean_run_code`.

* `mol ρ f` (definition: Mathlib's convolution `∫ ρ(v) f(w − v) dv`), `mol_apply`, `mol_apply_swap`, `mol_apply_even`.
* `poleMoment_mol`: `M₀(ρ ⋆ f) = M₀(ρ) M₀(f)` (Mathlib's `integral_convolution` on the two weighted functions).
* `mol_adjoint`: `∫ (ρ ⋆ g) F = ∫ g (ρ ⋆ F)` for `ρ` even, continuous with compact support, `g` continuous with
  compact support, `F` only locally integrable (one use of Mathlib's `convolution_assoc`).
* `cosTransform_mol`: the cosine transform of `ρ ⋆ f` is the product of the two, for `ρ` even and `f` integrable.
* `crossAutocorr_mol_left`, `crossAutocorr_mol_right`: the cross-correlations of `ρ ⋆ g` with `F` are those of `g`
  with `ρ ⋆ F`.
* `mol_eq_zero_of_support`, `mol_even`, `mol_contDiff`, `abs_mol_le` (`|ρ ⋆ f| ≤ sup|ρ| ∫|f|`), `isWindow_mol`: for
  a window `ρ` of level `yρ` and `f` even, locally integrable, vanishing outside the window of level `x`, `ρ ⋆ f` is
  a window of level `yρ x`.
* `integrable_of_memLp_support`, `integrable_mul_exp_neg_half`: an `L²` function vanishing outside `[−a, a]` is
  integrable, also against `e^{−u/2}`.
* `weilBInf_mol`: `B_∞(ρ ⋆ g, θ) = B_∞(g, ρ ⋆ θ)` for windows `ρ`, `g` and an integrable `θ` vanishing outside a
  bounded interval.

`MollifiedCut.lean` (13 theorems, 2 definitions, one door; `MollifiedCut.out`, 13 reports; imports `Mollify`).

* `xiTail X` (definition: `Φ − Φ_X`), `combTerm g h n` (definition: the term of index `n` of the comb),
  `weight_integrable_of_abs_le`, `abs_crossAutocorr_le_gen` (the cross-correlation of any `g` with a window decays
  exponentially in the shift, in the weighted `L¹` norm of `g`), `abs_combTerm_le` (each term of the comb is at most
  `2 H y^{3/2} ∫|g| e^{3|w|} / n²`), `combTerm_summable`, `crossAutocorr_sub_xiCut`, `combTerm_sub_xiCut`,
  `abs_cosTransform_le_integral`, `abs_poleMoment_le_of_support`.
* `abs_weilBInf_xiCut_le`: for a window `h` of a level `y > 1` bounded by `H` and `X ≥ 0`,
  `|B_∞(Φ_X, h)| ≤ 2 |M₀(h)| ∫|T| e^{|u|/2} + (1/π) ∫|T| ∫₀^∞ |ĥ k| + 2 H y^{3/2} ∫|T| e^{3|u|} Σ 1/n²`, `T = Φ − Φ_X`.
  It is `kernelNull` with a rate: `B_∞(Φ_X, h) = B_∞(Φ_X, h) − B_∞(Φ, h)`, and each of the three parts of the
  difference is bounded by the tail.
* `nearNull_mol_xiCut`: for an even window `ρ` of level `yρ ≥ 1` there is `C ≥ 0` such that, for every level `x > 1`
  and every `X ≥ 0`, `NearNull x (C ((log x)/2 + ½) e^{3 (log x)/2 − 4X}) (ρ ⋆ Φ_X)`. The pairing with a unit `L²`
  function `θ` of the level is `B_∞(Φ_X, ρ ⋆ θ)` by `weilBInf_mol`, `ρ ⋆ θ` is a window bounded by `sup|ρ| ∫|θ|`
  whose pole moment and `∫ |(ρ ⋆ θ)^ k|` are bounded by `∫|θ| ≤ (log x)/2 + ½`, and the tail is at most `e^{−4X}`
  times weighted norms of the kernel.
* **Door** `riemannHypothesis_of_kernel_overlap`: for an even window `ρ` of level `yρ ≥ 1`, ground states `θ_k` at
  levels `x_k → ∞` (all at least `yρ e²`) with `|∫ θ_k (ρ ⋆ Φ_X)| ≥ δ > 0`, `X = (log x_k)/2 − 1 − (log yρ)/2`, give
  Mathlib's `RiemannHypothesis`. With that `X` the mollified cut is a window of the level `x_k` itself and its
  defect is `C ((log x_k)/2 + ½) e^{4 + 2 log yρ} e^{−(log x_k)/2}`, which tends to 0. On the sealed and intake chain:
  `riemannHypothesis_of_nearNull_overlap` (`LocalisedLimit.lean`), `kernelNull` (`KernelLimit.lean`), the cuts
  (`KernelCut.lean`), the polarised explicit formula (`ZeroSidePolar.lean`), and the sealed `H_zero`, `EFBridge`,
  `allLevels_iff_rh`.

What the door asks and what it does not. Its inputs are the ground states (their existence, with the weak
eigen-equation, at levels tending to infinity) and the one bound `|∫ θ_k (ρ ⋆ Φ_X)| ≥ δ`. Nothing else: no near-null
hypothesis, no localisation, no convergence. The bound is of RH's strength (by hand it holds under RH and fails
after the critical level of a function with off-line zeros, where the bottom is an edge state; the receipt
`2026-11-17_edge_state_control` and the quick test above are about the plain cut). It is not proved.
The same door for the plain cuts is built as a corollary (next block). Way A itself, the near-nullity of the
plain cuts, is not.

**The door for the straight cuts, as a corollary** (Tom: "what does straight cuts get us", "Yes, write it").
`CutOverlap.lean`: `RH.Connections.NullWindow`, 14 theorems, no definition, one door, exit 0, every theorem within
`[propext, Classical.choice, Quot.sound]` (`CutOverlap.out`, 14 reports); imports `MollifiedCut` by stem (last in
`test.sh`'s build order; row in `scripts/intake_modules.tsv`).

* `xiKernel_abs_le_exp3`: `|Φ(u)| ≤ C₀ e^{−3|u|}`. `integrable_exp_neg_mul_abs`, `abs_xiTail_le_exp` (the tail beyond
  `X` is at most `C₀ e^{−3X}` everywhere), `xiTail_integrable`, `xiCut_integrable`.
* `isWindow_normed`: a normalised bump (Mathlib's `ContDiffBump.normed`) centred at 0 is an even window, of level
  `e^{2 rOut}`. `mol_integrand_integrable`, `abs_mol_normed_le`, `abs_mol_sub_le` (`ρ ⋆ Φ` and `ρ ⋆ Φ − Φ` decay like
  the kernel for a bump of radius at most 1), `mol_normed_continuous`, `sq_mol_sub_integrable`.
* `exists_bump_close`: for every `η > 0` there is a normalised bump `ρ` of radius at most 1 with
  `∫ (ρ ⋆ Φ − Φ)² ≤ η`. Dominated convergence along bumps of radius `1/(n+1)`: pointwise convergence is Mathlib's
  `ContDiffBump.convolution_tendsto_right_of_continuous`, the dominating function is `B² e^{−6|w|}`. No derivative
  of the kernel is used.
* `abs_overlap_sub_le`: for a unit `L²` function `θ` vanishing outside `[−a, a]`, a bump `ρ` bounded by `R` with
  `∫ (ρ ⋆ Φ − Φ)² ≤ η²`, `X ≥ 0` and any `X'`:
  `|∫ θ (ρ ⋆ Φ_X') − ∫ θ Φ_X| ≤ η + (a + ½)(R ∫|Φ − Φ_X'| + C₀ e^{−3X})`. The middle term is
  `|∫ θ (ρ ⋆ Φ − Φ)| ≤ η`, from `2|θ||G| ≤ η θ² + G²/η`.
* **Door** `riemannHypothesis_of_cut_overlap`: ground states `θ_k` at levels `x_k → ∞` with
  `|∫ θ_k Φ_X| ≥ δ > 0`, `X = (log x_k)/2 − 1` (the straight cut ending at the edge of the level's window), give
  Mathlib's `RiemannHypothesis`. Proof: one bump with `∫ (ρ ⋆ Φ − Φ)² ≤ (δ/4)²`; from some level on the tails
  contribute at most `δ/4`, so `|∫ θ_k (ρ ⋆ Φ_X')| ≥ δ/2`, and `riemannHypothesis_of_kernel_overlap` applies to the
  levels from there on. No condition on the first levels.

This is the door for the quantity the ladders measure (`2026-11-17_kernel_null_overlap`, and the quick test above),
up to the shape of the cut: the Lean cut is `RH.LevelThree.cutoff (X + 1) X`, a ramp of width 1 ending at the
window's edge, which needs `(log x)/2 ≥ 1`; the measured cuts ramp over the outer quarter or half of the window.
Its inputs are the ground states and the one bound; the bound is of RH's strength and is not proved.

**Sealed** (Tom: "Yes, seal it"). One pass for the route:
`/usr/bin/python3 scripts/seal_whole.py seal LocalisedLimit ZeroSidePolar KernelCut KernelLimit KernelTail Mollify
MollifiedCut CutOverlap`. The eight files are the modules `Vendor/Whole/Nov17/<Stem>.lean`, unchanged but for their
import lines; none was taken out. `RealAxisDoor.lean` is another route and stays in intake.

* Before the seal: docstrings reviewed against the Lean (status words and step labels taken out of twelve; no
  statement changed), no declared name already in the build, no word the forbidden scan reads.
* `lake build Vendor`: passes. `scripts/whole_axioms.lean`: 138 whole-file modules, 2867 theorems, 0 outside
  `[propext, Classical.choice, Quot.sound]`. `lake build`: completed (17571 jobs). `forbidden-scan`: clean.
  `lock-check`: ok. `receipts-index`: no change.
* `lake build FinalCheck`: fails, as it does until the root closes;
  `'RH.riemann_hypothesis' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]`.
* Not regenerated: `dag/ROUTES.md`, `dag/graph.jsonl`, the viewer (on request, once).

Doors now in the build, and what each still needs:

* `riemannHypothesis_of_cut_overlap`, `riemannHypothesis_of_kernel_overlap`: ground states at levels tending to
  infinity (existence, with the weak eigen-equation) whose overlap with the cut kernel of `ξ` (straight, or
  mollified) stays above one `δ > 0`.
* `riemannHypothesis_of_overlap`, `_of_nearNull_overlap` and their rate versions: the same ground states and
  windows that are nearly null against them with an overlap above the defect; for the mollified cuts the
  near-nullity is `nearNull_mol_xiCut`.
* `riemannHypothesis_of_lowerAt_tendsto`: lower bounds of the form tending to 0 at levels tending to infinity
  (exactly RH, `riemannHypothesis_iff_lowerAt_tendsto`).
* `riemannHypothesis_of_localised_limit`, `riemannHypothesis_of_localised_ground_states`: `WholeLineUniqueness`
  (and `LocalisedCompactness`), which are definitions here and are not proved, and the localised ground states.

## 9. The dilation operator on the kernel: a quick test (Tom: "like we've tied the dilation and all this stuff together does it not sit toether in lean")

Scratch, not a result of the record: `scratch/HeckeKernelQuick.lean` (+ `.out`), compiled with `lake env lean` against
the built modules; four theorems, each within `[propext, Classical.choice, Quot.sound]`. Nothing sealed, no door.

Record searched first (by the idea: dilation / Hecke operator on windows / prime translation; photon / pole /
Eisenstein line; ghost / negative direction): `Definitions/Def_RH_NaturalHodge.lean` (`heckeW`), the frozen
`isWindow_heckeW`, `poleMoment_heckeW`, `cosTransform_heckeW`, `cosTransform_heckeW_eisenstein`;
`Vendor/Whole/Nov03/FillM3M7.lean` (`weilBilin_heckeW_symm`, `weilForm_heckeW_le_of_RH`, `RamanujanBound`);
`hodge_count/` (`farGhost`, `riemannHypothesis_iff_noNegPlane`); `hecke_reality/`; `lock_doubling/` §2d;
`leech_lock/` (first 75 lines); the commit notes of `soft_lower/` and `modular_bootstrap/TemperatureLink.lean`.
Not read: the new files of `ym_gap_newer/`, the rest of `leech_lock/`, `soft_lower/SoftLower.lean` beyond its
statements, `dag/ROUTES.md`.

What Lean now says, composing sealed statements only:

* `weilBInf_heckeW_symm`: on windows the whole-line form is symmetric under `heckeW p`
  (`weilBInf_eq_weilB`, `weilB_eq_weilBilin`, the sealed `weilBilin_heckeW_symm`).
* `weilBInf_heckeW_xiCut_tendsto_zero`: the Hecke image of the cut kernel is null in the limit against every
  window (the symmetry, then `weilBInf_xiCut_tendsto_zero` on the window `heckeW p h`).
* `kernel_hecke_eigen`: in the pole-free form `weilBInf − 2 M₀ M₀`, the Hecke image of the cut kernel and `p + 1`
  times the cut kernel pair equally with every window, in the limit. The eigenvalue is the pole's
  (`poleMoment_heckeW`). The finite side's sealed statement of the same shape is `RH.BrandtTower.ip_mulVec_photon`:
  `ip v (T n *ᵥ photon) = σ(n) · ip v photon`.
* `heckeW_kernelTransform`: `∫ (heckeW p Φ)(u) e^{zu} du = (p^s + p^(1−s)) ξ(s)`, `s = ½ + z`: the multiplier is
  the Hecke value whose reality at the zeros is `hecke_reality`'s statement of RH (on the sealed `tree_real_iff`).

Read together with `hodge_count` (the kernel is the negative direction of the pole-free form): on the window side
the one negative direction is the kernel of `ξ` and the dilation acts on it by `p + 1`; on the finite side
(sealed) the one negative direction is the photon and the Hecke operator acts on it by `σ(n)`. The bound on the
rest is sealed there (`RH.BrandtTower.pairing_bound_prime`); on windows it is `RamanujanBound`, which the record has
only from RH (`ramanujanBound_of_rh`). No Lean statement
carries the count "at most one negative direction" from the finite side to the window form; that is the record's
named missing link (STATE, "Tower limit" and "Hodge index, the count"), and this test does not supply it.
