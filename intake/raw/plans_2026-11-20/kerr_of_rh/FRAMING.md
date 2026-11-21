# Framing the Kerr package from the viewer and the notebooks

Read 2026-11-20 for the Kerr package (`KerrOfRH.lean`: `KerrPicture`, the statements equivalent to RH;
`KerrMechanism.lean`: the identities that hold with no hypothesis; the write-up `paper/path_2026-11-20.md`, not yet in
the tree when this was written). Nothing in `dag/viewer/` or in the notebooks was changed.

What was read. The fifteen viewer pages named in the request, as their visible text and their embedded scripts (tags
stripped by a scratch script; the generators under `scripts/` read for data and for the text the scripts write at run
time: the cusp page's "Dictionary", the results page's "The dictionary" and Kerr facts). The notebooks
`turok_send/one_object.ipynb` (every cell and output) and the headings and opening cells of its two superseded versions;
`thesis_rh/sage/rh_3d_interactive.ipynb` (every cell; it has no stored outputs). Under
`thesis_other/notes/Turok Correspondance/notebooks/` (196 scripts, about 60 Markdown files, 401 outputs in `_out/`): the
header of every script; in full, the files that name Kerr, the horizon or the Wick angle (`24`, `58`, `89`, `114`,
`115`, `116`, `118`, `119`, `158`, `181`, with their `_out/`). Not read: the bodies of the other scripts and the other
Markdown files of that folder; `09`, `gravity_sheet_rerun_2026-09-08.md`, `personal_full_letter_comparison.md`,
`section8_restoration_review.md` mention Kerr and were read only where they do. Context: `KerrOfRH.lean`, `NOTES.md`,
`KerrMechanism.lean` (its fields, as of 20:10), `dag/STATE.md` rows "Kerr / scattering", `plans_2026-11-16/hawking_page/`,
`plans_2026-11-16/thesis_holonomy/NOTES.md` (opening), `plans_2026-11-19/NOTES.md` (opening).

Statuses below are from `dag/routes.jsonl` (sealed) and `dag/intake_graph.jsonl` (intake) as they are today, looked up
by name; the `Vendor/Whole/Nov19/` files (`BoundGivesHeat`, `HeatStep`, `CoinDoor`) are sealed whole but not yet in
`routes.jsonl`. A badge printed on a page is the status when the page was generated and is in places out of date (noted).

---------------------------------------------------------------------------------------------------------------------

## 1. The owner's framing, in the order the pages tell it

**The Kerr object is the archimedean factor.** "The repository's Kerr object is Γ(¼ + it/2), the archimedean factor of
ζ on the critical line" (kerr.html, "The Kerr factor turns backward, then forward"). "Its size is the throat
|Γ(¼ + it/2)|² and its phase is the Riemann–Siegel θ(t)" (same). The spiral turns "backward (retrograde): k < 0, θ falls"
then "forward (prograde): k > 0, θ rises" (same, legend). "The phase velocity θ′ is half the archimedean kernel k, the
same k that weighs ĝ² in the Weil form; it is negative below t ≈ 6.29" (kerr.html, "The phase counts the zeros").
Multiplying ζ(½ + it) by the Kerr phase e^{iθ(t)} "every point of the curve lands on the real axis: the result is Hardy's
real function Z(t)" (kerr.html, "Turning the Kerr factor into ζ"). "The phase divided by π, plus one, is the smooth count
of the zeros" (kerr.html, "The phase counts the zeros"). The integers are arrows turned by the Kerr phase; "Arrow n turns
at the rate θ′(t) − log n … the arrows of n > √(t/2π) turn backward, the ones below turn forward" (kerr.html, "The
integers as arrows, the Kerr phase as the turn").

**The throat and the dimension.** "The Kerr factor of dimension D is Γ(D/4 + it/2) … the Γ-factor a rung-D spectrum
carries on its corner line Re w = D/4. Its throat is |Γ(D/4 + it/2)|², the spectrum of the D-dimensional throat
sech(x)^{D/2}" (kerr.html, "The Kerr factor and its throat across dimensions, and the flip"). "The flip t ↦ −t … reverses
the spiral's handedness and leaves the throat exactly where it is" (same). "The throat is an overlap … the dilation by a
and the dilation by b overlap by sech(a − b)^{D/2}"; "At D = 2 it is exactly the catenoid r = cosh x" (kerr.html, "The
throat in 3D").

**The rungs are Kerr holes.** "Each rung D is read as a Kerr black hole with mass M = D/4 and spin a = √(D − 1)/2. Its
inner horizon sits at r₋ = ½, ζ's critical line, for every D. Its outer horizon sits at r₊ = (D − 1)/2, ζ's copy"
(geometry.html, "The rungs as Kerr black holes, in 3D"). "The flip r ↦ 2M − r that swaps the horizons is the functional
equation's mirror, and the radius M = D/4 between them is the corner where the ergosurfaces meet and the cusp forms live"
(same). "As D falls to 2 the outer horizon comes back down onto the inner one: the extremal hole, where everything
collapses onto ζ's line" (same). The rung D is one number with many faces: "the dimension of a lattice (Z², Z⁴, E8, E8²,
Leech), twice the weight of a modular form (k = D/2), the length of a code (2, 4, 8, 16, 24, 32), the fold of a Kerr hole
(r₊/r₋ = D − 1) and the reflection w ↦ D/2 − w" (levels.html, "One motion: the rung D from 2 to 36"). The owner's
hypothesis, as the page records it: "Your hypothesis is that the motion is smooth and that it produces the Wick rotation
and the swaps" (same).

**The dimensions collapse.** "Dimensions 8 and 4 collapse onto ζ's own line" (geometry.html, "The dimensions collapse:
Z², Z⁴, E8"). In the fan, ζ's zeros walk on "Re w = ½, the photon line, and the spin axis Re w = (D − 1)/2, ζ's copy";
"The two are mirror images in the middle line Re w = D/4, where the zeros of cusp forms sit"; an off-line zero's copies
"cross the middle line at D = 4β, inside the band 2 < D ≤ 4, and RH says no such crossing happens" (geometry.html, "The
dimension fan").

**Where the orbits touch.** "At real angles the ergospheres never meet. Continue the polar angle past the pole into
imaginary values and they do: at the angle iy with y = ½ log(r₊/r₋) both surfaces are at r = M, the one radius the flip
leaves alone" (geometry.html, "Where the two ergospheres touch"). That continuation is the Wick rotation: "Continue θ past
the pole to imaginary angle iy, the Wick rotation of the polar angle" (levels.html, "Kerr: the Wick angle and the swap").
"For the fold rung D the angle is ½ log(D − 1), the half-width of a window of level D − 1" (geometry.html, same section).
The loop and torus drawn there "are a picture of three intake statements: no Lean statement says torus" (same). As a step:
"a window of level n is supported inside the touch angle of rung n + 1, and the integer n enters the prime sum at the
frequency log n = 2τ_{n+1} … So the step from level n to n + 1 is a dilation by the ratio of two touch angles,
log(n + 1)/log n, and RH is the statement that what is left after the stretch is never negative" (geometry.html, "The
touch angle: where the primes enter, and E8's shells").

**Each prime is a Kerr hole on its rung.** "Each Euler term is the Poisson kernel of a Kerr hole at the Kerr angle
θ = τ log p: rung 3 for the prime 2, rung 4, the photon rung, for the prime 3" (geometry.html, "The step from level 3 to
4: two Kerr holes and their Wilson loops"). "Reverse the hole's spin, r ↦ −r, and the kernel moves half a period"
(geometry.html, "Prograde and retrograde: the twist of an Euler term"). The prime's Satake pair is flipped by the horizon
swap: "the photon part of a weight-D/2 theta function gives each prime p a pair of Satake numbers p^{±(D/2 − 1)/2}, one
inside the unit circle and one outside, and the flip swaps them, α ↦ 1/α. Their log-ratio is D/2 − 1, the horizon gap
r₊ − r₋. A cusp form's pair lies on the unit circle itself … those primes sit on the corner" (flow.html, "The Kerr flip
acting on the rung, on ζ and on the primes"). "Each prime p is a closed orbit of length log p" (flow.html, "The Kerr
involution on the prime orbits"); "Think of ζ as an instrument. Its zeros are its notes … Its primes are its closed
orbits" (step.html, "Riemann's side, and where the mechanism acts").

**A zero is a mode; an off-line zero is a pair.** "A zero ρ is a mode ω = −i(ρ − ½); ω is real exactly when Re ρ = ½";
"The photon is ω = −i/2"; "Rung D spins at Ω_H = 2/(D√(D − 1)); anti-aligned modes are never superradiant"; "RH holds
exactly when no zero in the strip is anti-aligned" (results.html, "The strip as a Kerr rung", its facts). "Aligned and
anti-aligned | ρ and 1 − ρ̄, both present for an off-line zero" (results.html, "The dictionary"). "A zero off the line
would be a pair. On the line the walk is its own mirror" (geometry.html, "The walk that comes home"). "A zero off the
line, ρ = ½ + δ + iγ, comes with 1 − ρ, ρ̄ and 1 − ρ̄ … a real part of a square, which can be negative" (zeros.html, "Off
the line, a square stops being a square").

**Photon and cusp.** "At every level one eigenvalue is p + 1 = 3, the photon, outside the band. Every other eigenvalue,
the cusp, lies in |λ| ≤ 2√2 … Being inside the band is the graph's Riemann hypothesis; the same inside/outside split is
what the proof's window side has to show" (cusp.html, "One photon outside, every cusp eigenvalue inside", text written by
`scripts/cuspview.py`). Through the mode map "λ = 2√2 cos(ω log 2) makes each eigenvalue a Kerr mode ω … The photon
λ = 3 is ρ = 1 with ω = −i/2, the one mode off the circle"; "rung D = q + 1 is the Kerr fold r₊/r₋ = q" (levels.html,
"The primes through the Brandt towers: curves, Kerr modes, codes and ζ").

**The rungs as phases (the step's open band).** "The sealed file HawkingPage reads the fold rungs as temperatures of free
N = 4 Yang–Mills theory on S³ … the photon rung D = 4 is the Hagedorn point and no other rung is … RH is the statement that
every confined rung is definite. The open input is the rungs 2 < D < 4" (geometry.html, "The rungs as phases: confined
below the photon rung").

**Where the codes and E₈ enter.** E₈'s theta series is a rung: "the sealed identity Z_E8(w) = 240·2^{−w}ζ(w)ζ(w − 3)"
(geometry.html, "The shells"); "Every prime is a photon for E8" (same page, heading). "E8 carries the golden field … The
Galois swap √5 ↦ −√5 exchanges 1/φ and −φ, so it exchanges the sheets" (geometry.html, "E8's golden sheets and the Galois
swap"). "The record has a code at every even-unimodular level": Hamming at D = 8, Golay at 24, RM(2,5) at 32, and "At
D = 24 the swap of sheets is the whole difference: sheet A gives the Niemeier lattice A₁²⁴ with 48 roots, sheet B gives
Leech with none" (levels.html, "The codes along the ladder, and the jitterbug"). In the unfolding, "In E₈ it is Σ^D …
the record's swap by sevens"; "Σ² is a quarter turn (eigenvalues ±i) that keeps the sheets"; the jitterbug "is at its
icosahedron at even D and at its great icosahedron at odd D, which is the same swap σ: √5 ↦ −√5" (unfold.html, "One
picture"). Codes rate ladder "[7, 4, 3], [8, 4, 4] (E₈), [24, 12, 8] (Leech)" (codes.html, "3 · The next rung").

**The levels and the step.** "RH is turned into one inequality per level x > 1: the Weil form W_x(g) is ≥ 0 on every
photon-free window of level x" (math.html, "Where the proof stands"). "The rung D and the window level are tied by the
Kerr fold, r₊/r₋ = D − 1: the touch angle ½ log(D − 1) is the half-width of a window of level x = D − 1" (levels.html,
"The proof at this level"). "Between n and n + 1 the orbits are the same … only the window lengthens … The open statement
is that step from 3 on" (step.html, "Riemann's side, and where the mechanism acts").

**The physical picture behind it (the notebooks).** "I think spacetime is a packing of very small extremal Myers-Perry
black holes with three equal spins, in eight dimensions. The extremality ratio `r_+/a = 1/sqrt(d - 3)` is golden only at
`d = 8`" (one_object.ipynb, cell 0, "One object, for Neil"). "inside the ergosphere the angular-momentum algebra is a
quaternion order - which is what "supersingular" means" (same). "The energy form on the cell is indefinite: eight
positive directions and seven negative. Inside a spinning black hole's ergosphere the Killing energy goes negative, and I
read the seven as exactly that" (one_object.ipynb, "6. Your Krein space, your ghost parity: the ergosphere"). "I read the
projection direction as time and the conjugation as the Wick rotation" (one_object.ipynb, "13. The cell, and the fold
that makes time"). The notebook separates "Theorems and finite computations" from "Readings, and held as readings"
(one_object.ipynb, "Tiers, once"). The orbit runs ask whether "the three frequencies is just M, Q , J into graviational
waves" (orbits.html, kerr_orbital_235's question). On 2026-11-19 the Kerr phase is "the codebook: one bit owed per turn of
π" and the coin "the decoded bit stream: one sign change per zero on the line" (`plans_2026-11-19/NOTES.md`, "The
reading").

---------------------------------------------------------------------------------------------------------------------

## 2. Page by page and notebook by notebook

Viewer pages: every number computed in the browser is float64, "pictures of the definitions, not receipts and not
statuses" (each page's footer). "Data source" says where the page's non-computed content comes from.

| file | what it shows (what can be moved) | key formulas or claims as written | generated by | data source |
|---|---|---|---|---|
| `kerr.html` "The Kerr factor" | the spiral √throat·e^{iθ(t)} (T slider); ζ turned into Z (u from 0 to 1); Z against θ/π; the integers as arrows head to tail (t, play, next zero, colour by primes/spin); θ′ = k/2; principal vs continuous θ; θ(T)/π + 1 against zeros; Γ(D/4 + it/2) across D (D slider, flip t ↦ −t); throat in t and in x; the throat in 3D (D, rings a, b, flip x ↦ −x); fcc shells round the rung-3 hole (shells, flip r ↦ 2M − r); "All or nothing: the cell {2, 3, 5}" table | "the Kerr object is Γ(¼ + it/2)"; θ′ = k/2 with k(τ) = Re ψ(¼ + iτ/2) − log π; N(T) = θ(T)/π + 1 + S(T); throat sech(x)^{D/2}; backward stretch gone "past D ≈ 14.5"; fcc hole M = ¾, a = √2/2, r₋ = ½, r₊ = 1, ω(r) = 2Ma/(r³ + a²r + 2Ma²), Ω_H = 2/(3√2), marked "An illustration, not a theorem" | `scripts/kerrview.py` | 23 Lean names' statuses from `dag/routes.jsonl`; the table from receipt `2026-10-31_kerr_235` (`data/kerr_235.json`, verdict NEG) |
| `orbits.html` "Orbits and log 2, log 3, log 5" | five receipts: circular Kerr orbits on the ladder a/M = 2√(D−1)/D; elliptical and tilted orbits (tilt, eccentricity, run the orbit); Myers–Perry by dimension; one slot per prime | "each prime's term in the Weil form is 2 cos(τ log p), so these are the frequencies of the first three prime terms"; verdicts NEG, MIXED, INCONCLUSIVE, MIXED, MIXED; least 4D mismatch 4.5% at D = 2, exact at a = 1.040 M (no horizon); 6D equal-spin extremal cell 0.59% (chance 3.5%); slot rule: random sets fit "at least 26% and 40%"; every write-up ends "Nothing about RH" | `scripts/orbitsview.py` | `compute/INDEX.md` rows; `data/results.json`, `data/posthoc.json`, `RESULTS.md` of `compute/receipts/2026-11-15_*` |
| `codes.html` "Codes: Hamming, Fano, Golay" | ym_gap's code drawings: the [8, 4, 4] rows of Moxness's appendix B, the thesis's [7, 4, 3] Fano plane, a decoder, 128 half-integer roots as cosets, 168 relabellings; 30 Fano planes and 480 octonions; the Golay code from the squares mod 11 and mod 23 (select a row or plane) | ladder "[7, 4, 3], [8, 4, 4] (E₈), [24, 12, 8] (Leech)"; 168 = \|GL(3, 2)\|; rh-lean's own `RH.TwoSheets.qr7_enumerator`, `golay_enumerator`, `golay_theta_eq_leech`, `RH.Connect.Octavians.fano_aut_card`, `RH.RHCurves.card_PSL2_7` | `scripts/codesview.py` (port of ym_gap's `codeview.py` §3, 4, 10) | `intake/raw/plans_2026-11-19/ym_gap_codes/` (sha256-checked copies); 45 ym_gap names "not in rh-lean's DAG"; 12 rh-lean names from `routes.jsonl`/`intake_graph.jsonl` |
| `geometry.html` "Groups and geometry" | dimension collapse Z², Z⁴, E8 (flip in a mirror, E series stack); tracing ζ on E8; shells; the photon walk on ℝ⁸/E8 (τ, flip τ ↦ 1/τ); the dimension fan (β slider); rungs as Kerr holes in 3D (D, move the horizon, flip); the U plane; ergospheres touching (D, flip, winding); step 3 → 4 Kerr holes and Wilson-loop weights (four weight sliders); the letter's prolate function; touch angle; rungs as phases (heat through); prograde/retrograde twist; Hurwitz half-steps; torus doubling (Ising stand-in); Hecke step at 167; Hodge index U ⊕ E8; walk home; window space; golden sheets; Wick split; walk angle | M = D/4, a = √(D − 1)/2, r₋ = ½, r₊ = (D − 1)/2; touch y = ½ log(r₊/r₋) = ½ log(D − 1); "no Lean statement says torus"; Euler term = Poisson kernel of the prime's Kerr hole; "Whether such weights exist is open, and no run has been made"; y_D = tanh(τ_D/2), m₁² = √(D − 1)(4 − D)/2; Z_E8 = 240·2^{−w}ζ(w)ζ(w − 3); A₀(H, H) = −2 | `scripts/geomview.py` | Mathlib's E₈ Cartan matrix (parsed from `.lake/…/Cartan.lean`); `routes.jsonl`, `intake_graph.jsonl`; receipts `2026-11-12_door_ground_states`, `2026-11-16_letter_trial_distance`; `LIVE_PROOF.md`, `compute/INDEX.md`; some badges hand-written in the script ("intake" for `ergo_touch`, `ergo_mirror`, `foldKerr_touch`, now sealed in `Vendor/Whole/Nov07/KerrComplexTime.lean`) |
| `levels.html` "One motion: D from 2 to 36" | one slider D (play 2 → 36, stops); the levels table; the proof at this level with λ(n); zeros of the Epstein Λ_D on the centre line and the strip (swap s ↦ D/2 − s); Satake pairs at p ≤ 13; RH for curves as a Hodge index (curve, p); codes along the ladder and the jitterbug (twist, sheet); Kerr Wick angle; Brandt levels as Kerr modes (level q); Ricci flow at every level | Λ_D(s) = ∫₁^∞ (θ(iv)^D − 1)(v^{s−1} + v^{D/2−s−1}) dv − 1/s − 1/(D/2 − s); photon pair p^{±(D−2)/4}; Hasse = "photon-free negativity"; "a code at every even-unimodular level"; "the Wick rotation of the polar angle"; λ = 2√2 cos(ω log 2); "Each [door from the towers] has an open input of RH strength" | `scripts/levelsview.py` (+ `scripts/levelsview.js`) | `routes.jsonl`, `intake_graph.jsonl`; receipt `2026-11-01_widen_budget` (λ(n)); LMFDB copies `plans_2026-11-18/d_motion/lmfdb/`; `Definitions/Def_RH_Tower_FillM8.lean`; quick tests `plans_2026-11-18/brandt_primes/`, `d_motion/scratch/ricci_levels.json` |
| `zeros.html` "Zeros and the Weil form" | one photon-free window g = h/4 − h″ (level, ω): primes side against zeros side; Re ĝ(z)² over the strip (click to place a zero); the pair at distance S; the sharp reading ψ(x) − ⌊x⌋; N₀(T) against θ(T)/π + 1; Hardy's Z | "each zero ρ = ½ + iγ contributes ĝ(γ)²"; off the line "a real part of a square, which can be negative"; "Lean has that one side is enough" | `scripts/zerosview.py` | `routes.jsonl`, `intake_graph.jsonl` |
| `step.html` "The step, measured" | ζ as an instrument; frequency and lag pictures of one window; "ring the primes"; the ladder; seven receipts on the step (photon_inheritance NEG, photon_lock INCONCLUSIVE, step_domination INCONCLUSIVE, step_domination_v2 NEG, prime_innovation MIXED, ward_sections POS, linear_gram NEG; door_births not run) | "Its zeros are its notes … Its primes are its closed orbits"; "Lean has every level up to 7/2 and the step from 2 to 3" | `scripts/stepview.py` | `compute/INDEX.md`; receipts' `data/` and `RESULTS.md`; statuses from Lean's output |
| `unfold.html` "Derived: the jitterbug, the swaps, E₈" | one clock D from 0 to 36 (step, play); the jitterbug's full turn (t, ellipse); the swap of roots three times; E₈'s two sheets, swap by sevens, the torus winding (1, 7); spheres and kissing points; C, H, O; Ricci flow on a Brandt level | Σ carries exponent m to 7m; Σ² quarter turn, Σ⁴ = −I; "No Weyl element of order 4 swaps the sheets"; the jitterbug curve x² − xy + y² = 1; the fold rung's two roots "are the Kerr horizons r₋ and r₊" | `scripts/unfoldview.py` (+ `unfoldview.js`) | `Definitions/Def_RH_Tower_FillM8.lean`; everything else computed in the browser |
| `flow.html` "Flip, flow, triangles" | the Kerr flip on the strip and on each prime's Satake pair (D, primes); the involution on prime orbits (D, winding m); the level-167 Ricci flow (start, dt); the (2,3,n) triangles (n) | flip "is the mirror w ↦ D/2 − w in the line Re w = D/4, the corner"; pair log-ratio "is D/2 − 1, the horizon gap r₊ − r₋"; −M_D′/M_D = L(Λ, w) + L(Λ, w − D/2 + 1); rate 3 − 2√2; E8 is T_{2,3,5} | `scripts/flowview.py` | `routes.jsonl`; Mathlib's Cartan matrix; a receipt's `levels.json`/`RESULTS.md` (`REC` in the script) |
| `holes.html` "Holes in the proof" | the open statements, the live hole's margin λ(n), the step 2 → 3 term by term, every sealed way in | "The core at rung n is PFLevel (n + 1)" | `scripts/holesview.py` | `routes.jsonl`, `dag/graph.jsonl`, `compute/INDEX.md`, receipt `2026-11-01_widen_budget` |
| `loops.html` "Loops: the determinant, its traces, the walk" | a prime as a point on its circle; the Grassmann determinant as chords; walk counts at 167; the tree and the Frobenius pair; one shape three times | "The k-th power of the entry is the loop that goes k times round p: length k log p, size p^{−k/2}" | `scripts/loopsview.py` | `routes.jsonl`, `intake_graph.jsonl`; conclusion of `RH.WalkCounts.elem167`; `plans_2026-11-15/wilson_cycles/NOTES.md` as written |
| `math.html` "RH as mathematics" | the ladder of levels, the chain to `RiemannHypothesis`, one window explorer (level, ω) | W_x(g) = 2M₀(g)² + (1/π)∫ĝ²k − 2Σ_{n≤x} Λ(n)n^{−1/2}A_g(log n); "One shape only. A positive curve here is not evidence for a rung" | `scripts/mathview.py` | `routes.jsonl`; receipt `2026-11-07_rung_two_magic` if present |
| `results.html` "New results" | four-field level ladder; ground state flow; Satake angles; Plancherel → Sato–Tate; the swap on every rung D; shells; ζ values; the modular group's two cycles; "The strip as a Kerr rung" (D, test zero δ); levels and prime orbits (x); "The dictionary" (Kerr / RH / E8–Hodge / In Lean) | M = D/4, a = √(D − 1)/2; ω = −i(ρ − ½); Ω_H = 2/(D√(D − 1)); "The Kerr and Hodge rows that concern positivity are equivalences with RH: they translate the problem; they do not shrink it" | `scripts/resultsview.py` | `routes.jsonl`, `intake_graph.jsonl`, `scripts/intake_modules.tsv`, `statements.lock`, the receipts named (`2026-11-11/12_*`) and recorded `.out` files |
| `cusp.html` "Photon and cusp" | T₂ eigenvalues at every tower level (Fricke swap); one level's 2-isogeny graph, Ihara roots in u and s; the trace of Frobenius; Kesten–McKay law; window side; "Dictionary" (photon / cusp) | λ = 3 photon outside, \|λ\| ≤ 2√2 cusp inside; u-roots on \|u\| = 1/√2; M₀(heckeW p g) = (p + 1)M₀(g); "that they are Sage's Brandt modules is Sage's word, not a Lean proof" | `scripts/cuspview.py` | `Definitions/Def_RH_Tower_FillM8.lean` (integers re-checked by the generator), `routes.jsonl` |
| `brandt.html` "Brandt tower joins" | which level q maps into q′ (block condition), every pair, recurring blocks, the 167·N tower | a join needs every T₂ block of q, with its Fricke sign, at q′ | `scripts/brandtview.py` | `Definitions/Def_RH_Tower_FillM8.lean` (exact Faddeev–LeVerrier), `LIVE_PROOF.md` joins, `routes.jsonl` |

Notebooks:

| file | what it shows | key claims as written | figures / outputs | stated conclusion |
|---|---|---|---|---|
| `turok_send/one_object.ipynb` "One object, for Neil" | 15 sections on B = `BrandtModule(167).hecke_matrix(2)`, each a computation in numpy/scipy against a statement of Turok and coauthors (§0 errata of 2608.12210; §1 the cell's arithmetic; §2 photon and speed of light; §3 mass gap; §4 four forces; §5 gravity is the flow; §6 Krein space = ergosphere; §7 CPT mirror; §8 bounce; §9 24 bits, Leech, Golay; §10 (12, 48, 36, 0); §11 mass is a broken phase; §12 confinement; §13 the cell and the fold that makes time; §14 alpha, proton) | row sums 3, trace 4, det −27, char poly (T − 3)(T² + T − 1)Q(T); gap 0.360673 above (√2 − 1)² = 0.171573; T₂, T₃, T₅, T₇ commute; surgery 15 = 12 + 3, gap ratio 1.838; signature (8, 7), κ = sign(S); W = T₁₆₇, trace 11, W = −1 on the golden pair; genera 2 + 6 + 5 + 11 = 24; r₊/a = 1/√(d − 3) golden at d = 8; Elser–Sloane shells 4 and 4φ², norm product 16; 144 − 7 = 137, 34 × 54 = 1836 | text outputs only, no plots | "What I am claiming is not any one of the readings. It is that the structures your two papers build are all present, simultaneously, on one object that nobody constructed for the purpose" ("Tiers, once") |
| `one_object_v2_superseded.ipynb` | "One object, against two papers": dictionary, §1–8 (identity, gap, one coupling, Krein space, four-derivative operator, W-odd sector, (12, 48, 36, 0), gravitational parent), "What this establishes, and what it does not" | "Everything in this notebook is a finite statement about one 15x15 matrix" ; "The object was not built for physics" | — | changed in v3: errata §0, bounce, entropy (24 bits, genus check, Golay), tilt, "Where it can die"; changed in the final: the up-front reading "spacetime is a packing of … extremal Myers-Perry black holes", the four forces, mass as broken phase, confinement, alpha, and the tier split |
| `one_object_v3_superseded.ipynb` | as v2 plus §0 errata, §8 bounce, §9 entropy with 9b genus and 9c Golay, §10b tilt, §11 "Where it comes from", §12 "Where it can die" | as above | — | — |
| `thesis_rh/sage/rh_3d_interactive.ipynb` "The Riemann Hypothesis — Interactive 3D Geometry" | five Sage scenes: 600-cell (Elser–Sloane shells, 120 + 120) with the cuboctahedron; the critical circle \|u\| = 1/√2 with the Ihara zeros at 167; the B₂(167) graph with the Ricci surgery (core 12, shed {0, 11, 12}); "zeros → π/3 as q → 1" (slider q); "The prime sieve" (slider p) | "All computations from real Brandt matrices and E₈ roots"; gold = Eisenstein (photon), blue = cuspidal zeros on the circle | 3D scenes, no stored outputs | none stated |
| Turok `24_the_cell_extremality_profile_orbits.sage` | equal-spin MP extremality, Kerr–Schild profile, extremal ISCO | (r₊/a)² = 1/(d − 3): 1/5 at d = 8; ISCO at a = 1: prograde r = 1, retrograde r = 9; Ω M = 1/26 | `_out/24_*.out.txt` | "Numbers only" |
| Turok `114`, `115`, `116`, `118`, `119` (Kerr/CFT of the cell) | Lü–Mei–Pope Kerr/CFT for equal-spin extremal MP holes, d = 4 … 16; the cell's c_i/J_i against minimal models; the reading "c_i/J_i = 4/5 is the Ricci surgery yield"; consequences if J_i = 15 | exact symbolic: (r₀/a)² = 1/(d − 3) even d, 2/(d − 3) odd d; at d = 8 c_i/J_i = 4/5, 2πT_i = 3√5, S/J_i = 2√5π/5; yield 4/5 at p = 151 and 167 only, among 76 primes | `_out/114 … 119` | "Data only"; `114`: "the D = 8 Cardy step is LMP's (4.28) assumed in the dimension they did not compute explicitly" |
| Turok `158_ramanujan_circle_is_the_critical_line.sage` | the 30 Bass roots at 167 | every cuspidal λ has λ² − 8 < 0, so \|u\|² = ½; λ = 3 gives u = 1, ½; 28 of 30 roots on \|u\| = 1/√2 to 1e−25 | `_out/158_*` | the title |
| Turok `181_one_cell_defect_and_kerr_clock.md/.sage` | closure defect 428/429, golden projector support {4, 6, 7, 8}, local defects, three clocks | Ω_H a = (d − 3)/(d − 2): 5/6, 13/14, 21/22 at d = 8, 16, 24; "The horizon angular velocity, collective involution rate, and projected observer clock therefore must not be substituted for one another without the thesis's coupling/projection map" | 181 named checks, `_out/181_*` | "What has not been obtained: … a dimension-changing evolution law; or a muon/tau mass prediction" |
| Turok `58_wick_angle_and_period_check.sage`, `89_two_wick_faces_disjoint_support.sage` | the Wick angle arctan φ against the magic angle; η ↦ iη (j = 1728 cell) against √5 ↦ −√5 | "Are they one involution on the module or two?" | `_out/58_*`, `_out/89_*` | not read past the header and question |

---------------------------------------------------------------------------------------------------------------------

## 3. The dictionary as the viewer and notebooks state it

Status: **U** proved in Lean, no hypothesis (unconditional); **E** proved equivalent to RH; **P** stated on the page or
in the notebook only (no Lean statement found by name search); **M** measured (a receipt, a quick test, or a notebook's
computed number). Bundle: **KP** a field of `KerrPicture`; **KM** a field of `KerrMechanism` (as of 20:10); **—** neither.
"Sealed" is the build; "Vendor" files are `Vendor/Whole/<date>/…`; "Theorems" means a frozen `Theorems/Thm_….lean` with
its solution.

| # | spacetime side | number-theory side | where stated | Lean (name, file) | bundle | status |
|---|---|---|---|---|---|---|
| 1 | the Kerr factor, size √throat, phase θ | Γ(¼ + it/2) = √(throat t)·e^{i(rsTheta t + (t/2) log π)} | kerr.html §1 | `RH.Thesis.Kerr.gammaFactor_polar` (Theorems) | — | U |
| 2 | phase velocity (retrograde while k < 0) | θ′ = archKernel/2 | kerr.html §"The phase counts the zeros" | `RH.Thesis.Kerr.rsTheta_hasDerivAt` (Theorems); `RH.Counting.B.theta_eq_rsTheta_add_int` | — | U |
| 3 | the Kerr turn lands ζ on the real axis | e^{iθ}ζ(½ + it) = Z(t) real; ζ(½ + it) = 0 ⟺ Z(t) = 0 | kerr.html §2, zeros.html §"Counting" | `RH.Counting.C.hardy_real`, `zeta_critical_polar`, `zeta_critical_zero_iff_hardyZ`, `Zr_eq_amp_mul_hardyZ` (Theorems) | — | U |
| 4 | the phase counts the zeros | N(T) = θ(T)/π + 1 + S(T), S small | kerr.html, zeros.html | none found for the formula; `RH.LineCount.riemannHypothesis_iff_count` (RH ⟺ N₀ = N, Theorems) | — | P (formula); E (count equality) |
| 5 | the D-dimensional throat, an overlap of dilations | ∫ dilate_a·dilate_b = sech(a − b)^{n/2}, positive definite; sech^{1/2} is the Fourier pair of \|Γ(¼ + it/2)\|² | kerr.html §"The throat in x/3D" | `RH.Thesis.Throat.throatN`, `throatN_pair`, `throatN_posDef`, `throat`; `RH.BerryKeating.Plancherel.throat_spectral_gamma`; `RH.Counting.A.throat_eq_thermal` (Theorems) | — | U |
| 6 | the throat surface at D = 2 is a catenoid | r(x) = cosh(x)^{D/2} | kerr.html §"The throat in 3D" | — | — | P |
| 7 | the backward stretch dies past D ≈ 14.5 | k_D(0) = ψ(D/4) − log π < 0 | kerr.html §"Where the backward stretch dies" | — | — | M (browser) |
| 8 | fcc shells orbiting the rung-3 hole, frame dragging ω(r), Ω_H = 2/(3√2) | the 12 nearest neighbours of D₃ = the cuboctahedron | kerr.html §"A Kerr hole in the fcc lattice" ("An illustration, not a theorem") | `Thermo47.D3_min_eq_cuboct`, `cuboct_kissing` (Theorems) for the shell; nothing for the orbits | — | P (orbits); U (shell) |
| 9 | rung D is a Kerr hole M = D/4, a = √(D − 1)/2, r₋ = ½, r₊ = (D − 1)/2 | inner horizon = critical line, outer = ζ's copy (the spin axis of `rungM D = ζ(w)ζ(w − (spinAxis − ½))`) | geometry.html, levels.html, results.html | `RH.KerrComplexTime.foldKerr_horizons` (Vendor Nov07); `RH.Bootstrap.Kerr.rung_horizons` (Vendor Nov16 Bootstrap); `RH.FoldOrbits.rungM_eq_spin` (Theorems) | — | U |
| 10 | the horizon swap r ↦ 2M − r | the mirror w ↦ D/2 − w about the corner Re w = D/4; `rungM D (rungRefl D w) = ζ(D/2 − w)ζ(1 − w)` | geometry.html, flow.html, results.html | `RH.FoldOrbits.re_rungRefl`, `rungRefl_fixed_iff`, `rungRefl_axes`, `rungM_rungRefl`; `RH.DLadderMap.mirror_copy` (Theorems) | — | U |
| 11 | the corner M = D/4, where the ergosurfaces meet and the cusp forms live | the centre line; Λ_f(k − s) = Λ_f(s) | geometry.html | `RH.KerrComplexTime.foldKerr_corner` (Vendor Nov07); `RH.FoldOrbits.cuspLine_eq_midpoint` (Theorems); `RH.LeechLock.Lambda_reflect` (Vendor Nov17) | — | U |
| 12 | the extremal hole D = 2: the horizons merge | the three lines ½, D/4, (D − 1)/2 meet only at D = 2; the copies merge | geometry.html, levels.html | `RH.FoldOrbits.threeAxes_merge_iff`, `threeAxes_equidistant`; `RH.DLadderMap.copies_merge_at_two`; `RH.PrimePath.copies_merge_iff` (Theorems) | — | U |
| 13 | the ergospheres touch at the imaginary polar angle iy, y = ½ log(r₊/r₋) (the Wick rotation of the polar angle) | for the fold rung y = ½ log(D − 1) | geometry.html, levels.html | `RH.KerrComplexTime.ergo_touch`, `ergo_mirror`, `foldKerr_touch` (Vendor Nov07; the page badges them "intake"); `RH.TouchStep.touch_eq`, `ergospheres_touch` (Vendor Nov16) | KM (`ergo_touch` only) | U |
| 14 | the loop and the torus swept by the two ergospheres | — | geometry.html ("no Lean statement says torus") | — | — | P |
| 15 | the touch angle is a window's half-width; the integer n enters at log n = 2τ_{n+1}; the step is a dilation by τ_{n+2}/τ_{n+1} | IsWindow (n + 1) ⟺ support inside touch(n + 2); log(n + 1)/log n | geometry.html, levels.html, results.html | `RH.TouchStep.isWindow_succ_iff_touch`, `frequency_eq_touch`, `touch_ratio` (Vendor Nov16) | — | U |
| 16 | RH is "what is left after the stretch is never negative" | stretch residual ≥ 0 at every n | geometry.html, results.html | `RH.TouchStep.rh_iff_stretch_residual`, `rh_iff_touch_step` (Vendor Nov16) | — | E |
| 17 | each prime's Euler term is the Poisson kernel of a Kerr hole at angle τ log p, rung p + 1 | 1 − P_{1/√p}(θ) = (r₋ − a cos θ)/(M − a cos θ); Ex = archKernel + Σ log p·(that) | geometry.html §"step from level 3 to 4" | `RH.Bootstrap.Kerr.euler_term_kerr`, `kerr_poisson`, `euler_term_eigen`, `Ex_eq_kerr` (Vendor Nov16 Bootstrap) | — (KM has the neighbouring `kerr_one_add_poisson`, `kerr_poisson_twist`) | U |
| 18 | a negative kernel needs a prime "inside the horizon" | Ex x τ < 0 with k ≥ 0 forces 1/√p < cos(τ log p) | geometry.html | `RH.Bootstrap.Kerr.Ex_neg_inside_horizon` (Vendor Nov16) | — | U |
| 19 | the horizon flip on each prime's term, its pole where the ergospheres touch = the photon s = 1 at every prime | 1 − P ↦ 1 + P; the flip is b ↦ b + i/2, a half period, not a symmetry of the zero condition | geometry.html (flip slider); `dag/STATE.md` Kerr row | `RH.Bootstrap.StepThree.kerr_flip_term`, `kerr_one_add_poisson`, `euler_pole_at_touch`, `touch_is_photon`, `flip_is_half_period`, `kerr_range_flip_disjoint` (Vendor Nov16) | KM | U |
| 20 | level 4 from Wilson-loop weights on the two holes | a certificate kernel ≥ 0 gives PFLevel 4 and the step at n = 3 | geometry.html ("Whether such weights exist is open, and no run has been made") | `RH.Bootstrap.StepThree.pfLevel_four_of_wilson_loops`, `widen_three_of_wilson_loops` (Vendor Nov16; doors with the certificate as hypothesis) | — | U (door); P (weights) |
| 21 | prograde/retrograde: reversing the spin moves the kernel half a period; the pair is the term of p² | P_{−r}(θ) = P_r(θ + π); floor −2q/(1 − q) | geometry.html §"Prograde and retrograde" | `RH.Bootstrap.Midpoint.poissonK_twist`, `prograde_retrograde`, `euler_pair`, `term_lower` (intake `plans_2026-11-16/modular_bootstrap/Midpoint.lean`, no door) | — | U (intake) |
| 22 | a zero is a mode ω = −i(ρ − ½), real exactly on the line | ℓ^ρ + ℓ^{1−ρ} = 2√ℓ cos(ω log ℓ) | results.html, levels.html | `RH.KerrModeMap.omega_real_iff`, `hecke_eq_cos` (Theorems) | — | U (pointwise) |
| 23 | the photon ω = −i/2 | the pole Re ρ = 1; the class H of norm −2; no zero takes the value p + 1 | results.html dictionary | `RH.KerrModeMap.omega_photon` (Theorems); `RH.PhotonRow.zetaZero_heckeEig_ne_photon` (Theorems); `RH.E8Hodge.lattice_signature_1_9` (Theorems) | — | U |
| 24 | the rung spins at Ω_H = 2/(D√(D − 1)); anti-aligned modes are not superradiant | — | results.html | `RH.KerrSuperradiance.omegaH_rung`, `not_superradiant_anti` (Vendor Nov08 Superradiance) | — | U |
| 25 | aligned and anti-aligned | ρ and 1 − ρ̄; RH ⟺ no anti-aligned zero | results.html | `RH.Helicity.rh_iff_no_antiAligned` (Theorems) | — | E |
| 26 | spectral positivity | RH; the Hodge index: nothing negative orthogonal to H | results.html | `RH.WardSpectral.spectral_iff_rh`, `RH.Thesis.PhotonFree.photonFree_iff_rh` (Theorems, both ⟺ `RH.Thesis.RiemannHypothesis`); `RH.Hodge.weil_hodgeHyp_iff_index_le_one` (Theorems) | — (KP has `thesis_rh`) | E |
| 27 | a closed orbit of length log n | a prime power n with weight Λ(n)/√n in the prime sum | results.html, flow.html, step.html | `RH.KnotsPrimes.primeComb_eq_orbits`, `orbit_weight` (Vendor Nov08) | — | U |
| 28 | each prime's Satake pair p^{±(D/2 − 1)/2}, flipped α ↦ 1/α; its log-ratio is the horizon gap r₊ − r₋ | the photon part of a weight-D/2 theta series | flow.html, results.html, levels.html | `RH.PrimePath.photonEigen_two` (= 2√p), `photonEigen_four` (= p + 1), `two_sqrt_le_photonEigen` (Theorems); the pair at general D and the gap identity: none found | — | U (D = 2, 4); P (general D, the gap reading) |
| 29 | a cusp form's pair on the unit circle, the corner | Deligne / Hasse; at Brandt levels \|λ\| ≤ 2√2 | flow.html, levels.html, cusp.html | Deligne not in Lean; `RH.FillM8.BrandtCert.ramanujan_abs`, `RH.FillM8.tower_levels` (58 levels), `RH.Thesis.Ramanujan167.brandt167_ramanujan` (Theorems) | — | U (the listed levels) |
| 30 | a T₂ eigenvalue as a Kerr mode; rung q + 1 is the fold r₊/r₋ = q; the photon the one mode off the circle | λ = 2√2 cos(ω log 2); Ihara roots on \|u\|² = ½ ⟺ Re s = ½ | levels.html, cusp.html, Turok `158` | `RH.KerrModeMap.hecke_eq_cos`; `RH.FillM8.BrandtCert.ihara_rh`, `RH.Thesis.Ramanujan167.ihara_root_on_circle` (Theorems); `RH.Bootstrap.Kerr.rung_horizons` | — | U (per level) |
| 31 | the rungs as temperatures; y_D = tanh(τ_D/2); the photon rung D = 4 is the Hagedorn point; Polyakov mass √(D − 1)(4 − D)/2 | — | geometry.html, results.html | `RH.HawkingPage.yRung_eq_tanh_touch` (KM), `hagedorn_iff_photon_rung`, `polyakovMass_rung`, `confined_iff` (Vendor Nov16) | KM (`yRung_eq_tanh_touch`, `sech_betaRung`, `tanh_betaRung`, `kw_duality`, `yRung_eq_dual`, `twist_dual_rung`) | U |
| 32 | every confined rung is definite | RH | geometry.html, results.html | `RH.HawkingPage.rh_iff_confined_rungs`, `rh_iff_strictly_confined_rungs` (Vendor Nov16) | KP (`confined_rungs`, `strictly_confined_rungs`) | E |
| 33 | every rung of the corner 2 < D ≤ 4 is definite | RH | results.html ("the sealed corner") | `RH.KerrComplexTime.rh_iff_corner` (Vendor Nov07); `RH.Connections.rungDefinite_all_iff_rh` (Theorems) | KP (`rungs_definite`) | E |
| 34 | inner/outer horizon on E8: Re w = ½ and its mirror; the flip s ↦ 8 − s | Z_E8 = 240·2^{−s}ζ(s)ζ(s − 3); RH ⟺ E8's zeros on its two lines | results.html dictionary, geometry.html | `RH.DLadder.ZE8_eq_zeta`, `RH.DimensionCollapse.rh_iff_e8Lines`, `rh_iff_d4Lines` (Theorems); `RH.HawkingPage.rung_eight_is_E8`, `rung_four_is_Z4` (Vendor Nov16) | KM (`rung_eight_is_E8`, `rung_four_is_Z4`) | U (identities); E (lines) |
| 35 | an off-line zero's copies cross the corner inside 2 < D ≤ 4 | copies centred ⟺ Re ρ = ½ | geometry.html "The dimension fan" | `RH.DLadderMap.copies_centered_iff` (Theorems); the crossing at D = 4β itself: none found | — | U (centring); P (crossing) |
| 36 | the Galois swap of E8's golden sheets is the Wick rotation | √5 ↦ −√5 exchanges 1/φ and −φ; ×7 mod 30 swaps the exponents | geometry.html, unfold.html; one_object §13 ("I read … the conjugation as the Wick rotation") | `RH.SheetSwap.seven_swaps_exps`, `sheets_goldE8`, `RH.Connect.E8Fold.golden_split` (Theorems) for the swap; nothing for "is the Wick rotation" | — | U (swap); P (Wick reading) |
| 37 | the Wick split: the flip kernel 1/cosh becomes 1/cos and blows up at τ = i/2, the photon point | weilForm = 2M₀² + contKernel part − 2 primeComb − flip part; flip part ≥ 0 | geometry.html §"The Wick split" | `RH.HornWick.Wick.weilForm_wick`, `flipForm_nonneg` (Theorems) | — | U |
| 38 | spacetime as a packing of extremal Myers–Perry holes, 8D, three equal spins; r₊/a = 1/√(d − 3) golden only at d = 8 | the 15 supersingular curves at 167 | one_object.ipynb §0, §13; Turok `24`, `114`–`116` | none (the record's Kerr Lean is 4D Kerr plus `RH.KerrComplexTime.myersPerry_at_most_one_horizon`, Vendor Nov07) | — | P (reading); M (Sage-exact arithmetic) |
| 39 | Kerr/CFT of the cell: c_i/J_i = 4/5, 2πT_i = 3√5 | read against the Ricci surgery yield core/H(p) | Turok `115`, `116`, `118` | — | — | M (yield 4/5 at p = 151, 167 only) |
| 40 | the photon (massless mode) and the speed of light c = q + 1 = 3 | B·1 = 3·1 | one_object §2 | `RH.BrandtTower.T_photon` (Theorems) for the identity | — | U (identity); P (reading) |
| 41 | the mass gap; gravity is the Ricci flow and keeps the gap open | every cusp mode above 3 − 2√2; flow rate 3 − 2√2 = (√2 − 1)² = the magic angle's gap | one_object §3, §5; flow.html, unfold.html, levels.html | `RH.Thesis.RicciBrandt167.ricci_flow_gap_167`, `ricci_flow_tendsto_167`; `RH.WalkAngle.magic_angle`, `gap_eq_angle` (Theorems) | — | U (at 167) |
| 42 | the ergosphere = the seven negative modes; ghost parity κ = sign(S); signature (8, 7) | the detailed-balance form S of B₂(167) | one_object §6 | none found | — | M |
| 43 | the bounce: 8 condense, 7 cannot, 8 − 7 = 1 time direction | the spectrum of B₂(167) | one_object §8 | — | — | M (numbers); P (reading) |
| 44 | three orbital frequencies of a bound orbit ∝ log 2 : log 3 : log 5 | the first three prime terms 2 cos(τ log p) | orbits.html | — | — | M: NEG in 4D Kerr (4.5% at D = 2; exact only at a = 1.040 M, no horizon); MIXED in MP (exact in 6D and 8D, random sets fit as often) |
| 45 | "2,3,5 is one kerr" | the photon-free form of the cell {2, 3, 5} | kerr.html "All or nothing" | — | — | M: NEG (`2026-10-31_kerr_235`) |
| 46 | the E8 shell at a prime from the touch equation | σ₃(p) = e^{3τ}·2cosh 3τ, τ = touch(p + 1) | geometry.html §"The touch angle" | `RH.TouchStep.touch_equation`, `e8_hecke_frequency`, `roots_to_shells` (Vendor Nov16; "No door applies the shell statements") | — | U |
| 47 | a code at every even-unimodular rung; the sheet swap at D = 24 turns A₁²⁴ into Leech | QR codes mod 7, 23, 31; Θ of the Golay code is Θ_Leech | levels.html, codes.html | `RH.TwoSheets.qr7_enumerator`, `golay_enumerator`, `golay_theta_eq_leech` (Vendor Nov18); `RH.CodeHodge.riemannHypothesis_of_code_cells` (door, Vendor Nov18) | — | U (D = 8, 24); M (16, 32: quick test `hamming_hodge/scratch/two_sheets.py`) |
| 48 | the Leech lock | RH ⟺ the Leech lock on the line | levels.html | `RH.LeechLock.riemannHypothesis_iff_leechLock`, `riemannHypothesis_iff_lock` (Vendor Nov17) | — | E |
| 49 | the scattering resonances of the modular surface | poles of φ in 0 < Re s < ½ are s = ρ/2; RH ⟺ each at Re s = ¼ | levels.html (`rh_iff_zeta_two_mul`); `dag/STATE.md` | `RH.Paths.Scattering.isPole_phi_iff`, `rh_iff_resonances_quarter`, `rh_iff_zeta_two_mul` (Theorems) | KM (`isPole_phi_iff`); KP (`resonances_quarter`) | U / E |
| 50 | the Kerr phase as a codebook, the coin as the bit stream | one sign change of Λ(½ + it) per zero on the line | `plans_2026-11-19/NOTES.md` | `RH.CoinDoor.coin_eq`, `rh_iff_coin_pays` (Vendor Nov19) | KM (`Coin`); KP (`coin_pays`) | U / E (the codebook reading P) |

Rows by the first mark in the status column (50 rows): **U 33** (1, 2, 3, 5, 9–13, 15, 17–24, 27–31, 34–37, 40, 41,
46, 47, 49, 50; of these 20, 28, 35, 36, 40, 47 also carry a P or M part, 34, 49, 50 an E part, and 21 is intake, not
sealed); **E 6** (16, 25, 26, 32, 33, 48; row 4 also has an E part); **P 5** (4, 6, 8, 14, 38); **M 6** (7, 39, 42, 43,
44, 45).
In the bundles: 4 rows have a `KerrPicture` field (32, 33, 49, 50; row 26 is related to the field `thesis_rh`), 6 have
`KerrMechanism` fields (13, 19, 31, 34, 49, 50); 42 of the 50 rows are in neither.

---------------------------------------------------------------------------------------------------------------------

## 4. Gaps

### 4a. Shown on a page or in a notebook, with no Lean statement found

- The Riemann–von Mangoldt formula N(T) = θ(T)/π + 1 + S(T) (kerr.html, zeros.html); the Lean has only the count
  equality N₀ = N as an equivalence with RH.
- The throat surface as a catenoid at D = 2, and the throat's 3D picture (kerr.html).
- The fcc orbits round the rung-3 hole: the frame-dragging rate ω(r) = 2Ma/(r³ + a²r + 2Ma²) and Ω_H at r₊ (kerr.html,
  which says so: "An illustration, not a theorem").
- The loop and the torus of the two ergospheres (geometry.html: "no Lean statement says torus"); the page also records
  "the intake notes record that the involution has not been tested against any RH statement".
- The Satake pair p^{±(D/2 − 1)/2} at general D, and "Their log-ratio is D/2 − 1, the horizon gap r₊ − r₋" (flow.html):
  only D = 2 and 4 (`photonEigen_two`, `photonEigen_four`) are stated.
- An off-line zero's copies crossing the corner at D = 4β (geometry.html "The dimension fan").
- The Galois sheet swap read as the Wick rotation (one_object §13; unfold.html places the swap and the quarter turn on
  one clock but makes no Wick claim in Lean).
- Every physical reading of one_object: the speed of light, the four forces, gravity as the flow, the seven negative
  modes as the ergosphere (no Lean statement of the signature (8, 7) was found), the bounce, the generations, the tilt,
  alpha, the proton. The notebook marks these "Readings, and held as readings".
- The Myers–Perry cell itself: equal-spin extremality, golden at d = 8, Kerr/CFT c_i/J_i = 4/5 (Turok `24`, `114`–`119`).
  The record's Lean is four-dimensional Kerr (`KerrComplexTime`, `KerrOrbits.horizon_factor`) plus
  `myersPerry_at_most_one_horizon`.
- The orbital-frequency matches (orbits.html): computations only, each write-up "Nothing about RH".
- The three clocks of Turok `181` (Ω_H a = (d − 3)/(d − 2)).
- The Kerr phase as a codebook (`plans_2026-11-19/NOTES.md`).

### 4b. Proved in Lean, shown on a page, but in neither bundle

These are unconditional identities or equivalences the pages build their Kerr story on; the package could carry them:
`gammaFactor_polar`, `rsTheta_hasDerivAt`, `hardy_real` and the other Counting.C statements, the throat statements
(rows 1–5); `foldKerr_horizons`, `rung_horizons`, `rungM_eq_spin` (row 9); `re_rungRefl`, `rungRefl_fixed_iff`,
`rungM_rungRefl`, `mirror_copy` (row 10); `foldKerr_corner`, `cuspLine_eq_midpoint` (row 11); `threeAxes_merge_iff`,
`copies_merge_at_two` (row 12); `ergo_mirror`, `foldKerr_touch`, `TouchStep.touch_eq`, `ergospheres_touch` (row 13);
`TouchStep.frequency_eq_touch`, `isWindow_succ_iff_touch`, `touch_ratio` (row 15); `euler_term_kerr`, `kerr_poisson`,
`Ex_eq_kerr`, `Ex_neg_inside_horizon` (rows 17–18); `KerrModeMap.omega_real_iff`, `hecke_eq_cos`, `omega_photon` (rows
22–23; `KerrMechanism` uses `omega` inside `touch_is_photon` but does not carry these); `KerrSuperradiance.omegaH_rung`,
`not_superradiant_anti` (row 24); `KnotsPrimes.primeComb_eq_orbits`, `orbit_weight` (row 27);
`HawkingPage.hagedorn_iff_photon_rung`, `polyakovMass_rung`, `confined_iff` (row 31); `DLadder.ZE8_eq_zeta` (row 34);
`HornWick.Wick.weilForm_wick`, `flipForm_nonneg` (row 37). Equivalences with RH shown on pages but not fields of
`KerrPicture`: `RH.Helicity.rh_iff_no_antiAligned` (row 25), `RH.TouchStep.rh_iff_stretch_residual` (row 16),
`RH.KerrComplexTime.rh_iff_corner` (row 33, the same content as the field `rungs_definite`),
`RH.DimensionCollapse.rh_iff_e8Lines` (row 34), `RH.WardSpectral.spectral_iff_rh` (row 26),
`RH.LeechLock.riemannHypothesis_iff_leechLock` (row 48), `RH.LineCount.riemannHypothesis_iff_count` (row 4).

### 4c. In the Kerr bundles, shown on no page

Searched in every viewer page's HTML by source name (`rungTemp`, `HorizonWindow`, `LightCone`, `BoundGivesHeat`,
`HeatStep`, `CoinDoor`, `HeckeReality`, `zeros_in_gap`/`slitVar`, `YangMills`, `GoldenTree`, `E8Block`, `KerrOrbits`):

- `KerrPicture` fields with no page: `pairs_within`, `heat_paid_by_turn`, `ramanujan_at`, `ramanujan_bound`, `pays_heat`,
  `coin_pays`, `window_rungs`, `zero_horizons_coincide`, `zeros_confined`, `zeros_confined_every_base`, `zeros_in_gap`,
  `real_hecke_two_three`, `resonances_quarter`, `nontrivial_zeros_on_line`, `strip_zeros_on_line`. Shown: `confined_rungs`
  and `strictly_confined_rungs` (geometry.html, results.html), `rungs_definite` (as `rh_iff_corner` on results.html),
  `winding_bound` (results.html names `RH.Bootstrap.Winding.rh_iff_winding_bound`), `thesis_rh` (results.html names
  `thesisRH_iff_rh`). The HorizonWindow, LightCone, BoundGivesHeat, HeatStep and CoinDoor material postdates the pages
  (Nov 16 thesis_holonomy and Nov 19; the pages were generated Nov 17 to 19).
- `KerrMechanism` groups with no page: `ZeroPairKinematics` (Hecke pair norm, `pairWithin_iff`, the light cone
  `re_half_iff_confined`, `lam_real_eq_cosh`, `rest_frame`, `lightCone_cover`); the nearest shown is the walk angle's
  ellipse on geometry.html (`RH.WalkAngle.tree_on_line`: λ = q^s + q^{1−s} inside the band forces Re s = ½), which is
  the same fact for the tree. `Ladder` (`YangMills.KerrOrbits.horizon_factor`, `ladder_ge_four`, `ladderS_*`,
  `QuaternionLadder`): no page. `GoldenLadder` (`GoldenTree.*`, `E8Block.Ico.*`, `GoldenArithmetic`): no page; the
  golden sheets on geometry.html and unfold.html are `SheetSwap`/`E8Fold`, not these. `Coin`: no page. In `KerrRung`:
  `rungTemp_*`, `window_iff`, `horizons_coincide_iff`, `hecke_factor_split`, `prime_is_kappa_ratio`, `winding_*`,
  `kerrRung_*`, `loop_boltzmann` (results.html names `loop_boltzmann`), `spectral_curve_kw`, `isPole_phi_iff` (levels.html
  shows its neighbour `rh_iff_zeta_two_mul`). `RungLattices`: `rung_join`, `rung_count`, `triality`, the letters; only
  `rung_four_is_Z4`, `rung_eight_is_E8` have their content on a page (geometry.html, as `DimensionCollapse`).
- The zero pair as a horizon pair `(x − ρ)(x − (1 − ρ)) = x² − x + casimir ρ` (`RH.Bootstrap.Midpoint.pair_horizon`,
  intake, no door) is on no page and in neither bundle.

### 4d. Out-of-date badges on the pages (no change made)

geometry.html's ergosphere panel badges `ergo_touch`, `ergo_mirror`, `foldKerr_touch` "intake (not in the DAG)"
(hand-written in `scripts/geomview.py`, `renderErgoFacts`); today they are sealed in
`Vendor/Whole/Nov07/KerrComplexTime.lean`. `geomview.py` also points `RH.TouchStep.*` at
`intake/raw/plans_2026-11-16/shell_ladder/TouchStep.lean`; they are sealed in `Vendor/Whole/Nov16/TouchStep.lean`.

---------------------------------------------------------------------------------------------------------------------

## 5. A proposed structure for the Kerr part of the write-up

The order follows the order of section 1. Each section says which Lean carries it (unconditional, then the
equivalence), the page that illustrates it, and the figure.

1. **The Kerr factor.** Γ(¼ + it/2) in polar form; θ′ = k/2 (retrograde then prograde); the turn that makes Z real; the
   phase and the count. Lean: rows 1–3 (U), row 4 (E for the count equality; the formula is not in Lean).
   Page: kerr.html. Figures: "√throat · e^{iθ(t)}, the factor turned by e^{−i(t/2) log π}" (the spiral);
   "e^{iuθ(t)} · ζ(½ + it) in the complex plane"; "Z(t) against θ(t)/π"; "Phase velocity θ′(t) = k(t)/2".
2. **The throat and the dimension.** throatN, the Fourier pair at D = 1, Γ(D/4 + it/2) on the corner line; the flip
   t ↦ −t. Lean: row 5 (U). Page: kerr.html. Figures: "The throat in x: sech(x)^{D/2}"; "Where the backward stretch dies"
   (labelled as a browser computation).
3. **The rung as a Kerr hole.** M = D/4, a = √(D − 1)/2; inner horizon the critical line, outer horizon ζ's copy; the
   horizon swap as the functional equation's mirror about the corner; D = 2 extremal. Lean: rows 9–12 (U). Pages:
   geometry.html ("The rungs as Kerr black holes, in 3D"; "The rungs in the U plane"), levels.html (the Epstein
   zeros "Zeros on the centre line, D from 2 to 36"). Figures: "The Kerr hole of rung D"; "The fan in 3D".
4. **Where the orbits touch: the Wick angle.** The ergospheres meet at the imaginary angle ½ log(D − 1); that angle is a
   window's half-width; the step as a stretch by log(n + 1)/log n. Lean: rows 13, 15 (U), row 16 (E). Pages:
   geometry.html ("Where the two ergospheres touch", "The touch angle"), levels.html ("Kerr: the Wick angle and the
   swap"). Figures: "The ergosurfaces, real angle then imaginary angle"; "Where n + 1 enters: the prime sum and its
   stretch". The torus picture can be shown only with the page's own caveat (row 14, P).
5. **Each prime a hole; the flip on the Euler term.** Euler term = Poisson kernel at τ log p on rung p + 1; the flip
   1 − P ↦ 1 + P; its pole at the touch is the photon s = 1; the flip is a half period, not a symmetry of the zero
   condition; prograde/retrograde. Lean: rows 17–19, 21 (U; 21 intake). Page: geometry.html ("The step from level 3 to
   4", "Prograde and retrograde"). Figures: "The level-3 kernel, piece by piece"; "The term, its twisted copy and their
   mean". The level-4 Wilson-loop certificate (row 20) goes here as an open input, as the page says.
6. **Zeros as modes, the photon, the pair.** ω = −i(ρ − ½); Hecke value 2√ℓ cos(ω log ℓ); photon ω = −i/2; Ω_H; an off-
   line zero as a pair (aligned/anti-aligned); the pair kinematics of `KerrMechanism.ZeroPairKinematics`. Lean: rows
   22–24 (U), 25 (E), and the KM group. Pages: results.html ("The strip as a Kerr rung" with its δ slider),
   zeros.html ("Off the line, a square stops being a square": "Re ĝ(z)² over the strip"), geometry.html ("The walk
   that comes home"). No page draws the Hecke pair's sinh/sin split (gap 4c); a new figure would be needed.
7. **Photon and cusp at the Brandt levels.** One photon outside, every cusp eigenvalue inside; T₂ as Kerr modes; the
   Ramanujan circle of the Ihara roots. Lean: rows 29–30 (U per level). Pages: cusp.html ("Eigenvalues of T₂ at every
   prime level q in the tower", "Ihara roots, u-plane", its "Dictionary" table), levels.html ("T₂ at level q as Kerr
   modes"). Notebook: rh_3d_interactive Scene 2 ("Critical circle with Ihara zeros"); Turok `158` for the exact count.
8. **The rungs as phases.** y_D = tanh(τ_D/2), the Hagedorn point at D = 4, the Polyakov mass; RH ⟺ every confined rung
   definite ⟺ the corner. Lean: row 31 (U), rows 32–33 (E; `KerrPicture` fields). Page: geometry.html ("The rungs as
   phases"). Figures: "The letter count z(y)"; "The Polyakov loop's mass on each rung".
9. **E₈, the golden sheets and the codes on the ladder.** Z_E8 = 240·2^{−s}ζ(s)ζ(s − 3) and the two lines; rung 4 = Z⁴,
   rung 8 = E8; the sheet swap by sevens; the QR/Golay codes and the Leech sheet. Lean: rows 34, 36, 46, 47 (U), 34, 48
   (E). Pages: geometry.html ("The dimensions collapse", "Tracing ζ on E8", "E8's golden sheets"), unfold.html ("One
   picture"), levels.html ("The codes along the ladder"), codes.html (ladder table). Notebook: rh_3d_interactive Scene 1.
10. **The picture equivalent to RH.** `KerrPicture` and `kerrPicture_iff_rh`, field by field, with the doors it names;
    `KerrMechanism` as the part that holds anyway. results.html "The dictionary" (Kerr / RH / E8–Hodge / In Lean) is
    the page that already lays out this split, and its lede is the sentence to keep: "they translate the problem; they
    do not shrink it".
11. **Readings and measurements, kept apart.** The Myers–Perry cell and Kerr/CFT (Turok `24`, `114`–`119`), one_object's
    physical readings (its "Tiers, once" split), and the orbital-frequency runs (orbits.html, with their verdicts and
    "Nothing about RH"), the kerr_235 NEG. Rows 38–45 (P, M). Figures, if any: orbits.html "Mismatch along the ladder"
    and "How close each extremal equal-spin cell comes".

Figures from the notebooks: one_object has only text outputs (its tables in §1, §3, §4, §6, §9 can be typeset as tables);
rh_3d_interactive has no stored outputs, so its five scenes would have to be run in Sage to be used.
