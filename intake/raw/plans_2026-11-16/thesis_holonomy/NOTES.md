# The thesis's reading of the Hawking–Page paper, against the RH record

Tom: "look in the new physics repo and the commits the other agent has been doing on the thesis final on the same
material", then "find other angles for the RH proof".

Tags: **[Lean]** = a theorem of `HorizonWindow.lean` in this folder (name given), **[sealed]** = a statement in the build,
**[thesis]** = stated in the other repository's chapter with its own tag there, **[by hand]** = worked here, not in Lean,
**[reading]** = an interpretation, not tested.

`HorizonWindow.lean`: namespace `RH.HorizonWindow`, 10 theorems, no `sorry`, standard axioms (`lake env lean`, every
theorem's axioms printed); intake, not built. It imports the sealed `Vendor.Whole.Nov16.HawkingPage`.

---------------------------------------------------------------------------------------------------------------------------------

## 0. The source, and what was read

Repository `new-physics` (beside this one), branch `master`, commits `0b1a39cc7` … `63bcca87e`, twenty commits of
2026-11-16 between 11:31 and 14:36, all in `thesis_final/`: the same paper as `../hawking_page/` (hexagon:2611.00175v1)
read against thesis chapters 4 to 14. 4,872 added lines: twelve chapter files, six scripts (Sage, Python, C), one Lean
file (`thesis_final/lean/Framework/Substrate/HagedornGibbsBias.lean`, 43 theorems, ring identities over a commutative
ring, Mathlib only, checked there against another Mathlib pin), and a session log (`thesis_final/agents.md`). The hub
is Chapter 5 §5.5.5, "What the comparison changes", items (i) to (xxviii). That agent's log says the Yang–Mills and RH
material of its chapters 14 to 16 was left to the other repositories, on Tom's steer; so nothing there is aimed at RH.

Read in full: the session log; all twenty commit messages; the Lean file's outline (every statement, no proof bodies);
Chapter 5 items (iv), (ix), (x), (xvii), (xxii), (xxiii), (xxvi); the additions to Chapters 11 and 14.

Not read: Chapter 5 items (i)–(iii), (v)–(viii), (xi)–(xvi), (xviii)–(xxi), (xxiv), (xxv), (xxvii), (xxviii) (known
only through the log's summaries); the additions to Chapters 4, 6, 7, 8, 9, 10, 12, 13; the six scripts; the
uncommitted edits to Chapter 7 in that working tree. Nothing was written in that repository.

## 1. How the two readings join (tested)

`../hawking_page/` reads the weak-coupling half of the paper: letters on `S³`, the free Hagedorn point. Its dictionary
puts the photon rung `D = 4` at the Hagedorn point and makes RH the definiteness of the confined rungs `2 < D < 4`
(**[sealed]** `RH.HawkingPage.rh_iff_confined_rungs`, `rh_iff_strictly_confined_rungs`).

The thesis reads the other half, the gravitational one (item (xxiii)) **[thesis]**. The Schwarzschild black hole in
five-dimensional anti-de Sitter space of radius `R` with horizon radius `ρR` has temperature `2πRT = 2ρ + 1/ρ`. The
adjacency eigenvalue of the 3-regular tree (the Bruhat–Tits tree at the prime 2) at spectral parameter `s` is
`λ(s) = 2^s + 2^(1−s)`, and the Hecke factor of a mode with that eigenvalue is `1 − λt + 2t²`. With `λ = 2πRT` and
`t = ρ` these are one equation: the two roots `2^(s−1)` and `2^(−s)` are the large and the small black hole at that
temperature. Then, line for line:

| the tree at the place 2 | the black hole |
|---|---|
| the critical line `Re s = ½`, the Ramanujan bound `λ = 2√2` | the minimum temperature `T_min = √2/πR`: the two horizons coincide at `ρ = 1/√2` |
| principal series, `λ` real with `λ² < 8` | `T < T_min`: no real horizon; the two roots are a complex pair of modulus `1/√2` |
| complementary series, `½ < s < 1`, `2√2 < λ < 3` | `T_min < T < T_HP`: black holes exist and the gas of particles still dominates |
| the trivial representation, `s = 1`, `λ = 3` | the Hawking–Page temperature `T_HP = 3/2πR`: horizons `R` and `R/2` |
| the functional equation `s ↔ 1 − s`, `t ↔ 1/2t` | the exchange of the small and the large black hole |

The join. In this repository rung `D` is definite when `ζ` has no zero on `Re s = D/4` and `Re s = 1 − D/4`
(**[sealed]** `RH.FoldOrbits.rungDefinite_iff`), and the rung function on its corner line is the Eisenstein series'
constant-term function at the point `D/4` (**[sealed]** `rungDefinite_iff_eisL`). So the rung's spectral parameter is
`s = D/4`, and it has a temperature at the place 2,

    rungTemp D = 2^(D/4) + 2^(1 − D/4).

* **[Lean]** `hecke_factor_split`: at any `p > 0`, `1 − (p^s + p^(1−s)) t + p t² = (1 − p^s t)(1 − p^(1−s) t)`.
* **[Lean]** `rungTemp_four`: the photon rung is at the Hawking–Page temperature, `rungTemp 4 = 3`.
* **[Lean]** `minTemp_lt_rungTemp_iff`: `2√2 < rungTemp D ↔ D ≠ 2`. The rung `D = 2` is the only one at the minimum
  temperature; it is the critical line itself.
* **[Lean]** `rungTemp_lt_three_iff`: `rungTemp D < 3 ↔ 0 < D < 4`.
* **[Lean]** `rungTemp_reflect`: `rungTemp (4 − D) = rungTemp D`; the mirror `D ↦ 4 − D` is the exchange of the two black
  holes, and it carries definiteness (**[sealed]** `RH.HawkingPage.rungDefinite_reflect`).
* **[Lean]** `window_iff`: a rung is strictly between the two temperatures exactly when `0 < D < 4` and `D ≠ 2`: the open
  range `2 < D < 4` and its mirror image.
* **[Lean]** `rh_iff_window_rungs` (door): RH iff every rung strictly between the minimum black-hole temperature and the
  Hawking–Page temperature is definite. It stands on the sealed `RH.KerrComplexTime.rh_iff_corner`,
  `RH.FoldOrbits.rungDefinite_four` and `rungDefinite_reflect`. Its open input is `RungDefinite D` for `2 < D < 4`, the
  same as the three sealed confined-rung doors: this is that range named from the gravitational side, with no side
  condition on `D`, and not a new input.
* **[Lean]** `horizons_coincide_iff`, `rh_iff_zero_horizons_coincide`: at any `p > 1` the two horizons `p^(−s)`, `p^(s−1)`
  of a mode have the same modulus exactly when `Re s = ½`; so RH iff every nontrivial zero's two horizons at the place 2
  have the same modulus. This is RH said per zero; the record already has it as the Satake angle of a zero
  (`dag/STATE.md`, Kerr / scattering row: "the Hecke bound at each zero"; **[sealed]** `isPole_phi_iff`). Nothing to
  compute with.

What the join says. **[reading]**

* The two ends of the paper's phase diagram land on one rung. At zero coupling the transition is the Hagedorn point,
  which is rung 4 in the letter dictionary; at infinite coupling it is the Hawking–Page point, which is rung 4 in the
  tree dictionary. The thesis records that its two readings of the hopping disagree on which side is hot (item (xxiii),
  "Two readings of one axis"); on the rungs they agree on the point and on the range.
* The rung `D = 2` is, in the record, the extremal hole (the two Kerr horizons of the rung coincide,
  **[sealed]** `RH.KerrComplexTime.foldKerr_horizons`), and here the temperature at which the two anti-de Sitter black
  holes are born as a double root. Every zero on the critical line sits there.
* The open range of RH is the complementary series at the place 2: the window in which a black hole exists and does not
  dominate. For cusp forms at a prime level Deligne's theorem empties that window (item (xxiii)(a), Chapter 14
  addendum **[thesis]**); for `ζ` the same emptiness is RH. In the record the Ramanujan bound enters as a hypothesis on
  the Weil form, `weilForm y (heckeW p v) ≤ 4p · weilForm y v` (`RH.Companion.RamanujanBound`, a hypothesis of the sealed
  doors `RH.WiringAuto.door_68`, `door_72`, `door_316` together with `PhotonFreePositivity` and `WeilTriangle`); the
  constant `4p` there is the discriminant `λ² = 4q` at which the black-hole pair is born.

## 2. The angles

Each is given with what the thesis states, what the record already holds (searched in `dag/STATE.md`, `dag/ROUTES.md`,
`dag/INVENTORY.md`, `LIVE_PROOF.md`, `dag/graph.jsonl`, `dag/intake_graph.jsonl` by the words Ihara, Bartholdi,
backtrack, Frobenius, Weil, Plancherel, Kesten, complementary, Satake, tempered, Epstein, Eichler–Shimura, Hagedorn,
Hawking, Ramanujan, Brandt series, Rankin, 3-4-1 / Mertens, Sato), and what a door would stand on and still need.
`compute/INDEX.md` and `dag/triage/` were not searched.

### (A) The window between the two temperatures — tested, §1

Door `rh_iff_window_rungs`. Open input unchanged. Its pieces are the gravitational ones (the horizon equation, the two
temperatures, the exchange of the two black holes), where the sealed doors use the letters.

### (B) All primes at once: the Brandt series — not tested

**[thesis]** item (xxii), a proposal there. Take as words the isogenies themselves. The open words from curve `i` to
curve `j` of degree `n` are counted by the Brandt matrix `B(n)`, and

    G(s) = Σ_n B(n) n^(−s) = ∏_p (I − T_p p^(−s) + p^(1−2s))^(−1).

Its entries are, up to units, the Epstein zeta functions of the degree form on `Hom(E_i, E_j)`. On the constant vector
it is `ζ(s)ζ(s − 1)` (with the level's factor), which is the rung function at `D = 4`; on a cusp form it is `L(f, s)`.
The thesis's own caveat: "nothing here bears on where the zeros are", and no model with these words is written.

Record. The routes through Brandt matrices use one Hecke prime at a time: `rh_of_brandtCert_sites` (intake; open
input the convergence of the Brandt products to `Ξ`, and its row in `dag/STATE.md` says "the across-primes data is
unused"), `rh_of_brandt_banach` (sealed; open input `hbanach`). `LIVE_PROOF.md` records
`BowenLanford.not_tower_of_periodic`: no tower of one-prime determinants reaches `ζ`. The class-number-one case of the
series is sealed: for the Hurwitz order the matrix is one by one and the count at norm `n` is the sum of the odd
divisors (`RH.FourD.card_blocks_of_pos`; `RH.DLadder.Four.ZZ4_eq_zeta`; `RH.HawkingPage.rung_four_is_Z4`). There is no
hit for a Brandt Dirichlet series at a level with more than one class.

Why it is an angle. It is the one object in this material that the one-prime no-go does not cover: every prime is in
it, and its Eisenstein eigenvalue is a rung function exactly. What a door would be: at a prime level, the rung-4
function as the mass-weighted row sum of the Epstein zeta functions of one genus (Siegel's identity), the level-`p`
form of the sealed `ZZ4_eq_zeta`. What it needs that does not exist here: the Brandt matrices `B(n)` at one level for
every `n` in Lean (the record has `B₂(167)` and the certified levels at the Hecke primes it uses). What it would still
not give: a statement about rungs below 4, since the quaternary forms sit at `D = 4`.

### (C) The backtrack family: zeros leaving the circle one at a time — not tested

**[thesis]** item (xvii). Charging one unit per backtrack joins the thesis's two counting functions in one model whose
confined partition function is Bartholdi's zeta, `det(I − zB + κz²)` with `κ = (1 − t)(2 + t)` between 0 and 2. At
`κ = 2` it is the Ihara determinant; at `κ = 0` the free determinant `det(I − zB)`. A cuspidal factor `1 − a z + κz²`
has its zeros on the circle `|z| = κ^(−1/2)` exactly when `|a| ≤ 2√κ`; as `κ` falls the modes leave the circle one at
a time, each at `κ = a²/4`. At level 167 the first leaves at `κ = 1.7415` (`a = 2.639`). At `κ = 1`, reached at
`t = 1/φ`, the determinant is `det(I − zB + z²)`.

Record. `RH.IharaKM` (intake, `plans_2026-11-11/ihara_km/`, `plans_2026-11-15/wilson_cycles/`): the Ihara determinant
as the Kazakov–Migdal integrand and its cycle expansion (Matsuura–Ohta). No hit for Bartholdi or backtrack: the family
between the two ends is not in the record.

Against the rungs. **[by hand]** The Euler factor of rung `D` at a prime `p` is `(1 − t)(1 − p^(D/2−1) t)` with
`t = p^(−w)`, so the coefficient of `t²` is `p^(D/2−1)`: at `p = 2` it runs from 1 at `D = 2` to 2 at `D = 4`. The open
range of RH is the stretch of the backtrack family between its golden point `κ = 1` and its Ihara end `κ = 2`. On the
graph side a level's largest cuspidal eigenvalue gives the smallest such rung at which all its modes are still on the
circle, `D = 2 + 4 log₂(a_max/2)`: 3.60 at level 167. Since the eigenvalues fill `[−2√2, 2√2]` as the level grows
(Serre; cited in the thesis), that rung tends to 4. So the finite levels' counterpart of a zero-free strip closes onto
the line `Re s = 1` in the limit. That agrees with the record's finding that positivity at finite levels does not carry
to the limit (`LIVE_PROOF.md` §8: `photon_limit`, `deep_bridge`, `brandt_sos`, `flow_entropy`), and it is the same
obstruction seen from this side, not a way round it. The match is partial: Bartholdi's Eisenstein factor is
`1 − 3z + κz²` and the rung's is `(1 − t)(1 − κt)`; they agree only at `κ = 2` (the thesis notes that only the Ihara end
has the gravitational form). No door is proposed. A Lean statement of the Bartholdi determinant would extend
`RH.IharaKM`.

### (D) The holonomy is the Frobenius: point counts — not tested

**[thesis]** item (xxvi). By Eichler–Shimura the pencil at level 167 is
`det(I − tB₂ + 2t²) = (1 − t)(1 − 2t) L(t)` with `L` the Frobenius polynomial of `X₀(167)` over `𝔽₂` on `H¹`; the three
cohomological degrees are the large black hole, the matter modes and the small black hole; Poincaré duality is the
exchange of the two black holes and Weil's theorem is the Ramanujan bound. Point counts over `𝔽_{2^k}`:
`2, 20, 8, 36, 42, 62, 114, 356`; and `Tr B₂(p) + #X₀(p)(𝔽₂) = 6` at every level checked. Both were computed there from
Hecke traces, twice, not from a model of the curve.

Record. Weil for curves is sealed (`RH.P2M.WeilConjectures.weil_conjectures_curves`, `pencil_hodge_of_eichler`). The
Eichler–Shimura step is a door with a point-count input, `RH.EsTower.WireStacks.eichlerCorrespondence_of_pointCountLe`
(intake, `plans_2026-11-12/weil_eichler_stacks/`); its input `EichlerShimuraPointCountLe` needs `X₀(q)` modulo `ℓ` as a
scheme, which is not formalised.

The angle. The thesis's counts are numerical instances of that door's input at `q = 167`, `ℓ = 2`. They do not
discharge it: the missing piece is the scheme, not the numbers. A count made on the curve itself (pairs of an elliptic
curve over `𝔽_{2^k}` and a Frobenius-stable line in its 167-torsion, plus cusps) would be independent of the Hecke
side and would be a receipt for the identity, if Tom wants one registered.

### (E) The measure on holonomies and the positivity of traces — not tested

**[thesis]** item (xxvi). The spherical Plancherel measure of the tree at `p` is the Haar measure of `SU(2)` times one
adjoint letter of fugacity `1/p`: the paper's matrix model at `N = 2`.

Record. Serre's measure is in as a measured fact (`2026-11-12_breathing_ladder_2`, Part B; `2026-11-12_born_exact`,
negative for convergence to the Weil form). The closed form as a letter model is not.

Against RH. **[by hand]** In the paper the weight of a letter in a holonomy `U` is `|tr Uⁿ|² ≥ 0`. With prime letters
and `U = diag(1, n^(−it))` that weight is `2 + 2cos(t log n)`, and its square is `2(3 + 4cos + cos 2·)`: the classical
3-4-1 inequality is the positivity of `|tr U|⁴`. With `N` phases the same positivity is
`Σ_{j,k} log ζ(σ + i(t_j − t_k)) ≥ 0` for `σ > 1`. At `σ = ½`, with the archimedean term added, that quadratic form in
the holonomy's density is the Weil form on a window, and its positivity is RH: the sealed
`RH.Counting.B.rh_iff_floor_ge_flips`, and the sealed doors `RH.HawkingPage.rh_iff_flips_le_oneLoopFloor` and
`rh_iff_primeTrace_le_oneLoop`. So this angle returns to an input the record already names; it adds the statement that
the paper's letter weight and the 3-4-1 inequality are one positivity.

### (F) Per zero — tested, §1

`rh_iff_zero_horizons_coincide`. RH said again; listed so it is not proposed twice.

## 3. What in the thesis does not bear on RH

By the log's summaries and the items read: the quartic coefficient `b` on isogeny graphs (items (xii), (xiv), (xv),
(xviii), (xix)), the count 42 as hypermultiplets (xvi), the three resolvents (xx), the lepton and `α` readings (viii),
(xxi), (xxiii)(c), the dimension-zero letters (xxiv), the near-BPS ensemble (xxv), colour (xxvii), (xxviii). The paper's
`b < 0` is still used by no Lean statement here. The single-trace counts at 167 were tested there for structure and
found level-specific (item (ix)).

## 4. Not done

* (B), (C), (D), (E) are not in Lean. No run was made; no receipt.
* The unread parts of the thesis additions (§0) may hold more; Chapter 12's additions and Chapter 4 §4.5.2d are the
  likeliest.
* `compute/INDEX.md` and `dag/triage/` were not searched for earlier runs of these ideas.
* No comparison door by door with `dag/ROUTES.md` §2.
