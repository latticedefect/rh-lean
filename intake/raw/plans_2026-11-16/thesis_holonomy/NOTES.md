# The thesis's reading of the Hawking–Page paper, against the RH record

Tom: "look in the new physics repo and the commits the other agent has been doing on the thesis final on the same
material", then "find other angles for the RH proof".

Tags: **[Lean]** = a theorem of `HorizonWindow.lean`, `BrandtSeries.lean`, `LightCone.lean` or `LetterConvergence.lean` in this
folder (name given), **[sealed]** = a statement in the build,
**[thesis]** = stated in the other repository's chapter with its own tag there, **[by hand]** = worked here, not in Lean,
**[reading]** = an interpretation, not tested.

`HorizonWindow.lean`: namespace `RH.HorizonWindow`, 10 theorems, no `sorry`, standard axioms (`lake env lean`, every
theorem's axioms printed); intake, not built. It imports the sealed `Vendor.Whole.Nov16.HawkingPage`.

`BrandtSeries.lean` (Tom: "Brandt series"): namespace `RH.BrandtSeries`, 21 theorems, same checks; §2 (B). It imports
the sealed `Vendor.Whole.Nov12.CertTowerGap` and the frozen tower and rung statements.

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

### (B) All primes at once: the Brandt series — built (`BrandtSeries.lean`)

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
divisors (`RH.FourD.card_blocks_of_pos`; `RH.DLadder.Four.ZZ4_eq_zeta`; `RH.HawkingPage.rung_four_is_Z4`). There was no
hit for a Brandt Dirichlet series at a level with more than one class. What the record did have, and what the file is
built on: the frozen structure `RH.BrandtTower p` (`Definitions/Def_RH_BrandtTower_Tower.lean`), which carries a Hecke
matrix `T n` for every `n` with coprime multiplicativity, the Hecke recursion at primes away from the level, the photon
law `T n · photon = σ₁(n) · photon` for `n` prime to the level, and the level involution `T p` with
`T (p m) = T p · T m`; the sealed `RH.BrandtTower.T_level_pow_mul`; and the sealed towers
`RH.CertTower.tower11`, `tower13`, `tower167`.

What is proved. `BrandtSeries.lean`: namespace `RH.BrandtSeries`, 21 theorems, no `sorry`, standard axioms
(`lake env lean`, every theorem's axioms printed); intake, not built.

* **[Lean]** `T_photon_all`: for every tower and every `n ≥ 1`, the level's multiples included,
  `T n · photon = c_p(n) · photon` with `c_p(n)` the sum of the divisors of `n` prime to `p` (`photonCoeff`). The
  record had this at primes (`T_photon`) and away from the level (the structure's field). Steps: `n = p^e m` with
  `p ∤ m`; `T (p^e m) = (T p)^e · T m` (sealed); the level involution fixes the photon (`level_pow_photon`); and the
  divisors of `p^e m` prime to `p` are the divisors of `m` (`photonCoeff_pow_mul`).
* **[Lean]** `hasSum_term_awayFrom`: for any `q ≥ 1` and `Re s > 2`, the Dirichlet series of `n ↦ n·[q ∤ n]` is
  `(1 − q^(1−s)) ζ(s − 1)`. This is the step of the sealed `ZZ4_eq_zeta` with 4 replaced by any modulus; `conv_eq`:
  `c_p = 1 * (n·[p ∤ n])` as a Dirichlet convolution.
* **[Lean]** `photon_hasSum`: for every tower at level `p` and `Re s > 2`,

      Σ_n n^(−s) · (T n · photon) = ζ(s) (1 − p^(1−s)) ζ(s − 1) · photon.

  The photon is an eigenvector of the Brandt series, every prime in it at once, and the eigenvalue is the same function
  at every level up to the one factor `1 − p^(1−s)`.
* **[Lean]** `rowSum_hasSum`: every row of the series sums to that function: for each class `i`,
  `Σ_n n^(−s) Σ_j T n i j = ζ(s)(1 − p^(1−s)) ζ(s − 1)`.
* **[Lean]** `eisEigen`, `eisEigen_eq`, `photon_hasSum_rung`: the eigenvalue is `(1 − p^(1−s)) · rungM 4 s`, the rung
  function of the photon rung times the level's factor. At `p = 2` with one class this is the sealed Hurwitz / `ℤ⁴`
  identity; here it holds at every prime level and any number of classes.
* **[Lean]** `hasSum_of_eigen`, `eigen_hasSum`: a simultaneous eigenvector of the `T n` with eigenvalues `a(n)` is an
  eigenvector of the series with eigenvalue the Dirichlet series of `a`, wherever that converges. So on a cusp vector
  the series is that vector's `L`-function. No continuation and no bound on `a` is proved; convergence is a hypothesis.
* **[Lean]** `photon_hasSum_tower11`, `photon_hasSum_tower167`: the statement at the sealed towers. Those towers carry
  the certified Brandt matrix at the prime 2 and the certified involution at the level; at primes `ℓ ∤ 2q` their cusp
  part is a stand-in (`2√ℓ`), as their own docstring says. The photon statement is exact on them because the photon law
  is exact; the cusp side of those two towers is not the true one.
* **[Lean]** `zeta_ne_zero_of_neg`: `ζ` has no zero with `−1 < Re < 0`, from the sealed `rungDefinite_of_gt_four` and
  `rungDefinite_iff` (the rungs `4 < D < 8`). `levelFactor_zero`: `1 − p^(1−s) = 0` forces `Re s = 1`.
* **[Lean]** `rh_iff_eisEigen_zeros` (door): for a prime `p`, RH iff every zero of `eisEigen p` with `0 < Re s < 2` has
  `Re s = ½`, `1` or `3/2`. The three lines are the zeros of `ζ(s)`, of the level's factor, and of `ζ(s − 1)`. It
  stands on the sealed `RH.FoldOrbits.rh_iff_strip`, `rungDefinite_of_gt_four`, `rungDefinite_iff`.

What it is and is not.

* The strip `0 < Re s < 2` is the strip of the functional equation `s ↔ 2 − s` of a quaternary form; the middle line
  `Re s = 1` is rung 4's own corner line, where the rung is definite (**[sealed]** `rungDefinite_four`) and where the
  level puts its own zeros. The zeros of `ζ` sit on the two lines a half to either side. **[reading]**
* The door's open input is RH: the zeros of `eisEigen p` with `0 < Re s < 1` are the zeros of `ζ(s)`. The other two
  lines and the emptiness of the rest are proved. It is RH restated on the eigenvalue of the series, with every prime
  in the object; it does not move the zeros.
* The series is proved equal to `eisEigen p` for `Re s > 2` only. `eisEigen` is defined on the whole plane through
  `riemannZeta`; the continuation of the series itself (through the theta function of the genus) is not built.
* The tower is the frozen abstract structure. Its entries are not shown to be representation numbers of quaternary
  forms, so "the rung-4 function is the mass-weighted sum of the Epstein zeta functions of one genus" (Siegel) is not
  proved here; what is proved is the row-sum identity for any tower. **[reading]** for the Epstein form.
* Nothing here is below rung 4: the quaternary forms sit at `D = 4`.
* What would make it differ from the one-prime routes: the pairing of the series with a cusp vector (the series is then
  that vector's `L`-function times a fixed projector, and at a zero of `ζ` the photon part of the series vanishes and
  only the cusp part is left); and the functional equation through the level involution `T p`. Neither is built.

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

## 3. The light cone, and the theorem that pins zeros to it (`LightCone.lean`)

Tom: "cones rigitity therom is begging on the light cone to solve"; "I put connes rh paper in literature"; "I thought
maybe that was yM but in the thsies work they talked abotu the cone rigity light cone result"; "maybe the commits from
that agent is better".

`LightCone.lean`: namespace `RH.LightCone`, 8 theorems, no `sorry`, standard axioms (`lake env lean`, every theorem's
axioms printed); intake, not built. It imports the sealed `Theorems.Thm_RH_ConnesVS_theorem_6_1`.

### 3.1 What was found, and where

* **The light cone, in the thesis** (`new-physics/thesis_final/13_engagements_open_conclusions/chapter.md`, "The
  spin-factor light cone — RH and YM are one Jordan-algebra statement", Sage receipts 104, 105 there) **[thesis]**. Each
  Brandt eigenvalue `λ` is sent to the quadratic `q u² − λ u + 1`; the product of its roots is `1/q` for every eigenvalue;
  its discriminant `(λ/q)² − 4/q` is called the light-cone form: positive for the photon, negative for cuspidal modes
  (roots on the circle `|u| = 1/√q`), zero on the null cone `|λ| = 2√q`, the Ramanujan edge. "Graph-RH is light-cone
  confinement." This is the quadratic of §1 (the Hecke factor, the two horizons).
* **The light-cone result, in the other agent's commits** (`new-physics`, commit `ab6ea1673` of 2026-11-15 17:42,
  `ym_gap/YMGap/Boost.lean` and `LorentzGap.lean`; Lean, read here: the header, the statement and proof of
  `belowGap_forwardCone_cover`, the statements of `hasMassGap_of_energy_gap` and `hasMassGap_iff_energy_gap`; the rest
  of the two files not read) **[thesis]**. A nonzero momentum of the closed forward cone with `p² < Δ²`, the light cone
  `t = r` included, either has energy below `Δ` or is carried there by a boost (`e^θ = Δ/(t + r)` gives energy
  `(Δ + (t² − r²)/Δ)/2 < Δ`). With positive energy and the Lorentz invariance of the energy–momentum measure, an energy
  gap is therefore a mass gap: nothing sits on the light cone or anywhere below the mass shell. That file's own caveat:
  it converts one form of the gap into the other and produces no gap.
* **No theorem named "cone rigidity" was found** in those commits or in the thesis chapters. The record has the phrase
  once, as Tom's, on the `flow_entropy` run of 2026-10-29 (`LIVE_PROOF.md` §8, negative: along the abscissa the form is
  a step function, so there is no flow, and "constant ⇒ cone point" was false on that run). `ym_gap/YM/Pert/Rigid/` is a
  folder of the vendored Yang–Mills Lean and was not opened.
* **Connes's paper** (`literature/papers/2602.04022v1.pdf`, "The Riemann Hypothesis: Past, Present and a Letter Through
  Time", arXiv:2602.04022, 5 February 2026; pages 1 to 34 read, the reference list not read). The word "rigidity" does
  not occur in it. The theorem that forces zeros onto the line is its Theorem 6.1 (with van Suijlekom): for a real
  distribution on `[0, L]` whose quadratic form is lower bounded with lowest spectral value a simple isolated eigenvalue
  and even eigenfunction `η`, every zero of `η̂` is real. The letter: the Weil form restricted to test functions supported
  in `[1, 13]` uses the primes up to 13 only; the transform of its minimiser has zeros agreeing with the first 50 zeros
  of `ζ` to between `2.6·10⁻⁵⁵` and `10⁻³`; by Theorem 6.1 those approximating zeros are on the critical line, modulo
  the lowest eigenvalue being simple and even; what is not known is that they converge to the zeros of `ζ` as the
  support grows, after which Hurwitz's theorem would give RH. Its §6: `Ξ` is the Fourier transform of `k = ℰ(h)`,
  `ℰ(f)(u) = u^(1/2) Σ f(nu)`, `h` the combination of the Hermite functions `h₀`, `h₄` with vanishing integral
  (Fact 6.2); the prolate functions `h_{0,λ}`, `h_{4,λ}` give `k_λ = ℰ(h_λ)` on `[λ⁻¹, λ]`, and `k̂_λ → Ξ` uniformly on
  closed substrips of `|Im z| < ½`, the difference on `Im z = α` bounded by `c λ^(−1/2−α)(1 − 2α)⁻¹` (Fact 6.4); the
  smallest eigenvalue `ε(λ)` of the Weil form's operator falls like `1 − χ₂(λ)`, exponentially in `λ²` (Figure 1).
  Remaining steps (its §6.6): the smallest eigenvalue of the Weil form is simple with even eigenvector; `k_λ` is close
  enough to the minimiser. Its §7: the archimedean trace formula `W_∞(f) = log(TW) f(1) + Trace(ϑ(f)(1 − P_T − P̂_W))`,
  the Sonin-space lower bound (Theorem 7.1), the semilocal trace formula with the primes of `S`.

Record. All of the paper's route is already here: Theorem 6.1 is sealed (`RH.ConnesVS.theorem_6_1`, with
`rh_iff_realRooted_approximants`, `allLevels_iff_rh`); the Hurwitz step is the ground-state doors
`RH.ConnesVSQuad.Wire.riemannHypothesis_of_density_ground_states` and
`RH.ConnesVSQuad.GroundLimit.riemannHypothesis_of_weil_ground_states_envelope` (intake); their open inputs in
`dag/STATE.md` are H2 (a spectral gap above the lowest value), H3 (even trial vectors close to the ground state) and
`hconv` (the ground states' transforms converge to `Ξ`), which are the paper's two remaining steps and its "what we do
not know". Prolate functions have been run against the door: its form does not commute with a prolate operator
(`2026-11-12_sturm_commutator`), and the door's states are prolate harmonics whose band is not the gap
(`2026-11-12_prolate_harmonics`). The earlier paper's note is `literature/papers/connes2025quadraticforms.md`. Not in
the record: Fact 6.4 with its rate, and the explicit approximant `k_λ = ℰ(h_λ)` as a candidate for `hconv`.

### 3.2 What is proved

Light-cone coordinates. At a prime `p` the two horizons are `p^(s−1)` and `p^(−s)`, with product `1/p`. Put
`u = p^(s−½)`, `v = p^(½−s)`: `uv = 1`, a shift of `Re s` by `θ / log p` is the boost `u ↦ e^θ u`, `v ↦ e^(−θ) v`, the
invariant mass is 1 and the energy is `(u + v)/2 = (p^s + p^(1−s))/(2√p)`. The imaginary part of `s` turns `u` and `v`
by opposite phases: a rotation, where the real part is a boost.

* **[Lean]** `lam_re_im`: with `A = p^σ`, `B = p^(1−σ)`, `φ = τ log p`,
  `p^s + p^(1−s) = (A + B) cos φ + i (A − B) sin φ`.
* **[Lean]** `re_half_iff_confined`: for real `p > 1`, `Re s = ½` iff `p^s + p^(1−s)` is real with square at most `4p`.
  This is the thesis's "light-cone confinement" for a single mode, as an equivalence at one prime: no boost, a pure
  rotation. Reality alone does not give it (a real `s` has a real eigenvalue); the bound alone does not (when
  `cos φ = 0`, off the line, the eigenvalue is imaginary and its square is negative).
* **[Lean]** `rh_iff_zeros_confined`: RH iff every nontrivial zero is confined at the place 2. RH said per zero, as
  `rh_iff_zero_horizons_coincide` of §1.
* **[Lean]** `lam_real_eq_cosh`: for real `σ`, `p^σ + p^(1−σ) = 2√p · cosh((σ − ½) log p)`: the energy of a unit mass
  at rapidity `(σ − ½) log p`. So rung `D` (`σ = D/4`) is the boost of rapidity `(D − 2)/4 · log p`; the rung `D = 2`
  is the rest frame, and the photon rung has `e^θ = √p`. **[by hand]** for the rung sentence.
* **[Lean]** `rest_frame`: for real `σ` and `p > 1` the energy is at least the mass `2√p`, with equality exactly at
  `σ = ½`. This is the equality case, the one statement here that is a rigidity in the plain sense: energy equal to
  mass forces the rest frame.
* **[Lean]** `lightCone_cover`: the covering step of the other agent's theorem, in the plane. For `u, v ≥ 0` with
  `uv < Δ²`, the light cone `uv = 0` included, some boost `u ↦ c u`, `v ↦ v/c` brings the energy `(u + v)/2` below `Δ`.
* **[Lean]** `connes_zeros_confined` (door piece): under the hypotheses of the sealed `theorem_6_1`, every zero `z` of
  the ground state's transform gives a mode `s = ½ + i z` that is confined to the light cone at every prime. This is
  Connes's theorem stated on the light cone: at every level where the lowest value is simple with even eigenvector, the
  approximating zeros are at rest at every place.

### 3.3 What the light-cone result would need here, and does not have

The Yang–Mills statement works because the energy–momentum measure is invariant under boosts: a gap seen in one frame
is then a gap in every frame, and a point of the cone that a boost carries into the gap has null measure. In the plane
of the two horizons a boost is a shift of `Re s`. The zeros of `ζ` are not carried to zeros by a shift of `Re s`, so
that invariance is not available and the theorem does not transport as it stands. **[by hand]** What is available:

* the reflection `Re s ↦ 1 − Re s` (the functional equation; the exchange of the two horizons; `rungDefinite_reflect`):
  a single boost-reversal, not the group;
* the rung ladder, which is the family of boosted frames: all rungs in `(4θ, 4]` definite iff `ζ` is zero-free above
  `θ` (**[sealed]** `rungs_definite_iff_zeroFree`). In these words RH is "definite in every frame between rest and the
  photon's", which is `rh_iff_window_rungs` again;
* a different rapidity at each prime: a zero with `Re ρ = β` has rapidity `(β − ½) log p` at `p`, so an off-line zero is
  boosted without bound along the primes and a zero on the line is at rest at all of them. **[by hand]** No statement
  in the record uses this growth in `p`.

So the two results sit like this. Connes's theorem is the one that pins: it gives rest at every place, for the
approximants, at each level where its hypothesis holds. The light-cone covering is the one that would spread a gap from
one frame to all, and the invariance it rests on is what the zeros of `ζ` do not have. The open inputs are unchanged:
H2, H3 and `hconv` for the route through Theorem 6.1.

### 3.4 The convergence candidate: Fact 6.4 and the prolate approximant (`LetterConvergence.lean`)

Tom: "Yes, Fact 6.4"; "you had a convergence candidate that was more promosing".

`LetterConvergence.lean`: namespace `RH.Letter`, 12 theorems at this commit and 20 after §3.5, no `sorry`, standard axioms (`lake env lean`, every
theorem's axioms printed); intake, not built. It imports the sealed `RH.ConnesVS.theorem_6_1`,
`RH.Hurwitz.hurwitz_ne_zero`, `RH.Thesis.Xi.xi_zero_iff`, `RH.Shot.riemannZeta_ne_zero_of_real`,
`RH.FoldOrbits.rh_iff_strip`.

The idea. The route through Theorem 6.1 has one input that is about a limit: `hconv`, the ground states' transforms
converge to `Ξ` (`dag/STATE.md`, Connes–van Suijlekom row). The record's doors ask it on the whole half plane
`Re s > ½`. The letter gives something to converge *through*: explicit functions `k_λ`, built from two prolate
functions, whose transforms do converge to `Ξ` on the open strip `|Im z| < ½` (its Fact 6.4, stated there with a
rate). Then `hconv` splits into two statements of different kinds:

1. Fact 6.4: `k̂_λ → Ξ` on closed substrips. A statement about prolate and Hermite functions; no primes in it.
2. Closeness: the ground state's transform at level `x` is close to `k̂_λ`, `λ = √x`, locally uniformly on the half
   strip. This is where the primes are.

The strip `|Im z| < ½` in the variable `z` is the critical strip `0 < Re s < 1` in `s = ½ + i z`; its half
`½ < Re s < 1` is enough for the Hurwitz step, since `ξ(1 − s) = ξ(s)`.

Stated, not proved (the paper's objects, in my formalisation; the paper states Facts 6.2 and 6.4 without proof and
fixes `h_λ` only up to a scalar):

* `Xi z = ξ(½ + i z)`; `scaleSum` (the map `ℰ(f)(u) = u^(1/2) Σ f(nu)`); `hRiemann u = (π/2) u² (2πu² − 3) e^(−πu²)`;
  `kRiemann = ℰ(h)`; `mellinLine k z = ∫₀^∞ k(u) u^(iz) du/u`.
* `Fact62`: `Ξ(t) = mellinLine kRiemann t` for real `t`.
* `IsProlate lam χ f`: `f` supported in `[−lam, lam]`, even, continuous there, and reproduced up to `χ` by the Fourier
  transform cut to the interval. `IsLetterApprox lam hl`: `hl` is a nonzero combination with vanishing integral of the
  two such functions with the largest positive eigenvalues (the paper's `h_{0,λ}`, `h_{4,λ}`: the eigenvalue of
  `h_{2m,λ}` has sign `(−1)^m`). `kLam`: `ℰ(h_λ)` on `[λ⁻¹, λ]`. `IsLetterTransform lam G`: `G` is the transform of
  such a `k_λ` times a nonzero scalar. The scalar is my reading of "up to a multiplicative scalar".
* `ConvergesOnSubstrips G`: `G lam → Ξ` uniformly on every closed substrip `a ≤ Im z ≤ b` of `|Im z| < ½`.
  `LetterFact64`: there is a family of letter transforms that converges on substrips (Fact 6.4, first sentence).
  `RateOnLines G`: on `Im z = α` the difference is at most `C λ^(−1/2−α)/(1 − 2α)` (second sentence). The rate is
  stated and used by nothing: a constant for each line does not by itself give uniformity on a substrip.

Proved:

* **[Lean]** `xi_one_sub`: `ξ(1 − s) = ξ(s)`. `rh_of_xi_ne_zero_halfStrip`: if `ξ` has no zero with `½ < Re s < 1`, RH
  (on the sealed `rh_iff_strip`, `xi_zero_iff`).
* **[Lean]** `riemannHypothesis_of_half_strip_limit`: the Hurwitz step on the half strip. Functions differentiable and
  without zeros on `½ < Re s < 1` that converge to `ξ` locally uniformly there give RH. On the sealed
  `RH.Hurwitz.hurwitz_ne_zero` (any open connected set), with `ξ(3/4) ≠ 0` from the sealed
  `riemannZeta_ne_zero_of_real`. The record's sealed door of this kind asks convergence on all of `Re s > ½`; this one
  asks it only where Fact 6.4 gives it.
* **[Lean]** `tendsto_half_strip`: uniform convergence on every closed substrip is locally uniform convergence on the
  half strip. `tendsto_of_close`: functions close to a convergent family converge to its limit.
  `tendsto_of_convergesOnSubstrips`: Fact 6.4 in the variable `s`, along any `lam k → ∞` (`Xi_rotate`:
  `Ξ(−i(s − ½)) = ξ(s)`).
* **[Lean]** `riemannHypothesis_of_fact64` (door): a family `G` that converges on substrips, and functions `F k`
  differentiable and without zeros on the half strip with `F k − G (lam k) → 0` locally uniformly there, give RH.
* **[Lean]** `ne_zero_of_real_zeros`: a function with only real zeros gives, in the variable `s`, a function without
  zeros off the critical line.
* **[Lean]** `riemannHypothesis_of_theorem61_and_fact64` (door): the same with `F k` the rescaled transforms of the
  ground states of the sealed `theorem_6_1` at levels `k` (its hypotheses H1, H2, H3 at each level), each multiplied by
  a function of `s` without zeros on the half strip (corrected in §3.5: it was a constant).

What each door still needs.

* `ConvergesOnSubstrips G` for a family of letter transforms: Fact 6.4. The paper states it and points to "the
  classical estimates on the convergence of the prolate wave functions towards the Hermite–Weber function"; no proof
  is in the paper. To prove it here: the prolate functions as objects (existence, the two top eigenvalues), the
  convergence of `h_{0,λ}`, `h_{4,λ}` to `h₀`, `h₄`, and Fact 6.2. None of that is in Mathlib or the record.
* `hclose`: the ground state's transform is close to `k̂_λ` on the half strip. The paper's own remaining step ("it
  still remains to show that `k_λ` is a sufficiently good approximation of `θ_x`, `λ = √x`"); its evidence is
  numerical (its reference [25] and Figure 1: the smallest eigenvalue falls like `1 − χ₂(λ)`).
* H1, H2, H3 at each level (the lowest value simple with even eigenvector): the paper's other remaining step; the
  record has the even bottom at level 2 and the odd sector bounds (`RH.DoorH3.*`), numerically true at every computed
  level.
* `hdiff`: the rescaled transform of the ground state is differentiable on the half strip. A hypothesis here; the
  record's door gets it from `differentiable_ftOn01` for transforms of functions on `(0, 1]`.

What is and is not gained. Under RH the door's hypotheses can be met trivially (take `F k = ξ`), so it is not empty,
and all its content is in which functions are close. What the split gains is that the limit statement no longer
mentions the ground states: `hconv` was "an eigenvector of a matrix built from primes converges to `Ξ`", and is now
"that eigenvector is close to a function built from two prolate functions", with the passage to `Ξ` a separate
statement with no primes. The record has two measurements that bear on closeness and were made for a different
question: the door's form does not commute with a prolate operator (`2026-11-12_sturm_commutator`), and the door's
states are prolate harmonics whose band rises with the level (`2026-11-12_prolate_harmonics`). Neither measured the
distance between the ground state and `ℰ(h_λ)`. That distance, level by level, is the number this candidate turns on;
it has not been computed here.

### 3.5 Second look, and the shot: closeness from a gap and a trial energy

Tom: "have a second look at the math you made and take a shot", "in lean".

`LetterConvergence.lean` now has 20 theorems (same checks). What follows is in that file unless tagged otherwise.

**Second look. One error of mine, which the record's doors share.** The sealed Theorem 6.1 speaks of `ftl2 ξ`, the
transform on `[0, 1]` (`ftOn01 g z = ∫₀¹ g(t) e^(−izt) dt`). A ground state with even coefficients is symmetric about
`t = ½`, so `ftOn01 g (w) = e^(−iw/2) · C(w)` with `C` the centred transform. On the critical line the factor has
modulus 1. Off it, at `w = σ · (−i(s − ½))`, it is `e^(−σ(s−½)/2)`: not a constant in `s`. My door
`riemannHypothesis_of_theorem61_and_fact64` had a constant `c k` in front of `ftl2`; with that, its closeness
hypothesis could not hold. **[by hand]** If the centred transforms converge to a limit that is nonzero at two points
`s₁`, `s₂` of different real part, and `c_k e^(−σ_k(s−½)/2) C_k(s)` converges at both to nonzero values, then
`e^(−σ_k Re(s₁−s₂)/2)` converges to a nonzero number, so `σ_k` stays bounded; the levels cannot go to infinity. The
door is corrected: `c k` is now a function of `s` without zeros on the half strip. The record's intake doors
`riemannHypothesis_of_weil_ground_states`, `_limit` and `_envelope` (`plans_2026-11-10/wire_connes/`,
`plans_2026-11-12/ground_state_door/`) have a constant `c k` in front of `ftOn01` in the same way; their `hconv` has the
same difficulty. They are not changed here. The measurement `2026-11-12_door_ground_states` that found "`Ξ` times an
envelope" was on the line, where the factor is a phase. The run to be registered should use the centred transform.

**Second look. What Fact 6.4 is.** **[by hand]** The transform of `ℰ(f)` is
`∫₀^∞ u^(1/2) Σ f(nu) u^(iz) du/u = ζ(½ + iz) · ∫₀^∞ f(u) u^(1/2+iz) du/u`: the summation map puts `ζ` itself in front.
So `k̂_λ` is `ζ(½ + iz)` times the transform of `h_λ`, up to the cut to `[λ⁻¹, λ]`. The approximants carry the zeros of
`ζ` by construction, wherever those are; Fact 6.4 holds whether or not RH does. Nothing about the place of the zeros
is in it. All of that is in the other half: that the minimiser of the form built from the primes up to `x` is close to
this function. If `ζ` had a zero off the line, `k̂_λ` would nearly vanish at a point off the real axis while the ground
state's transform has only real zeros (Theorem 6.1), so they could not be close near that point. The closeness is where
RH is.

**Second look, the rest.** The statements of `HorizonWindow.lean`, `BrandtSeries.lean` and `LightCone.lean` were read
again against their notes; no change. In `LetterConvergence.lean` the formalisation of the prolate functions and the
scalar in `IsLetterTransform` remain my reading of the paper.

**The shot.** The closeness is a statement about entire functions on a strip. It follows from two numbers at each
level.

* **[Lean]** `gap_closeness`: a symmetric form `B` on a real inner product space, a unit eigenvector `θ` of eigenvalue
  `ε`, and the gap `B(w, w) ≥ (ε + δ)‖w‖²` on the orthogonal complement of `θ`. Then for every `v`,
  `δ · ‖v − ⟨θ, v⟩θ‖² ≤ B(v, v) − ε‖v‖²`. (Write `v = aθ + w`; the cross terms vanish because `θ` is an eigenvector.)
* **[Lean]** `trial_close`: if moreover `B(v, v) ≤ (ε + η)‖v‖²`, then `‖v − ⟨θ, v⟩θ‖ ≤ √(η/δ) ‖v‖`. A trial vector
  whose energy is within `η` of the bottom is within `√(η/δ)` of the ground state.
* **[Lean]** `tendsto_zero_of_bound`: functions bounded on a set by numbers tending to zero converge to zero locally
  uniformly there.
* **[Lean]** `riemannHypothesis_of_gap_and_trial` (door). At each level `k`: such a form with eigenvector `θ k`, bottom
  `ε k`, gap `δ k > 0`; a trial vector `v k` with energy excess `η k`, not orthogonal to `θ k`; a transform, linear in
  the vector, bounded on the half strip by `Mbar k` times the norm; the transform of `θ k` differentiable and without
  zeros on the half strip (what Theorem 6.1 gives); the transform of `v k` equal to the letter's approximant at
  `lam k`. If the approximants converge to `Ξ` on closed substrips (Fact 6.4) and

      Mbar k · √(η k / δ k) · ‖v k‖ → 0,

  RH holds. The closeness hypothesis is gone; in its place are the gap and the trial energy.

What `Mbar` is. **[by hand]** For the centred transform of a function supported in `[−ℓ, ℓ]` (`ℓ = log λ`),
`ĝ(s) = ∫ g(x) e^((s−½)x) dx`, Cauchy–Schwarz gives `|ĝ(s)| ≤ ‖g‖₂ · (∫ e^(2(Re s−½)x) dx)^(1/2) ≤ ‖g‖₂ · √(2ℓ) · e^(ℓ/2)`
for `Re s < 1`. So `Mbar = √(2 λ log λ)`, and the door's condition is

      (η / δ) · λ log λ → 0      (with `‖v‖` bounded).

On a closed substrip `Re s ≤ b < 1` the bound is `√(2ℓ) · λ^(b−½)`, so for locally uniform convergence
`η/δ = O(1/λ)` is enough; the door as proved uses the bound on the whole half strip. This Cauchy–Schwarz step is not in
Lean.

What kind of condition this is. It is relative (the excess against the gap), it is a power of `λ`, and it does not
ask the bottom `ε` to be positive: nowhere in the door is the sign of `ε k` used. Theorem 6.1 gives real zeros for a
simple even bottom of either sign. Whether `η/δ` falls like `1/λ` has not been computed; the paper's Figure 1 is about
`ε` itself against `1 − χ₂`, not about the gap.

**The other use of the same data, and why it is worse.** Positivity at a level, directly:

* **[Lean]** `temple`: for a symmetric operator `A` with eigenvector `θ` of eigenvalue `ε₁ ≤ ε₂` and
  `⟨Aw, w⟩ ≥ ε₂‖w‖²` on the orthogonal complement, `‖Av‖² − (ε₁ + ε₂)⟨Av, v⟩ + ε₁ε₂‖v‖² ≥ 0` for every `v`
  (Temple's inequality: `(A − ε₁)(A − ε₂) ≥ 0`).
* **[Lean]** `bottom_nonneg_of_trial`: a vector `v` with `⟨Av, v⟩ < ε₂‖v‖²` and `‖Av‖² ≤ ε₂⟨Av, v⟩` gives `ε₁ ≥ 0`.
  `form_nonneg_of_bottom`: then the form is nonnegative on every vector.
* **[Lean]** `riemannHypothesis_of_temple` (door): a family of such operators, each with such a trial vector, whose
  forms bound the Weil form of every window of zero pole moment from below up to any `η > 0`, gives RH (on the sealed
  `RH.Thesis.PhotonFree.zeta_ne_zero_of_photonFree`).

This asks one trial vector per level and no limit. **[by hand]** But its condition `‖Av‖² ≤ ε₂⟨Av, v⟩` is in the graph
norm, and it asks the residual of the trial vector to be of the size of the bottom itself: writing `v = aθ + w`, it is
`‖Aw‖² − ε₂⟨Aw, w⟩ ≤ a² ε₁ (ε₂ − ε₁)`, and the left side is positive for any part of `w` above `ε₂`. With `ε₁` falling
faster than exponentially in the level (`2026-11-01_widen_budget`: `9.45·10⁻⁴`, about `10⁻⁷`, about `3·10⁻¹²` at
levels 3, 4, 5), that is a certificate of ever finer precision at each level: the obstruction the record already has
(`dag/STATE.md`, "Why levels cannot be pushed one by one to the end"). The route through the gap and Hurwitz asks for a
power of `λ` relative to the gap, and no sign.

What is still open, exactly.

1. Fact 6.4 (`ConvergesOnSubstrips` for the letter's transforms): stated, not proved. No primes; needs the prolate
   functions as objects.
2. At each level, a simple bottom with even eigenvector and a gap `δ` (the record's H2, H3).
3. `(η/δ) · λ log λ → 0` for the trial vector `ℰ(h_λ)`: not computed (registered 2026-11-17 as
   `compute/receipts/2026-11-17_trial_energy/`, the form evaluated on the function itself; not run).
4. The realisation: an inner product space and transform at each level for which the trial vector's transform is the
   letter's approximant and the ground state's transform is the one of Theorem 6.1, with the bound `Mbar`.

The run to register measures 2 and 3: at each level the two lowest values of the even sector, the energy of the
normalised `ℰ(h_λ)`, the ratio `η/δ` against `1/(λ log λ)`, the `L²` distance to the ground state against `√(η/δ)`, and
the centred transforms off the line.

### 3.6 The run: how close the ground state is to the letter's trial function

Tom: "Yes, register it", "Yes, run it". Receipt `compute/receipts/2026-11-16_letter_trial_distance/` (proposal registered in
`ab4dda0a1`, generator and amendment 1 in `d743113a7`, both before any computation). All numbers below are from that
receipt.

What was measured. At the 201 stored levels `x = 1.5 … 4` of `2026-11-12_door_ground_states` (rung 1, `ζ`): the `L²`
distance `d(x)` between the normalised trial function `K_x = ℰ(h_λ)` of the letter and the line of the stored ground
state of the door's form; `D = d · √(√x log x)`, the door's `Mbar · d`; the difference `E` of the two centred transforms
at 93 points of the half strip (`Re s ∈ {0.6, 0.75, 0.9}`, height 0 to 30); and `R`, the distance of the trial
function's transform from `ξ` on those points (Fact 6.4). The energy excess `η` was not measured (the trial function has
jumps of size about `e^(−πx)`, and its energy is small only through a cancellation a truncated basis loses); the distance
is what the door uses.

Result (registered verdict: positive on both parts; six controls pass).

| x | d | D | E | R |
|---|---|---|---|---|
| 1.5 | 1.2·10⁻¹ | 8.5·10⁻² | 8.1·10⁻² | 0.47 |
| 2 | 1.4·10⁻² | 1.4·10⁻² | 7.5·10⁻³ | 0.25 |
| 2.5 | 2.1·10⁻³ | 2.5·10⁻³ | 1.5·10⁻³ | 0.17 |
| 3 | 1.1·10⁻³ | 1.5·10⁻³ | 9.4·10⁻⁴ | 0.13 |
| 3.5 | 1.0·10⁻³ | 1.6·10⁻³ | 9.2·10⁻⁴ | 0.11 |
| 4 | 7.8·10⁻⁴ | 1.3·10⁻³ | 6.8·10⁻⁴ | 0.092 |

* The ground state of the form built from the primes up to `x` is the letter's prolate function to about one part in a
  thousand from level 3 on, and its transform agrees with the trial function's to the same accuracy off the line. The
  ground state is even at every level.
* The fitted slope of `log d` over `[2, 4]` is `−4.6`, of `log D` `−3.8`. Post hoc, outside the verdict: almost all of
  the fall is before level 3. On `[3, 4]` `d` moves between `3·10⁻⁴` and `1.1·10⁻³` without a clear trend (it rises
  between consecutive levels 60 times out of 160 on `[2, 4]`). This is not the accuracy of the stored vectors: the
  80-function ground states of the earlier run are within `1.5·10⁻⁵`, `2.4·10⁻⁶`, `4.2·10⁻⁶` of the 64-function ones at
  `x = 2, 3, 4`.
* `R` falls slowly, `0.25 → 0.13 → 0.092` at levels 2, 3, 4. So on this range the half of the convergence input that
  has the primes in it is the close one, and Fact 6.4, the half with no primes, is the slow one.
* The least energy excess compatible with the distance, `η_min = δ d²`, is `3·10⁻⁴` to `4·10⁻⁴` of the bottom value at
  levels 3 to 4: far below what the gap bound alone allowed (`√(μ₁/μ₂)` is about `0.05`).

What it says for the door. `riemannHypothesis_of_gap_and_trial` needs `D → 0` as the level grows without bound. The run
shows `D` small (about `10⁻³`) and fallen by a factor of about 60 from level 1.5 to level 3; it does not show `D` still
falling from 3 to 4. The stored ground states stop at level 4. Whether the fall resumes, or `d` has a floor near
`10⁻³`, needs ground states at higher levels (the earlier pipeline at more digits).

**[reading]** Why `R` is slow while the zeros agree. The transform of `ℰ(h_λ)` is `ζ(½ + iz)` times the transform of
`h_λ`, up to the cut. Its zeros are those of `ζ` from the first factor; `R` measures the second factor against the
transform of the Hermite function, which is the Γ-factor of `ξ`. So the trial function's transform is `ξ` times an
envelope that tends to 1 slowly. This is the "`Ξ` times a smooth envelope" seen on the line in
`2026-11-12_door_ground_states`.

Found by control C6: with the paper's `h` and `ξ`, the transform of `k = ℰ(h)` is `ξ/4` (to `3·10⁻⁵⁰` in the ratios, and
by hand: `ζ(s) ∫ h(u) u^(s−1) du = (1/8) s(s−1) π^(−s/2) Γ(s/2) ζ(s)`). The Lean `Fact62` had no factor; corrected to
`Xi t = 4 * mellinLine kRiemann t`.

### 3.7 The pointwise door: one level, one point, no limit

Tom: "what are some new routes and paths we can explore door and progress", then "Pointwise door".
`LetterConvergence.lean` now has 27 theorems (same checks).

The idea. At a zero of `ζ` the transform of a function of the form `ℰ(f)` vanishes, because it is `ζ(s)` times the
transform of `f`. The ground state's transform does not vanish off the line (Theorem 6.1). So at a point `s` off the
line, if the two are closer than the ground state's transform is large, `s` is not a zero. One level and one point: no
limit over levels, no convergence to `Ξ`, so Fact 6.4 is not used.

Record. This door's shape is already in the sections route: intake `RH.Sections.zeta_ne_zero_of_close`
(`plans_2026-11-14/sections/Sections.lean`): for a strip `(a, b) ⊆ (0, 1)`, a point `s` of it, any `f` and a section `S`
with `(1/(2(σ−a)) + 1/(2(b−σ))) · ‖S − f‖² < |𝓜f(s)|²`, `ζ(s) ≠ 0`; with `mellin_bound` (evaluation of the Mellin
transform is bounded by the strip's norm) and `hasMellin_section_of_zeta_eq_zero`. There the sections are the span of
the dilates of the periodized Gaussian, and the function used was the Gaussian itself
(`zeta_ne_zero_of_section_close_xi`; door `riemannHypothesis_of_dist_xi`; measured in `2026-11-14_ward_sections`: the
certificate reaches height 6.74 at `P = 10⁶`, and "a zero at height `γ` moves the distance by `e^{−πγ/2}` only"). I
described this door on 2026-11-16 as new before reading that file; what is added here is narrower, and is the list
below.

Proved.

* **[Lean]** `zeta_ne_zero_of_close_at`: if `S = ζ(s) · M` and `‖F − S‖ < ‖F‖`, then `ζ(s) ≠ 0`. The section is any value
  of the form `ζ(s) · M`: it need not come from the Gaussian's dilates, so `ℰ` of a compactly supported function is
  allowed once its transform is known to have that form.
* **[Lean]** `zeta_ne_zero_of_level_close`: the level form. A transform at `s`, linear in the vector and bounded by
  `Mbar` times the norm; a trial vector `v` whose transform, up to a tail `τ`, is `ζ(s) · M`; any vector `θ` and real
  `a`. If `Mbar · ‖v − aθ‖ + |τ| < |a · Tθ|`, then `ζ(s) ≠ 0`.
* **[Lean]** `zeta_ne_zero_of_gap_trial_at`: the same with the distance bounded by `trial_close`: a simple bottom with
  gap `δ`, energy excess `η`, and `Mbar · √(η/δ) · ‖v‖ + |τ| < |⟨θ, v⟩ · Tθ|`.
* **[Lean]** `rh_of_zeta_ne_zero_halfStrip`; `rh_iff_pointwise`: RH iff at every point of the half strip some `F` is
  closer to some `S = ζ(s) · M` than its own size. The pair may be chosen point by point (under RH take
  `F = S = ζ(s)`), so this equivalence is RH said again. The content of the route is in taking `F` and `S` from one
  level for a whole region.
* **[Lean]** `prod_abs_re_le_norm`, `abs_im_pow_le_norm`: a product over real roots is, at `z`, at least the product of
  the distances of `Re z` to the roots, and at least `|Im z|` to the number of roots.

What the door does not use, and what makes its right side usable. Logically the door does not need Theorem 6.1: the
strict inequality already forces `Tθ ≠ 0`. What Theorem 6.1 gives is that the right side cannot vanish off the line,
and more: **[by hand]** the transform `F` of an even real function of compact support with only real zeros is
`F(0) ∏(1 − z²/x_k²)`, so `|F(x + iy)| ≥ |F(x)| ∏(1 + y²/(x − x_k)²)^(1/2)`: its size off the line is bounded below by
its values and zeros on the line. In Lean only the finite product is proved (the two lemmas above); the infinite
product is not.

What it still needs.

1. The identity for the trial function: the transform of `ℰ(h_λ)` over all of `(0, ∞)` is `ζ(s)` times the transform
   of `h_λ`, for `0 < Re s < 1` (Müntz's formula; it is why `h_λ` must have vanishing integral). Not in Lean for a
   compactly supported function; the record has it for the periodized Gaussian (`hasMellin_periodizedReg`). The tail
   `τ` is the part of `ℰ(h_λ)` below `λ⁻¹`, cut off by the window.
2. The transform realised on a space at the level, with its bound `Mbar` (by hand: `√(√x log x)` for `L²` of the
   window).
3. The inequality itself, at every point of the half strip, at some level.

How far the `L²` distance alone reaches. With the run's numbers, `Mbar · d` is about `1.3·10⁻³` at levels 3 to 4, so the
inequality with the `L²` bound in place of the difference can hold only while the transform exceeds about `10⁻³` of its
size at height 0. Measured (§3.8): on `σ = 0.75` that is up to height 13.75 to 20.25 at levels 2 to 4, and on
`σ = 0.55` up to 14.0 at level 4, where it stops at the dip of the transform beside the first zero. (An estimate by
hand from the Γ-factor's decay `e^{−π|τ|/4}` gave height about 8; it was wrong, the transform falls more slowly off the
line.) With an `L²` distance alone the door stops near the first few zeros: the same wall as the sections route's
`e^{−πγ/2}`.

What would change that. The zeros of the two transforms agree to about the size of the bottom value (`10⁻¹²` at level
4, the margin law of `2026-11-12_door_ground_states`) while the `L²` distance is `10⁻³`. That is what one would see if
the two transforms differ by a smooth factor close to 1 and not by an additive error: `Tθ = (1 + ε(s)) · T K̂` with `ε`
small and without zeros. Then `|a Tθ − T K̂| = |ε| |T K̂|` is small relative to `|Tθ|` at every height where `|ε| < 1`,
and the door's inequality holds there whatever the Γ-factor does. Measured in §3.8: the mismatch has that form on the
stored levels, up to the height the grid reaches.

### 3.8 The run: the mismatch is a factor (`2026-11-16_letter_envelope_reach`)

Tom: "Yes, register it", "Yes, run it". Registered before computing (proposal `d037f4b09`, generator and amendment 1
`15901272e`); verdict positive, five controls pass. Objects: the 201 stored rung-1 levels `x = 1.5 … 4`;
`F = ⟨K_x, θ_x⟩ · Tθ_x`, the ground state's centred transform; `S = ζ(s) · M_λ(s)`, the transform of the whole `ℰ(h_λ)` by
Müntz's formula, `M_λ` in closed form from the Legendre coefficients; `r = |F − S|/|F|`, the door's quantity;
`ε = F/S − 1`; lines `σ = 0.55, 0.6, 0.75, 0.9`, heights 0 to 30 by 0.25. Control C3 checks Müntz's formula numerically
at level 2 (the windowed transform plus the tail below the window equals `ζ(s) M_λ(s)` to `1.2·10⁻⁵`).

What it found, on `σ = 0.75` unless said.

* Where `r < 1` fails first, it is at the grid point after a zero of `ζ`: 14.25 or 14.5 (37 levels), 21.25 or 21.5
  (37), 25.25 (17), after `γ₁ = 14.13`, `γ₂ = 21.02`, `γ₃ = 25.01`. As the level rises the reach steps from one zero to
  the next: a level's inequality holds up to the first zero its ground state does not carry.
* From level 2.6375 up (110 of 201 levels) there is no failure up to height 30. The fourth zero is at 30.42, above the
  grid: the reach of these levels is the grid's cap, not a measurement. The registered hypothesis that the reach grows
  with the level held only as 30 = 30.
* The mismatch scales with the transform. At level 4 and height 30, `|F|` is `10^−5.24` of its largest value and
  `r = 0.050`: the difference is about `3·10⁻⁷` of that value, against about `10⁻³` allowed by the `L²` distance.
  Over the levels 3.5 to 4, `r < 0.1` holds up to height 29.5 or 30.
* The factor is not constant: at level 4, `max |ε|` up to heights 5, 10, 14, 20, 30 is `5.8·10⁻⁴`, `4.0·10⁻³`,
  `8.6·10⁻³`, `1.9·10⁻²`, `5.2·10⁻²`; over levels 3.5 to 4 the value up to height 30 is between `0.026` and `0.141`.
* Under 1 is not close: at the levels that have only just stopped failing, `r` at height 30 is `0.69` (level 2.75) and
  `0.51` (level 3).

What it does not say. It is computed with `ζ` itself, on a grid, off the critical line, at levels up to 4 and heights
up to 30. The door needs the inequality at every height at some level; every level below 2.64 fails at a zero it does
not carry, and the levels above were not followed past the third zero. Nothing here bounds `ε` without knowing the
zeros: a bound on `|ε|` at a level is what the pointwise door would need in place of the `L²` distance, and no
statement of the record gives one.

## 4. What in the thesis does not bear on RH

By the log's summaries and the items read: the quartic coefficient `b` on isogeny graphs (items (xii), (xiv), (xv),
(xviii), (xix)), the count 42 as hypermultiplets (xvi), the three resolvents (xx), the lepton and `α` readings (viii),
(xxi), (xxiii)(c), the dimension-zero letters (xxiv), the near-BPS ensemble (xxv), colour (xxvii), (xxviii). The paper's
`b < 0` is still used by no Lean statement here. The single-trace counts at 167 were tested there for structure and
found level-specific (item (ix)).

## 5. Not done

* (C), (D), (E) are not in Lean. No run was made; no receipt.
* (B): the continuation of the series, the Epstein form of the entries, the pairing with cusp vectors and the functional
  equation through the level involution are not built; the sealed towers' cusp side at odd primes is a stand-in.
* The unread parts of the thesis additions (§0) may hold more; Chapter 12's additions and Chapter 4 §4.5.2d are the
  likeliest.
* `compute/INDEX.md` and `dag/triage/` were not searched for earlier runs of these ideas.
* No comparison door by door with `dag/ROUTES.md` §2.
* §3.4: Fact 6.4 and Fact 6.2 are stated, not proved. §3.6: the distance is measured on levels 1.5 to 4 only; ground
  states beyond level 4 are not computed. §3.8: the grid stops at height 30, below the fourth zero; the reach of the
  levels from 2.64 up is not measured.
* §3: the paper's reference list, the rest of `Boost.lean` and
  `LorentzGap.lean`, and `ym_gap/YM/Pert/Rigid/` were not read; the PDF Tom added is untracked and has no literature note.
