# glued_genus — the gluing picture as one Lean object

`GluedGenus.lean` (namespace `RH.GluedGenus`, Mathlib only) states the gluing Z₂ → E8 → Leech as a genus of even
unimodular lattices over all places at once. `GenusHalfStep.lean` joins it to the record's Brandt-level shape
(`YangMills.HalfStepFamily`). `E8Holonomy.lean` closes the open field for rank 8: `globalHolonomy_rank8`.
`UnitaryTransfer.lean` is the skeleton from the genus to Galois representations through definite unitary groups, with
the descent as the named hypothesis `QuadraticDescent` (`NODES.md`). `Congruence691.lean` takes the open inputs of rank
16 as hypotheses and shows what follows: Ramanujan's 691 congruence. `FrobBridge.lean` joins grh-compact's Chebotarev
(ported in `grh_port/`) to our Frobenius elements. `IndexTwo.lean` is the extension from `Gal(ℚ̄/ℚ(√-D))` to
`Gal(ℚ̄/ℚ)`, `Intertwiner.lean` produces its `B` for irreducible representations (Brauer–Nesbitt, Schur), and
`Invariance.lean` proves the trace invariance it needs, from Chebotarev. `Designs.lean` and its receipt measure how round
each glued object is. No file has a `sorry`.

Build: `sh intake/raw/plans_2026-12-12/glued_genus/build.sh`, about 100 s cold. Outputs: `GluedGenus.out`,
`GenusHalfStep.out`, `E8Holonomy.out`, `UnitaryTransfer.out`, `Congruence691.out`, `IndexTwo.out`, `FrobBridge.out`,
`Intertwiner.out`, `Invariance.out`. `Designs.lean` (Mathlib only, about 15 minutes) runs on its own into `Designs.out`. The last step
needs the port built (`grh_port/build.py`, about 4 minutes cold; `build.sh` runs it when its output is missing). Modules go in `.lake/glued_genus_scratch/`, and `WalkEntropy`,
`LatticeClasses` go in `.lake/intake_build_ymnewer/` when missing.

| piece | Lean | status |
|---|---|---|
| the object: classes `ι`, `rank`, `aut i` (= \|Aut\|), `nbr p i j` (Kneser `p`-neighbours of class `i` in class `j`), `theta i n` (vectors of norm `2n`) | `structure RH.GluedGenus` | data |
| mass `∑ 1/\|Aut i\|` | `mass` | definition |
| gluing operator at `p` | `heckeAt G p` (matrix of `nbr p`) | definition |
| Siegel's product `\|B_{n/2}\|/n · ∏_{j<n/2} \|B_{2j}\|/(4j)` | `siegelMass n` (Mathlib's `bernoulli`) | definition |
| reciprocity `nbr p i j · \|Aut j\| = nbr p j i · \|Aut i\|` | `BalancedAt G p`, `Balanced G` | definition |
| common eigenvector of all `T_p` | `IsHeckeEigen G f a` | definition |
| real Frobenius in `Gal(ℚ̄/ℚ)` | `IsFrobeniusAt σ p` | definition |
| continuous `ℓ`-adic representation with those traces | `HasGaloisRep n a` | definition |
| **global holonomy, the one open field** | `GlobalHolonomy G` | `Prop`; proved for rank 8, open for rank 16 |

The structure is data. Lean checks the arithmetic on the numbers. It does not check that they count lattices: that comes
from the receipt below and the literature.

## Proved (kernel-checked; `#print axioms` = `propext, Classical.choice, Quot.sound` for all 20 of `GluedGenus.lean` and all 5 of `GenusHalfStep.lean`)

- `bernoulli_two_eq` … `bernoulli_fourteen_eq`: B₂ = 1/6, B₄ = −1/30, B₆ = 1/42, B₈ = −1/30, B₁₀ = 5/66,
  B₁₂ = −691/2730, B₁₄ = 7/6, each by `decide +kernel` (the method of `RH.LeechLock.bernoulli_twelve`; the
  `norm_num [bernoulli, bernoulli'_def]` route hit max recursion in the other session's quick test).
- `siegelMass_eight : siegelMass 8 = 1/696729600`, `siegelMass_sixteen : siegelMass 16 = 691/277667181515243520000`.
- `mass_rank8 : mass rank8 = siegelMass 8` (E8, |Aut| = |W(E8)| = 696729600).
- `mass_rank16 nbrOdd : mass (rank16 nbrOdd) = siegelMass 16` (E8⊕E8 with 2·696729600², D16⁺ with 2¹⁵·16!).
- `balanced_rank8` (one class), `balancedAt_rank16_two` (the measured `T_2` below satisfies reciprocity).
- `hecke_rank16_two_const`: `T_2 (1,1) = 32895 (1,1)`; `hecke_rank16_two_cusp`: `T_2 (405,−286) = 1800 (405,−286)`.
  (405/286 = |Aut E8⊕E8| / |Aut D16⁺|, so (405, −286) is mass-orthogonal to the constants.)
- `isHeckeEigen_rank8`: the constant is an eigenvector at every prime with eigenvalue `e8Neighbours p = 1+p+⋯+p⁶+p³`.
- `globalHolonomy_rank8_iff : GlobalHolonomy rank8 ↔ HasGaloisRep 8 (e8Neighbours ·)`: in rank 8 the open field is
  one concrete statement.
- `isFrobeniusAt_iff`: for prime `p`, `IsFrobeniusAt σ p` ↔ some prime `Q` of the algebraic integers over `p` has
  `σ x − x^p ∈ Q` for every algebraic integer `x`. `algebraMap_restrictToZbar`: the restriction is the Galois action.
  `HasGaloisRep.congr`: `HasGaloisRep` reads `a` only at primes.

`GenusHalfStep.lean` (5 theorems, same three axioms; `GenusHalfStep.out`):
- `toHalfStepFamily G p q hward hbal`: a genus at `p` whose classes all have `q + 1` neighbours, with reciprocity at `p`,
  is a `YangMills.HalfStepFamily` (counts `nbr p`, masses `1/|Aut|`; reciprocity is Eichler's `balance`). So the genus and
  the Brandt levels are one kind of object, and the family's `walk`, `contracts` and `ThetaLifts`' theta pairing apply.
- `ward_rank16_two`, `rank16Two`: rank 16 at 2 is such a family with `q + 1 = 32895`.
- `not_ramanujan_rank16_two`: its `HalfStepFamily.Ramanujan` (the `GL₂` bound `2√q`) fails: `(405, −286)` is mass-zero
  with eigenvalue 1800, and `1800² > 4 · 32894`. This is where the Brandt shape stops fitting. The yardstick for a tempered
  `SO₁₆` parameter at 2 is `2⁷ · 16 = 2048`, and 1800 is inside it. Its Arthur parameter is still non-tempered ([7] and
  [4]); that shows at other primes or in the other Hecke operators, not in this one number.
- `one_le_e8Neighbours`, `ward_rank8`, `rank8At`, `ramanujan_rank8`: rank 8 is a half-step family at every `p`, and the
  bound holds (one class, so the only mass-zero vector is 0).

## Computed (receipt `compute/receipts/2026-12-12_glued_genus_neighbours/`, VERDICT positive)

Generator `compute/sage/glued_genus_neighbours/glued_genus_neighbours.py` (proposal block written before the run;
uncommitted at the run, as `RUN.md` says). It builds E8 (Cartan matrix), E8⊕E8 and D16⁺ (D16 plus the glue
(½,…,½)). Every 2-neighbour is formed as `L_x + ℤ x/2` (x·x ≡ 0 mod 8), checked even unimodular, and classified by the
number of components of its root system (2 means E8⊕E8, 1 means D16⁺). Run time 351 s.

| measured | value | used in Lean |
|---|---|---|
| \|Aut E8\|, \|Aut E8⊕E8\|, \|Aut D16⁺\| (pari `qfauto`) | 696729600, 970864271032320000 = 2·696729600², 685597979049984000 = 2¹⁵·16! | `rank8.aut`, `rank16.aut` |
| 2-neighbours of E8 | 135, all E8 | `e8Neighbours 2 = 135` |
| `T_2` in rank 16, rows/cols (E8⊕E8, D16⁺) | [[14670, 18225], [12870, 20025]] (rows sum to 32895) | `nbr16Two` |
| reciprocity n(i,j)\|Aut j\| = n(j,i)\|Aut i\| | holds (18225·\|Aut D16⁺\| = 12870·\|Aut E8⊕E8\|) | `balancedAt_rank16_two` |
| eigenvalues of `T_2` | 32895, 1800 | `hecke_rank16_two_*` |
| theta counts at norms 2, 4, 6 | E8: 240, 2160, 6720; both rank-16 classes: 480, 61920, 1050240 | `theta` fields (240σ₃, 480σ₇) |

Rank 24 (not in Lean): `siegelMass 24 = 1027637932586061520960267/129477933340026851560636148613120000000` ≈ 7.93678e−15
(quick test, Sage `bernoulli`; matches the other session's Python value).

### Quick tests from the other session, rerun here (`scratch/`, outputs `scratch/*.out`)

Copied unchanged from that session's scratchpad after reading them end to end. Each file's first line says where it came
from. Rerun 2026-12-12; the numbers below are as measured.
- `turyn.py`: three copies of the [8,4,4] Hamming code (`hammingGens = [15, 60, 240, 170]`) side by side give the E8³
  code {0:1, 4:42, 8:591, 12:2828, 16:591, 20:42, 24:1}; with Turyn's twist they give Golay's {0:1, 8:759, 12:2576,
  16:759, 24:1}.
- `icosian_leech.sage`, `twist_rational.sage`: the icosian ring is E8 under the form f(a + bφ) = a applied to the
  quaternion trace pairing. It has 600 elements of quaternion norm 2: 480 (all using √5) glue three copies into Leech
  (196560 vectors of norm 4, no roots); the 24 √5-free ones and the other 96 √5 ones do not. One Leech twist is
  h = (φ⁻² + i − φ²k)/2.
- `hilbert_theta.sage` then `hilbert_analyse.sage` (run in the same folder; the second loads `hilbert_theta.sobj`):
  plain-glued minus golden-glued theta over ℚ(√5) is 360 × a unit-invariant ideal function. Its diagonal restriction is
  720Δ at norms 2, 4, 6, its normalized values at (2), (3), (√5), 𝔭₁₁, 𝔭₁₁′, 𝔭₁₉, 𝔭₁₉′ are 20, 90, −90, 252, 252, −220,
  −220, and the weight-6 Hecke relations hold at (4), (5), (2√5), (6). FFT rounding margins are 0.013 and 0.033.
  `hilbert_analyse.sage` stops with a TypeError at its last step (comparison with the newform); `dn_check.sage` does
  that comparison and all five values match the lift of the weight-6 level-5 newform with χ₅ (b(2)² = −44,
  coefficients in ℚ(√−11)).
- Seen in passing, not examined: a((6)) = 1800 in the Hilbert computation equals the rank-16 `T_2` cusp eigenvalue 1800.

`E8Holonomy.lean` (8 theorems, same three axioms; `E8Holonomy.out`): the open field, closed for rank 8.
- `frob_rootOfUnity`: a Frobenius element at `p` (Mathlib's `IsArithFrobAt` form) raises every root of unity of order
  prime to `p` to the `p`-th power.
- `cycChar_frob`: so the `ℓ`-adic cyclotomic character (Mathlib's `cyclotomicCharacter`, continuous by
  `cyclotomicCharacter.continuous`) is `p` at every Frobenius element at `p ≠ ℓ`.
- `diagCyc ℓ k`, `continuous_diagCyc`, `trace_diagCyc_frob`: the representation `σ ↦ diag(χ(σ)^{k i})` into `GL_n(ℚ̄_ℓ)`;
  it is continuous, with trace `∑ᵢ p^{k i}` at Frobenius.
- `diagCyc_e8`, `hasGaloisRep_e8`: with `k = (0,1,2,3,4,5,6,3)` the trace is `e8Neighbours p`.
- **`globalHolonomy_rank8 : GlobalHolonomy rank8`.** Every eigen-system of the rank-8 gluing is the Frobenius traces of
  a continuous 8-dimensional `ℓ`-adic representation of `Gal(ℚ̄/ℚ)`. That is the open field, closed for rank 8. It rests
  on the data being right: `e8Neighbours p` is the neighbour count (cited, measured at `p = 2`).
- `eigenvalue_rank8`: an eigen-system of the rank-8 gluing has eigenvalue `e8Neighbours p` at every prime.

## The `theta` fields against the record's theta results (linked, not duplicated)

- Rank 8, `240 σ₃(n)`: `RH.Thesis.PackingE8` (`intake/raw/plans_2026-11-01/packing/E8Theta.lean`, built copy
  `Vendor/Whole/Nov01/E8Theta.lean`):
  - `e8Count_zero`, `e8Count_one` count the actual E8 vectors (1 and 240, kernel enumeration);
  - `E4_coeff`: `a_n(E₄) = 240 σ₃(n)`; `weight4_eq_smul_E4`, `cuspForm_weight4_eq_zero`;
  - `e8_theta_eq_E4_of_modular`: `e8Count n = 240 σ₃(n)` for all `n`, given the modularity `H` of the E8 theta series,
    which is not in Lean.
  So `rank8.theta` agrees with E8's counts in Lean at `n = 0, 1`, and at every `n` under `H`. The receipt measures `n ≤ 3`.
- Rank 16, `480 σ₇(n)`: `Doubling.qExpansion_E8_eq` (`plans_2026-10-31/doubling`: `E₈ = 1 + 480 Σ σ₇(n) qⁿ`) and its
  `σ₇ = σ₃ + 120 Σ σ₃σ₃` (so `E₄² = E₈`). With `H`, `θ_{E8⊕E8} = θ_{E8}² = E₄² = E₈`. That D16⁺ has the same series is
  the one-dimensionality of `M₈`; it is cited, and the receipt measures it for `n ≤ 3`.
- Rank 24 (no instance here): `RH.LeechLock.theta_coeff` at `k = 12` with `leechForm_eq_thetaLeech` gives
  `691 r_Leech(n) = 65520 (σ₁₁(n) − τ(n))`, the `theta` of the Leech class in a rank-24 instance.
- A Lean join of these to the instances (for example `rank8.theta 0 1 = e8Count 1`) needs `E8Theta`'s import, the vendored
  FLT closure, built first. Not done.

## Cited, not checked here

- Kneser's neighbour method; the Smith–Minkowski–Siegel mass formula in general (checked here only at ranks 8, 16, and
  24 numerically). Reciprocity in general (derivation: count neighbour pairs (L, M) weighted by 1/|Stab|; measured here
  at p = 2, rank 16).
- `e8Neighbours p` = number of isotropic lines of the split 8-dimensional quadratic space over 𝔽_p, which is the number
  of p-neighbours of E8. Measured at p = 2 only.
- theta = 240σ₃ (E8) and 480σ₇ (rank 16, both classes: weight-8 level-1 forms are one-dimensional). Measured for n ≤ 3.
- Chenevier–Lannes, *Automorphic forms and even unimodular lattices*: the rank-16 parameters [15]⊕[1] and
  Δ₁₁[4]⊕[7]⊕[1], recalled from memory, not checked against the book. They predict 1800 =
  τ(2)(1+2+4+8) + (2⁴+⋯+2¹⁰) + 2⁷, and the receipt measures 1800. Deligne's ℓ-adic representations of Δ.

## Open: `GlobalHolonomy`

`GlobalHolonomy G := ∀ f a, IsHeckeEigen G f a → HasGaloisRep G.rank a`, where `HasGaloisRep n a` says: there are a prime
`ℓ`, a group homomorphism `ρ : Field.absoluteGaloisGroup ℚ →* GL_n(ℚ̄_ℓ)` that is continuous, and a finite set `S`, with
`trace ρ(σ) = a p` for every prime `p ∉ S` and every `σ` with `IsFrobeniusAt σ p`.

Why it is not vacuous:
- The group is Mathlib's absolute Galois group of ℚ, with its Krull topology. It is not an abstract group with chosen
  elements.
- The Frobenius elements are the real ones: Mathlib's `AlgHom.IsArithFrobAt` on the algebraic integers
  (`integralClosure ℤ ℚ̄`), reached through `galRestrict`. `isFrobeniusAt_iff` unfolds it to σx ≡ xᵖ mod Q.
  The trace condition is universal over every Frobenius element at p.
- Coefficients are `PadicAlgCl ℓ` (ℚ̄_ℓ with Mathlib's spectral norm), and `ρ` must be continuous. Without continuity the
  statement is weak. G_ℚ^ab ≅ Ẑ^×; the Frobenius classes there are independent modulo the (algebraic) sum of the
  inertia groups; ℂ^× is divisible. So an abstract character can send each Frobenius class to any nonzero value. This is
  an argument on paper, not a Lean check.
- The dimension is the rank. That is what Chenevier–Lannes' standard parameter twisted by ε^{rank/2−1} supplies:
  rank 8 gives ⊕_{j=0}^{6} εʲ ⊕ ε³, with trace 1+p+⋯+p⁶+p³.

Frobenius elements in this form exist densely: `FrobBridge.chebotarev_frob` says every nonempty open set of
`Gal(ℚ̄/ℚ)` contains an `IsFrobeniusAt σ p` with `p` outside any finite set. So the trace clause is not empty, and the
traces of a representation in `HasGaloisRep` are determined everywhere by `a` (`trace_eq_of_frob`).

What the Lean does not give:
- The rank-16 operators at odd primes are the input `nbrOdd`, so `Balanced (rank16 _)`, `IsHeckeEigen (rank16 _)` and
  `GlobalHolonomy (rank16 _)` depend on it.
- Eigenvalues are rational (`f : ι → ℚ`, `a : ℕ → ℚ`). That covers ranks 8 and 16. A genus whose Hecke eigenvalues are
  irrational has no rational eigenvector for them and would need a coefficient field.

Over a function field this field is what a shtuka supplies (Drinfeld, V. Lafforgue). Over ℚ, for the orthogonal genera
of ranks 8 and 16, it comes from Arthur, Chenevier–Lannes and Deligne, which are not in Lean. The record's own shtuka, the
FLT tree's Čerednik–Drinfeld theorem (Frobenius on the supersingular places = the Brandt matrix), applies to the quaternion
genus `brandtGenus`; see "The shtuka on the quaternion genus" below.

## The shtuka on the quaternion genus (`BrandtGenus.lean`, `ShtukaJoin.lean`; Tom: "Join the shtuka")

The record's shtuka is `CerednikDrinfeld.ssFrobMatrixC_apply_eq_classSetHeckeMatrix_primeHeckeSet_of_forall_toValuationSubring_eq_comap_moduliPlace`
(`Vendor/FLT/Theorems/`). Take the definite quaternion algebra `ℍ[ℚ, a, b]` ramified exactly at `q'` and `∞`, an Eichler
order `R` of level `N`, and a matching `e` of the class set of `R` with the supersingular places of the modular function
field of level `N` in characteristic `q'`. The theorem says Frobenius on those places equals the class-set Hecke matrix at
`q'`. That is Frobenius = Hecke on a finite set of classes, which is the shape of `GluedGenus`.
- **`brandtGenus R`** (`BrandtGenus.lean`, 2 theorems, standard axioms): the class set of an order `R` as a `GluedGenus`.
  - The classes are `ClassSet (R̂^×)`. The weights are the record's `classWeight`, which is `|O_i^×| / 2`.
  - `nbr p` is the Brandt matrix `classSetHeckeMatrix (R̂^×) (primeHeckeSet R p)`.
  - `theta i n` counts the elements of reduced norm `n` in the order of class `i`.
  - The rank is 2, the dimension of the Galois representations of the Brandt eigen-systems (Eichler–Shimura). The
    lattice rank of the norm form is 4.
  - `heckeAt_brandtGenus`: the gluing operator at `p` is the Brandt matrix read in `ℚ`. `mass_brandtGenus`: the mass is
    `∑ 1/classWeight`, Eichler's mass.
- **`frob_eq_heckeAt_brandtGenus`** (`ShtukaJoin.lean`): under the Čerednik–Drinfeld hypotheses, and with the class set
  finite, the Frobenius matrix on the supersingular places, re-indexed by `e`, is `heckeAt (brandtGenus R) q'`. It
  applies the FLT theorem itself, not a hypothesis standing for it. Its statement copies the theorem's binders and the
  theorem file's `attribute [-instance]` lines, so it elaborates with the same instances.
- **Building it.** The FLT tree was not compiled in this checkout (no `.lake/build`). `build.sh` now runs
  `lake build` on the theorem's module when its olean is missing. The 66 definition modules took about 2 minutes. The
  theorem's closure (9,928 Lake jobs, Mathlib included) took about 40 minutes on 2026-12-13 and built without errors.
  `ShtukaJoin.lean` then compiles in about 8 seconds, standard axioms.
- **The other primes** (`HeckeJoin.lean`; Tom: "Matching at ℓ ≠ q′"). The record had already reduced the match of the
  Brandt matrix at `ℓ ≠ q'` (`ℓ ∤ N`) with the supersingular `ℓ`-correspondence `ssHeckeMatrixC`. That reduction is
  `HeckeMatch.ssHeckeMatrixC_apply_eq_classSetHeckeMatrix_primeHeckeSet_of_cosets_of_geom`
  (`plans_2026-11-07/weil_positivity/HeckeMatch.lean`). It compiles here against the newly built FLT tree, on the standard
  axioms, from two inputs:
  - **(L4)** `ℓ + 1` elements of `primeHeckeSet R ℓ` in distinct cosets of `R̂^×`. **Proved**:
    `HeckeCosets.exists_primeHeckeSet_injective_cosets`, 8 theorems and definitions, standard axioms. Its statement is
    identical to HeckeMatch's open lemma. The proof:
    - the place over `ℓ`;
    - a splitting `ℍ ⊗ ℚ_ℓ ≅ M₂(ℚ_ℓ)` in which `R̂_ℓ` is the integral matrices, since `ℓ ≠ q'` and `ℓ ∤ N`;
    - the local matrices `[[ℓ, t], [0, 1]]` and `diag(1, ℓ)`, each written `k₁·diag(1, ℓ)·k₂`;
    - adelic units that are `1` away from `ℓ`;
    - the FLT tree's Hecke-set and stabiliser criteria;
    - the non-integrality of `(t'−t)/ℓ` and `1/ℓ`, which separates the cosets.

    It reuses helpers from the FLT tree's generated proof file
    `S_QuaternionAlgebra_IsMaximalOrder_localBoxUnits_and_…` (namespace `LocalType`). A regenerated file with other
    internal names would break it.
  - **(G)** `HeckeMatch.GeomFibreCount`: at a supersingular place that is the moduli place of `(E, C)`, the column of
    `ssHeckeMatrixC` counts the order-`ℓ` subgroups `D` of `E` by the moduli place of `(E/D, C)`.
    `ssHeckeMatrixC y x` is the sum, over places `W` of the level-`ℓ` degeneracy cover with `β(W) = x` and `α(W) = y`,
    of `e_β(W)·f_α(W)`. So (G) is the moduli reading of that cover at supersingular points: places over `(E, C)` ↔
    `Aut(E, C)`-orbits of `D`, with the ramification index the orbit's size. The FLT tree has moduli places
    (`IsModuliPlaceOf`, `isModuliPlaceOf_nonempty`, `eq_of_isModuliPlaceOf`), the analogous statement for Frobenius
    (`frobOnPlacesGeomLevel_toValuationSubring_eq_comap_moduliPlace_map_frobenius`) and ramification of Galois covers
    (`Place.ord_restrictAlong_eq_natCard_algHom_of_isGalois`). It has no moduli description of the degeneracy cover's
    places.
  - `hecke_eq_heckeAt_brandtGenus` and `hecke_eq_heckeAt_brandtGenus_of_geom` (2 theorems, standard axioms) read the
    match on `brandtGenus R`: given (G), the gluing operator at `ℓ` is `ssHeckeMatrixC`, re-indexed by `e`. The first
    takes (L4) as a hypothesis; the second has it proved. With `frob_eq_heckeAt_brandtGenus` at `q'`,
    every gluing operator of the quaternion genus at a prime not dividing `N` is a correspondence on the supersingular
    places.
- **What the join does not give:**
  - (G) as stated above.
  - Why the Brandt matrix at all (Tom: "why are we still using the brandt I thought that was limiting", "we have more
    generalized solutions"). `plans_2026-11-19/flt_ramanujan` works on `ssHeckeMatrixC` itself. It has reciprocity with
    the place widths (`ssHeckeMatrixC_balance`) and `ramanujan_every_level` (every prime level, FLT statements as
    hypotheses, `N = 1`). A genus built on the supersingular places, with `ssHeckeMatrixC` as its gluing, needs neither
    the Brandt dictionary nor (G). `brandtGenus` is the quaternion reading of that object, and (G) is the cost of that
    reading.
  - `GlobalHolonomy (brandtGenus R)` (Galois representations with the Brandt eigenvalues as Frobenius traces) is not
    proved. It would come from that matching at every `ℓ`, the Tate module of the Jacobian, and the trace chain of
    `SignChoice`/`Intertwiner`.
  - Brandt reciprocity (`BalancedAt (brandtGenus R) p`) is not proved. The record has the fibre-mass lemma
    (`Vendor/Nov06/FibreMass.lean`) it would come from.

### Set against the outside Lean (`upstream/`)

Levent Alpöge's tree, the suggested model (`Row0b`), is not in this checkout. `.lake/alpo` and
`plans_2026-11-21/alpo_topshape/src/` were gitignored and are gone after the re-clone. `alpo_formalism/TOPG_AUDIT.md`
describes `Row0b` as `r : G E Ω →* GL (Fin a) (Q̄_l)` with continuity and local–global compatibility away from `l`.
Instead the model here is `lsernau/grh-lean`'s `grh-compact`, which its `NOTICE` calls a rewriting of Alpöge's proof
(`upstream/SOURCES.md`).
- **Same:** their `GalRep ℓ E m := Gal(Ω/E) →* GL m (PadicAlgCl ℓ)` is ours (Mathlib's `PadicAlgCl`). Continuity is not
  in their definition and is the first clause of `Attached`, as here.
- **Different:**
  - Base field: ℚ here, a CM field `E` there.
  - Group: `SO_n` definite over ℚ here (functions on the genus), `U_n` definite over `E` there (functions on the unitary
    class set).
  - Frobenius data: the trace (the eigenvalue of `T_p`) here; there, the whole characteristic polynomial against the
    Hecke polynomial `P_w`, within every `η`, at most Frobenii. Our structure carries only `T_p`. The rest of the Hecke
    polynomial at `p` needs the other operators at `p` (neighbours along isotropic planes), which the structure does not have.
- **Theirs is proved:** their tree proves `SphericalCompat` (every eigenform on the standard definite unitary space has an
  attached representation, `SphericalAllRanks.lean:18`, after Chenevier–Harris 2013 Thm 3.2.3). It uses ℓ-adic limits,
  quadratic descent, and theta lifts for even rank (`EvenRank/ThetaLift.lean`, not read).
- **So, for this genus,** what is open is the passage from our definite `SO_n` over ℚ to their definite `U_n` over a CM
  field: an even unimodular `L` gives the Hermitian lattice `L ⊗ 𝒪_E`, and the eigen-systems have to be carried across.
  That is a transfer (Arthur, then base change); it is in neither tree as far as read. After it, `SphericalCompat`
  supplies the representation over `E`, and a descent from `G_E` to `G_ℚ` is still needed.

### The skeleton (`UnitaryTransfer.lean`, `NODES.md`)

The chain for one orthogonal genus `G`, through every imaginary quadratic `E = ℚ(√-D)`:
- `galE D` is `Gal(ℚ̄/ℚ(√-D))`, the stabilizer of `√-D` in Mathlib's absolute Galois group.
- `HasGaloisRepOverAt ℓ D n a` is a continuous representation of it into `GL_n(ℚ̄_ℓ)`, with trace `a p` at the
  Frobenius elements inside it, for `p ∤ 2Dℓ`.
- `UnitaryGenus D` is the unitary side as data. `UnitaryTransfer G U` says every eigen-system of `G` is one of `U` at the
  split primes. `UnitaryHolonomyAt ℓ U` is grh-compact's `SphericalCompat`, trace part.

Proved:
- `holonomyOver_of_transfer` (standard axioms): transfer and grh-compact's theorem give the representation over each `E`.
- `globalHolonomy_of_unitary`: from that, over every `E`, `GlobalHolonomy G`, given the hypothesis `QuadraticDescent`.
- `transfer_rank8` (standard axioms; it was a node): the cyclotomic representation restricted to `Gal(ℚ̄/ℚ(√-D))`, with
  the one-class datum `unitaryE8`.
- `globalHolonomy_rank8_skeleton` (given the descent). `globalHolonomy_rank8` in `E8Holonomy` does without it.
- `globalHolonomy_rank16_of_unitary`, the door for rank 16 with the unitary side as hypothesis.

All on the standard axioms. The descent is a hypothesis (Tom: "take the important one as a hypothesis"). `NODES.md`
lists the hypotheses, where each comes from outside, and what of ours fills it. Nothing in the record fills the descent,
and grh-compact's own descent (`IsWeakBaseChange.exists_attached_descent`, `Main/AttachedDeterminant.lean:202`) goes from
a CM extension back to an open subgroup of `Gal(ℚ̄/E)`, CM to CM, never to `Gal(ℚ̄/ℚ)`.

### The descent's Chebotarev step, ported (`grh_port/`, its own `NOTES.md`)

Tom: "copy and past and run the lean mcp tools to repair", "grab it". The import cone of grh-compact's `chebotarev`
(80 files) is copied into `grh_port/src/`, scanned (not read), and repaired for our pin with 20 `-- PORT:` lines. It
builds 80/80 (`grh_port/build.py`). `chebotarev` and `dense_of_mostFrobenii` are on the standard axioms: Frobenius
elements at degree-one primes are dense in `Gal(ℚ̄/K)`, in their valuation-ring form `IsFrob`. Still to do for
`QuadraticDescent`: the bridge `IsFrob → IsFrobeniusAt`, trace agreement across the fields, and the extension from an
index-2 subgroup.

### The bridge (`FrobBridge.lean`, 6 theorems, standard axioms; Tom: "Write the bridge")

- `toAbs`: their `Gal(Ω/ℚ)` read as Mathlib's absolute Galois group; same field, same ring automorphism, for any
  `Algebra ℚ Ω` on their side.
- `val_le_one_of_isIntegral`: algebraic integers have value `≤ 1` at every place of `Ω`. Mathlib's valuation subrings are
  integrally closed.
- `primeBelow A`, `mem_primeBelow`, `under_primeBelow`: the algebraic integers of `A`-value `< 1` form a prime lying over
  `p` when `A` is over the place of `ℚ` at `p`. It lies over `p` because `p ∈ v` (`Ideal.absNorm_mem`) and `(p)` is maximal.
- **`isFrobeniusAt_of_isFrob`**: their `IsFrob A p σ` at a place `A` over `p` gives our `IsFrobeniusAt (toAbs σ) p`.
- **`chebotarev_frob`**: every nonempty open `W ⊂ Gal(ℚ̄/ℚ)` and finite set `S` of primes give `p ∉ S` and `σ ∈ W` with
  `IsFrobeniusAt σ p`. It is their `chebotarev`, run with the `Algebra ℚ` structure of Mathlib's absolute Galois group
  (`AlgebraicClosure.instAlgebra`), so that their `Gal(Ω/ℚ)` and its Krull topology are ours; the places `v` with
  `v.q ≤ max S` are finite by `Ideal.finite_setOfPred_absNorm_le`.
- **`trace_eq_of_frob`**: two continuous representations into `GL_n(ℚ̄_ℓ)` whose Frobenius traces are `a p` outside
  finite sets have equal traces everywhere. This is the trace-agreement half of `QuadraticDescent` for `Gal(ℚ̄/ℚ)`
  itself. For the subgroups `galE D` the same argument needs `galE D` open in `Gal(ℚ̄/ℚ)`, which it is (the stabilizer
  of an algebraic element), but that is not written.

### The extension (`IndexTwo.lean`, 7 theorems, standard axioms; Tom: "Do the extension")

- `extendIndexTwo`, `extendIndexTwo_of_mem`, `extendIndexTwo_g0`: for any group, a homomorphism `ρ` on an index-2
  subgroup `H`, `g₀ ∉ H` and `B` with `ρ(g₀hg₀⁻¹) = Bρ(h)B⁻¹` and `B² = ρ(g₀²)`, give `ρ̃` on the whole group. It is `ρ`
  on `H` and `ρ(gg₀⁻¹)B` off it, restricts to `ρ`, and sends `g₀` to `B`.
- `continuous_extendIndexTwo`: `ρ̃` is continuous when `H` is open and `ρ` is (through any homomorphism into a topological
  monoid; for us `GL_n → Matrix`).
- `index_stabilizer_sqrt_neg`, `index_galE`: `Gal(ℚ̄/ℚ(√-D))` has index 2 for `D > 0`. The orbit of `√-D` is `{±√-D}`:
  an element fixed by all of `Gal(ℚ̄/ℚ)` is rational (`InfiniteGalois.mem_bot_iff_fixed`), and no rational squares to
  `-D`. `isOpen_galE`: it is open (Mathlib's `stabilizer_isOpen_of_isIntegral`).
- **`exists_extension_galE`**: a continuous `ρ : Gal(ℚ̄/ℚ(√-D)) →* GL_n(ℚ̄_ℓ)` with such a `B` extends to a continuous
  `ρ̃ : Gal(ℚ̄/ℚ) →* GL_n(ℚ̄_ℓ)` equal to `ρ` on `Gal(ℚ̄/ℚ(√-D))`. So `ρ̃` has `ρ`'s traces at every Frobenius element at a
  prime split in `ℚ(√-D)`.

### Producing `B` (`Intertwiner.lean`, 5 theorems, standard axioms; Tom: "Port it")

grh-compact's `SemisimpleReps.lean` (Brauer–Nesbitt, Clifford, Wedderburn) was already in the port, and builds. It has
now been read end to end.
- `isTraceNondeg_of_span_top`: an irreducible representation, in Burnside's form (its image spans all matrices), has
  non-degenerate trace form (grh-compact's `IsTraceNondeg`).
- `exists_intertwiner`: their `IsTraceNondeg.exists_conj_of_trace_eq` (Brauer–Nesbitt) applied to `ρ` and its
  `g₀`-conjugate `h ↦ ρ(g₀hg₀⁻¹)` (`conjE`; their `IsTraceNondeg.comp` carries non-degeneracy across). If the traces of
  `ρ` are invariant under conjugation by `g₀`, there is `A` with `ρ(g₀hg₀⁻¹) = Aρ(h)A⁻¹`.
- `exists_B_of_span_top` (Schur): for irreducible `ρ`, `ρ(g₀²)⁻¹A²` commutes with every matrix, so it is a scalar `λ ≠ 0`
  (Mathlib's `mem_range_scalar_iff_commute_single'`). `B = μ⁻¹A` with `μ² = λ` (`ℚ̄_ℓ` algebraically closed) meets both
  conditions of the extension.
- **`exists_extension_of_irreducible`**: a continuous irreducible `ρ : Gal(ℚ̄/ℚ(√-D)) →* GL_n(ℚ̄_ℓ)` whose traces are
  invariant under conjugation by some `g₀ ∉ Gal(ℚ̄/ℚ(√-D))` extends to a continuous representation of `Gal(ℚ̄/ℚ)`.
- Instance note: the port's `Base.lean` makes `Classical.decEq` a global instance (priority 101), so `GL (Fin n)` in
  `Intertwiner.lean` carries classical decidable equality. `GluedGenus`'s `HasGaloisRep` carries Lean's `instDecidableEqFin`.
  `IndexTwo.exists_extension_galE` is stated for any finite index type and any decidable equality, so it serves both.
  Joining `Intertwiner` to `HasGaloisRep` needs a transport between the two `GL`s (a `MulEquiv` that is the identity on
  matrices). It is not written.

### The trace invariance (`Invariance.lean`, 4 theorems, standard axioms; Tom: "Prove invariance")

- `isFrobeniusAt_conj`: if `σ` is a Frobenius element at `p` (at the prime `Q` of the algebraic integers), `gσg⁻¹` is
  one at `p` (at `g(Q)`). It comes from `galRestrict` being multiplicative and `ℤ`-linear.
- `eq_of_frob_galE`: Chebotarev inside `Gal(ℚ̄/ℚ(√-D))`. Two continuous functions on it, into a Hausdorff space, that
  agree at its Frobenius elements outside a finite set agree everywhere. The subgroup is open, so its open sets are open
  in `Gal(ℚ̄/ℚ)`, where `chebotarev_frob` applies.
- **`trace_conj_invariant`**: a continuous `ρ` of `Gal(ℚ̄/ℚ(√-D))` with Frobenius traces `a p` at `p ∤ 2Dℓ` has
  `tr ρ(g₀hg₀⁻¹) = tr ρ(h)` for all `h` and every `g₀`.
- **`exists_extension_of_frob`**: so an irreducible continuous `ρ` with Frobenius traces `a p` extends to a continuous
  representation of `Gal(ℚ̄/ℚ)`, with no invariance hypothesis left.

What `QuadraticDescent` still needs, all about the inputs and the choice, not the extension:
1. ~~`B` from `ρ`~~ done for irreducible `ρ` (above), and the trace invariance is proved (`Invariance`). When the traces of `ρ` are invariant
   under conjugation by `g₀`, and `ρ` is semisimple, trace-conjugacy gives an intertwiner `A`. The invariance should follow from `trace_eq_of_frob` once it is shown that a conjugate of a
   Frobenius element is a Frobenius element at the same prime (Mathlib has `IsArithFrobAt.conj`; not applied here).
   The intertwiner itself comes from grh-compact's `exists_conj_of_trace_eq` (a 4-module port). For `ρ` irreducible, Schur's lemma makes
   `A²` a scalar times `ρ(g₀²)`, so `B = A/√scalar`.
2. The sign. `ρ̃` and `ρ̃ ⊗ sign` both extend `ρ`. At a prime inert in `ℚ(√-D)` they have opposite traces, so the right
   one is fixed by comparing with the representation over a second field in which that prime splits. Against one second
   field this is `SignChoice.sign_choice_two_fields` (next section). Two second fields give the same sign when `ρ̃` is
   irreducible on the intersection of the three subgroups (`SignChoice.sign_eq_of_span_three`). By a fourth field
   `ℚ(√-D''')`, `D''' = sqfree(DD'D'')`, irreducibility on `H ∩ H'` and `H ∩ H''` is enough
   (`SignChoice.sign_eq_four_fields`; the door `sign_choice_pair`). The element of `(H' ∩ H'') \ H` is proved to exist
   (`SignChoice.exists_mem_galE_not_mem`).
3. The reducible case: each irreducible piece either extends (as above) or pairs with its conjugate (induction).

### The sign at the inert primes (`SignChoice.lean`, 23 theorems, standard axioms; Tom: "Sign choice", "Yes, prove it", "prove the fourth field", "prove the element x exists")

`exists_extension_of_frob` gives one extension `ρ̃` of `ρ_D`; `ρ̃ ⊗ χ_D` (`χ_D` the sign of `Gal(ℚ̄/ℚ)/Gal(ℚ̄/ℚ(√-D))`)
is the other, with the opposite trace at every prime inert in `ℚ(√-D)`. Write `H = Gal(ℚ̄/ℚ(√-D))`,
`H' = Gal(ℚ̄/ℚ(√-D'))`.
- `sign_of_two_extensions` (any group `G`, index-2 subgroup `K`): if `r₁, r₂` agree in trace on `K`, `r₁` is irreducible
  on `K` (its image spans all matrices) and `r₂` semisimple there (non-degenerate trace form), then `tr r₂(σ) =
  c · tr r₁(σ)` for all `σ ∉ K`, one `c` with `c² = 1`. Proof: Brauer–Nesbitt on `K` (`exists_conj_of_trace_eq`, the
  port) gives `P` with `r₂ = P r₁ P⁻¹` on `K`; for one `σ₀ ∉ K`, `C = r₁(σ₀)⁻¹ P⁻¹ r₂(σ₀) P` commutes with `r₁(K)`, so with
  every matrix, so it is a scalar `c`; every `σ ∉ K` is `κ σ₀`, and `σ₀² ∈ K` gives `c² = 1`.
- `eq_of_frob_open`: Chebotarev on any open subgroup `U` of `Gal(ℚ̄/ℚ)` (the earlier `eq_of_frob_galE` is `U = H`).
- **`sign_choice_two_fields`**: `ρ̃` with Frobenius traces `a p` on `H` (`p ∤ 2Dℓ`), `ρ'` a representation of `H'` with
  Frobenius traces `a p` (`p ∤ 2D'ℓ`). If `H ∩ H'` has index 2 in `H'`, `ρ̃` is irreducible on `H ∩ H'` and `ρ'`
  semisimple there, then for one `c = ±1`, `tr ρ'(σ) = c · tr ρ̃(σ)` on `H' \ H`. Chebotarev on `U = H ∩ H'` (exceptional
  primes those dividing `2DD'ℓ`) makes the traces agree on `H ∩ H'`, and `sign_of_two_extensions` with `G = H'`,
  `K = H ∩ H'` does the rest. So at a prime `p ∤ 2DD'ℓ` split in `ℚ(√-D')` and inert in `ℚ(√-D)`, a Frobenius element
  `σ` in `H'` has `c · tr ρ̃(σ) = a p`: `ρ̃` for `c = 1`, `ρ̃ ⊗ χ_D` for `c = -1`, has the right trace there.

Hypotheses of `sign_choice_two_fields` that `QuadraticDescent`'s inputs do not yet give:
- `hK`, the index 2 of `H ∩ H'` in `H'` for `ℚ(√-D) ≠ ℚ(√-D')`. `index_galE` gives `[G : H] = 2`, so the index is 1 or 2;
  2 needs an element of `H'` moving `√-D`. Not proved.
- `hirr`, irreducibility of `ρ̃` on `H ∩ H'`. It is stronger than irreducibility on `H`: when `ρ_D` is induced from
  `H ∩ H'`, it fails. For such `D'` another second field is needed, or the reducible case (item 3).
- `hss`, semisimplicity of `ρ'` on `H ∩ H'`: an input, as for `ρ_D` on `H`.

The sign `c` is chosen separately for each second field `D'`. Comparing two of them:
- **`trace_eq_two_fields`**: `ρ'` and `ρ''` agree in trace on `H' ∩ H''` (Chebotarev on that open subgroup, exceptional
  primes those dividing `2D'D''ℓ`).
- **`trace_eq_zero_of_sign_ne`** (the three-field step): if `c(D') ≠ c(D'')`, then `tr ρ̃ = 0` on `(H' ∩ H'') \ H`. On
  that set `c(D') · tr ρ̃ = tr ρ' = tr ρ'' = c(D'') · tr ρ̃`.
- **`exists_trace_ne_zero_of_span`** (any group): if `r` is irreducible on a subgroup `K` (its image spans all matrices),
  then for every `x` some `x κ` with `κ ∈ K` has nonzero trace. Otherwise `tr(r(x) · Y) = 0` for every matrix `Y`, so
  `r(x) = 0`, which is impossible for an invertible matrix. No averaging over the group is needed, so the argument works
  over `ℚ̄_ℓ`.
- **`sign_eq_of_span_three`**: suppose some `x` lies in `(H' ∩ H'') \ H`, and `ρ̃` is irreducible on `N = H ∩ H' ∩ H''`.
  Then `c(D') = c(D'')`, because `x κ ∈ (H' ∩ H'') \ H` for every `κ ∈ N`. If `(H' ∩ H'') \ H` is empty, no prime splits in
  both second fields and is inert in `ℚ(√-D)`, so the two signs never meet at a prime.

The fourth field (proved):
- `smul_sqrtNeg`: every `σ` sends `√-D` to `±√-D`. `mem_galE_of_mul`: if `D D' D'' = s² D'''` with `s ≠ 0`, and `σ`
  fixes `√-D · √-D' · √-D''`, then `σ` fixes `√-D'''`. The product is `±s√-D'''`, because both square to `−s²D'''`.
  So `χ_{D'''} = χ_D χ_{D'} χ_{D''}`, and an element that fixes exactly one of `√-D`, `√-D'`, `√-D''` fixes `√-D'''`.
- **`sign_eq_four_fields`**: suppose `ρ'''` over `ℚ(√-D''')` gives a sign `c'''` against `ρ̃`, some `x` lies in
  `(H' ∩ H'') \ H`, and `ρ̃` is irreducible on `H ∩ H'` and on `H ∩ H''`. Then `c' = c''`. The irreducibility is stated
  in the `subgroupOf` form that `sign_choice_two_fields` asks for; `range_inf_eq_range_subgroupOf` converts it.
  - Proof: if `c' ≠ c''`, then `c'''` differs from one of them.
  - If it differs from `c'`, `tr ρ̃` vanishes on `(H' ∩ H'') \ H` and on `(H' ∩ H''') \ H`
    (`trace_eq_zero_of_sign_ne` twice). For `κ ∈ H ∩ H'`, `x κ` lies in one of these sets: in the first when `κ ∈ H''`,
    and in the second otherwise, by the sign relation. That contradicts `exists_trace_ne_zero_of_span` on `H ∩ H'`.
  - If it differs from `c''`, the same argument runs on `H ∩ H''`.
  - It needs no `c² = 1`.
- **`sign_choice_pair`** (the door): it takes the inputs of `sign_choice_two_fields` for `D'`, `D''` and `D'''` (index 2,
  irreducibility on `H ∩ ·`, semisimplicity of each second-field representation), and that `DD'`, `DD''` are not squares.
  It returns one `c` with `c² = 1` that serves both `D'` and `D''`. It builds `x` (`exists_mem_galE_not_mem`), applies
  `sign_choice_two_fields` three times, then `sign_eq_four_fields`.

The element `x` (proved; Tom: "prove the element x exists"):
- **`exists_mem_galE_not_mem`**: for `D, D', D'' > 0` with `DD'` and `DD''` not squares, some `x` lies in `H' ∩ H''` and
  not in `H`. That is, `√-D ∉ ℚ(√-D', √-D'')`. The proof needs no basis of the biquadratic field:
  - `√-D√-D'` is not rational, because its square `DD'` is not a rational square (`Rat.isSquare_natCast_iff`). The
    rationals are exactly what all of `Gal(ℚ̄/ℚ)` fixes (`InfiniteGalois.mem_range_algebraMap_iff_fixed`), so some `b`
    moves it, and `b` lies in exactly one of `H`, `H'` (`smul_sqrtNeg_mul_of_iff`). The same holds for `√-D√-D''`, with
    some `c`.
  - `√-D√-D'√-D''` is not rational, because its square `−DD'D''` is negative. So some `s` lies outside an odd number of
    `H`, `H'`, `H''`.
  - `exists_not_three` (any group): take three memberships that multiply like index-2 subgroups, each missing some
    element, and some element lying in an even number of them. Then some element lies in none. Apply it to `H`,
    `{σ ∈ H ↔ σ ∈ H'}` and `{σ ∈ H ↔ σ ∈ H''}`. An element in none of these is `x`.
  - The arithmetic is the sign: `−DD'D''` is negative, so it is never a square. This is the same reason
    `ℚ(√-D''')`, `D''' = sqfree(DD'D'')`, is imaginary, so it is one of the fields `QuadraticDescent` quantifies over.
- **`exists_mem_galE_not_mem_of_squarefree`**: the form for distinct squarefree `D, D', D''`, through
  `eq_of_isSquare_mul` (two squarefree numbers with square product are equal, from `Nat.Squarefree.ext_iff`).

Still open for one sign for every second field:
- **The hypothesis `hK`** (index 2) for each pair; see above.
- **Assembling `QuadraticDescent`'s output.** Fix a reference field `D₀`. Then `ρ̃ ⊗ χ_D^{(1−c)/2}` should have trace
  `a p` at every `p` inert in `ℚ(√-D)`. That needs:
  - a `D'` in which `p` splits;
  - a Frobenius element at `p` inside `Gal(ℚ̄/ℚ(√-D'))`;
  - `sign_choice_pair` for `(D₀, D')`, or for `(D₀, D'')` and `(D'', D')` when `(H₀ ∩ H') \ H` is empty.

### The supersingular genus (`SSGenus.lean`, 4 theorems, standard axioms; Tom: "we have more generalized solutions", "Yes, that order")

`ssGenus p K N data hKr hlegs hw` is a `GluedGenus` built with no quaternion class set and no Brandt matrix:
- **Classes:** the FLT tree's supersingular places `ssPlaces p N K`, over an algebraically closed `K` of characteristic `p`.
- **Weights:** the place widths `placeWidthChar` (`flt_ramanujan/FLTDefs`).
- **Gluing at a prime `ℓ`:** the FLT tree's `ssHeckeFamilyC` at `ℓ`, transposed.
- **Rank:** 2.
- **`theta`:** `2 · width · nbr n i i` (1 at `n = 0`).

What is proved about it:
- **`heckeAt_ssGenus_self`:** the gluing at `p` is the Frobenius matrix on the places. The record's shtuka is the
  genus's own operator at `p`; nothing has to be matched.
- **`heckeAt_ssGenus_of_ne`:** the gluing at `ℓ ≠ p` is the supersingular `ℓ`-correspondence `ssHeckeMatrixC`.
- **`balancedAt_ssGenus`** (level one): reciprocity with the widths at every prime `ℓ ≠ p`, from
  `RH.FLTRamanujan.Levels.ssHeckeMatrixC_balance`.
- **`ramanujan_ssGenus`** (level one): at every prime `p` (over a valuation ring of `ℚ̄` above `p`) and every prime
  `ℓ ≠ p`, the gluing at `ℓ` is a half-step family satisfying `HalfStepFamily.Ramanujan`, from
  `RH.FLTRamanujan.Levels.ramanujan_every_level`.

Against `brandtGenus`:
- No (G) and no (L4) are needed. Here the shtuka is the gluing by definition; there it is a theorem to be matched.
- `brandtGenus` is this genus read through the Deuring bijection `e`, and (G) is the cost of that reading.

Inputs (as in `flt_ramanujan`):
- the FLT tree's statements, taken as hypotheses (`RHIntake.FLTInputs.*`): the correspondence on a point, the two width
  statements, and for Ramanujan the toric part, Eichler–Shimura, the Weil polynomial and the rest;
- the integrality of the degeneracy maps (`hlegs`) and positive widths (`hw`).

Several of those statements are FLT theorems now compiled under `.lake/build` (this checkout built the FLT tree on
2026-12-13). Discharging them from `Vendor/FLT` is not done.

Build: `build.sh` runs `flt_ramanujan`'s chain when `FLTRamanujanLevels.olean` is missing. The chain is `lake build` of
the main-tree modules its RH doors import, then `brandt_ramanujan/build.sh`, `build_inputs.sh`, `test.sh` and
`test_inputs.sh`; it took about 7 minutes.

### The octonion genus (`OctGenus.lean`, 8 theorems, standard axioms; Tom: "can we push to the octonions?", "Yes, start it")

The setting: Coxeter's integral octonions (the octavians) have `E8` as their norm lattice. Their automorphism group is
`G₂` over `ℤ` (Gross, "Groups over Z", 1996, cited, not checked here). It is compact at `∞`, has class number one, and
`G₂(ℤ) ≅ G₂(𝔽₂)`. So the octonion genus has one class, like `E8`'s `rank8`. `octGenus` records it:
- **Weight:** the one class has weight `|G₂(𝔽₂)| = 2⁶(2⁶−1)(2²−1) = 12096` (`g2F2Order_eq`).
- **Mass:** **`mass_octGenus`** proves that the mass `1/12096` is Gross's `|ζ(−1)ζ(−5)|/4`, through Mathlib's `B₂`, `B₆`.
  This is the octonion side of the Siegel mass identity `mass_rank8`.
- **Gluing:** the Hecke operator of the small coroot of `G₂`, of degree `p + ⋯ + p⁶` (Macdonald's formula).
  `isHeckeEigen_octGenus`: the constants are the eigenvector. `balanced_octGenus` holds because there is one class.
- **Theta:** `E8`'s. **`theta_octGenus_one`**: its first coefficient is the length of the record's list of unit
  octavians (`RH.Connect.Octavians.Omega`, `plans_2026-11-01/connect_groups/Octavians.lean`, compiled read-only as a
  module, about 2 minutes), which is 240.
- **Holonomy:** **`hasGaloisRep_octGenus`** and **`holonomy_octGenus`**. Every eigen-system `a` of the octonion genus has
  `p ↦ a p + 1` as the Frobenius traces of a continuous 7-dimensional representation, `ε⁰ ⊕ ⋯ ⊕ ε⁶` (`E8Holonomy`'s
  `diagCyc`). `G₂ ⊂ SO₇` acts on the imaginary octonions.
  - The trace is the eigenvalue **plus one**. The receipt checks why: the small coroot of `G₂` is quasi-minuscule, its
    7-dimensional representation has a zero weight, and the Satake transform is `p³χ₇ − 1`.
  - For `E8` the coroot is minuscule and there is no shift (`globalHolonomy_rank8`).
  - So `GlobalHolonomy`, as stated (eigenvalue = trace), fits `E8` and not `G₂`. The octonion form is the shifted one.
    The `+1` is the extra fixed direction: the zero weight, the real axis of the octonions that `G₂` fixes.

Receipt `compute/receipts/2026-12-13_glued_genus_g2_hecke` (positive). It checks:
- the degrees of both dominant coroots, `q + ⋯ + q⁶` and `q⁵ + ⋯ + q¹⁰`;
- `q³χ₇ = 1 + q + ⋯ + q⁶ = degree + 1`;
- the mass `1/12096`;
- the Lean `g2Degree` against Macdonald at `p ≤ 13`.

Not done:
- the class number one of `G₂` over `ℤ` (cited);
- that `Aut` of the octavians is `G₂(𝔽₂)` (the record has its Fano subgroup of order 168, `fano_aut_card`);
- the octonion order structure (the octavians' `ℤ`-span is a ring, `lattice_ring`) as the genus's integral model;
- the second Hecke operator (the large coroot, degree `p⁵ + ⋯ + p¹⁰`).

### The `n − 1` centre: gluing eigenvalues as ladders (`Ladder.lean`, 14 theorems, standard axioms; Tom: "add that to the glued genus file")

For a genus of rank `2n`, every gluing eigenvalue at `p` is `p^{n−1}` times the trace of a sum of ladders. `[d]` is the
`d`-step ladder: `p` to the powers `(d−1)/2, …, −(d−1)/2`. With `s = √p` its trace is
`ladder d s = ∑_{j<d} s^{2j−(d−1)}`. `centre_ladder`: `s^{d−1}·tr[d] = 1 + p + ⋯ + p^{d−1}`, so multiplying a ladder by
the top of its own spin clears the half-integers.

- **Photon** (the constant eigenvector), parameter `[2n−1] ⊕ [1]`. `photon_centre` / `photon_centre_sqrt`:
  `p^{n−1}(tr[2n−1] + tr[1]) = 1 + p + ⋯ + p^{2n−2} + p^{n−1} = (p^{2n−1} − 1)/(p − 1) + p^{n−1}`.
  - Rank 8: `photonEigen_four`: it is `e8Neighbours` (by `rfl`).
  - Rank 16, `p = 2`: `photonEigen_eight_two` gives `32895`, and `hecke_rank16_two_photon` is the measured constant
    eigenvalue.
  - The parameter `[2n−1] ⊕ [1]` is non-tempered. Its Frobenius eigenvalues run up to `p^{2n−2}`, not on the circle
    `|·| = p^{n−1}`. This is the Eisenstein, or photon, line.
- **Matter of rank 16**, parameter `Δ₁₁[4] ⊕ [7] ⊕ [1]` (Chenevier–Lannes; cited, not checked here). `Δ` enters with
  Deligne's normalisation `τ(p)p^{−11/2}`. `matter16_centre` (with `p = s²`, any `t`):
  `p⁷(t·p^{−11/2}·tr[4] + tr[7] + tr[1]) = t(1 + p + p² + p³) + p⁴ + ⋯ + p¹⁰ + p⁷` (`matterEigen16 t p`).
  - **τ from Mathlib's `Δ`:** `tauc_two_three`, `discriminant_coeff_two` read `τ(2) = −24` and `τ(3) = 252` off
    `ModularForm.discriminant`'s `q`-expansion, through the main tree's `RH.LadderRing.tau_values` and
    `qExpansion_discriminant_coeff_tau`.
  - `matterEigen16_two`: `−24·15 + 2032 + 128 = 1800`. `hecke_rank16_two_matter` is the measured cusp eigenvalue of
    `(405, −286)`.
  - The matter is tempered on its `Δ` part: `|τ(p)| ≤ 2p^{11/2}` (Deligne).
- **The two spins fit** (`spins_fit`, arithmetic only). `Δ`'s own spin is `(12 − 1)/2 = 11/2 = 6 − ½`, Deligne's
  Frobenius radius `p^{(k−1)/2}`. The top step of its 4-ladder adds `3/2`. `11/2 + 3/2 = 7 = n − 1` for rank 16. So a
  single `GL₂` form at spin `n − ½` (here `n = 6` for weight 12) climbs its ladder to the genus's centre `n − 1` of
  `SO(2n)` (here `n = 8`). Read with the ladder picture: the photon is the bare ladder `[2n−1]` plus the fixed `[1]`.
  The matter replaces the bottom of the ladder with `Δ ⊗ [4]` and keeps `[7] ⊕ [1]`, so both sit at the same centre
  `n − 1`. The difference is `(1 + p + p² + p³)(1 + p¹¹ − τ(p))`, Ramanujan's 691 (`Congruence691.lean`).
- **The prediction at 3** (`matterEigen16_three`): `252·40 + 81·1093 + 2187 = 100800`. It is not tested. A 3-neighbour
  count in rank 16 means about 7.2 million neighbours per class, and no cheap method was at hand, so it was skipped.
- **The octonion genus, against this:** `G₂`'s 7-dimensional parameter at the constant is `[7]` alone, centred at `3`
  (`p³·tr[7] = 1 + ⋯ + p⁶`). The Hecke degree of its small coroot is `p³·tr[7] − 1`, because of the zero weight of a
  quasi-minuscule coroot (`OctGenus.holonomy_octGenus`, receipt `2026-12-13_glued_genus_g2_hecke`). The rank-8 photon is
  `p³·(tr[7] + tr[1]) = p³·tr[7] + p³`. So at the same centre `3` the orthogonal genus adds `p³` and `G₂` subtracts `1`.

### The rank-16 holonomy from the genus and `ρ_Δ` (`Rank16Count.lean`, 5 theorems, standard axioms; Tom: "build the rank 16 holonomy from the genus and the stucka")

**Already in the record, not redone here.** `plans_2026-12-13/rank16_holonomy` (commit e58ddee4f, another session) proves
`globalHolonomy_rank16_of_nodes`, on the standard axioms:
- **Proved there:** the cyclotomic pieces (the `[7] ⊕ [1]` part as `ε⁴ ⊕ ⋯ ⊕ ε¹⁰ ⊕ ε⁷`, and `ε⁰ ⊕ ⋯ ⊕ ε¹⁴ ⊕ ε⁷` for the
  constants), with `cyclotomicAt` proved.
- **Built there:** the representation `ρ_Δ ⊗ (1 ⊕ ε ⊕ ε² ⊕ ε³)` from a given `ρ_Δ`.
- **Its two nodes:** `CLSpectrum nbrOdd` (the Chenevier–Lannes spectrum at odd `p`) and `DeligneDelta ℓ`
  (Deligne's `ρ_Δ`).

**New here: the spectrum from the genus's own count.**
- `CountCL nbrOdd`: at every odd `p`, the number of `p`-neighbours of `E8 ⊕ E8` that are `D16⁺` is
  `405·(1 + p + p² + p³)(1 + p¹¹ − τ(p))/691`.
- **`clSpectrum_of_count`:** `WardBalanced16` (Ward and reciprocity, `Congruence691`) and `CountCL` give `CLSpectrum`.
  The constants have eigenvalue `d16Neighbours p = N16 p`. The cusp eigenvalue is `N − 691·t(p)` (`cuspEigen_rank16`),
  which is `mu16 p` by `N16_sub_mu16`.
- **`globalHolonomy_rank16_of_count`:** `WardBalanced16`, `CountCL` and `DeligneDelta ℓ` give
  `GlobalHolonomy (rank16 nbrOdd)`.
- **`count_two`:** the formula gives `18225` at `p = 2`, the record's measured count (`nbr16Two 0 1`).
- **`count_three`:** the prediction at `p = 3` is `4147200` `D16⁺`-neighbours out of `d16Neighbours 3 = 7176640`. It
  is not tested.

**`ρ_Δ`: no source on the standard axioms.**
- **(a) Alpöge's `Row0b`.** It is proved in his tree (Harris–Lan–Taylor–Thorne / Scholze; proof
  `galoisRepresentations_of_thetaLift tLiftK`), but its import cone is 66,168 modules (`alpo_topshape/NOTES.md`), and
  neither that source nor its build is in this checkout. Using it for `Δ` would also need, in neither tree:
  - the cyclic base change of `Δ` to `ℚ(√−D)`;
  - its cuspidality and regular-algebraic polarization;
  - the descent's index-2 hypotheses (open, see "The sign at the inert primes").
- **(b) grh-compact.** It proves `SphericalCompat` (representations attached to eigenforms on definite unitary groups
  over CM fields), but only 3 of its 794 files are fetched. Reaching `Δ` from it needs a transfer from `GL₂` over `ℚ` to
  a definite unitary group, which neither tree has.
- **(b′) OpenAI's `openai/math`** (Tom: "we have the openAI gh"). Read through `gh` at 0a7d702b, which is its `main`.
  The recursive tree listing is truncated past 53,774 files. Eleven `Modularity` files were downloaded into a session scratchpad (not copied here; see
  `../../plans_2026-12-17/scratch_audit/review/882523829114.tsv`), and the reads were stopped by
  GitHub's code-search rate limit.
  - `NumberTheory/Transcendence/Modularity` is a modularity development: 2-dimensional representations `GR GQ A`,
    residual reductions, patching, a `Lift` statement (Galois to modular), and `Pat/WeightFinal.lean`, "Attachment in
    arbitrary weight".
  - `Weighted.assemblyStep` proves weight-`k` attachment, but from typeclass inputs `[Packets] [GLq.Theory]
    [Pat.Weight.Lattice] [DelTwo] [FrobeniusDensity] [MixedTate.Modular.Weight.Theory]`.
  - `DelTwo` (`LLC/LgSpec.lean`) is `class DelTwo : Prop where exists_rho (p) : ∃ rho, Attached₂ p rho`, the weight-2
    Galois representations, as a class. No `instance : DelTwo` was found (a named instance was not ruled out before the
    rate limit).
  - So their tree reduces weight `k`, `Δ` included, to weight 2 plus four theories. It does not give `ρ_Δ` outright.
  - The weight-2 input is where the record's FLT tree stands: Eichler–Shimura on `J₀`, `ESWeilDatum`, the Tate-module
    side (`plans_2026-11-07` chain).
- **(c) Building `ρ_Δ` ourselves:** Deligne's construction (étale cohomology of the Kuga–Sato variety, or Deligne–Serre
  congruences to weight 2) is in no Lean library we know of. The cheapest faithful route visible is OpenAI's weight-`k`
  reduction over the FLT tree's weight 2, which would mean porting their `Modularity` cone and its four theories.

**Verdict: "the genus plus a cited representation", not yet "the genus produces its holonomy".** With `ρ_Δ` cited
(`DeligneDelta`), the rest of rank 16's holonomy comes from the genus's own data: Ward, reciprocity, and one integer
per odd prime (the `D16⁺`-neighbour count of `E8 ⊕ E8`), which `CountCL` pins and `p = 2` confirms. The count itself is
the Chenevier–Lannes / Ikeda content. Testing it at `p = 3` means a 3-neighbour computation (about 7.2 million
neighbours per class), not run.

### The photon and the Myers–Perry hole (`MyersPerry.lean`, 12 theorems, standard axioms; Tom: "add that to the glued genus file", "why are you avoiding because dependencies")

**Standard, and proved or stated here (the group correspondence).**
- A rotating black hole in `D` spacetime dimensions (Myers–Perry, 1986; cited) spins in `⌊(D − 1)/2⌋` independent
  planes. Its rotation group is `SO(D − 1)`; for `D = 2n` that is `SO(2n − 1)`, with `n − 1` planes. In Lean
  `rotationPlanes D = (D − 1)/2`, and `rotationPlanes_two_mul`: `rotationPlanes (2n) = n − 1`.
- The genus photon's parameter is `[2n−1] ⊕ [1]` (`Ladder.lean`). `[2n−1]` is the `(2n−1)`-dimensional irreducible
  representation of `SL₂`, the principal `SL₂` of `SO(2n − 1)`: the maximal-spin ladder of that rotation group
  (standard; cited).
- `ladder_top` and `photon_top_eq_rotationPlanes`: the top term of `ladder (2n−1)` is `p^{rotationPlanes (2n)}`.
- `photon_centre_rotationPlanes` and `photonEigen_rotationPlanes`: the centre of `photon_centre`, and the `[1]`-term of
  the photon eigenvalue, are `p^{rotationPlanes (2n)}`. So the photon's top exponent is the centre exponent `n − 1`, and
  it is the number of rotation planes in `D = 2n`.
- Instances (`rotationPlanes_instances`, `e8Neighbours_rotationPlanes`, `d16Neighbours_rotationPlanes`,
  `photonEigen_twelve_rotationPlanes`):

  | rank | `D` | planes | `[1]`-term |
  |---|---|---|---|
  | 8 | 8 | 3 | `p³` |
  | 16 (`E8 ⊕ E8`, `D16⁺`) | 16 | 7 | `p⁷` |
  | 24 (Leech genus) | 24 | 11 | `p¹¹` |

- The extremal touch, imported from the record (not restated) and applied:
  - `YangMills.KerrOrbits.extremal_meet` (`ym_gap_newer/KerrOrbits.lean`): at the extremal spin the horizon and the
    photon orbit meet. `extremal_meet_and_photon_centre` applies it beside `photon_centre_rotationPlanes`.
  - `RH.ErgoTemp.surface_gravity_extremal` (`hecke_touch/ErgoTemp.lean`): when the horizons meet, `κ₊ = 0`.
    `extremal_cold_and_photon_centre` applies it beside the photon centre.
  - `RH.HeckeTouch.touch_only_photon` (`hecke_touch/HeckeTouch.lean`): applied to the glued genus itself through
    `toHalfStepFamily`. **`touch_only_photon_genus`**: for any glued genus with Ward and reciprocity at `p` whose
    half-step family is Ramanujan, an eigenvector reaching the touch `2√q cosh(touch(q + 1))` has nonzero weighted sum,
    so it is the photon's direction, not a cusp form's.
  - The extremal-pair theorems only put two statements side by side. `touch_only_photon_genus` is a real theorem about
    the genus.
  - Build: their dependencies were not built in this checkout. Lake built 13 main-tree modules, about 45 minutes
    including the `Vendor/Nov0x` certificate files. Twelve intake modules were compiled read-only into
    `.lake/glued_genus_scratch` (`TraceDoubling`, `TraceConcentration`, `HolonomyTrace`, `EvenOddTrace`, `KerrOrbits`,
    `HeckeTouch`, `LatchClose`, `FirstRung`, `HconvCore`, `TowerDoors`, `ErgoBand`, `ErgoTemp`). `build.sh` reruns both
    only when the oleans are missing.

**Tom's interpretation, not a theorem.** The genus photon is the extremal, maximally spinning Myers–Perry hole in
`D = 2n`, and its centre `n − 1` is the hole's `n − 1` rotation planes. Matter such as `Δ` sits at spin `n − ½` (here
`11/2`, Deligne's radius) and climbs its ladder `[4]` to `n − 1 = 7` (`Ladder.spins_fit`). Nothing in the Lean says the
photon *is* a black hole. The Lean proves that the photon's centre exponent equals the rotation-plane count, and it
states the record's extremal theorems beside that.

### The golden chirality (`Chirality.lean`, 8 theorems, standard axioms; Tom: "add the chirality to the glued genus file too")

**Proved in Lean (exact).**
- `golden_roots`, `golden_swap`: `φ` and `ψ = −1/φ` are the two roots of `x² − x − 1`. `φ + ψ = 1`, `φψ = −1`,
  `ψ = −φ⁻¹`, and `φ − ψ = √5`, so `√5 ↦ −√5` swaps them.
- `golden_two_cos`: `φ = 2cos(π/5)` (`RH.PhaseIndependence.goldenRatio_eq_two_cos`, imported read-only from
  `plans_2026-12-13/phase_independence`) and `ψ = 2cos(3π/5)` (`goldenConj_eq_two_cos`, here).
- `five_isSquare_iff`: for a prime `p ∉ {2, 5}`, `5` is a square mod `p` iff `p ≡ ±1 (mod 5)`. This is quadratic
  reciprocity, through Mathlib's `ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one` (`5 ≡ 1 mod 4`).
- **`frob_golden`: Frobenius chooses the chirality.** Take a field `K` of characteristic `p ∉ {2, 5}` and a root `x` of
  `x² = x + 1`. Then `x^p = x` when `p ≡ ±1 (mod 5)`, and `x^p = 1 − x` (the other root) when `p ≡ ±2`. The proof:
  - `(2x − 1)² = 5`;
  - Frobenius is additive, so `(2x − 1)^p = 2x^p − 1`;
  - Euler's criterion gives `5^{(p−1)/2} = ±1`;
  - `five_isSquare_iff` decides the sign.

  This is the residue-field form of "Frobenius at `p` fixes `φ` at the primes split in `ℚ(√5)` and swaps `φ ↔ ψ` at
  the inert ones".

**Computed (receipt `compute/receipts/2026-12-13_glued_genus_chirality`, positive, 70 s).** `σ` is `√5 ↦ −√5`, applied
to quaternion coefficients.
- `σ` fixes 24 of the 120 unit icosians: the Hurwitz units, which have no `√5`. It sends the other 96 outside the set.
  `σ(U)` is again a group of 120 elements of norm 1, the other chirality's icosians.
- `σ(J) ≠ J` as `ℤ`-lattices: the two chiralities are two icosian rings.
- `σ(J)` is `E8` for the same three functionals as `J`, `f(a + bφ) = a`, `a + b`, `2a − b`. In particular it is `E8`
  with `J`'s own form `(1, 0)`. So the two chiralities are two icosian models of one `E8`.
- Gluing three copies of `σ(J)` by `σ(h)`, for each of the three twists `h` that give Leech on `J`, gives Leech (196560
  vectors of norm 4). The golden twist `h = (φ⁻² + i − φ²k)/2` has the conjugate `σ(h) = (φ² + i − φ⁻²k)/2`.
- **The matter is chirality-blind.** In the golden-twist Hilbert theta difference over `ℚ(√5)` (`D(1) = 360`), the
  normalized values are `a(𝔭) = a(𝔭′) = 252` at the two primes above 11, and `−220` at the two above 19. The conjugate
  model gives `D_σ(I) = D(σ(I))` at every ideal within the trace bound. That is Galois-symmetric, as a lift from `ℚ` (the
  level-5 newform, `scratch/hilbert_analyse.sage`) must be.
  - The four FFT runs round with a maximal distance from an integer of `0.013` to `0.033`.
  - The Lean statement that a base-change eigen-system is invariant under swapping the two primes above a split `p` is
    left cited. Stated on a function of the norm it would be a tautology.

**Cited, not ported:** Tom's other repository `latticedefect/ym_gap` proves `rap_gal` (Galois conjugation reflects the
`E8` rapidity `2 log φ`) and `rap_up` (`YMGap/GoldenDescent.lean`).

**Interpretation.** The chirality reading is exact: two Galois-conjugate golden numbers, swapped by Frobenius at the
primes inert in `ℚ(√5)` (`frob_golden`), with two icosian models of `E8` and of Leech (the receipt). Any physical
reading of the two chiralities (handedness, matter and antimatter, and the like) is Tom's interpretation, not a theorem.

### With the open inputs of rank 16 as hypotheses (`Congruence691.lean`, 5 theorems, standard axioms)

- `cuspEigen_rank16` (no Galois input): if at `p` every class of rank 16 has `N` neighbours and the gluing is reciprocal,
  then `405 ∣ nbr p 0 1`, and `(405, −286)` is an eigenvector with eigenvalue `N − 691 t(p)`, `t(p) = nbr p 0 1 / 405`.
  The reason is `405 : 286 = |Aut E8⊕E8| : |Aut D16⁺|` and `405 + 286 = 691`, the numerator of `B₁₂` in `siegelMass 16`.
  So the cusp eigenvalue is congruent to the Eisenstein one mod 691 at every prime: Ramanujan's
  `τ(p) ≡ 1 + p¹¹ (mod 691)`. In Chenevier–Lannes' parameters (recalled), `N − μ = (1 + p + p² + p³)(1 + p¹¹ − τ(p))`.
- `cuspT_two`: at 2, `t = 45`, cusp eigenvalue `32895 − 691 · 45 = 1800`.
- `WardBalanced16 nbrOdd` (hypothesis): at every prime each class has `d16Neighbours p` neighbours and the gluing is
  reciprocal. It holds at 2 by the receipt; at odd primes it is a hypothesis on `nbrOdd`.
- `isHeckeEigen_cusp16`: under it, `(405, −286)` is a common eigenvector of all the gluing operators.
- `ramanujan691_of_holonomy`: under it and `GlobalHolonomy (rank16 nbrOdd)`, the cusp eigen-system is the Frobenius
  traces of a continuous 16-dimensional `ℓ`-adic `ρ`. At every prime `p ∉ S`, `p ≠ ℓ`, the trace of `ε⁰ ⊕ ⋯ ⊕ ε¹⁴ ⊕ ε⁷`
  minus that of `ρ` at a Frobenius element is `691 t(p)`: the cusp holonomy is the cyclotomic one mod 691 on traces.
  Its reduction as a representation mod 691 is not stated.

## Designs: how round each glued object is (Tom: "Yes, add them")

A finite set on a sphere is a `t`-design when every polynomial of degree `≤ t` averages on it to its average on the
sphere; equivalently every harmonic polynomial of degree `1..t` averages to 0.

**Measured** (receipt `compute/receipts/2026-12-12_glued_genus_designs/`, VERDICT positive). The generator is
`compute/sage/glued_genus_designs/glued_genus_designs.py` (`sage -python -I`, 6 s). It extends the other session's
`scratch/designs.py` (copied after reading it end to end), whose random-direction moment test it repeats. The exact
strength is Delsarte–Goethals–Seidel's: the first `k` with `S_k = ∑_{x,y} C_k^{(n/2−1)}(⟨x,y⟩/r²) ≠ 0`, minus one.

| object | vectors | inner products from one vector (`⟨x,y⟩/r²`: count) | strength | first nonzero `S_k` |
|---|---|---|---|---|
| E8 roots | 240 | 1: 1, ½: 56, 0: 126, −½: 56, −1: 1 | 7 | `S_8 = 1555200` |
| unit icosians (600-cell) | 120 | 1: 1, (1+√5)/4: 12, ½: 20, (√5−1)/4: 12, 0: 30, and the negatives | 11 | `S_12 = 14400` (exact over ℚ(√5)) |
| Leech minimal vectors | 196560 | 1: 1, ½: 4600, ¼: 47104, 0: 93150, and the negatives | 11 | `S_12 = 348229597716000` |

For Leech one row is used (5 rows checked to agree; that every row agrees is the transitivity of `Co₀`, cited). The
random-direction test gives the same 7, 11, 11.

**Proved** (`Designs.lean`, Mathlib only, `lake env lean` about 15 minutes for the kernel enumerations; output
`Designs.out`):
- `IsDesign t r2 X`, the moment form: for every `k ≤ t` and every `u`,
  `∑_{x∈X} (x·u)^k = sphereMoment n k · |X| · r2^{k/2} · (u·u)^{k/2}`. `IsDesignDelsarte t r2 X`: the Gegenbauer sums
  vanish for `1 ≤ k ≤ t`. That the two are equivalent is Delsarte–Goethals–Seidel (1977); it is cited, not proved.
- `e8RootsDbl_card`, `e8_inner_values`, `e8_inner_counts` (kernel): from every root, the other roots sit at
  `⟨x,y⟩ = 2, 1, 0, −1, −2`, 1, 56, 126, 56, 1 of them. `e8_double_sum`: any function of `⟨x,y⟩` summed over pairs.
- **`e8_isDesignDelsarte_seven`**: E8's roots pass Delsarte's test up to degree 7. **`e8_not_isDesignDelsarte_eight`**:
  they fail it in degree 8.
- **`e8_not_isDesign_eight`**, in the moment form itself: at `u = e₁`, `∑ x₁⁸ = 57/2` (`e8_moment_eight_e1`), while the
  sphere gives `sphereMoment 8 8 · 240 · 2⁴ = 30`.
- Not proved: `IsDesign 7 2 e8Roots` in the moment form. It needs the cited equivalence, or a polynomial identity in 8
  variables of degree 7 that the kernel does not reach at this size. The 600-cell (ℚ(√5) arithmetic in the kernel) and
  Leech (196560 vectors) are not in Lean; they are measured.

### The extra dimension (Tom: "that makes a lot of sense e.g. the extra dimension think about it")

A harmonic polynomial of degree `d` raises a theta series' weight from `n/2` to `n/2 + d = (n + 2d)/2`, so degree-`d`
harmonics act as `2d` extra dimensions. A lattice's shells stop being designs at the first `d` whose extra dimensions
reach a weight that carries a cusp form with the vanishing the lattice allows:

| rung | rank `n` | roots | breaks at `d` | `n + 2d` | cusp form | strength |
|---|---|---|---|---|---|---|
| E8 | 8 | yes | 8 | 24 | Δ (weight 12) | 7 |
| E8 ⊕ E8, D16⁺ | 16 | yes | 4 | 24 | Δ | 3 |
| Leech | 24 | no | 12 | 48 | Δ² (weight 24) | 11 |

Every rung with roots breaks when its extra dimensions reach 24, the Leech level. Leech, its roots removed, breaks only at
48. This is Venkov's pattern: extremal lattices of rank `24m`, `24m+8`, `24m+16` have 11-, 7-, 3-design shells (cited).

**Receipt** `compute/receipts/2026-12-12_glued_genus_extra_dimension/` (VERDICT positive; Tom: "Make it a receipt").
Generator `compute/sage/glued_genus_extra_dimension/`, `sage -python -I`, 8 s. It repeats the quick test
`scratch/extra_dimension.py`. The sums are exact: each zonal-harmonic shell sum depends only on the distribution of
`⟨x,v⟩` over the shell, and the Gegenbauer polynomial is evaluated in ℚ.
- **E8:** degrees 2, 4, 6 vanish exactly on shells 1–5. Degree 8 gives `1658880 · τ(n)` for `n = 1..5`, so
  `θ_{E8,P₈} = 1658880 Δ` on these shells.
- **E8 ⊕ E8:** degree 2 vanishes on shells 1–3. Degree 4 gives `215040 · τ(n)`, `n = 1..3`.
- **Rank-16 roots:** the roots of E8 ⊕ E8 and of D16⁺ are both exactly 3-designs (first Gegenbauer sum `6451200`
  at `k = 4` for both).
- **Leech, how the shell was built:** the norm-6 shell (16,773,120 vectors) is generated by shape from the congruence
  description of Λ. In `√8`-scaled coordinates: all coordinates of one parity `m`; the positions `≡ 2 (mod 4)` (for
  `m = 0`) or `≡ 1 (mod 4)` (for `m = 1`) form a Golay word; `∑ xᵢ ≡ 4m (mod 8)`.
- **Leech, the check on the build:** the same description, by the same shape method, reproduces the 196,560 minimal
  vectors and their inner-product distribution.
- **Leech, the sums:** against a minimal vector `v`, the norm-6 shell has `⟨x,v⟩ = ±3, ±2, ±1, 0` with counts
  47104, 953856, 4147200, 6476800. Degrees 2–10 vanish exactly on norms 4 and 6. Degree 12 gives `29722848893337600`
  and `−1426696746880204800`. Their ratio is `−48`, the `q³` coefficient of `Δ² = q² − 48q³ + ⋯`. So
  `θ_{Λ,P₁₂}` is a multiple of Δ² on these shells.

Reading, not proved:
- Δ is where every rooted rung's harmonics land. It is also the cusp form of the rank-16 gluing eigen-system
  (Chenevier–Lannes' `Δ₁₁[4]`, recalled), whose Ramanujan 691 `Congruence691.lean` finds in the gluing.
- The harmonic tower `8 → 24`, `16 → 24`, `24 → 48` sits on the gluing ladder `8 → 16 → 24` (`RH.LatticeStates`), each
  rung moved up by `2d`.
- The Molien count above is the same picture on `S³`: degree-`d` harmonics are `V_d ⊠ V_d`, and the left group sees the
  right factor as a `(d+1)`-fold extra multiplicity (13 at `d = 12`).
- In the record, the equivalence between Delsarte's test and the design property is proved in dimension 24:
  `isBS81SphericalDesign24_of_isGegenbauerDesign24` and its converse (`intake/raw/thesis_rh/lean_rh_final/SpherePacking/
  Dim24/Uniqueness/BS81/Thm14/AdditionTheorem/DesignEquivBridge24.lean`, the thesis's Bannai–Sloane port, on the
  thesis's pin; not read beyond the statements). Ported, it would give `IsDesign` from `IsDesignDelsarte` for Leech.
  E8 would need the same argument at `n = 8`.

### The links (cited, not proved, except where a receipt says measured)

- **Molien.** The orbit of a finite group `G ⊂ O(n)` is a `t`-design exactly when `G` has no invariant harmonic
  polynomial in degrees `1..t` (the average of a harmonic `P` over an orbit is the average of its `G`-projection).
  - Measured, same receipt: the Molien series of the binary icosahedral group acting on ℝ⁴ by left multiplication,
    times `(1 − t²)`, has harmonic invariants 0 in degrees 1–11, 13 in degree 12, then 21, 25, 31 in degrees 20, 24, 30.
  - Degree-`d` harmonics on `S³` are `V_d ⊠ V_d` under `SU(2) × SU(2)`; the left group sees `V_d^{2I} ⊗ V_d`.
    So 13 = (Klein's degree-12 invariant, one) × (the 13-dimensional `V_12`). 21, 25, 31 are his degree-20 invariant,
    the square of the degree-12 one, and his degree-30 invariant, times `V_d`.
  - So the 600-cell's strength 11 is 12 − 1: Klein's first icosahedral invariant.
- **Venkov.** The shells of a lattice `L ⊂ ℝⁿ` are `t`-designs exactly when the theta series with a harmonic polynomial
  `P` of degree `1..t` vanish. For `deg P = d ≥ 1` these are cusp forms of weight `n/2 + d`.
  - E8 (`n/2 = 4`): the weights 6, 8, 10 carry no cusp forms (Mathlib's `CuspForm.rank_eq_zero_of_weight_lt_twelve`,
    used in the record's `E8Theta.lean`, whose `cuspForm_weight4_eq_zero` is the weight-4 case and gives `θ_{E8} = E₄`).
    Weight `4 + 8 = 12` carries Δ, so E8 holds to 7 and breaks at 8, as `e8_not_isDesignDelsarte_eight` and the receipt
    find.
  - Leech (`n/2 = 12`) has no roots, so every harmonic theta series lacks the `q¹` term: it vanishes to order 2 at `i∞`.
    The first cusp form vanishing to order 2 is `Δ²` in weight 24 = 12 + 12, so Leech holds to 11 (`LeechLock.lean`:
    `theta_coeff`, `leechForm_eq_thetaLeech`).
  - Reading, not proved: the twist that removes the roots raises the vanishing order at the cusp from 1 to 2, and the
    strength from 7 to 11. This is the same photon/matter split as the gluing (Eisenstein part `E₄`, `E₁₂`; the matter
    in the cusp forms).
  - The record's `F_vanishing_order`, `G_vanishing_order` (`plans_2026-11-02/sphere_packing/port/SpherePacking/
    ModularForms/FG.lean`) belong here, not with Stepanov. They say Viazovska's forms `F`, `G` vanish to order 2 at `i∞`:
    vanishing at the cusp, the mechanism of the Leech line.
- **Stepanov, and the new proofs.** The record's Stepanov vanishing is vanishing on the Frobenius-fixed points
  `{x : x^q = x}`, a Zariski-closed, Frobenius-invariant set:
  - `stepanov_vanishing_roots` and `stepanov_vanishing_nonzeros` (`Vendor/Nov01/StepanovVanishing.lean`; intake original
    `plans_2026-11-01/hasse/StepanovVanishing.lean`): Hasse derivatives below order `ℓ` of the auxiliary vanish at the
    points;
  - `hasse_vanishing_card_bound` (`Vendor/Nov01/RiemannHypothesisHEC.lean`): a nonzero polynomial vanishing to order
    `ℓ` on `S` has `|S| ≤ deg/ℓ`.
  - OpenAI's ERH paper opens the same way (`main.tex` 249–260, read): `t^Q − t` vanishes at every rational point; over
    `ℤ`, `a^p − a ≡ 0 (mod p)` depends on `p`, which is why they pass to the Vandermonde and then to tensors.
  - Their Schanuel engine (the Monodromy paper, Theorem 7.3: vanishing at one point spreading over the Zariski closure of
    a Galois orbit) is relayed by the other session; I have not read it.

## All places: the mass formula is an identity, the new proofs need an inequality

Siegel's mass formula here (`mass_rank8`, `mass_rank16`) is an identity across all places: the sum over the classes
equals a product of local densities, written with Bernoulli numbers. The two new RH/ERH proofs need an inequality across
all places, the product formula used as a bound:
- In the record, `RH.StepanovM5.sum_mult_log_le_log_abs` (`Vendor/Whole/Nov20/StepanovM5.lean`, proved): a nonzero integer
  divisible by `p^{ℓ_p}` has `Σ ℓ_p log p ≤ log |N|`.
- `RH.LevelZ` (`plans_2026-11-21/level_z`) is the door: an integer system with (a) collapse, (b) nonzero, (c) size gives RH
  through Siegel's lemma. Its construction node `system_on_windows` is a `sorry`. Its Vandermonde quick test meets (a) and
  (b) by construction and (c) only linearly.
- OpenAI's ERH paper (`upstream/SOURCES.md`; `main.tex` 211–297, read) opens with the same inequality,
  `r Σ_{p≤M} log p ≤ log|n| ≤ D` ("the product formula for ℚ"), and the same Vandermonde auxiliary (one integer vanishing
  at every `p ≤ M`, because columns `t` and `t^p` agree mod `p`). It then replaces the integer by a tensor priced at every
  place.
  - Their Lean's two inputs are `ArithmeticBound` (gain per lane bounded above under prime excess) and `GainLowerBound`
    (arbitrarily large gain by construction). Both rest on `OAI.NumberTheory.Transcendence`: 11,724 files, not fetched or
    read.
- Alpöge's route gets the multiplicity from chains of theta lifts instead (relayed by the other session: `alpo.ge/remark.pdf`;
  not read here).

## Asked in passing (Tom, 2026-12-12)

- "didn't my rh-lean or lattice collab prove the cone": no. The cone OpenAI's ERH imports is `OAI.NumberTheory.Transcendence`.
  - rh-lean has its integer version, `sum_mult_log_le_log_abs` (proved), and the systems door `RH.LevelZ`, whose
    construction node is a `sorry`.
  - The lattice collab (`intake/raw/lattice_collab`, 916 Lean files) has no tensor price, product-formula bound or Siegel
    lemma (grep).
- "the light cone":
  - rh-lean's `RH.LightCone` (`Vendor/Whole/Nov16/LightCone.lean`) proves `re_half_iff_confined`, unconditionally:
    `Re s = ½` iff `p^s + p^{1−s}` is real with square `≤ 4p`. It proves `rh_iff_zeros_confined`, `RiemannHypothesis` iff
    every nontrivial zero is confined at `p = 2`. That is an equivalence: it moves RH onto the light cone and does not
    prove the confinement.
  - The lattice collab has no light cone (grep).
  - OpenAI's cone is another object: the upper cone `{0 < P₀ < P₁}` of their price plane (`Resonance/Secant/Cone.lean`,
    `coneIntegral`). The paper's Proposition `t:jointcone`, joint saturation in the upper cone, is a lower bound on read
    costs. Their Lean states the consequence it uses, `PulseSaturation` (`Spec.lean`).

## Route

**In the tree (2026-12-13; Tom: "no move from intake in the theory everything", "lets start wrapping up and getting
everything commited and into the dag").** Units 64 and 67 (`scripts/pipeline/units/unit64.spec.json`, `unit67.spec.json`) file every
Lean file of this folder and the 49 intake modules they import; the folder's Lean sources are retired (they are
in git history at the commits the ledger names). Each module is `Vendor/<MonDD>/<Module>`, every theorem is
a `Theorems/Thm_*` statement with a `Solutions/S_*` proof, and the definitions it uses are in `Definitions/Def_U64_*` and
`Def_U67_*`; the descent imports grh-compact from `Ports/GrhCompact`. 518 statements: 516 on the standard axioms from the
tree (`axioms_units64_65.out`); the 2 open are HeckeMatch's (G) `geomFibreCount` and its target, and HeckeMatch's (L4)
applies `RH.GluedGenus.exists_primeHeckeSet_injective_cosets`. Other sessions import the names by
`Theorems.Thm_<id>` and `Definitions.Def_U64_<Module>`.

**On the map (2026-12-13; Tom: "why are these scratch and not incroporating into the the dag").** The folder is in `scripts/intake_modules.tsv`. That covers its 21 modules and the 120 intake modules it imports and that were not listed: grh-compact's 80-file Chebotarev port, the `flt_ramanujan`/`brandt_ramanujan` chain, `rank16_holonomy`, `phase_independence`, `KerrOrbits`, `HeckeTouch`/`ErgoBand`/`ErgoTemp` and `Octavians`. `scripts/intake_graph.py graph` read the theorem-bearing ones into `dag/intake_graph.jsonl` (412 rows added, none lost), and `scripts/viewer.py` drew them. `dag/STATE.md` §5 has the folder's row: what is proved, and the open inputs as attack points. The `Theorems/`, `Solutions/` and `Vendor/` filing (Prove2me, `scripts/pipeline/file_unit.py`, `vendor.py`) is not done: CLAUDE.md allows it only on Tom's word.


`no route` to the roots: no door to `RH.riemann_hypothesis` or the GRH root applies these results. The one door written is
`toHalfStepFamily` (`GenusHalfStep.lean`). It applies `ward_rank16_two` and `balancedAt_rank16_two` to make the genus at
2 a `YangMills.HalfStepFamily`, the shape of the Brandt levels. Of that family's results, `not_ramanujan_rank16_two`
uses `Ramanujan`. The open field is a Langlands-type statement, not an input of any door I found. I did not read
`dag/ROUTES.md` for a route that could take it as input.

## In the record already (searched `dag/graph.jsonl`, `dag/intake_graph.jsonl` for mass, neighbour, Leech, E8, genus, Bernoulli, unimodular, Frobenius; nothing for neighbour, Niemeier, Kneser)

- `RH.LeechLock.bernoulli_twelve`, `bernoulli_sixteen` (`decide +kernel`, reused here); `RH.Doubling.bernoulli_16` (stepwise).
- `RH.Thesis.PackingMass` (Theorems/): the quaternion analogue. Brandt matrices self-adjoint for the mass
  (`selfAdjoint41`, `selfAdjoint83`), Eichler's mass `∑ 1/|aut| = (83−1)/24` (`eichler83`). `RH.FLTLaws.fibre_mass`
  (mass formula of a finite action).
- `CerednikDrinfeld.ssFrobMatrixC_apply_eq_classSetHeckeMatrix_primeHeckeSet_of_forall_toValuationSubring_eq_comap_moduliPlace`
  (Vendor/FLT): Frobenius equals Hecke on a class set, the one-place version of the holonomy for Brandt classes.
- `RH.TwoSheets` (Golay by the kernel, Construction A sheets), `RH.HopfE8`, `GoldenIcosian`, `RH.LatticeStates`
  (ranks 8, 16, 24 as states), `RH.LadderRing` (Leech theta).
- `YangMills.HalfStepFamily` (`plans_2026-11-17/ym_gap_newer/LatticeClasses.lean`), joined by `GenusHalfStep.lean`;
  `RH.ThetaLifts` (`plans_2026-11-21/theta_lifts`: `thetaCoeff_one`, `ramanujan_iff_theta` on every half-step family);
  `RH.Thesis.PackingMass` (`plans_2026-11-01/packing/MassFormula.lean`, the Eichler mass at 41, 83, 167).
- Not read: `dag/STATE.md`, `LIVE_PROOF.md` beyond a grep, the viewer.

## Next, if wanted

1. Existence of Frobenius elements in Mathlib's form (from `IsArithFrobAt.exists_of_isInvariant` on finite quotients and
   compactness), so that `HasGaloisRep` provably constrains every p.
2. (done: `globalHolonomy_rank8`.)
3. Rank 16 at odd p: 7,176,640 3-neighbours per class (needs orbits), or `nbrOdd` from the Chenevier–Lannes eigenvalues.
4. Rank 24: 24 Niemeier classes, mass above.
5. A Gram-matrix field, so that Lean checks det 1 and evenness of each class by `decide`.
