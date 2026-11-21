# N4 in the code: what it asks, which forms of it carry content, and where Tom's five ideas sit (2026-11-21)

Tom: "tell me more about what n4 needs mechanically or in the code"; "I think its the erosphere, theromdynamic flipping coin
memeory and the coupling of the heck freuqnecies that are probablistic and connect to how z2 goines to e8, and to leech and
and 32... and how those freuqencies releate to ellipitcal curves". Everything below is read from the Lean named; file paths
are under `intake/raw/` unless they start with `Vendor/`.

## 1. The statement
`RH.AlpoSkeleton.WindowBound` (`plans_2026-11-20/alpo_skeleton/Skeleton.lean`):
`∀ ψ : PChar, ∀ θ > ½, HasWindows {x | (Level.cyc ψ).Gm x ≤ x^θ} (3/2)`, with
- `HasWindows S la := ∀ y, ∃ Y ≥ y, ∀ x ∈ [Y, Y^la], x ∈ S` (stretches `[Y, Y^{3/2}]` beyond every point);
- `Level.Gm y := Gz y + Σ_{ψ' ∈ Nt} wt ψ' · Re gChiL(ψ'.χ, y)`, `Nt` the nontrivial characters inducing the powers of `ψ`,
  `wt = (3o + 1)⁻¹` at the cyclic level (`Level.wt_cyc`), `o = |⟨ψ⟩|`;
- `Gz y = Σ_{n ≤ y} Λ(n)(y/n − 1) − y log y + (1 + γ)y` (`RH.GzDoor.Gz`);
- `gChiL χ y = Σ_{n ≤ y} Λ(n)χ(n)(y/n − 1)⁺ + y·L′(1, χ)/L(1, χ)` for `χ ≠ 1`.
At each `x` this is a finite sum (plus the constants `γ`, `L′/L(1, χ)`); the statement is about every `x` of infinitely many
stretches, so no finite computation certifies it.

What it feeds, all proved: `formB_strip_cyc` (N3, `RH.WindowedLandau`) and N4 give `zeroFreeAll`, `imprimitive` lifts it to
`EveryCharacter` (the GRH root's statement), the sealed `AlpoClose` door gives RH. At the trivial character `Gm = Gz`
(`scratch/n4_one_gz.lean`, `cyc_one_Gm`) and N4 there alone gives RH (`scratch/n4_one.lean`, `rh_of_windowBound_one`).

## 2. The forms of N4 in the record, and which carry content
| form | Lean | what it asks | content beyond N4 |
|---|---|---|---|
| N4s | `StepanovAt o C ε x G` | numbers `n nT nT2 m b k aE Err S` in `SizeWindows` (`m ∈ [x^{1/2−ε}, x^{1/2+ε/2}]`, `k ∈ [xm, n² x^{1/2−ε}]`, `Err ≤ …`) with `nT m b (nT2/n)/2 · ((G − S) − 4x^{1/2+ε}) ≤ Err + 2nT m b/x` | **none**: `stepanovAt_of_le_mult` takes `n = nT = nT2 = ⌈xm⌉`, `b = 1`, `k = xm`, `aE = Err = 0`, `S = 4o x^{1/2+ε}` and gets it from `G ≤ 4(o+1)x^{1/2+ε}`; `windowBound_iff_stepanov` |
| per-unit (Core) | `UnitBoundAt Λ ξ C ε x` | numbers in `SizeWindows` and weights `w t j ≥ b` with `Σ_t Σ_j (ask − main)(w x, w) ≤ errB` | **none** at one host: `unitBoundAt_of_le` gets it from `Gm − Tw ≤ 2x^{1/2+Cε}` |
| host (Core) | `HostAt Λ ξ ε x` | `‖gT(ξ, x)‖ ≤ x^{1/2+ε}` and the same for every twist `φξ` | it is the same kind of bound for another real character `ξ` (two-sided) |
| auxiliary integer | `LevelAuxM ψ x m E` | `Z : ℤ`, `Z ≠ 0`; primes `S`, exponents `mult`; `p^{mult p} ∣ Z`; **count** `m · levelCount ψ x ≤ Σ_{p∈S} mult p · log p`; **size** `log |Z| ≤ m · levelMain ψ x + E` | **yes**: an object. `Gm_le_of_levelAuxM`: `Gm x ≤ E/(m(6o + 2))` by the sealed M5 count `sum_mult_log_le_log_abs` (`Σ mult p log p ≤ log |Z|`); `windowBound_of_levelAux` asks `E = m x^{1/2+ε}` on windows |
| for `Gz` alone | `GzAuxM x m E` (`gz_auxiliary/`), `RankAux` (`rank_bound/`) | the same with `Sz` and `x log x − (1+γ)x`; `RankAux` spreads the count over several nodes `y_j` and pays the size once | yes, same shape |

`levelCount ψ x = Σ_{n≤x} Λ(n) c(n)(x/n − 1)`, `c(n) = (6o + 2) + Σ_{χ ∈ Nt} 2 Re χ(n)` (a weighted count of the primes by their
class in `⟨ψ⟩`); `levelMain ψ x = (6o + 2) x log x − A x`. Core's `ask` is the same count with the host's inert weight
`kap = (1 − ξ(n))(1 + Σ wt Re φ(n))` (`kap_eq_inert`) and `ask_sub_main`: `ask − main = w (Gm − Tw)`.

So the content is a construction of `Z` (or of a bound on `Gm` directly). Mechanically `Z` must have:
1. **divisibility from a reason**: `p^{mult p} ∣ Z` with `Σ mult p log p ≥ m · levelCount`, i.e. every prime `p ≤ x` divides `Z`
   about `m` times its weight in the count, and this must hold without knowing the primes' distribution (if the exponents are
   chosen after counting, `exists_aux_rounding_once`, the size condition is the bound itself);
2. **size from the construction**: `log |Z| ≤ m · levelMain + m x^{1/2+ε}`;
3. **multiplicity `m ≈ √x`**: with `m = 1` the best `Z` is the factorial up to rounding, and its excess is `γx`
   (`Gz_le_factorial`; quick test `gz_auxiliary/scratch/`: `R(x) = γx − (about 1.1)√x`, whatever the construction, when the
   divisibility dominates the count one prime at a time). The excess must not grow with `m`: `m` copies of the count paid by one
   excess `m x^{1/2+ε}`, i.e. `x^{1/2+ε}` per copy. That is Stepanov's mechanism (a polynomial vanishing to order `m` at all the
   points, of controlled degree), here over `ℤ`.

## 3. Tom's five ideas against that slot
| idea | in the record (Lean) | what it concludes | in N4's slot |
|---|---|---|---|
| ergosphere (Kerr) | `RH.Bootstrap.Kerr.riemannHypothesis_of_zeros_in_gap`, `rh_iff_zeros_in_gap` (`Vendor/Whole/Nov16/Bootstrap.lean:1481,1499`); `plans_2026-11-08/kerr_superradiance/` (`WardSpectral`: `spectral_iff_rh`) | RH iff at every zero `ρ` the place-2 variable `2^ρ + 2^{1−ρ}` is real in the gap between the slits | an equivalence on the zero side; gives no bound on `Gm` and no `Z` |
| thermodynamic coin memory | `RH.LettersCharacters.coin_memory` (`χ(p^k) = χ(p)^k`), heads/tails identities and positivity (`letters_characters/`); `RH.ThermalChessboard` (`plans_2026-11-20/chessboard_rungs/`); at a real coin `Gm = (6/7)Gz + (1/7)·heads` (`Level.Gm_cyc_coin`) | identities; `|Re Schi| ≤ Sz` (size `x log x`); the thermal kernel is not reflection-positive across a wall; Weil positivity on the rungs `3·2^{k+1}` gives RH | N4 at a real coin is an upper bound on `Gz` and the heads count; the coin identities say what is counted, not a bound of size `x^{1/2+ε}` |
| Hecke frequencies, probabilistic | `RH.LevelJoin.HeckeTwo` (`traceTwo_q`, `traceSq_q`, checked on LMFDB at 1,224 prime levels), `RH.LevelPencil.gz_le_of_pencils` (`plans_2026-11-21/level_pencil/`), `levelFluct_eq_tails` (Brandt count `= ¼ tails(χ₋₄) + ⅓ tails(χ₋₃)`), `levelFluct_ge_main`; LIVE_PROOF 2026-11-12 (Born witness from Hecke-2 eigenvalues follows Serre's `μ₂`, grows with the dimension); `247_finite_explicit_formula.sage`: "the tower AVERAGE is Serre equidistribution; the POINTWISE upgrade = RH" | the pencil `8 − T₂²` is `≥ 0` at every level from the characters' values; summed over the levels it bounds `Gz` by about `x²/2`; nonnegativity of `dim − mass` gives the Brandt count's lower side at size `x log x`; equidistribution controls averages | the right objects (the Brandt count is the coins' tails) with bounds of the wrong size: `x²/2`, `x log x`, against `x^{1/2+ε}`; the probabilistic law gives `o(·)`, and its power-saving form is RH-strength |
| `ℤ²` → E8 → Leech → 32 | `RH.LeechLock.riemannHypothesis_iff_leechLockSum`, `riemannHypothesis_iff_bwLockSum` (`Vendor/Whole/Nov17/LeechLock.lean:702,813`); `RH.CodeHodge` (extended Hamming, `RM(1, m)`); `RH.CyclicCode` (`plans_2026-11-20/cyclic_code/`: a quadratic-residue code word gives `m` with `p ≤ m²`, `m ≤ p^{1/2+ε/2}`); icosians (E8 over `ℚ(√5)`) | RH iff the zeros of `Z_Λ + (65520/691) L(Δ)` (Leech) or the Barnes–Wall analogue lie on the line; the code gives a number `m` in the multiplicity window | equivalences on the zero side; the code's `m` fits `MultWindow` but `StepanovAt` asks only numbers, so a multiplicity alone adds nothing (§2); it would count as the `m` of a `LevelAuxM` whose `Z` is built from the code |
| the frequencies and elliptic curves | `RH.P2M.WeilConjectures.weil_conjectures_curves` (sealed; Hasse–Weil for curves over `𝔽_q`), Eichler–Shimura doors (`plans_2026-11-12/weil_eichler_stacks/`, `eichlerCorrespondence_of_pointCountLe`); the coins as the five elliptic curves over `𝔽₂` (`plans_2026-11-21/hodge_cohomology/` §4) | `|a_q| ≤ 2√q` for every curve over every finite field; Hecke eigenvalues of a level are point counts | the square root in N4 (`x^{1/2+ε}`) is the same square root as Hasse's, which is why this family is natural; but N4 is one coin over all levels up to `x`, not a point count over one finite field (`hodge_cohomology` §4), and the per-level bound does not sum to it (the pencils' `x²/2`) |

## 4. What would connect them, stated as the slot
A term of `LevelAuxM ψ x m (m x^{1/2+ε})` for every `x` of the windows, with `m ≈ √x`, where `Z` is built from the Hecke /
elliptic-curve / lattice data so that (1) the primes counted by the level divide `Z` to order about `m` for an algebraic reason
(an Eichler–Shimura congruence, a supersingular or inert reduction: the remark's `D^p ≡ 0` on a CM curve at inert `p`), and
(2) `log |Z|` is bounded by the construction (a degree or height bound, where Ramanujan–Hasse `|a_q| ≤ 2√q` could enter).
Nothing in the record builds such a `Z`; the closest objects are the factorial (`m = 1`, excess `γx`), the rounding auxiliary
(exponents chosen after the count, circular), and the CM-point integers (excess larger than the factorial's).

## 5. The trees (Tom: "so that tree that pops up", "that of the banach contraction of the primes")
- **The Banach contraction over the primes.** `RH.Thesis.BanachWiden.widen_core_of_banach_approx` (`Theorems/`, proved): if at
  every level `n ≥ 2` and pole-free window `g` there are approximants `Q n k g ≥ 0` with
  `|Q n (k+1) g − weilForm n g| ≤ κ |Q n k g − weilForm n g|`, `κ < 1`, then `0 ≤ weilForm n g` (the widening step). With
  `Q_k` the Weil form at level `n` with the Euler determinant over the first `k` primes, each its whole local factor (receipt
  `2026-11-16_grassmann_banach`, NEG, LIVE_PROOF §8): `hpos` fails at every `n = 3 … 8` already at `k = 0` (least value
  `−0.154 … −0.636` per unit norm), the determinant over every proper subset of the primes is negative, the errors are
  indefinite; only `n = 2` (one prime) meets both hypotheses. Its side is the Weil form at a level (the RH root's route through
  `widen_core_ge_three`), not N4's prime sum.
- **The 2-isogeny tree.** `RH.ChessboardRungs` (`plans_2026-11-20/chessboard_rungs/`): `pairLadder_sq` (squaring the scale is
  `t ↦ t² − 2`, the doubling of a Satake angle), `pairLadder_eq_two_iff` (rung 0 is the line), `rungs` (3, 6, 12, 24, 48: the
  sphere sizes of the 3-regular tree, the degrees of the primitive Hecke correspondence at `2^k`, the indices of `Γ₀(2^k)`).
  Its quotients at the prime levels are the Brandt graphs, whose adjacency is `T₂` (`HeckeTwoTrace`, `LevelPencil`).
- **In N4's slot.** Neither supplies the object of §2. The contraction would have to act on the level's prime sum `Gm` as
  primes are added, toward a bound with error `x^{1/2+ε}`, not on the Weil form at a fixed level; the tree's Ramanujan bound on
  its quotients is a per-level size (item 2 of §2), not the divisibility (item 1) and not the sum over the levels up to `x`
  (the pencils' `x²/2`).

## 6. "It takes all the primes below it", and the determinant from Stepanov (Tom, 2026-11-21)
- **All the primes.** In N4's slot every prime `p ≤ x` enters: `levelCount ψ x` sums over `n ∈ [1, ⌊x⌋]`, so `Z` must carry
  every prime below `x` to about `m` times its weight (the factorial `⌊x⌋!` is that product with `m = 1`). On the Weil-form side
  the Banach run says the same (`compute/receipts/2026-11-16_grassmann_banach/RESULTS.md` §1): the least value of the form with
  the Euler determinant over a set `S` of primes is negative for **every proper subset** of the primes `≤ n` at every
  `n = 3 … 8`, and positive only for all of them (`W_n`: `9.85e−8, 3.13e−12, 8.18e−17, 1.05e−21, 1.37e−26, 1.28e−31` at
  `n = 3 … 8`). No prime-by-prime path stays nonnegative; only the complete determinant does.
- **Stepanov's determinant over `𝔽_q`, in the record (sealed, `Vendor/Nov01/Stepanov*.lean`, `Vendor/P2M/.../WeilStepanov`).** The
  auxiliary is a nonzero solution of a linear system with fewer constraints than unknowns
  (`exists_nonzero_solution_of_finrank_lt`, `stepanov_system_has_solution`, `stepanov_constructed_nonzero`), vanishing to
  order `ℓ` at every rational point by the collapse `hasseDeriv b (X^q) = 0`, so `ℓ · #points ≤ degree` (Hasse–Weil).
- **Over `ℤ`, all primes at once (in the record, `Vendor/Nov03/StepanovChase.lean`).** The collapse is false in characteristic 0
  (`hasseDeriv_X_pow_ne_zero_charZero`), but the Adams operation `ψ^p = expand p` lifts Frobenius mod every prime
  (`adams_lifts_frobenius`) and the collapse holds mod `p` (`adams_collapse_mod_p`: `hasseDeriv b (X^{p^n}) ≡ 0 mod p` for
  `0 < b < p^n`). This is item 1 of §2 (divisibility for a reason) at every prime at once.
- **The size over `ℤ` (Mathlib at the pin).** Siegel's lemma, `Int.exists_ne_zero_int_vec_norm_le`: an integer matrix `A` with
  more columns `n` than rows `m` has an integer `t ≠ 0` with `A t = 0` and `‖t‖ ≤ (n · max 1 ‖A‖)^{m/(n−m)}`. It is the integer
  form of `exists_nonzero_solution_of_finrank_lt` with a bound: item 2 of §2 (size from the construction).
- **Missing, as Lean statements:** (a) the integer system whose Siegel solution is an auxiliary `P ∈ ℤ[X]` (or a matrix of values)
  such that a number `Z` built from it is divisible by `p^{≈ m·weight}` for every prime `p ≤ x` the level counts (from the Adams
  collapse); (b) `Z ≠ 0` (the integer form of `stepanov_constructed_nonzero`); (c) the bookkeeping `log |Z| ≤ m · levelMain ψ x +
  m x^{1/2+ε}` from Siegel's bound, with `m ≈ √x`. With (a)–(c) a term of `LevelAuxM` follows, and `windowBound_of_levelAux`,
  `everyCharacter_of_stepanov` take it to the GRH root's statement. Skeleton: `RH.LevelZ` (`plans_2026-11-21/level_z/`):
  `IntSystem` with (a)–(c) as `Collapse`, `Nonzero`, `Size`, Siegel's lemma and the doors proved, one node `system_on_windows`.

## 7. Stepanov through the Ihara determinant (Tom: "the walks should give it to you", "the ihara determinate is zeta so see if you can use the stepanov")
- **The walks give the determinant (in the record, no `sorry`).** `RH.WalkCounts.elemList_getLast`
  (`plans_2026-11-15/wilson_cycles/NewtonBridge.lean`): the Faddeev–LeVerrier recursion on the walk counts `Tr M, …, Tr M^n`
  returns the characteristic polynomial's coefficients and, last, `det M`; `RH.IharaKM.trace_W_pow`, `cycle_expansion`: the Ihara
  determinant as a product over closed reduced paths.
- **The Ihara determinant is a zeta of a curve over `𝔽₂`.** On the Brandt module at a prime level `p`, `det(1 − T₂ u + 2u²)` is
  `(1 − u)(1 − 2u)` (the photon, the zeta of `P¹/𝔽₂`) times the L-polynomial of `X₀(p)/𝔽₂` (Eichler–Shimura; not in Lean).
- **Stepanov on it is in the record, wired.** `RH.P2M.WeilConjectures.weil_conjectures_curves` (sealed: RH for every smooth
  projective curve over a finite field; `weil_stepanov` is Stepanov's count for `y² = f(x)`) → `ramanujan_of_pointCount_le` →
  `RH.EsTower.WireStacks.eichlerCorrespondence_of_pointCountLe` (`plans_2026-11-12/weil_eichler_stacks/`): every photon-free
  Brandt eigenvalue has `|λ| ≤ 2√ℓ` at every Hecke prime `ℓ`; `RH.Thesis.Ihara.cuspidal_on_critical_circle` (sealed): then the
  Ihara roots lie on `|u| = 1/√ℓ`. Open input: `EichlerShimuraPointCountLe` (the Brandt eigenvalues are Frobenius eigenvalues of a
  curve over `𝔽_ℓ`), Eichler–Shimura, published, not formalized. The certified levels `11 ≤ q ≤ 293` have it by certificate.
- **What it gives in N4's slot.** Per level, an absolute bound on each eigenvalue. N4 is one sum over all levels `p ≤ x`, and the
  record's trace identities say how the levels enter it (`RH.LevelJoin.HeckeTwo`, `level_join/HeckeTwoTrace.lean`): the first walk
  moment `2 tr B₂ = traceTwoZ q` is a combination of the coins' values at `q` (bounded in `q`), so summed over `p ≤ x` it is the
  coins' twisted prime sums, the unknown of N4 itself; the second moment `12 tr B₂² = traceSqZ q n` carries the dimension `n`, so
  the positivity Stepanov gives (`8 − T₂² ≥ 0`) sums to the main term `5 Σ_{p≤x} w(p)(p − 1) ≈ x²/2` (`gz_le_of_pencils`). An
  absolute per-level bound adds up over the levels (genus `≈ p/12` at level `p`); N4 needs the levels' errors to cancel to
  `x^{1/2+ε}`, which is the record's "the tower AVERAGE is Serre equidistribution; the POINTWISE upgrade = RH" (`247`), and the
  Banach contraction across the levels converges to Serre's `μ₂` average, not to `ζ`'s form (`2026-11-12_born_exact`, NEG).
- **Where a Stepanov count could still enter N4.** Not as the per-level Ramanujan bound, but as the integer `Z` of §2: a product or
  determinant over the levels `p ≤ x` whose divisibility by each `p` comes from the level's supersingular structure (the CM curve's
  `D^p ≡ 0` at inert `p`, the remark's item 2) and whose size comes from its degree; the CM-point integers tried for this miss by
  more than the factorial (`gz_auxiliary/scratch/cm_integers.out`).
