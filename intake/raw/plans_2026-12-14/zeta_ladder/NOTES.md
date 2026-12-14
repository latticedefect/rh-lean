# zeta_ladder: the regular rungs of ζ(1 − k) and the Eisenstein congruence primes (2026-12-14)

Tom, 2026-12-14: "Yes, build them" (after "put it all in the tree").

The Lean is in the tree, not here: `Vendor/Whole/Dec14/ZetaLadder/ZetaLadder.lean`, module
`Vendor.Whole.Dec14.ZetaLadder.ZetaLadder`, namespace `RH.ZetaLadder`. It imports Mathlib and `RH.Rank24Ladder`
(`Vendor/Whole/Dec14/Rank24Ladder/Rank24Ladder.lean`, which brings `RH.LeechLock`). Pin: rh-lean's (Lean v4.33.1,
Mathlib `0df444a`). Built with `lake build Vendor.Whole.Dec14.ZetaLadder.ZetaLadder` (about 11 s). `Axioms.lean` here
prints the axioms of its 40 theorems into `axioms.out`: every one is `[propext, Classical.choice, Quot.sound]`, no
`sorry`, no `native_decide`. Not yet in `Vendor.lean` (the parent session wires it). Receipt:
`compute/receipts/2026-12-14_zeta_ladder/` (script `compute/sage/zeta_ladder/zeta_ladder.py`), VERDICT: positive.

## Sources

* The reader of `fresh_start`: `intake/raw/plans_2026-12-14/fresh_start_dig/LOOKED_AT.md` l.16 (item 4, "the ζ ladder
  and the regular rungs": corrected, new and provable), l.89–90 and l.93 (notes 47, 48, 51), l.131. Its checks: session
  scratchpad `fs/C/check2.py` l.27–31 (196560 against the Leech form at 2), l.33–36 (`ζ(1 − k)`, `2/ζ`, `dim S_k` for
  `k ≤ 18`); read and re-derived, not copied.
* The notes themselves (session scratchpad `np/fresh_start/`, read-only, outside the repository):
  * 47 (`47_navier_stokes_lives_in_24d_photon_is_the_evidence_2026-05-25.md`) l.13, l.47 and l.231–241: "196560 =
    240·7·9·13 = E₈·b·9·(l_max + 2)"; l.192–194: `Θ_Λ = E₁₂ − (65520/691)Δ`.
  * 48 (`48_riemann_prime_connection_monster_in_24d_2026-05-26.md`) l.11–13, l.36–44, l.77–123 (the ladder
    `ζ(−n)⁻¹ = −12, 120, −252, 240, −132` at `n = 1 … 9`, "`ζ(−7)⁻¹ = 240` is the α vacuum base"), l.127–160 (the break
    at `n = 11` "= matter prime", "691 … the smallest modular-form irregularity prime", l.39 and l.136), l.173–192 (the
    pattern "resumes" at 13 and, in the table l.187–192, again at 17).
  * 51 (`51_complete_synthesis_kerr_to_yang_mills_2026-05-26.md`) l.108 ("the matter prime 11 is the 24D spin
    count"), l.725–733 ("β₀ = 11 = the matter prime"), l.932–936 ("196560 = 240·7·9·13", closed).
* In the tree: `RH.Rank24Ladder` (`bernoulli_values` l.411, `E_coeff_one` l.464, `E4_coeff_one` l.473,
  `f16_coeff_two` … `f22_coeff_two` l.494–521, `f18`, `f20`, `f22` l.433–437, `E12` l.864, `siegelMass` l.643,
  `siegelMass_24_num_den` l.674); `RH.LeechLock` (`lockConst` l.129, `tau` l.514, `tau_one` l.516, `tau_two` l.529,
  `bernoulli_twelve` l.541, `ThetaLeech` l.550, `leech_coeff_thermo47` l.582, `f16_coeff_one` l.729).
* Mathlib at the pin: `riemannZeta_neg_nat_eq_bernoulli` (`NumberTheory/LSeries/HurwitzZetaValues.lean` l.251),
  `ModularForm.dimension_level_one` (`NumberTheory/ModularForms/LevelOne/DimensionFormula.lean` l.248, with
  `CuspForm.rank_eq_zero_of_weight_lt_twelve` l.153 and `CuspForm.discriminantEquiv` l.63), `hasSum_zeta_nat`
  (`NumberTheory/ZetaValues.lean` l.430), `EisensteinSeries.E_qExpansion_coeff`
  (`NumberTheory/ModularForms/EisensteinSeries/QExpansion.lean` l.323), `Real.pi_lt_d2`
  (`Analysis/Real/Pi/Bounds.lean` l.163), `bernoulli'_def` (`NumberTheory/Bernoulli.lean` l.92); von Staudt–Clausen is
  `Bernoulli.vonStaudt_clausen` (same file, l.665), not used in a proof here.

The brief asked to prove the dimension formula only if Mathlib has it at the pin, and to state the ζ side with
`riemannZeta` if Mathlib has `ζ(1 − k) = −B_k/k`. Mathlib has both, so the cusp-form side is a theorem, not a cited
list, and every statement is about Mathlib's `riemannZeta`, `bernoulli` and `CuspForm 𝒮ℒ k`.

## What it says

`zetaNeg k = −B_k/k` (a rational), equal to `riemannZeta (1 − k)` for every `k ≥ 2`. `N_k` is the numerator of
`zetaNeg k`. `S_k` is `CuspForm 𝒮ℒ k`.

| Theorem | Statement |
|---|---|
| `bTable_rec`, `bernoulli'_eq_bT`, `bernoulli_eq_bT` | a table of `B'₀ … B'₁₀₀` satisfies Mathlib's recursion at every `n ≤ 100` (one `decide +kernel`), so it is Mathlib's `bernoulli'` and `bernoulli` (`n ≠ 1`) |
| `riemannZeta_one_sub_nat` | `riemannZeta (1 − k) = −B_k/k` for every `k ≥ 2` |
| `zetaNeg_eq_zetaT`, `riemannZeta_of_zetaNeg` | the table form of `zetaNeg`; a `riemannZeta` value from a `zetaNeg` value |
| `zetaNeg_values` | `ζ(1 − k)` for `k = 2, 4, …, 32`: `−1/12, 1/120, −1/252, 1/240, −1/132, 691/32760, −1/12, 3617/8160, −43867/14364, …, 7709321041217/16320` |
| `riemannZeta_neg_odd_values` | Mathlib's `riemannZeta` at `−1, −3, …, −23` |
| `zetaT_num_table`, `zetaNeg_num` | the ladder: `N_k` for every even `k ≤ 100` is the table `zetaNumTable` |
| `zetaT_regular`, `zetaT_ne_zero`, `ladder_regular` | for even `2 ≤ k ≤ 100`, `|N_k| = 1` iff `k ∈ {2, 4, 6, 8, 10, 14}`; `ζ(1 − k) ≠ 0` |
| `primeFactors_prod` | a list of primes multiplies to a number whose prime factors are the list |
| `breaks_primes`, `breaks_primeFactors` | `N_k` at `k = 12 … 32` in primes: `691`; `3617`; `−43867`; `283·617`; `−131·593`; `103·2294797`; `−657931`; `9349·362903`; `−1721·1001259881`; `37·683·305065927`, each factor proved prime |
| `irregular_thirtyseven` | `37 ∣` numerator of `B₃₂`, `32 ≤ 37 − 3`, and no prime `p < 37` divides the numerator of any `B_k`, even `2 ≤ k ≤ p − 3`: 37 is the smallest irregular prime (Kummer's definition), not 691 |
| `factorial_growth` | `2m·63^{2m} < 2(2m)!·10^{2m}` for `m ≥ 9` |
| `abs_bernoulli_gt` | `|B_{2m}| > 2m` for `m ≥ 9`, from `hasSum_zeta_nat` (`ζ(2m) ≥ 1`) and `π < 3.15` |
| `one_lt_abs_zetaNeg` | `|ζ(1 − k)| > 1` for even `k ≥ 18` |
| `abs_le_one_of_natAbs_num`, `natAbs_num_eq_one_iff` | numerator `±1` gives `|q| ≤ 1`; for `q ≠ 0`, numerator `±1` iff `q = 1/n` with `n ∈ ℤ` |
| `zetaNeg_ne_zero` | `ζ(1 − k) ≠ 0` for even `k ≥ 2` |
| `zetaNeg_num_natAbs_eq_one_iff` | **every weight**: for even `k ≥ 2`, `|N_k| = 1` iff `k ∈ {2, 4, 6, 8, 10, 14}` |
| `zetaNeg_eq_neg_twelfth_iff` | `ζ(1 − k) = −1/12` (even `k ≥ 2`) only at `k = 2, 14` |
| `rank_cuspForm` | `dim S_k = ⌊k/12⌋ − [k ≡ 2 mod 12]` for every even `k` (truncated: `0` at `k = 2`) |
| `rank_cuspForm_eq_zero_iff` | `S_k = 0` (even `k ≥ 2`) iff `k ∈ {2, 4, 6, 8, 10, 14}` |
| `regular_iff_no_cuspForm` | for every even `k ≥ 2`: `|N_k| = 1` iff `S_k = 0` |
| `riemannZeta_inv_int_iff_no_cuspForm` | for every even `k ≥ 2`: `riemannZeta (1 − k) = 1/n` for some `n ∈ ℤ` iff `S_k = 0` iff `k ∈ {2, 4, 6, 8, 10, 14}` |
| `cuspForm_ne_zero_of_coeff_one` | a cusp form with `q¹` coefficient 1 is nonzero |
| `breaks_cuspForms` | `Δ, E₄Δ, E₆Δ, E₄²Δ, E₄E₆Δ` are nonzero; `dim S_k = 1` at `k = 12, 16, 18, 20, 22`, `2` at 24 |
| `breaks_eisenstein_two` | `1 + 2^{k−1} − a_k(2) = 3·691, 9·3617, 3·43867, 3·174611, 27·77683` with `N_k = 691, 3617, −43867, 174611, −77683` |
| `siegelMass_24_num_eq_breaks` | the rank-24 Siegel mass numerator is `691 · N₁₂N₁₆N₁₈N₂₀N₂₂` |
| `E_coeff_eq_zeta` | `(E_k)ₙ = (2/ζ(1 − k)) σ_{k−1}(n)`, `n ≥ 1`, even `k ≥ 4` |
| `lockConst_eq_two_div_zeta` | `RH.LeechLock.lockConst k = 2/ζ(1 − k)` (its docstring's reading, now a theorem) |
| `two_forty` | `(E₄)₁ = 240 = 2/ζ(−3)`; `ζ(−3) = 1/120`, `ζ(−7) = 1/240`; `B₈ = B₄`, so `ζ(−7) = ζ(−3)/2`; the weight-8 coefficient is `2/ζ(−7) = 480` |
| `leech_two_ladder` | `r_Λ(2) = 196560 = (2/ζ(−11))(1 + 2¹¹ − τ(2))`, `2/ζ(−11) = 65520/691`, `1 + 2¹¹ − τ(2) = 3·691`; `196560 = 3·65520 = 72·2730 = 2⁴·3³·5·7·13 = 240·7·9·13`; its primes are those of 2730 |
| `eleven_eq_weight_sub_one` | `(E₁₂)ₙ = (2/ζ(−11)) σ_{12−1}(n)`; `12 − 1 = 11`; `16 − 1` and `22 − 1` are not prime |
| `vonStaudt_twelve` | `den B₁₂ = 2730 = 2·3·5·7·13`, its primes `{2, 3, 5, 7, 13}`; a prime `p` has `p − 1 ∣ 12` iff `p ∈ {2, 3, 5, 7, 13}`; `B₁₂ + 1/2 + 1/3 + 1/5 + 1/7 + 1/13 = 1` |
| `den_ladder` | for even `2 ≤ k ≤ 100`, `den B_k = ∏_{p prime, p − 1 ∣ k} p` |

## The readings the old notes got wrong, and what replaces them

* **The ladder.** The "regular" rungs (`ζ(1 − k)` the reciprocal of an integer) are exactly `k = 2, 4, 6, 8, 10, 14`,
  at every weight, and these are exactly the weights with no cusp form for `SL₂(ℤ)`. Note 48's table (l.187–192) has the
  pattern resuming at `n = 17`; it does not: `ζ(−17) = −43867/14364` (`zetaNeg_values`), and `−12` comes back only at
  `n = 13` (`zetaNeg_eq_neg_twelfth_iff`). The integers on the regular rungs (`−12, 120, −252, 240, −132, −12`) are the
  Eisenstein constants `2/ζ(1 − k)` halved, not framework integers.
* **691 is not "the smallest irregularity prime".** It is the first break, the first Eisenstein congruence prime of
  `SL₂(ℤ)` (weight 12). The smallest irregular prime is 37, which is itself a break, at weight 32.
* **240** is `2/ζ(−3)`, the `E₄` coefficient (the `E₈` lattice's root count). It is `1/ζ(−7)` only because `B₈ = B₄`.
* **196560** is `(65520/691)(1 + 2¹¹ − τ(2)) = 3·65520`: the Eisenstein constant `2/ζ(−11)` times the weight-12
  Eisenstein factor at 2. Its `7` and `13` are not "b" and "l_max + 2": `196560 = 72·2730` and `2730` is the
  denominator of `B₁₂`; `7` and `13` are its von Staudt–Clausen primes (`p − 1 ∣ 12`).
* **The "matter prime 11"** is `12 − 1`, the weight of `Δ` minus one, the exponent of `σ₁₁` and of Ramanujan's
  congruence. At the next breaks the same exponent is `15, 17, 19, 21`; `15` and `21` are not prime.

## Proved, and what is cited or only an identification

Proved from Mathlib and the tree, on the standard axioms: every line of the table, including Mathlib's Bernoulli
numbers to 100, the identity `ζ(1 − k) = −B_k/k`, the dimension of `S_k` at every even weight, the "regular iff no
cusp form" equivalence at every even weight (both directions, all `k`, not only up to a bound), the prime
factorisations of the breaks to weight 32, and the readings.

Cited or identified, not proved:
* That each prime factor `ℓ` of `N_k` (`k ≥ 12`, `k ≠ 14`) is an Eisenstein congruence prime, `a_f(p) ≡ 1 + p^{k−1}`
  modulo a prime above `ℓ` at every `p`, for an eigenform `f` of weight `k`. The Lean proves it at `p = 2` for weights
  12 to 22 (`breaks_eisenstein_two`); `RH.Rank24Ladder` derives the 691 and 3617 congruences at every prime from the
  integrality of the Leech and Barnes–Wall counts. The receipt checks it numerically at every prime `p < 200` for
  weights 12 to 22, and at `p = 2` for weights 24 to 32 (each prime of `N_k` divides `charpoly(T₂ | S_k)` at
  `1 + 2^{k−1}`). Calling the breaks "Eisenstein congruence primes" is this identification.
* Kummer's criterion (irregular primes and the class number of `ℚ(ζ_p)`): `irregular_thirtyseven` proves the
  arithmetic statement that defines "irregular", not the criterion.
* The general von Staudt–Clausen denominator formula: Mathlib has the integrality form; the Lean checks the
  denominator of every `B_k` to `k = 100`, not the formula for all `k`.

## Not done

* Primality of the large factors of `N_k` for `k ≥ 34` (for example `151628697551` at 34): the Lean states every `N_k`
  to `k = 100` as a number, the factorisations to `k = 60` are in the receipt's log only (Sage), and the factors above
  about 10¹¹ are out of reach of `norm_num`'s trial division.
* Von Staudt–Clausen was not needed: the all-weight statement uses the growth `|B_k| > k` (`k ≥ 18`) instead. The
  denominator formula for all `k` (from Mathlib's integrality form) was not proved.
* The Eisenstein congruence at a general prime for weights 16 to 22 (beyond `RH.Rank24Ladder`'s 3617) is not proved;
  it would need the integrality of the cusp forms' coefficients and a lattice or Hecke argument per weight.
