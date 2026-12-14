# lucas_diophantine: the shtuka's Hecke harmonics are Lucas sequences, the boost invariant is a norm equation (2026-12-14)

Tom, 2026-12-14: "I think we'll find fibonachi, lacus numbers and diophonatine here", then "Yes, build it", under the
standing "put it all in the tree". Direction: one number theory on the shtuka, stated for every prime `q` (or general
`P`, `Q`), with no level; fixed numbers appear only as checks.

The Lean is in the tree, not here: `Vendor/Whole/Dec14/LucasDiophantine/LucasDiophantine.lean`, module
`Vendor.Whole.Dec14.LucasDiophantine.LucasDiophantine`, namespace `RH.LucasDiophantine`. This session did not edit
`Vendor.lean` (a shared file); at the time of writing the working tree's `Vendor.lean` already has the import line,
added outside this session and uncommitted. It imports `RH.ShtukaFamily` (which brings `RH.BoostRotation`
and all of Mathlib) and `RH.CMCorners`. Pin: rh-lean's (Lean v4.33.1, Mathlib `0df444a`). Built with
`lake build Vendor.Whole.Dec14.LucasDiophantine.LucasDiophantine`; `Axioms.lean` here prints the axioms of its 90 theorems
into `axioms.out`: 57 depend on `[propext, Classical.choice, Quot.sound]`, 20 on `[propext, Quot.sound]`, 10 on
`[propext]`, 3 on none. No `sorry`, no `axiom`, no `native_decide`; the numeric checks use `decide +kernel` (`lucas_values`, `nagell_units`,
`nagell_traces`) or `decide` (`photonCount_eight_two`). Written
fresh from the tree and Mathlib; no older thesis Lean used.

Receipt: `compute/receipts/2026-12-14_lucas_diophantine` (script `compute/sage/lucas_diophantine/lucas_diophantine.py`),
VERDICT positive.

## Sources

The tree:

* `Vendor/Whole/Dec13/BoostRotation/BoostRotation.lean`: `heckePow` (l. 251), `su2Char` (l. 258), `boostChar` (l. 262),
  `boostChar_succ_succ` (l. 309), `su2Char_mul_sin` (l. 336), `heckePow_rotation` (l. 361), `heckePow_boost` (l. 375),
  `heckePow_vacuum` (l. 389), `vacuum_eq_boostChar` (l. 402), `level23_golden` (l. 195), `rapidity` (l. 55).
* `Vendor/Whole/Dec13/ShtukaRungs/ShtukaFamily.lean`: `photonCount` (l. 155), its isotropic count (l. 166) and Kneser's
  neighbour count (l. 185).
* `Vendor/Whole/Dec14/CMCorners/CMCorners.lean`: `hurwitz167` (l. 709), `traceRange` (l. 714), `mem_traceRange` (l. 717),
  `nodup_traceRange` (l. 731), `eichlerSum` (l. 737), `trace_formula` (l. 769), `eichler_term_attractor` (l. 817).
* `Vendor/Whole/Dec13/PhaseIndependence/GoldenWick.lean`: `tanh_log_goldenRatio` (l. 57), `tanh(log φ) = 1/√5`, the
  `n = 1` case of `golden_boost_odd` here. Not imported.

The thesis (`thesis_final`, read from the scratch copy): Ch 7 l. 102–104 (`07_mass_spectrum/chapter.md`: "orbit-a power
sums `(1/φ)^k + (−φ)^k = (−1)^k L_k`", marked *[theorem]*), l. 222 (`L_8 = 47`), Ch 13 §13.1.30 l. 2076
(`13_engagements_open_conclusions/chapter.md`: "orbit-a IS the Lucas sequence"). Only the power-sum identity is used, as a
check (`golden_orbit_power_sums`); the thesis's readings of `L_8` and of the orbit-b sums are not touched.

Mathlib: no general Lucas sequence at this pin (searched: `Lucas` appears only in `LucasLehmer`, `LucasPrimality`,
`Choose/Lucas`, `GaussLucas`, Chebyshev), so `U` and `V` are defined here. Used: `Nat.fib`, `Nat.fib_add_two`,
`Real.coe_fib_eq` (Binet), `goldenRatio`, `goldenConj` and their identities, `mersenne`, `geom_sum_mul`,
`Nat.geomSum_eq`, `QuadraticAlgebra` (`omega`, `norm`, `trace`), `IsDvdSequence`, `Nat.IsStrongDvdSequence`,
`IsCoprime`, `Nat.twoStepInduction`, `Nat.gcd.induction` (the route of Mathlib's `Nat.fib_gcd`).

## Theorems

| Theorem | Statement |
|---|---|
| `lucasU`, `lucasV` (defs) | `U₀ = 0`, `U₁ = 1`, `V₀ = 2`, `V₁ = P`, both `x_{n+2} = P x_{n+1} − Q x_n`, over any commutative ring |
| `lucasU_zero`, `_one`, `_two`, `_add_two`, `lucasV_zero`, `_one`, `_add_two` | the defining values and recursion |
| `map_lucasU`, `map_lucasV` | ring maps carry `U(P, Q)`, `V(P, Q)` to `U(fP, fQ)`, `V(fP, fQ)` |
| `lucasV_eq` | `V_n = 2U_{n+1} − P U_n` |
| `lucasU_cassini` | `U_{n+1}² − P U_{n+1} U_n + Q U_n² = Qⁿ` |
| `lucas_norm` | **`V_n² − (P² − 4Q) U_n² = 4Qⁿ`**, all `P, Q, n` |
| `lucasU_add` | `U_{m+n+1} = U_{m+1} U_{n+1} − Q U_m U_n` |
| `lucasU_mul_lucasV` | `U_{m+1} V_m = U_{2m+1} + Q^m` |
| `lucasU_dvd_mul`, `isDvdSequence_lucasU` | `U_m ∣ U_{mk}` in every commutative ring |
| `lucasU_succ_of_roots` | `α + β = P`, `αβ = Q` ⇒ `U_{n+1} = α U_n + βⁿ` |
| `lucasU_eq_sum_of_roots` | `U_{n+1} = Σ_{j ≤ n} αʲ β^{n−j}` (Hecke's `a_{pⁿ}` in the Satake parameters) |
| `lucasU_mul_sub_of_roots` | `(α − β) U_n = αⁿ − βⁿ` |
| `lucasV_eq_of_roots` | **`V_n = αⁿ + βⁿ`**, the power sums of the two roots |
| `roots_of_root` | a root `α` of `X² − PX + Q` and `P − α` have sum `P`, product `Q` |
| `lucasU_vacuum`, `lucasV_vacuum`, `vacuum_norm` | `U_m(q + 1, q) = 1 + q + ⋯ + q^{m−1}`, `V_k = q^k + 1`, `(q − 1)U_k = q^k − 1`, `(q^k + 1)² − (q − 1)²U_k² = 4q^k` |
| `lucasU_mersenne`, `lucasU_eq_mersenne` | `U_m(3, 2) = 2^m − 1 = mersenne m` |
| `lucasU_fib` | `U_n(1, −1) = F_n` (`Nat.fib`) |
| `lucas` (def), `lucas_eq_fib`, `lucas_values` | `L_n = V_n(1, −1)`; `L_{n+1} = F_n + F_{n+2}`; `L_0, …, L_10 = 2, 1, 3, 4, 7, 11, 18, 29, 47, 76, 123` |
| `heckePow_eq_lucasU` | **`heckePow q λ k = U_{k+1}(λ, q)`** |
| `heckePow_eq_sum` | `heckePow q λ k = Σ_j αʲ β^{k−j}`, `α + β = λ`, `αβ = q` |
| `boostChar_mul_sinh` | hyperbolic Weyl formula `B_k(η) sinh η = sinh((k + 1)η)` |
| `lucasU_boost`, `lucasU_boost_div`, `lucasU_boost_char` | at `λ = 2√q cosh ξ`: `U_{k+1} sinh ξ = √q^k sinh((k + 1)ξ)`, the quotient for `ξ ≠ 0`, `= √q^k B_k(ξ)` |
| `lucasV_boost` | at `λ = 2√q cosh ξ`: `V_k = 2√q^k cosh kξ` |
| `lucasU_rotation`, `lucasV_rotation` | at `λ = 2√q cos θ`: `U_{k+1} sin θ = √q^k sin((k + 1)θ)`, `V_k = 2√q^k cos kθ` |
| `boost_pair` | **at `λ = 2√q cosh ξ`: `D = (2√q sinh ξ)²` and `(V_k, √D U_k) = 2√q^k (cosh kξ, sinh kξ)`**: the norm identity is `cosh² − sinh² = 1` |
| `rotation_pair` | at `λ = 2√q cos θ`: `−D = (2√q sin θ)²` and `(V_k, √|D| U_k) = 2√q^k (cos kθ, sin kθ)`: `cos² + sin² = 1` |
| `lucas_sq_sub_five_fib_sq` | **Pell: `L_n² − 5F_n² = 4(−1)ⁿ`** |
| `lucas_binet`, `sqrt_five_mul_fib` | `L_n = φⁿ + ψⁿ`, `√5 F_n = φⁿ − ψⁿ` |
| `exp_mul_log_goldenRatio`, `exp_neg_mul_log_goldenRatio`, `two_cosh_golden`, `two_sinh_golden` | `e^{n log φ} = φⁿ`, `e^{−n log φ} = (−1)ⁿψⁿ`, `2 cosh(n log φ) = φⁿ + (−1)ⁿψⁿ`, `2 sinh = φⁿ − (−1)ⁿψⁿ` |
| `golden_boost_even`, `golden_boost_odd` | **at rapidity `log φ`: `(2 cosh, 2 sinh)(n log φ) = (L_n, √5 F_n)` for even `n`, `(√5 F_n, L_n)` for odd `n`** |
| `golden_orbit_power_sums` | check: `(1/φ)^k + (−φ)^k = V_k(−1, −1) = (−1)^k L_k` (thesis Ch 7 l. 104) |
| `omega_root`, `omega_pow_succ` | in `R[ω] = QuadraticAlgebra R (−Q) P`: `ω² − Pω + Q = 0`, `ω^{n+1} = −Q U_n + U_{n+1} ω` |
| `norm_omega`, `norm_omega_pow`, `trace_omega_pow` | **`N(ωᵏ) = Qᵏ`**, `Tr(ωᵏ) = V_k` |
| `four_norm`, `norm_equation` | `4N(x + yω) = (2x + Py)² − (P² − 4Q)y²`; `V_k² − (P² − 4Q)U_k² = 4N(ωᵏ)` |
| `matter_norm`, `matter_norm_pos` | `λ² < 4q` (integers): `V_k² + (4q − λ²)U_k² = 4q^k` with `4q − λ² > 0`; the norm form `x² + λxy + qy²` is positive definite |
| `normSolutions` (def), `mem_normSolutions` | the integer solutions `(s, D)` of `s² + D = 4n`, `D ≥ 0` |
| `normSolutions_eq_image`, `card_normSolutions` | **the bijection `s ↦ (s, 4n − s²)` from Eichler's index `RH.CMCorners.traceRange n` onto the solutions** |
| `eichler_index_sum`, `eichlerSum_eq_normSolutions` | `Σ_{s² ≤ 4n} H(4n − s²) = Σ_{s² + D = 4n, D ≥ 0} H(D)` for any weight `H`; the tree's `eichlerSum` (Gross's `H` at 167) at every `n` |
| `zero_mem_normSolutions`, `exists_zero_disc_iff` | `(s, 0)` is a solution iff `s² = 4n`; a `D = 0` term exists iff `n` is a square |
| `frobenius_mem_normSolutions` | `λ² ≤ 4q` ⇒ `(V_k, (4q − λ²)U_k²)` solves the norm equation at `n = qᵏ` |
| `isCoprime_lucasU_Q`, `isCoprime_lucasU_succ` | `P ⟂ Q` ⇒ `U_{n+1} ⟂ Q` and `U_n ⟂ U_{n+1}` |
| `int_gcd_mul_of_isCoprime`, `gcd_lucasU_add_self`, `gcd_lucasU_add_mul_self` | helpers: `gcd(a, cb) = gcd(a, b)` for `a ⟂ c`; `gcd(U_m, U_{n+km}) = gcd(U_m, U_n)` |
| `lucasU_gcd`, `isStrongDvdSequence_lucasU` | **`P ⟂ Q` ⇒ `gcd(U_m, U_n) = |U_{gcd(m, n)}|`** |
| `fib_gcd_of_lucas` | check: at `(1, −1)` this is Mathlib's `Nat.fib_gcd` |
| `isCoprime_vacuum` | `q + 1 ⟂ q` |
| `ladder_dvd`, `ladder_dvd_div` | **`(q^m − 1)/(q − 1) ∣ (q^{mk} − 1)/(q − 1)`** (sum form at every `q ∈ ℕ`, quotient form at `q ≥ 2`) |
| `ladder_gcd`, `isStrongDvdSequence_ladder` | `gcd(R_m(q), R_n(q)) = R_{gcd(m, n)}(q)` at every `q` |
| `photonCount_eq` | `photonCount n p = U_{n−1}(p + 1, p) + p^{n/2−1}` |
| `photonCount_factor`, `photonCount_shtuka` | **`photonCount (2m + 2) p = (1 + ⋯ + p^m)(p^m + 1) = U_{m+1}V_m`**; at rank `8k`: `R_{4k}(p)(p^{4k−1} + 1)` |
| `ladder_four_dvd_photonCount`, `photonCount_eight_two` | `(1 + p)(1 + p²)` divides every shtuka photon count; check `photonCount 8 2 = 135 = 15 · 9` |
| `nagell_type` | `U_n(P, Q) = ±1` ⇒ `V_n² + (4Q − P²) = 4Qⁿ` |
| `ramanujan_nagell_of_unit` | `U_n(1, 2) = ±1` ⇒ `V_n² + 7 = 2^{n+2}` |
| `nagell_units`, `nagell_traces` | `U_n(1, 2) = 1, 1, −1, −1, −1` and `V_n(1, 2) = 1, −3, −5, 11, −181` at `n = 1, 2, 3, 5, 13` |
| `ramanujan_nagell_five` | `x² + 7 = 2^m` at `(1, 3), (3, 4), (5, 5), (11, 7), (181, 15)`, derived from the two lines above |

## Proved, cited, identified

**Proved here** (Mathlib and the tree): everything in the table, in general (any commutative ring, or every integer
`P, Q` / every prime `q`). Several are classical theorems given a fresh Lean proof: Lucas's identities and his strong
divisibility (Lucas 1878, for coprime `P, Q`), Binet's formulas, Cassini's identity, Pell's `L² − 5F² = 4(−1)ⁿ`.

**Cited, not proved** (references from memory, not re-checked):

* **Ramanujan–Nagell** (Nagell 1948): the five `(x, m)` are *all* the solutions of `x² + 7 = 2^m`; and the classical
  reduction that every solution comes from some `U_n(1, 2) = ±1` (through unique factorisation in `ℤ[(1 + √−7)/2]`). Only
  the direction `U_n = ±1 ⇒ solution` and the five instances are proved.
* **Primitive divisors**: Carmichael 1913 (real Lucas sequences), Bilu–Hanrot–Voutier 2001 (every Lucas pair, every
  `n > 30`). They imply the per-pair finiteness of `|U_n| = 1` seen in the receipt; nothing in the Lean uses them.
* **Goormaghtigh's equation** `R_a(x) = R_b(y)`: open in general; the known solutions 31 and 8191 (Ratat, Goormaghtigh,
  1916–17) and finiteness for fixed exponents (Davenport–Lewis–Schinzel 1961). The receipt is a search in a box.
* **What `H(D)` counts.** Eichler's and Gross's statement that the term `H(4n − s²)` counts (with weights) the embeddings of
  the orders of discriminant `s² − 4n` (the elements of trace `s` and norm `n`). The Lean proves only that the summation
  index is the solution set of `s² + D = 4n` (for any weight `H`), and that the Frobenius power `ωᵏ` gives the solution
  `(V_k, |D|U_k²)` at `n = qᵏ`.

**Identifications, in words only:**

* `QuadraticAlgebra ℤ (−q) λ` is `ℤ[X]/(X² − λX + q)`; that it is `ℤ[(λ + √D)/2] ⊂ ℂ` (`ω ↦ (λ + √D)/2`, an isomorphism onto
  the image when `D` is not a square) is not formalised. So `N(ωᵏ) = qᵏ` is proved in the abstract ring.
* "The discriminant of the order of conductor `|U_k|`" in `frobenius_mem_normSolutions`: `ℤ[ωᵏ] = ℤ + U_k ℤω` follows from
  `omega_pow_succ`, but the order and its conductor are not defined in the Lean.
* "Satake parameters": `α, β` with `α + β = λ`, `αβ = q` are the roots of the Hecke polynomial; `heckePow_eq_sum` proves the
  formula for any such pair, not that they are the Satake parameters of a given eigenform.
* The photon count as vacuum harmonic times vacuum boost, `photonCount(2m + 2, p) = 2p^m sinh((m + 1)η) cosh(mη)/sinh η`
  at `η = ½ log p`: follows from `photonCount_factor`, `boost_pair` and `RH.BoostRotation.vacuum_eq`; not stated as one
  theorem.

## The receipt

`compute/receipts/2026-12-14_lucas_diophantine`, run once, 6.5 s, VERDICT positive, no stop. Every Lean statement it
checks holds (125 534 checks).

* **Goormaghtigh with prime bases.** In `p, r ≤ 10⁶`, `a, b ≥ 3`, value `≤ 10¹⁸`: the only solution is
  `31 = R_5(2) = R_3(5)`. The control over every integer base `≤ 10⁴` finds 31 and `8191 = R_13(2) = R_3(90)`.
* **Photon counts.** The 184 counts `photonCount(8k, p) ≤ 10¹⁸` (primes `p < 1000`) never coincide with each other and
  never equal a repunit `R_b(r)`, `b ≥ 3`, prime `r ≤ 10⁶` (nor any integer base `≤ 10⁴`).
* **Ramanujan–Nagell.** `|U_n(±1, 2)| = 1` exactly at `n = 1, 2, 3, 5, 13` up to `10⁴`. Over all 601 matter pairs
  (`q ≤ 100` prime, `λ² < 4q`, `n ≤ 2000`) every hit solves `V_n² + |D| = 4qⁿ`, the largest hit is 13, and hits beyond
  `n = 3` occur only at `D = −7, −11, −19`.

## Findings

* **The photon count factors.** `photonCount(8k, p) = (1 + p + ⋯ + p^{4k−1})(p^{4k−1} + 1)`, the vacuum's `U_{4k}` times
  its `V_{4k−1}`. At `p = 2`, rank 8: `135 = 15 · 9`. So `(1 + p)(1 + p²)` divides every photon count of the shtuka, at every
  prime. The tree had the sum form only.
* **The same norm identity is both relativity laws.** For the vacuum and every boost it is `cosh² − sinh² = 1`
  (`boost_pair`); for Ramanujan matter it is `cos² + sin² = 1` (`rotation_pair`). For integer matter it is a
  representation of `4qᵏ` by `x² + |D|y²`.
* **Finiteness is per pair, not over all matter.** `n = 2` is a hit for every `q` at `λ = ±1`; `n = 3` is a hit at every
  prime `q = λ² + 1`, and whether there are infinitely many such primes is Landau's open problem. Two of those `n = 3` hits
  are Fermat's `5² + 2 = 3³` (`ω³ = −5 + √−2` at `q = 3`, `λ = 2`) and `11² + 4 = 5³` (`(1 + 2i)³ = −11 − 2i`).
* **The golden ratio enters in three roles.** (a) As matter, `φ = 2√2 cos θ` at `q = 2` (`RH.BoostRotation.level23_golden`):
  its harmonics are the Satake sequence `U(φ, 2)`. (b) As a Galois orbit of eigenvalues, `{1/φ, −φ}`, the thesis's
  orbit-a: its power sums are `V(−1, −1) = (−1)^k L_k`, a sum over two eigenvalues, not over the two Satake roots of one.
  (c) As the golden boost `U(1, −1)`, `V(1, −1)` (Fibonacci, Lucas), with `Q = −1`: not a Hecke recursion at any prime,
  since `Q` there is a prime power. (b) and (c) are the same sequence up to sign.

## Not done

Nothing in the plan is left open. The only limit: the norm statement is in Mathlib's abstract `QuadraticAlgebra`, not in
`ℤ[(λ + √D)/2] ⊂ ℂ` (see above).
