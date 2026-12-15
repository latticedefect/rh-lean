# twist_ladder: inversion on 𝔽_{2ⁿ}, how it changes with dimension and with projection (2026-12-14)

Tom, 2026-12-14: "or hamming, we seem to have a match and see how it changes in dimension or projection", then "Yes,
build it" ("put it all in the tree").

The Lean is in the tree, not here: `Vendor/Whole/Dec14/TwistLadder/TwistLadder.lean`, module
`Vendor.Whole.Dec14.TwistLadder.TwistLadder`, namespace `RH.TwistLadder`. It imports Mathlib,
`RH.LucasDiophantine` (`lucasV`) and `RH.OpenAIERH.Tensor` (the code tensor). It is not imported by `Vendor.lean`
(a shared file; the parent session wires it). Pin: rh-lean's (Lean v4.33.1, Mathlib `0df444a`). Built with
`lake build Vendor.Whole.Dec14.TwistLadder.TwistLadder`. `Axioms.lean` here prints the axioms of all **168** theorems
into `axioms.out`: 122 depend on `[propext, Classical.choice, Quot.sound]`, 30 on `[propext, Quot.sound]`, 16 on
`[propext]`. No `sorry`, no `axiom`, no `native_decide`; the finite checks are `decide +kernel`.

The Sage receipt is `compute/receipts/2026-12-14_twist_ladder/` (script `compute/sage/twist_ladder/twist_ladder.py`),
**VERDICT: positive**: every Lean statement it checks holds, and in (D) the twisted Turyn code `[96, 48]` built from
`RM(2, 5)` and its inversion twist is doubly-even self-dual with minimum weight exactly 16 (10230 words), against 8
for the untwisted control; `C ∩ π(C) = {0, 1}`.

## Sources

* OpenAI's code tensor: `Vendor/Whole/Dec12/OpenaiErh/CodeTensor.lean`: `code` (line 39, `(−1)^{a·x}` on the cube),
  `code_eq_tpow` (line 43, the `n`-th tensor power of the hole), `walsh` (line 71, the code transform),
  `walsh_walsh` (line 96). The rows of `code` are the words of `RM(1, n)` (the extended Hamming code at `n = 3`).
* Lucas sequences: `Vendor/Whole/Dec14/LucasDiophantine/LucasDiophantine.lean`: `lucasV` (line 73),
  `lucasV_add_two` (94), `map_lucasV` (105), `lucasV_eq_of_roots` (225), `lucasV_vacuum` (250), `lucasV_rotation`
  (377). Used: `lucasV`, `lucasV_one`, `lucasV_add_two`, `map_lucasV`, `lucasV_rotation`.
* Weil / Hasse in `Vendor/P2M` (named, not imported):
  - `WeilConjectures.hasse_elliptic_curve`, `Vendor/P2M/Theorems/Thm_WeilConjectures_hasse_elliptic_curve.lean`
    line 11 (proof `Vendor/P2M/Sol/S_WeilConjectures_hasse_elliptic_curve.lean`): for an elliptic Weierstrass curve
    `E` over a finite field `k`, `∃ α β : ℂ, β = conj α, |α| = |β| = √#k, ∀ m ≥ 1,
    #E(k_m) = 1 − α^m − β^m + #k^m` (`k_m` the degree-`m` extension). This is exactly the input `hN` of
    `kloosterman_lucas` (`V_m = α^m + β^m` by `lucasV_eq_of_roots`, `t = α + β`, `αβ = q`) together with Hasse's
    bound `|t| ≤ 2√q` (the input of `exists_angle`). **Not imported**: when this was built the file was untracked in
    the working tree, not merged into `Vendor/P2M` on `main` (`git ls-files` does not list it; the abc session is
    porting it). The same holds for `WeilConjectures.weil_conjectures_curves`
    (`Thm_WeilConjectures_weil_conjectures_curves.lean` line 11) and `WeilConjectures.rationality`.
  - On `main`: `AlgebraicCurve.exists_LPolynomial_of_finite`
    (`Vendor/P2M/Theorems/Thm_AlgebraicCurve_exists_LPolynomial_of_finite.lean` line 13: the L-polynomial of a curve
    over a finite field, degree `≤ 2g`, functional equation, `(1 − T)(1 − qT) Z = L`) and
    `WeilStepanov.weil_stepanov` (`Vendor/P2M/Theorems/Thm_WeilStepanov_weil_stepanov.lean` line 8: Stepanov's bound
    for `y² = f(x)`). Stepanov's statement assumes **odd** `q`, so it does not apply in characteristic 2; the
    L-polynomial theorem applies to `E_a` once the curve is put in its function-field form (not done here).
* Literature (cited, not formalized): K. Nyberg, *Differentially uniform mappings for cryptography*, EUROCRYPT 1993
  (inversion is APN for odd `n`, uniformity 4 for even `n`; proved here in general); G. Lachaud and J. Wolfmann, *The
  weights of the orthogonals of the extended quadratic binary Goppa codes*, IEEE Trans. IT 36 (1990) (`K(a)` takes
  every value `≡ 0 (mod 4)` in `[1 − 2√q, 1 + 2√q]`; checked here only for `n = 3, …, 8`); N. Katz and R. Livné,
  *Sommes de Kloosterman et courbes elliptiques universelles en caractéristiques 2 et 3*, C. R. Acad. Sci. 309 (1989)
  (Kloosterman sums as Frobenius traces of `y² + xy = x³ + a`); R. Turyn's `(a + x | b + x | a + b + x)` construction
  (MacWilliams–Sloane, ch. 18 §7.4).
* Not used: the older thesis Lean (`intake/raw/thesis_*`), `LIVE_PROOF.md`, `Ports/`.

## The exact tie (B), with its sign

`E_a : y² + xy = x³ + a` over `𝔽_q`, `q = 2ⁿ`, `K(a) = Σ_{x ∈ 𝔽_q} (−1)^{Tr(x⁻¹ + ax)}` with the convention
`0⁻¹ = 0`, so the `x = 0` term (`+1`) is **included**. Then

  `#E_a(𝔽_q) = q + K(a)` (projective count, the point at infinity included), i.e. `t = q + 1 − #E_a = 1 − K(a)`.

With the Kloosterman sum over `𝔽_q^×` only, `K*(a) = K(a) − 1`, this reads `#E_a = q + 1 + K*(a)`, `t = −K*(a)`.
Proved in Lean for every finite field of characteristic 2 and every `a` (`curve_count`; for `a = 0` the cubic is the
node `y² + xy = x³`, `#E₀ = q`, `K(0) = 0`). The Sage receipt checks it with `EllipticCurve.cardinality()` for every
`a ≠ 0`, `n = 3, …, 8`, and by brute-force point counting for every `a`, `n = 3, …, 6`. Tom's conjectured form
`#E_a(𝔽_q) = q + K(a)` is right with this convention.

So `|K(a) − 1| ≤ 2√q` is Hasse's bound for `E_a`, `a ≠ 0` (cited: `hasse_elliptic_curve`, not on `main`). In the
spectra this is why `max |W|` can exceed `2·2^{n/2}` by up to 1: at `n = 5`, `max |W| = 12 > 2√32 = 11.31`, but
`K − 1 = 11 ≤ 11.31`.

## What is proved, for which `n`

**General `n` (every finite field `F` of characteristic 2 with `#F = 2ⁿ`, `n > 0`), by algebra:**

| Theorem | Statement |
|---|---|
| `absTr_add`, `absTr_pow_two`, `absTr_sq`, `absTr_eq_zero_or_one`, `absTr_zero'`, `absTr_sum` | `Tr = x + x² + ⋯ + x^{2^{n−1}}` is additive, Frobenius-invariant, `0` or `1` |
| `chi_add`, `chi_sq`, `chi_zero`, `chi_mul_self`, `chi_one`, `chi_sum` | `χ = (−1)^{Tr}` is an additive character; `χ(1) = (−1)ⁿ` |
| `exists_absTr_ne_zero`, `sum_chi`, `sum_chi_mul`, `sum_chi_affine`, `card_absTr_eq_zero` | `Tr ≠ 0` (a degree count), `Σ χ = 0`, `#ker Tr = q/2` |
| `filter_as_eq`, `card_as` | Artin–Schreier: `#{z : z² + z = c} = 1 + χ(c)` |
| `squaring_bijective`, `walsh_eq_kloosterman` | `W(u, v) = K(uv)` for `u ≠ 0`: the whole Walsh spectrum of `π` is the Kloosterman spectrum |
| `kloosterman_zero`, `kloosterman_sq`, `sum_kloosterman`, `sum_kloosterman_sq` | `K(0) = 0`, `K(a²) = K(a)`, `Σ K = q`, Parseval `Σ K² = q²` |
| `card_sq_eq`, `card_curve_fiber`, `sum_chi_curve`, `card_curveAffine`, `curve_count` | **`#E_a(𝔽_q) = q + K(a)`** |
| `diffCount_scale`, `diff_inv_eq`, `diffCount_one_zero`, `diffCount_one`, `diffCount_one_one`, `diffCount_le_four` | the differential counts of `π`: `δ(a, b) = δ(1, ab)`, `δ(1, c) = 1 + χ(c⁻¹) + 2[c = 1]` |
| `apn_iff`, `diffUniformity_odd`, `diffUniformity_even` | **Nyberg**: APN iff `n` odd; uniformity exactly 2 (odd), exactly 4 (even) |
| `absTr_mul`, `pow_pow_of_fixed`, `relTr_add`, `relTr_smul`, `relTr_pow` | **projection = trace**: `Tr_{2^{nk}} = Tr_{2ⁿ} ∘ Tr_rel` (any ring of char 2), `Tr_rel` is `𝔽_{2ⁿ}`-linear and lands in `𝔽_{2ⁿ}` |
| `kloosterman_tower`, `walsh_tower` | for `a, u, v ∈ 𝔽_{2ⁿ}`: `K_{2^{nk}}(a) = Σ_x χ_{2ⁿ}(T x⁻¹ + a T x)`, `W_{2^{nk}}(u, v) = Σ_x χ_{2ⁿ}(u T x⁻¹ + v T x)` |
| `kloosterman_lucas`, `kloosterman_lucas_succ` | **going up**: if `#E(𝔽_{q^k}) = q^k + 1 − V_k(t, q)` (input) then `K_k = 1 − V_k(1 − K₁, q)` and `1 − K_{k+2} = t(1 − K_{k+1}) − q(1 − K_k)` |
| `kloosterman_rotation`, `exists_angle` | the spin circle: `1 − K₁ = 2√q cos θ` ⇒ `K_k = 1 − 2q^{k/2} cos kθ`; `|t| ≤ 2√q` ⇒ such `θ` exists |

**The concrete fields** (`BinField n R`: bit vectors below `2ⁿ`, `α` a root of `Xⁿ + R(X)`), any certified `(n, R)`:

| Theorem | Statement |
|---|---|
| `step_xor`, `step_zero`, `iterate_step_zero`, `iterate_step_xor`, `step_lt`, `mod_two_pow_succ`, `xorFold_bits`, `xorFold_congr`, `xorFold_succ'` | bit lemmas: multiplication by `α` is XOR-linear |
| `orbitOK_spec`, `invOK_spec`, `Cert.one_lt`, `expo_*` (`lt`, `add`, `succ`, `period`, `ne_one`, `mul_period`, `mod`, `ne_zero`, `inj`, `surj`, `eq_two_pow`), `stepInv_step`, `stepInv_expo` | from the certificate: `α` has order `2ⁿ − 1` and its powers are all nonzero vectors |
| `BinField.*` (`card_eq`, `mul_def`, `lg_spec`, `ex_lg`, `ex_mod`, `ex_lg_add`, `val_mul`, `ex_ne_zero`, `ex_add_lg`, `mul_of_left/right/ne`, `mul_comm'`, `lg_one`, `ex_zero`, `ex_period`, `ex_ne_zero'`, `ex_mul`, `ex_pow`, `ex_inv`, `univ_eq`, `ex_injOn`, `zero_notMem`, `sum_univ_eq`, `univ_val`, `val_sum`, `eq_sum_bits`) | the `Field` and `CharP 2` instances and the exponent calculus |
| `trAux_eq`, `traceOK_spec`, `BinField.val_sq`, `BinField.val_pow_two_pow`, `BinField.absTr_ex`, `BinField.absTr_eq`, `BinField.chi_eq` | under `traceOK n R b`: `Tr(x)` is bit `b` of `x` |
| `kcount_eq`, `allC_length`, `allC_get`, `BinField.kloosterman_ex`, `BinField.spectrum_eq`, `BinField.card_kloosterman_eq`, `BinField.kloosterman_mem`, `spectrum_of_specOK` | the multiset of all `K(a)` is `0 :: kTable`, computed by a register loop |
| `BinField.bits_injective`, `BinField.bits_bijective`, `BinField.chi_mul_eq_code`, `BinField.code_comm`, `BinField.walsh_eq_code_walsh` | **the match with OpenAI's tensor**: `χ(ux) = code(u*, x)` (`u*` the trace-dual coordinates `i ↦ Tr(uαⁱ)`), and `W(u, v)` = OpenAI's `walsh` of `x ↦ χ(u x⁻¹)` at `v*` |

**`n = 3, …, 8`, by `decide +kernel` on the models** (`R = 3, 3, 9, 3, 3, 29`, trace bit `b = 0, 3, 0, 5, 0, 5`;
`cert3`–`cert8`, `trace3`–`trace8`):

| Theorem | Statement |
|---|---|
| `spectrum_3` … `spectrum_8` | every value of `K(a)`, `a ∈ 𝔽_{2ⁿ}`, with its multiplicity (table below) |
| `almostBent_3` | `n = 3`: every `W(u, v)`, `u ≠ 0`, is `0` or `±4`: almost bent |
| `walsh_max_3` … `walsh_max_8` | `max_{u≠0} |W(u, v)| = 4, 8, 12, 16, 20, 32`, attained |
| `not_almostBent_4` … `not_almostBent_8` | `n ≥ 4`: `W` takes both `4` and the maximum: two nonzero magnitudes, not almost bent |
| `weil_3_to_8` | `(W − 1)² ≤ 4q` for every `u ≠ 0`, `v` (the Weil/Hasse bound, checked) |
| `diffUniformity_3_to_8` | uniformity 2 at `n = 3, 5, 7` and 4 at `n = 4, 6, 8` (Nyberg's theorem applied) |
| `curve_count_3` | `#E_a(𝔽₈) ∈ {4, 8, 12}` |
| `exists_walsh_eq`, `walsh_mem` | helpers |

The Kloosterman values (multiplicity over `a ∈ 𝔽_q`; the Walsh multiplicity over `u ≠ 0`, `v` is `(q − 1)×` this):

| n | values of `K(a)` (count) | max `|W|` | `2^{(n+1)/2}` | `2·2^{n/2}` | `1 + 2·2^{n/2}` | uniformity |
|---|---|---|---|---|---|---|
| 3 | −4 (1), 0 (4), 4 (3) | 4 | 4 | 5.66 | 6.66 | 2 |
| 4 | −4 (4), 0 (6), 4 (4), 8 (2) | 8 | 5.66 | 8 | 9 | 4 |
| 5 | −8 (5), −4 (5), 0 (6), 4 (10), 8 (5), 12 (1) | 12 | 8 | 11.31 | 12.31 | 2 |
| 6 | −12 (6), −8 (7), −4 (12), 0 (13), 4 (6), 8 (9), 12 (8), 16 (3) | 16 | 11.31 | 16 | 17 | 4 |
| 7 | −20 (7), −16 (7), −12 (8), −8 (21), −4 (7), 0 (15), 4 (21), 8 (7), 12 (14), 16 (14), 20 (7) | 20 | 16 | 22.63 | 23.63 | 2 |
| 8 | −28 (8), −24 (16), −20 (8), −16 (18), −12 (24), −8 (16), −4 (32), 0 (17), 4 (16), 8 (20), 12 (16), 16 (16), 20 (16), 24 (20), 28 (8), 32 (5) | 32 | 22.63 | 32 | 33 | 4 |

How it changes with `n`: the values are the multiples of 4 in `[1 − 2√q, 1 + 2√q]` (all of them, at every `n` here,
as Lachaud–Wolfmann say in general). `max |W|` equals `2^{(n+1)/2}` only at `n = 3`; from `n = 4` on it is the largest multiple of 4 below
`1 + 2·2^{n/2}`: equal to `2·2^{n/2}` at even `n`, above it by less than 1 at `n = 5` (12 against 11.31), below it at
`n = 3, 7`.

**The tower at `n = 3`, in the kernel** (models `𝔽₆₄ = 𝔽₂[β]/(β⁶ + β + 1)`, `𝔽₅₁₂`: `β⁹ + β⁵ + 1`,
`𝔽₄₀₉₆`: `β¹² + β⁶ + β⁴ + β + 1`; `cert9`, `cert12`, `trace9`, `trace12`):

| Theorem | Statement |
|---|---|
| `embOK_spec`, `expo_mul_mod`, `F8_lt`, `embFun_zero`, `embFun_ex'`, `emb_ex`, `emb6_ok`, `emb9_ok`, `emb12_ok` | `emb : 𝔽₈ →+* 𝔽_{8^k}`, `αʲ ↦ β^{je}` (`e = 27, 219, 585`), a ring map from a checked table |
| `tower_of_check`, `lucas_tower_1` … `lucas_tower_4` | for every `a ∈ 𝔽₈ˣ`: `K_{8^k}(emb a) = 1 − V_k(1 − K₈(a), 8)`, `k = 1, 2, 3, 4` |
| `tower_fails_at_zero` | at `a = 0` (the node) `K = 0` at every level while `1 − V₄(1, 8) = −96` |

Values: `K₈(a) = −4, 0, 4` give `K₆₄ = −8, 16, 8`, `K₅₁₂ = −4, 24, −44`, `K₄₀₉₆ = 48, −96, 80`.

## Cited, Sage-only, or not done

* **Cited (input, not proved):** the zeta function of `E_a`, `#E_a(𝔽_{q^k}) = q^k + 1 − V_k(t, q)`, and Hasse
  `|t| ≤ 2√q` for general `n` (`hasse_elliptic_curve`, not on `main`). `kloosterman_lucas` and `exists_angle` take
  them as hypotheses. For `n = 3, k ≤ 4` the tower is proved outright in the kernel (`lucas_tower_*`), and the bound
  `(K − 1)² ≤ 4q` is proved for `n = 3, …, 8` (`weil_3_to_8`).
* **Cited:** Lachaud–Wolfmann's value set for general `n`; "not almost bent for every `n ≥ 4`" is proved only for
  `n = 4, …, 8`.
* **Point counting (B) for `n = 3..6`:** proved for **every** `n` by algebra (`curve_count`), not by enumerating
  points in the kernel. The point counts themselves are checked in Sage (brute force `n = 3..6`, `cardinality()` up to
  `n = 8`).
* **Sage only (D):** the Turyn code from `RM(2, 5)` and its inversion twist: `[96, 48, 16]`, doubly even, self-dual,
  `A₁₆ = 10230` (exact, by a two-information-set enumeration); control `C³`, `d = 8`. Sage's own `minimum_distance()`
  (GAP method) did not finish in 300 s on either code. No Lean claim; not extremal (the bound is 20).
* Every `n` and model in the Lean is checked against Sage in the receipt (same polynomials, same trace bit).
