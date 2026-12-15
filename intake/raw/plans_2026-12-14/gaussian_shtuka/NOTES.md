# gaussian_shtuka: `ℤ² = ℤ[i]` as an absolute shtuka with one leg, no hypothesis (2026-12-15)

Tom, on the `ℤ²` rung after the E8 shtuka: "why aren't we doing that" (the go-ahead). Standing rule: "put it all in the
tree".

The Lean is in the tree: `Vendor/Whole/Dec14/GaussianShtuka/GaussianShtuka.lean`, module
`Vendor.Whole.Dec14.GaussianShtuka.GaussianShtuka`, namespace `RH.GaussianShtuka`, 951 lines. Pin: rh-lean's (Lean
v4.33.1, Mathlib `0df444a`). Built with `lake build Vendor.Whole.Dec14.GaussianShtuka.GaussianShtuka`, no warnings in the
file. It is not yet in `Vendor.lean` (the parent session adds it). `Axioms.lean` here prints the axioms of all 82
theorems and of the 10 definitions that carry proofs into `axioms.out`: 89 depend on `[propext, Classical.choice,
Quot.sound]`, 3 (`sq_ne_p`, `conj_c`, `conj_d`) on `[propext]` only. No `sorry`, no `native_decide`, no new axiom;
`scripts/forbidden-scan.sh` is clean. Plain `decide` (kernel-checked) is used three times, on finite facts: `4` is not
prime (`five_le`), the isotropic vectors over `𝔽₂` (`card_isotropic_two`), and `x² + y² ≢ 3` over `ℤ/4` (`split_iff`).
No receipt: there is no numerical claim, everything is a theorem.

This is the second family, after E8 (`RH.AbsoluteShtuka.e8Shtuka`), on which the candidate absolute shtuka of
`absolute_shtuka/NOTES.md` holds with no hypothesis, and the first at rank 2. As there, the definition is a candidate:
these are theorems about it as written, not evidence that it is the right definition.

## Sources (file:line)

| What | Where |
|---|---|
| `LegModification`, `LegModuli`, `FrobeniusEquation`, `AbsShtuka`, `e8Shtuka` (the template) | `Vendor/Whole/Dec14/AbsoluteShtuka/AbsoluteShtuka.lean:86, 650, 672, 709, 745` |
| `liftInt`, `index_eq_of_comap`, `castVec` (reused for the index of `πℤ[i]`) | `Vendor/Whole/Dec14/AbsoluteShtuka/AbsoluteShtuka.lean:203, 218, 516` |
| `InfModification`, `AbsShtukaInf`, `e8ShtukaInf` (the template for `∞` as a leg) | `Vendor/Whole/Dec14/CdBalance/CdShtuka.lean:98, 174, 655` |
| `mapLeg`, `realLat`, `discreteTopology_of_int`, `span_top_of_smul_single`, `span_inf_eq_top`, `covolume_scaleLattice` | `Vendor/Whole/Dec14/CdBalance/CdShtuka.lean:503, 532, 540, 559, 78, 62` |
| `degChangeInf` | `Vendor/Whole/Dec14/CdBalance/CdBalance.lean:185` |
| `HasGaloisRep` (the target of the Frobenius equation) | `Definitions/Def_U64_GluedGenus.lean:286` |
| `cycChar` (the `ℓ`-adic cyclotomic character) | `Definitions/Def_U64_E8Holonomy.lean:60` |
| `continuous_cycChar_vendored`, `frob_rootOfUnity_vendored`, `cycChar_frob_vendored` | `Vendor/Dec12/E8Holonomy.lean:23, 28, 53` |
| `HasGaloisRep.congr_vendored` | `Vendor/Dec12/GluedGenus.lean:101` |
| `diagRep`, `diagRep_apply_vendored`, `hasGaloisRep_of_matrixRep_vendored` | `Definitions/Def_U64_Rank16Reduction.lean:49`, `Vendor/Dec13/Rank16Reduction.lean:104, 123` |
| `RH.CodeDescent.gauss`, `gauss_norm`, `lam_one_top` (`Λ₁ = ℤ² = ℤ[i]`) | `Vendor/Whole/Dec14/CodeDescent/CodeDescent.lean:1173, 1191, 1081` |
| Fermat's two squares `Nat.Prime.sq_add_sq` | Mathlib `NumberTheory/SumTwoSquares.lean:35` |
| `quadraticChar_card_sqrts`, `quadraticChar_neg_one` (the count at odd `p`) | Mathlib `NumberTheory/LegendreSymbol/QuadraticChar/Basic.lean:214, 258` |
| `GaussianInt.prime_iff_mod_four_eq_three_of_nat_prime` (splitting in `ℤ[i]`) | Mathlib `NumberTheory/Zsqrtd/QuadraticReciprocity.lean:83` |
| `PadicInt.ker_toZModPow`, `PadicInt.norm_le_pow_iff_mem_span_pow` (continuity of reduction mod 4) | Mathlib `NumberTheory/Padics/RingHoms.lean:459`, `NumberTheory/Padics/PadicIntegers.lean:470` |

Searched and not used: the integer `chi4Z` of `Vendor/Whole/Nov20/LevelJoin/HeckeTwoTrace.lean:27` (it serves Brandt
trace identities); Mathlib's `ZMod.χ₄` is used, as asked. The tree had no Galois character built from `cycChar` other
than the powers in `diagCyc`; `chi4Gal` is new.

## The mathematics, checked

`L = ℤ² ⊂ ℚ²`, read as `ℤ[i]`. At `p ≡ 1 mod 4`, `p = a² + b²`, `π = a + bi`, multiplication by `π` is
`(x, y) ↦ (ax − by, bx + ay)`. `M = πL`, `L' = (π/π̄)L`, `π/π̄ = π²/p = ((a² − b²) + 2ab i)/p`, of norm 1. Every step of
the brief holds and is proved; two points needed care.

* `L ∩ L' = M` uses `p` odd. A point `x = (π²/p)y` of `ℤ²` with `y = (m, n)` gives
  `2b(bm + an) = p(m − x₀)`, so `p ∣ bm + an` because `p ∤ 2b`; then `b x₀ − a x₁ = −(bm + an) ≡ 0`, which is membership
  in `πℤ[i]` (`mem_map_gmul_iff`). At `p = 2` it fails, as the brief says: `(1 + i)/(1 − i) = i`, `L' = L`, and
  `L ∩ L' = L ≠ (1 + i)L`. So `gaussMod` is defined only at `p ≡ 1 mod 4`.
* `[L : πL] = p` is proved without determinants: `πℤ[i]` is the kernel mod `p` of the surjection `(x, y) ↦ bx − ay` onto
  `ℤ` (surjective since `a`, `b` are coprime), through the tree's `index_eq_of_comap`. `[L' : M] = [L : π̄L] = p` by
  transporting along the rotation, since `M = (π/π̄)(π̄L)`.

## Theorems

| Theorem | Statement |
|---|---|
| `gmul_gmul`, `gmul_conj`, `gmul_normSq`, `gmul_injective` | multiplication by `u + vi` on `ℚ²` is multiplicative, `(u − vi)(u + vi) = u² + v²`, multiplies `x² + y²` by `u² + v²`, injective when `u² + v² ≠ 0` |
| `mem_gaussL`, `gaussL_eq_lam` | `L = ℤ²` is the tree's `Λ₁ = lam 1` in `ℚ²` |
| `mulPi_gauss` | on `ℤ²`, `gmul a b` is multiplication by `a + bi` in `GaussianInt` through `RH.CodeDescent.gauss` |
| `mem_map_gmul_iff` | for `a² + b² = p` prime, `p ∤ b`: `(m, n) ∈ (a + bi)ℤ[i]` iff `p ∣ bm − an` |
| `relIndex_map_gmul` | `[ℤ[i] : πℤ[i]] = p` |
| `exists_sq_add_sq` | a prime `p ≡ 1 mod 4` is `a² + b²` (Fermat, Mathlib) |
| `GaussData.not_dvd_a`, `not_dvd_b`, `isCoprime`, `norm_pi` | `p ∤ a`, `p ∤ b`, `a`, `b` coprime, `N(π) = p` via `gauss_norm` |
| `GaussData.rot_normSq`, `rot_isometry` | `π/π̄` has norm 1: the rotation keeps `x² + y²` |
| `GaussData.rot_gmul_conj`, `M_eq_map_rot` | `(π/π̄)·π̄ = π`, so `πL = (π/π̄)(π̄L)` |
| `GaussData.inf_eq` | `L ⊓ L' = πL` |
| `GaussData.down_eq`, `up_eq` | `[L : L ⊓ L'] = [L' : L ⊓ L'] = p` |
| `GaussData.gauss_leg` | the modification has legs `{p}`, `down = up = p`, balanced prime by prime, zero change of degree, `L ⊓ L' = πL` |
| `GaussData.not_dvd_c`, `not_dvd_d`, `L'_ne_conj` | `p` divides neither `Re π²` nor `Im π²`; the rotations by `π/π̄` and `π̄/π` give two different neighbours |
| `gaussCount_cast`, `gaussCount_one_mod_four`, `gaussCount_two`, `gaussCount_three_mod_four` | the count `1 + χ₄(p)` (Mathlib's `ZMod.χ₄`) is `2`, `1`, `0` at `p ≡ 1`, `p = 2`, `p ≡ 3 mod 4` |
| `gaussModuli_hecke`, `gaussModuli_eigen` | the one-class moduli has Hecke count `1 + χ₄(p)`; every eigensystem has eigenvalue `1 + χ₄(p)` at every prime |
| `continuous_toZModPow` | `ℤ_p → ℤ/pⁿ` is continuous |
| `chi4Gal_apply`, `continuous_chi4Gal` | `χ₄` of `Gal(ℚ̄/ℚ)`: `cycChar 2` read mod 4, then `χ₄`; continuous |
| `chi4Gal_frob` | at a Frobenius element at odd `p`, `χ₄(σ) = χ₄(p)` |
| `frob_fixes_i` | for `t² = −1` in `ℚ̄`, a Frobenius element at odd `p` fixes `t` iff `p ≡ 1 mod 4`, and sends it to `−t` iff `p ≡ 3 mod 4` |
| `chi4Gal_frob_eq_one_iff` | at Frobenius, `χ₄(σ) = 1` iff `σ` fixes `i` |
| `trace_gaussRep`, `hasGaloisRep_gauss` | `1 ⊕ χ₄` is continuous with Frobenius trace `1 + χ₄(p)` off `{2}`: `HasGaloisRep 2 (1 + χ₄)` |
| `gaussModuli_frobeniusEquation` | the Frobenius equation of the moduli, no hypothesis |
| `gauss_disc`, `gauss_zlat`, `GaussData.disc'`, `zlat'`, `relIndex_real` | `ℤ²` and `(π/π̄)ℤ²` are lattices of `ℝ²`, same index `p` |
| `GaussData.infMod_down_up`, `infMod_balancedInf`, `gaussInf_covolume` | with `∞` as a leg at scale `1`: balanced, and `covol (π/π̄)ℤ² = covol ℤ²` |
| `card_sq_add_sq`, `quadraticChar_neg_sq`, `card_isotropic_two` | the square roots of `−y²` number `1 + χ₄(p)` for `y ≠ 0`; at `p = 2` the isotropic vectors are two |
| `count_eq_isotropic` | `#{v ∈ 𝔽_p² : v₀² + v₁² = 0} − 1 = (p − 1)(1 + χ₄(p))`: the count is the number of isotropic lines, every prime |
| `split_iff` | odd `p`: count `> 0` iff `p ≡ 1 mod 4` iff `p = a² + b²` iff `p` not prime in `ℤ[i]`; count `= 0` iff `p ≡ 3 mod 4` |
| `no_shtuka_inert` | an `AbsShtuka` with moduli `gaussModuli` has its leg `≢ 3 mod 4` |
| `gaussian_shtuka` | the capstone: all of the above on one statement |

Definitions: `gmul`, `gaussL`, `psi`, `GaussData` (with `ofPrime`, `conj`, `c`, `d`, `rot`, `M`, `Mbar`, `L'`,
`toLegModification`, `shtuka`, `infMod`, `shtukaInf`), `gaussMod p hp hp1 : LegModification (Fin 2 → ℚ)`, `gaussCount`,
`gaussModuli`, `chi4Gal`, `gaussRep`, `gaussShtuka p hp hp1 : AbsShtuka (Fin 2 → ℚ)`,
`gaussShtukaInf p hp hp1 : AbsShtukaInf (Fin 2)`.

## The geometric reading

* **Hecke at `p` is a rotation.** The one-leg modification at a split prime is `L ↦ (π/π̄)L`: the plane rotated by
  `π/π̄ = π²/p`, a number of norm 1, so by twice the argument of the Gaussian prime `π`. It keeps the form (`rot_isometry`)
  and the covolume (`gaussInf_covolume`); the change of degree is zero at `p` and at `∞`. The conjugate prime rotates the
  other way (`L'_ne_conj`): two neighbours, the two isotropic lines of `x² + y²` mod `p`.
* **Frobenius is whether it fixes `i`.** The eigenvalue `1 + χ₄(p)` is the trace of `1 ⊕ χ₄`, and `χ₄` at Frobenius is
  `1` exactly when Frobenius fixes `i` (`chi4Gal_frob_eq_one_iff`): `p` splits in `ℚ(i)`, there are two rotations, and
  the shtuka exists. At an inert prime Frobenius sends `i` to `−i`, the count is `0`, and no shtuka with this moduli has
  its leg there (`no_shtuka_inert`).

## What is proved, and what is data or only an identification

Proved: the modification and its indices, the two neighbours, the count as isotropic lines, the Galois character and its
Frobenius values, the Frobenius equation, both shtukas, the splitting statement.

Data, not proved here (as for E8, where `rank8` is given with one class):
* **Class number one.** `gaussModuli` has one class by definition. That `ℤ²` with `x² + y²` is alone in its genus is not
  proved here; the class map `cls` is constant.
* **The count as a count of modifications.** `gaussModuli.hecke p = 1 + χ₄(p)` is data. Proved: it equals the number of
  isotropic lines over `𝔽_p` (`count_eq_isotropic`), and at a split prime there are at least two distinct neighbours
  (`L'_ne_conj`). Not proved: that every balanced one-leg modification of `ℤ²` at `p` is one of the two rotations.

Not built:
* **`p = 2`.** The count there is `1` and the neighbour is `L` itself (`(1 + i)/(1 − i) = i` is a unit), so there is no
  modification with legs `{2}` of this shape; `gaussMod` and `gaussShtuka` are for `p ≡ 1 mod 4` only.
* **Inert primes.** `no_shtuka_inert` says only that the count is `0` there. The inert geometry (`pℤ[i]`, index `p²`) is
  not modelled.
* The Frobenius equation is shown at `ℓ = 2` with exceptional set `{2}`, as in the rank-8 case.
