# gaussian_ladder: the `ℚ(i)` ladder on the Gaussian shtuka, and the Gaussian rung at `2` (2026-12-17)

Tom: "so why ar we wriign this if notthing uses it", "why are not not thinking about how it connects", "Yes, build
both".

**Lean:** `Vendor/Whole/Dec17/GaussianLadder/GaussianLadder.lean`, namespace `RH.GaussianLadder`, 32 theorems, standard
axioms (`Axioms.lean`, `axioms.out`). It uses:
- `RH.GaussianShtuka`: `ℤ[i]` in `ℚ²`, `gmul`, `gaussCount`, `gaussModuli`, `gaussRep = 1 ⊕ χ₄`;
- `RH.OctavianLift`: `hurMod`, `octInfMod`, and the Hurwitz line from `HurwitzLine`;
- the `ℚ(i)` Weil form `weilFormK` and `PFLevelK` (`Definitions/Def_U63_DedekindGaussian.lean`).

## Why these two links

The level-5 chain that the move put in the tree (`RH.QiCheck5.pfLevelK_five`, the level-6 doors) is about the `ℚ(i)` Weil
form, and nothing else in the tree touched it. That form is the explicit formula of `ζ_{ℚ(i)} = ζ · L(χ₄)`, which
`RH.ShtukaRH` identifies as the `L`-function of the Gaussian shtuka. The prime `2` is where the `1 + i` modifications
(`RH.OctavianLift`) sit. The two links make both of those statements in Lean.

## What is proved

| theorem | statement |
|---|---|
| `gaussInfTwo`, `gaussInfTwo_down_up`, **`gaussInfTwo_balancedInf`**, `gaussInfTwo_not_balanced` | `ℤ[i] ⊇ (1 + i)ℤ[i]` in `ℝ²`: leg `2`, `down = 2`, `up = 1`, scale `1/2`. Balanced with `∞` as a leg (`covol((1 + i)ℤ[i]) = 2·covol ℤ[i]`), not at the finite leg |
| **`gaussShtukaInfTwo`** | with the Gaussian moduli (count `1 + χ₄(2) = 1`) and its Frobenius equation, an absolute shtuka with `∞` as a leg at `p = 2`. `RH.GaussianShtuka` has no shtuka at `2` with a balanced finite leg (the neighbour is `L` itself); with `∞` as a leg the ramified prime `1 + i` gives one |
| `plane_mem_hurLat_iff`, `plane_mem_hurLat'_iff`, **`gaussInfTwo_restrict_hur`** | the Hurwitz order meets the plane `{1, i}` in `ℤ[i]`, and `(1 + i)·(Hurwitz order)` meets it in `(1 + i)ℤ[i]`: `hurMod` cut by the plane is `gaussInfTwo` |
| **`gaussInfTwo_restrict_oct`** | the same for `octInfMod` and the plane `{1, e₁}` of `ℝ⁸` |
| **`cd_ladder_two`** | the ladder at `2`: ranks `2, 4, 8`, `down = 2, 2², 2⁴`, `up = 1`, scale `1/2`, all balanced with `∞` as a leg and not at the finite leg; each is the restriction of the next |
| `gaussVM`, `primeComb_add_primeCombChi`, **`weilFormK_eq`** | `weilFormK x g = 2M₀² + (1/π)∫ĝ²k + (1/π)∫ĝ²k_χ − 2 Σ_{n ≤ x} Λ_K(n) n^{−1/2} A_g(log n)` with `Λ_K(n) = Λ(n)(1 + χ₄(n))`, the von Mangoldt function of `ζ · L(χ₄)` |
| **`pfLevelK_iff`** | `PFLevelK x` iff, on pole-free windows, the prime side `2 Σ Λ_K(n) n^{−1/2} A_g(log n)` is at most the archimedean side |
| **`gaussVM_prime`**, `gaussVM_eigen` | `Λ_K(p) = log p · gaussCount p` (the Gaussian shtuka's Hecke count) `= log p · a(p)` for any Hecke eigensystem `a` of its moduli |
| **`gaussVM_pow_frob`** | for odd `p`, `σ` a Frobenius element at `p`, `k ≥ 1`: `tr ρ(σᵏ) = t` and `Λ_K(p^k) = log p · t`, with `t = 1 + χ₄(p)ᵏ` and `ρ = 1 ⊕ χ₄` |
| `gaussVM_small`, **`primeCombK_four`**, `gaussVM_five` | `Λ_K = 0, log 2, 0, log 2` at `n = 1, 2, 3, 4`, so at level `4 ≤ x < 5` the prime side is `log 2 · (A_g(log 2)/√2 + A_g(log 4)/2)`, the ramified prime alone. `Λ_K(5) = 2 log 5`: `5` is the first split prime, the first leg of the Gaussian shtuka |

## What it says

- **The `ℚ(i)` ladder is the Gaussian shtuka's explicit formula.** Every prime term of `weilFormK` is `log p` times a
  Frobenius trace of `1 ⊕ χ₄`, whose Hecke counts are the shtuka's moduli. `PFLevelK x` bounds that Frobenius side by
  the archimedean side up to `x`.
- **The levels.** Up to level 4 the form sees only the ramified prime `2` (the `1 + i` rung, `gaussShtukaInfTwo`); the
  inert `3` drops out (count `0`). Level 5 is the first level that reaches a split leg (`5 = (2 + i)(2 − i)`). So
  `pfLevelK_five` is the first certificate that involves a leg of the Gaussian shtuka at a split prime.
- **The ladder at `2`.** The `1 + i` modification is one object in ranks `2, 4, 8`: `ℤ[i]`, the Hurwitz order, the
  octavians, each the restriction of the next, with the same leg and scale and `down = 2^{rank/2}`.

## Honest limits

- `PFLevelK n` for `n ≥ 6` does not follow from any of this. That positivity at every level is RH for `ζ_{ℚ(i)}`. RH
  for `ζ_{ℚ(i)}` is in the tree (`RH.ShtukaRH`, from OpenAI's RH and ERH), but a search of the tree found no theorem from
  RH back to `PFLevelK`.
- `gaussVM_pow_frob` is for odd `p`. At `2`, `χ₄` is ramified and the tree's `χ₄` is built from the `2`-adic cyclotomic
  character, so the trace at `2` is not stated (`RH.ShtukaRH` has the same limit). The coefficient there is
  `Λ_K(2^k) = log 2`.
- `gaussShtukaInfTwo` takes the Gaussian moduli as they stand: one class, count `gaussCount p`. Its count `1` at `2` is
  the one neighbour `(1 + i)ℤ[i]`; the moduli does not see which lattice is the neighbour.
