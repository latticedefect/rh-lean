# letters_characters: the alpo.ge mechanism in our letters, with the Riesz weight

`LettersCharacters.lean`, namespace `RH.LettersCharacters`, imports `Vendor.Whole.Nov20.GzDoor` and Mathlib only. It
compiles with `LEAN_NUM_THREADS=4 lake env lean`, no errors and no warnings. All 33 theorems print
`[propext, Classical.choice, Quot.sound]` (`scratch/AxiomsCheck.lean`, output in `scratch/axioms.out`). Not sealed, not
committed.

## The dictionary

| their object (alpo.ge, read only) | our letters object | Lean here | in our record |
|---|---|---|---|
| a prime `p` | a letter of energy `log p` | (index `n` of the sums) | `RH.HawkingPage.primeTrace`, `primeSym_eq_re` |
| `p^i` (`i • frob p`) | the letter wound `i` times, weight `Λ(p^i) = log p` | `vonMangoldt_prime_pow` | `HolonomyTrace` (`z n = Σ x_aⁿ`) |
| `frob p`, `ψ` evaluated on it | the holonomy of a letter, `χ(p)` | `χ (p : ZMod N)` | `RH.KnotsPrimes.quadCover_weight` (monodromy `χ(p)`) |
| `primVal ψ n` (product over prime letters) | the holonomy of a word, `χ(n)` | `χ (n : ZMod N)` | `LinkHolonomy` (`B_A`, phase per walk) |
| `GPsi ψ` (`ψ ≠ 0` branch, no `ell` term) | the twisted Riesz count | `Schi χ x` | new |
| `Gz` at `ψ = 0` | flat links: the untwisted Riesz sum | `Schi_one` | `RH.GzDoor.Sz` |
| (`‖ψ‖ = 1`) | diamagnetic inequality, flat links maximise | `re_Schi_le`, `neg_Sz_le_re_Schi` | `re_trace_phased_pow_le` |
| `ASK` ≥ 0 (sum of nonnegative terms over inert primes) | the index pair `Tr Bᵏ − Re Tr B_Aᵏ ≥ 0` | `inertCount_nonneg`, `splitCount_nonneg` | `index_pair_term_nonneg` |
| a real `ψ` (`chC`, `psC` on `E0 = ZMod 2 × ZMod 2`) | a coin on each letter: heads `χ(p) = 1`, tails `−1` | `IsCoin`, `isCoin_of_sq_eq_one`, `coin_trichotomy` | `RH.CoinDoor.coin` (a different coin: `Λ(½+it)`) ; owner's coins, `plans_2026-11-19/NOTES.md` top and §7 |
| `PrimValPow` (`primVal (p^i) = ψ(i • frob p)`) | the coin remembers: `χ(p^k) = χ(p)^k` | `coin_memory`, `tails_winding`, `heads_winding` | new |
| all heads | `ζ` (the trivial character) | `Schi_one` | §7 there: "only all heads (`ζ`) is positive" |
| (counts by heads/tails) | `Schi = H − T`, `Sz = H + T + R` | `Schi_eq_heads_sub_tails`, `Sz_eq_heads_add_tails` | new |
| `ASK`'s inert part | the inert count is the tails: `Sz − Re Schi = 2T + R` | `Sz_sub_re_Schi`, `Sz_add_re_Schi` | new |
| `askP` (windings `i` with `i • frob p` off the heads class) | the tails see only the odd windings of tails letters | `tails_eq_odd_windings` | new |
| two coins `E0`, `Gsig` | four flip-pair counts; `G(1)+G(ψ)−G(χ)−G(χψ) = 4·#(χ tails, ψ heads)` | `four_pairCount`, `Gsig_eq` | new |
| `n mod N`'s coset, `OrthoUnram`, `ColourSum` | the class of a word; orthogonality | `classCount_eq` (from `DirichletCharacter.sum_char_inv_mul_char_eq`) | new |
| `De`, `AskExpansion` (a count expanded in characters) | a class weight in characters, `Σ_χ ŵ(χ) Schi χ` | `weightCount`, `hat`, `weightCount_eq` | new |
| `PhiSet`, `InPhi` (the heads subgroup) | the split letters: class in a subgroup `H` | `TrivialOn`, `hat_ind`, `subgroupCount_eq`, `subgroupCount_eq_re` | new |

## What the subgroup statement gives once composed

`subgroupCount_eq_re`: for `H ≤ (ZMod N)ˣ`,
`Σ_{n ≤ x, n mod N ∈ H} Λ(n)(x/n − 1) = (|H|/φ(N)) Σ_{χ trivial on H} Re Schi χ x`.

The left side is `RH.FamilyDoor.SC c x` for the real coefficient `c n = 1` if `n mod N ∈ H`, else `0` (`|c n| ≤ 1`), by
unfolding both sums; that glue is one line once both files are importable (they are not yet: intake files cannot import
each other). The right side says `Σ Λ(n) c(n) n^{−s} = (|H|/φ(N)) Σ_{χ trivial on H} −L′/L(s, χ)`: that is `−(|H|/φ(N)) Z′/Z` with
`Z = Π_{χ trivial on H} L(χ)`, i.e. (up to the Euler factors at `p | N`, which have no zeros in
`Re s > 0`) the Dedekind zeta of the fixed field of `H`, which contains `ζ` as its principal factor. So a one-sided bound
on the split count's correction `σ · (subgroupCount H x − (|H|/φ(N)) x log x + A x) ≤ C x^{1/2+ε}` would make every
`L(χ)` with `χ` trivial on `H` zero-free on `Re s > 1/2`, `ζ` among them. The open input is that one-sided bound
(it implies RH, since `ζ` is a factor of `Z`); the composition itself needs the door's `L`-series hypothesis in the form
`L(Λc, s) = −Z′/Z(s) + a/(s−1)`, which `subgroupCount_eq` supplies termwise for `Re s > 1` after summing the
`n^{−s}`-version of the same orthogonality (not written here: this file has only the Riesz-weighted finite sums).

Note on the family door's real form `c = a₀ + Σ aᵢ · 2 Re χᵢ`: for a subgroup `H`, the characters trivial on `H` are
closed under `χ ↦ χ⁻¹ = conj χ`, so `Σ_{χ trivial on H} Schi χ x` is already real and pairs as `Schi χ + Schi χ̄ =
2 Re Schi χ`; the real form above is the one to feed it.

## Not done

* The glue `subgroupCount H x = RH.FamilyDoor.SC c x` and the composed door: blocked on importability (both are intake
  files); it is a definitional unfolding once one of them is sealed.
* The Dirichlet-series (`n^{−s}`) form of the class/subgroup identities, which the door's `L`-series hypothesis needs;
  only the finite Riesz sums are here.
* `IsCoin` is stated as "`χ a = ±1` on units", with `isCoin_of_sq_eq_one` from `χ² = 1`; the converse is not stated.
* `four_pairCount` uses the trivial character of modulus `N` (`Schi 1`), so the ramified letters drop out exactly; the
  owner's `G(1)` with `Sz` (modulus `1`) differs from it by the ramified count `R` (`Sz_eq_heads_add_tails`).
* Nothing sealed, nothing in `dag/`, no backlog row (outside this folder by the brief).
