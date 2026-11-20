# forced_sums — the CM-type forced sums of the alpo.ge map, ours (2026-11-20)

Tom: "Yes, prove them" (the first gap of the map in `plans_2026-11-20/alpo_remark/NOTES.md`, layer 2). Their statements
(`Formalism/StatementCM.lean` of the alpo.ge tree: `IsCMType`, `dualType`, `counts`, `TwoTypes`, `ForcedSumIdentity`,
`ForcedSumCM`) were read as the map; the definitions and proofs here are ours, on the sealed `GzDoor`'s `Sz` and `Gz`.
Nothing of theirs is imported.

## What is proved (`ForcedSums.lean`, `lake env lean`, no errors, no warnings; `ForcedSums.out`: `[propext, Classical.choice, Quot.sound]`)

| statement | what it says |
|---|---|
| `IsCMType Φ`, `dualType Φ`, `Counts Φ σ`, `CountedBy Φ n`, `classSum l Φ a b` | a CM type of `ℚ(ζ_l)` holds exactly one class of each `{g, −g}`; its dual is `1` with the negatives of `Φ \ {1}`; `Φ` counts the classes outside it other than `−1`; `classSum = Σ_{n ≤ a/b, n counted by Φ} Λ(n)(a/n − b)` |
| `twoTypes` | for `l ≥ 3`, `Φ*` is a CM type containing `1`, and on `σ ≠ ±1` it counts exactly what `Φ` does not (their `TwoTypes`, without their `1 ∈ Φ`, which is not needed) |
| `classSum_add_le` | for `l ≥ 3`, `Φ` a CM type with `1 ∈ Φ`, `b > 0`: `classSum Φ + classSum Φ* ≤ b · Sz(a/b)`: the remainder of their `ForcedSumCM` is `≥ 0` (no primality of `l` needed) |
| `forcedSumIdentity` | `b · Sz(a/b) = a (log(a/b) − 1 − γ) + b · Gz(a/b)` for `b > 0` (their `ForcedSumIdentity`) |
| `riemannHypothesis_of_classSum_lower` | door: if for every `ε > 0` there are `C, X₀` with, at every `x ≥ X₀`, some `l ≥ 3` and CM type `Φ ∋ 1` whose two class sums add to at least `x log x − (1 + γ) x − C x^{½+ε}`, then `RiemannHypothesis` (through `GzDoor.riemannHypothesis_of_Gz_bound`, sign `−1`) |
| `restSum`, `mul_Sz_div_eq`, `rest_cases` | the remainder (the Riesz sum over the integers neither type counts); `b · Sz(a/b) = classSum Φ + classSum Φ* + restSum`; for a prime `l ≥ 3` such an integer has `l ∣ n`, `l ∣ n − 1` or `l ∣ n + 1` |
| `sum_dvd_le`, `sum_dvd_sub_one_le`, `sum_dvd_add_one_le`, `sum_le_harmonic`, `harmonic_le_log` | the three pieces: prime powers of `l`, `≤ a log l/(l − 1)` (geometric series); classes `1` and `−1`, `≤ (a log X/l)(1 + log X)` and `≤ (2a log X/l)(1 + log X)` (reindexed `n ↦ (n ∓ 1)/l` onto a harmonic sum, `H_K ≤ 1 + log K`) |
| `restSum_le` | for a prime `l ≥ 3`, `0 < b ≤ a`: `restSum ≤ 3a/l · log(a/b)(1 + log(a/b)) + a log l/(l − 1)` |
| **`forcedSumCM`** | both halves of their `ForcedSumCM`: `0 ≤ R ≤ 3a/l · log(a/b)(1 + log(a/b)) + a log l/(l − 1)` with `R = b · Sz(a/b) − (classSum Φ + classSum Φ*)` |

## The open input

The lower bound on the two class sums, with `l` free to depend on `x`. By `forcedSumCM` the class sums are the Riesz sum up
to `R ≤ 3x/l · log x (1 + log x) + x log l/(l − 1)`; with `l` near `√x · log² x` that is `O(√x)`, so for such `l` the
door's input is `GzDoor`'s input up to `O(√x)`: the forced sum moves the problem onto the classes a CM type counts, it
does not make it smaller.

## One type alone (quick test, `scratch/one_type.py`, `.out`, `.md`; not a receipt)

The pair carries nothing beyond `Gz`, so a sign has to be an inequality for one type. One type is
`W(Φ) = ½(Sz − R) + ½D(Φ)`, `D(Φ) = W(Φ) − W(Φ*) = Σ Λ(n)(x/n − 1) d(n)` with `d` odd (`d(−n) = −d(n)`, from `twoTypes`; not a
Lean statement). Measured to `x = 10⁷` (pure Python; `L′/L(1, ψ)` from PARI/gp at 30 digits):

- `D(Φ)(x) = κ(Φ) x + E(x)`, `κ(Φ) = −Σ_{ψ odd} d̂(ψ) (L′/L)(1, ψ)`: `D(10⁷)/10⁷` equals `κ` to `1.3·10⁻⁶ … 5.6·10⁻⁴` on 17 types
  (`l = 7, 11, 13, 101`); `κ` runs from `−2.88` (`l = 101`, the half type) to `0.80`; opposite types have opposite `κ`. One
  type's main term is half the full one plus `(κ/2) x`: a bound on one type at half the main term is false unless `κ(Φ)` is in it.
- `|E|/√x ≤ 0.23, 0.69, 0.73, 7.2` for `l = 7, 11, 13, 101` on `[10⁴, 10⁷]`; two `l = 101` types have `E` of one sign over the
  whole range.
- Fixed host (their `HostPrimes`; triples `(3, 11, 7)` and their `NonVac` triple `(7, 31, 11)`): `Sz − ¼ Σ_S S_{χ_S}` has linear
  coefficient `−(1 + γ) + ¼ Σ_S (L′/L)(1, χ_S)` to `10⁻⁴`; the pair sum over `n` coprime to the `q_i` differs from it by a linear
  term from the ramified prime powers (`−1.014 x`, `−0.647 x`); residuals below `1.31 √x`.
- `l` growing with `x` (`l` near `√x` and `√x log² x`): `D/x` between `−11.9` (the half type) and `±1.8` (random types); with
  the signs chosen at a given `x`, `|D|` is `1.3·10⁻³ √x` (greedy, `l ≈ √x`, `x = 10⁷`) or less. One type kept small over a
  range of `x` was not tested.

## The same shape in our record

The forced sum of a CM field is already a sealed identity of ours: `RH.Connect.SheetIdentity` (`Vendor/Whole/Nov18/`),
`weilFormK = 2·weilForm − 2·poleMoment² + flipFormChi + log 4·mass + 2·swapComb`, with `swapComb` the primes that do not split
in `ℚ(i)` (what the CM type of `ℚ(i)` counts, in the Weil form's weights), the proved sign `flipFormChi_nonneg` and the door
`riemannHypothesis_of_sheetExcess`. The join of the swap comb to the Brandt modules level by level is
`plans_2026-11-20/level_join/`.
