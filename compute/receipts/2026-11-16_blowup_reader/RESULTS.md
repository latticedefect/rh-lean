# blowup_reader — results

**VERDICT: INCONCLUSIVE by the rule** (C2 fails, H1 UNDECIDED: the registered reader's `Ei(x) ≈ eˣ/x` is invalid near the
line). C1, C3, C4 PASS. Post hoc, with the exact `Ei`, the leftover blow-up reads every zero tested on the line.

1. **The leftover blow-up is the zeros (C1, PASS).** After the Ward term and `M_P`, `h_P(s) = log|ζ(s)| + Σ_{p≤P}log|1 − p^{−s}|
   − Re E₁((s−1)log P) + Re M_P(s)` equals `−Re Σ_ρ E₁((s − ρ)log P)` over the first 2000 zeros (`P = 10⁶`): `3.0626` against
   `3.0547` at `0.4 + 14.1347i`, `2.9646` against `2.9631` at `0.4 + 21.0220i`, and to `10⁻⁵` at `σ = 0.9`. Primes only on the
   left, zeros only on the right.
2. **It peaks at the zeros' heights.** At `σ = 0.4`, `P = 10⁸`, the maximum of `h_P(0.4 + it)` over `|t − γ_k| ≤ 1` sits at
   `14.135, 21.022, 25.011, 30.425, 32.935` (grid `0.01`; the zeros `14.1347 … 32.9351`).
3. **Its rate is `β − σ` with `β = ½` (post hoc).** Solving `Ei((β − σ)log P) = h_P` at `P = 10⁸` for the first five zeros at
   `σ = 0.30, 0.35, 0.40, 0.45`: `β = 0.4939 … 0.5032` in all 20 cases (`data/posthoc.json`, by `P`). The same for `L(s, χ₋₄)`
   at its first three zeros: `0.5018, 0.5000, 0.4988`. The injected zero `0.7 + 20i` reads `0.7003` (C3; the registered reader gave
   `0.684`). The registered slope reader, biased by `1/x` terms: `0.50, 0.52, 0.56, 0.64` at the four `σ` (ζ), `0.56–0.57` (`χ₋₄`).
   A joint fit with a free constant is noisier (`0.42 … 0.60`): the other zeros' share oscillates in `P` with phases
   `(γ_j − γ_k) log P` and is not a constant. That reader is not used.
4. **The prime powers are a blow-up of their own (H2).** Without `M_P`, the slope of `log|h|` is `0.16 … 0.21`, neither `½ − σ`
   nor `1 − 2σ` (it oscillates as `P^{−2iγ}`); by the rule NEG/UNDECIDED. With `M_P` removed exactly the rate is the zeros'.

Reading: the partial Euler product's blow-ups are a hierarchy of singularities of `log ζ`, each removable in closed form once
named (pole: Ward; prime powers: `M_P`), and what is left blows up at each zero `ρ` at rate `P^{β−σ}`, centred at `γ`. Read from
primes up to `10⁸`, the first five zeros of `ζ` and three of `L(χ₋₄)` have `β = ½` to `0.006`. This is the explicit formula read
from the prime side, not a proof: a zero at height `γ` is read only once `log P ≫ 1/(β − σ)` and `P` resolves `γ`.

## Post hoc 2: the other zeros removed by the explicit formula (Tom: "go with the explicity formula wsa the loss of maring on small primes? it should converge highe")
The scatter of item 3 (`|β − ½| ≤ 0.019` at `P = 10^{3.5}`, `≤ 0.006` at `10⁸`, oscillating in `P`) is not a loss on the small
primes: the prime side is exact at every `P`. It is the other zeros' terms, with phases `(γ_j − γ_k) log P`, which fall only like
`1/log P` against the diagonal. Removing them (`br_posthoc2.py`: `h_P + Re Σ_{j≠k}[E₁((s − ρ_j)log P) + E₁((s − ρ̄_j)log P)]` over
the first 2000 zeros, the conjugate partner included, every other zero held at `β = ½`) and solving `Ei((β − σ)log P) = h_P^{(k)}`
for the one zero left (`data/posthoc2.json`): at `P = 10⁸`, `β = ½` to `3·10⁻⁵` in all 20 cases (five zeros, four `σ`); at
`10^{4.5}` and `10⁷` to `10⁻⁵`; the largest at any `P` is `1.2·10⁻³` (`P = 10^{3.5}`). What remains is the truncation of the zero
sum at `γ ≤ 2515` (oscillating tail). Conditional reading: each zero is read with the others on the line.
