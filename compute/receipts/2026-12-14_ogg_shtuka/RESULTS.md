# ogg_shtuka — results (2026-12-14)

VERDICT: POSITIVE

All eight questions came out as the proposal said. No refutation, no stop.

- **(1) Ogg on the shtuka.** Among the 1229 primes `p ≤ 9999`, every supersingular `j` lies in `𝔽_p` (`n = f`, the
  shtuka's flip at its own prime trivial) exactly at 2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 41, 47, 59, 71, which is
  `monsterPrimes`.
- **(2)** `n = genus X₀(p) + 1` at every prime.
- **(3)** `(n − f)/2 = genus X₀(p)⁺` at every prime `5 ≤ p ≤ 9999`, with the genus from Riemann–Hurwitz and class numbers.
  The flip-odd sector has the dimension of the genus of `X₀(p)⁺`. The first prime with odd sector of dimension
  `k = 0, …, 6` is 2, 37, 67, 97, 137, 157, 163.
- **(4)** For `p ≤ 600`, the Brandt matrix at the ramified prime is an involution of size `n` with trace `f`: it is the
  flip.
- **(5)** For `p ≤ 600`, `dim S₂(Γ₀(p))^{w_p = +1} = (n − f)/2`: the flip-odd sector is the Fricke-even forms (root
  number `−1`, a forced zero at the centre).
- **(6)–(7)** 329 isogeny classes of prime conductor `≤ 9999`, of which 140 have root number `−1`. None sits at a prime
  with `n = f`, and at no prime do they exceed `(n − f)/2`. The Monster primes with a curve of prime conductor are 11, 17,
  19 (`11a1`, `17a1`, `19a1`), all with root number `+1`.
- **(8)** `2⁴⁶·3²⁰·5⁹·7⁶·11²·13³·17·19·23·29·31·41·47·59·71` is the published order of the Monster, and its prime
  support is `monsterPrimes` (also in Lean, `monsterOrder_eq`, `primeFactors_monsterOrder`).

Against the record's `RH.MonsterFlip`, which computed the flip on Brandt data at 23, 41, 83, 167:

| p | n | f | (n − f)/2 | `RH.MonsterFlip` |
|---|---|---|---|---|
| 23 | 3 | 3 | 0 | no odd vector |
| 41 | 4 | 4 | 0 | no odd vector |
| 83 | 8 | 6 | 1 | the odd vectors are the multiples of `u83` |
| 167 | 15 | 11 | 2 | the odd vectors are spanned by `gold1`, `gold2`, the golden pair |

So the golden pair at 167 is the shtuka's flip-odd sector there, the genus-2 curve `X₀(167)⁺`: two Fricke-even forms,
each with a forced central zero.
