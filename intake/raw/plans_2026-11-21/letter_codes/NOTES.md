# letter_codes (2026-11-21): the codes come from the letters

Tom: "and now you see where the codes come from the letters".

`LetterCodes.lean` (namespace `RH.LetterCodes`), built by `build.sh` (4 s) against the intake module `CyclicCode`
(`plans_2026-11-20/cyclic_code/`, compiled into `.lake/intake_build/`). `LetterCodes.out`: no error, no `sorry`, 7 theorems on
`[propext, Classical.choice, Quot.sound]`.

## What was already in the record

- The letters, `RH.LettersCharacters` (`plans_2026-11-20/letters_characters/`): a prime is a letter of energy `log p`, its
  holonomy under a character `χ` is `χ(p)`, a real character is a coin on the letters (heads `χ(p) = 1`, tails `−1`),
  `coin_memory` (`χ(p^k) = χ(p)^k`).
- The codes, `RH.CyclicCode` (`plans_2026-11-20/cyclic_code/`): the coin `coin p` (the quadratic character mod `p`), the
  transform `ev ψ k c = Σ_x c(x) ψ(kx)` of a binary word in characteristic 2, the QR code `QR ψ` (transform zero at every
  nonzero square), `ev_mult`, `mult_mem_NR`, `const_of_ev`, `sqrt_bound`, `sq_dOdd` (`p ≤ d²`); the Hamming and Golay
  minima. Its quick-test table lists only `p ≡ 1, 7 mod 8`. `RH.TwoSheets` (`Vendor/Whole/Nov18/TwoSheets.lean`): the extended QR codes mod 7 and 23.
- `RH.TowerCycle` (11-21): the letter 2's cycle up the icosian tower, `2^k ≡ ±1 mod 5^{n+1}` iff `2·5ⁿ ∣ k`.

## What is new, in Lean

- `ev_two_mul`: the letter 2 squares the transform, `ev ψ (2k) c = (ev ψ k c)²` (Frobenius in characteristic 2: the bits are
  `0, 1` and `ψ(2kx) = ψ(kx)²`). `ev_zero_two_pow`: the zeros of a word's transform run along the letter 2's cycle `2^j k`.
- `squares_closed_iff`: the nonzero squares are closed under the letter 2 exactly when 2 is a square mod `p`.
- `coin_two_heads_iff`: the record's coin at `p` is heads at the letter 2 exactly when 2 is a square mod `p`.
  `heads_iff_half_cycle`: exactly when the letter 2's cycle (`orderOf 2` mod `p`) divides `p / 2`, half the units.
- `QR_const_of_tails`: if the letter 2's coin at `p` is tails, every word of the binary QR code has transform zero at every
  nonzero frequency and is constant. `QR_const_of_mod_eight`: so at `p ≡ 3, 5 mod 8` the binary QR code is the constants only
  (Mathlib's `ZMod.exists_sq_eq_two_iff`).

## Reading

A binary code's zeros are forced to move along the letter 2's cycle, because squaring is what the letter 2 does in
characteristic 2. The QR code puts its zeros on the squares, so it holds together only when the squares are a union of the
letter 2's cycles, which is when the letter 2's coin at `p` is heads, when its cycle fits in half the units. Hamming (7) and
Golay (23) are heads (`7, 23 ≡ 7 mod 8`). At a tails length the code collapses to the constants; then the record's
`sqrt_bound` / `sq_dOdd` speak only of the all-ones word (`dOdd = p`), which is why the cyclic-code table has only
`p ≡ 1, 7 mod 8`. Up the icosian tower 2 has a full cycle mod `5^{n+1}` (`RH.IcosianTower.two_order`), so 2 is tails mod 5:
`heads_iff_half_cycle` fails at `p = 5` (`orderOf 2 = 4 ∤ 2`). No route: this says where the codes come from, not RH.
