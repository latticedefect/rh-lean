# doubling — notes (2026-11-08)

Tom: "cayley and e8 is not well explored or reasreched", "sure". `Doubling.lean`: 10 theorems, no `sorry`, every one on
`[propext, Classical.choice, Quot.sound]`; intake, not built.

* Proved: `w ↦ 2w` carries rung `D`'s corner onto rung `2D`'s and conjugates the flips (`rungRefl_double`); every open rung
  `2 < D ≤ 4` doubles to a definite rung, so the doubled corner never vanishes with no hypothesis on rung `D`
  (`doubled_corner_ne`), because both doubled factors leave the critical strip (`doubled_corner_re`: real parts `D/2 > 1` and
  `1 − D/2 < 0`). Definiteness has no doubling law (`6` definite, `12` not) and no halving law (`24` definite, `12` not).
* Where it breaks: the doubling reads rung `D`'s corner only through `ζ(2w)` and `ζ(2w − D + 1)`, both outside the strip, where
  `ζ` is already known not to vanish. It cannot see a zero on rung `D`'s corner, and no law carries definiteness back down.
* Not in Lean (classical, for the reading): `Σ r₄(n) n^{−s} = 8(1 − 4^{1−s})ζ(s)ζ(s − 1)` (Jacobi), the E8 theta is `E₄` with
  Dirichlet series `240 ζ(s)ζ(s − 3)`, and `ζ` has zeros on `Re = ½` (Hardy), so rung `2` is not definite. The open rungs lie
  strictly between ℍ (`4`) and ℂ (`2`); the interpolation between them is unit 49's Eisenstein family `eisL (D/4)`.
