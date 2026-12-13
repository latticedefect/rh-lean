# prime_dimensions (2026-11-21): more primes, more dimensions

Tom: "more prime more dimesions". `PrimeDimensions.lean` (namespace `RH.PrimeDimensions`, Mathlib only), built by `build.sh` (4 s).
`PrimeDimensions.out`: no error, no `sorry`, 4 theorems on `[propext, Classical.choice, Quot.sound]`.

- `factorization_prod_prime_pow`: the factorization of `∏_{p∈S} p^{k p}` over distinct primes reads off `k`.
- `log_primes_independent`: `Σ_{p∈S} c_p log p = 0` with integers forces every `c_p = 0` (unique factorization, through `log` injective
  on positives). Not in Mathlib at the pin as such.
- `angles_independent`: for `t ≠ 0` the angles `t log p` of distinct primes are independent over `ℤ`.
- `line_never_closes`: if `t log p` and `t log q` are both multiples of `2π` for distinct primes, then `t = 0`.

On the torus of angles (`dag/viewer/new.html`) each prime is one angle; a zero `½ + iγ` of `ζ` is the point `(γ log p)_p`
(`RH.KerrModeMap.hecke_eq_cos`). So adding a prime adds an independent dimension, and `ζ`'s zeros lie on one line through the origin
that closes in no torus of two or more primes. The page now computes the angles at 2, 3, 5, 7, 11, 13 for every cusp form of the 58
certified levels (`exponent_torus/scratch/torus_data.py`; at the level equal to the prime that angle is omitted) and lets the reader
choose the primes of the torus and of the cell. Not in Lean here: Kronecker's theorem (the line is dense in every such torus), which
needs the independence above plus Kronecker–Weyl.

## In the tree (2026-12-13)

`PrimeDimensions.lean` moved raw to `Vendor/Whole/Nov21/PrimeDimensions/PrimeDimensions.lean` (module `Vendor.Whole.Nov21.PrimeDimensions.PrimeDimensions`, CLAUDE.md "The loop"); built with `lake build Vendor.Whole.Nov21.PrimeDimensions.PrimeDimensions`. `Axioms.lean` here prints its 4 theorems (`axioms.out`, standard axioms). This folder's `build.sh` predates the move.
