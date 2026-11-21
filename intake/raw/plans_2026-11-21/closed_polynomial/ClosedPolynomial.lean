import HeckeTwoTrace

/-!
# ClosedPolynomial: the Brandt traces of the levels from one integer polynomial per rung (skeleton, named `sorry`)

Tom, 2026-11-21: "we should be able to pull it out..  I don't think we we know how to get he closed polynominal out",
"can you deploy an opus agent to formalize in lean".

The quick test of this folder (`scratch/closed_poly.gp`, PARI, 667 prime levels to 5000) says: for the rung `2^k` the
diagonal of the modular polynomial, `Φ_{2^k}(X, X)`, is one integer polynomial whose roots are curves with complex
multiplication, and the trace of the Brandt matrix `B_{2^k}` at a prime level `q` is the number of its roots, with
multiplicity, that are supersingular mod `q` (plus lower rungs), away from the primes dividing the rung's
discriminants. This file states that in Lean on the record's objects:

* §1 the polynomials: `phi2` (the modular polynomial of level 2), `phi2_diag` (its diagonal is
  `−(x − 8000)(x − 1728)(x + 3375)²`), the class polynomials and the diagonals of rungs 2 and 3 by their factors;
* §2 supersingular by the Hasse invariant (the coefficient of `x^(q−1)` in `f^((q−1)/2)` mod `q`) of the three curves of
  rung 1, and the criterion for each in its coin (`hasse_1728`, `hasse_8000`, `hasse_3375`);
* §3 the count `ssRootsTwo q` of supersingular roots of `Φ₂(X, X)` is the coin formula (`ssRootsTwo_eq_coins`), and at a
  certified level the Brandt trace is that count (`trace_eq_ssRoots_11`, from the frozen certificate);
* §4 rung 3 on the certificates: `tr B₈ − tr B₂ = tr(B₂³) − 5 tr B₂` is the coin formula read off the factors of
  `Φ₈(X, X)` (`traceEight_11`, by the kernel).

Nodes proved by `sorry`: `hasse_1728`, `hasse_8000`, `hasse_3375`, `ssRootsTwo_eq_coins`.
On the proof path: the Brandt level sums are sums over the levels of these traces; with the closed polynomial the sum
over the levels is a count of primes of supersingular reduction of fixed curves.
-/

set_option autoImplicit false

namespace RH.ClosedPolynomial

open RH.FillM8 RH.LevelJoin.HeckeTwo

/-! ## 1. The closed polynomials -/

section poly

variable {R : Type*} [CommRing R]

/-- The modular polynomial of level 2, `Φ₂(x, y)`: it vanishes on the `j`-invariants of two curves joined by an isogeny
of degree 2. On the proof path it is the one polynomial behind the first rung at every level. -/
def phi2 (x y : R) : R :=
  x ^ 3 + y ^ 3 - x ^ 2 * y ^ 2 + 1488 * (x ^ 2 * y + x * y ^ 2) - 162000 * (x ^ 2 + y ^ 2)
    + 40773375 * x * y + 8748000000 * (x + y) - 157464000000000

/-- `Φ₂` is symmetric. -/
theorem phi2_symm (x y : R) : phi2 x y = phi2 y x := by
  unfold phi2
  ring

/-- **Rung 1.** The diagonal of `Φ₂` is `−(x − 8000)(x − 1728)(x + 3375)²`: its roots are the curves with an
endomorphism of degree 2, of discriminants `−8`, `−4` and `−7` (twice). -/
theorem phi2_diag (x : R) : phi2 x x = -((x - 8000) * (x - 1728) * (x + 3375) ^ 2) := by
  unfold phi2
  ring

/-- The class polynomial of discriminant `−15`. -/
def H15 (x : R) : R := x ^ 2 + 191025 * x - 121287375

/-- The class polynomial of discriminant `−32`. -/
def H32 (x : R) : R := x ^ 2 - 52250000 * x + 12167000000

/-- The class polynomial of discriminant `−23`. -/
def H23 (x : R) : R := x ^ 3 + 3491750 * x ^ 2 - 5151296875 * x + 12771880859375

/-- The class polynomial of discriminant `−31`. -/
def H31 (x : R) : R := x ^ 3 + 39491307 * x ^ 2 - 58682638134 * x + 1566028350940383

/-- **Rung 2**, the diagonal of `Φ₄` by its factors: discriminants `−16`, `−12` (twice), `−7` (twice), `−15` (twice). -/
def phi4diag (x : R) : R := (x - 287496) * (x - 54000) ^ 2 * (x + 3375) ^ 2 * H15 x ^ 2

/-- **Rung 3**, the diagonal of `Φ₈` by its factors: discriminants `−28`, `−16`, `−7` (each twice), `−32`, and `−23`,
`−31` (each twice). -/
def phi8diag (x : R) : R :=
  (x - 16581375) ^ 2 * (x - 287496) ^ 2 * (x + 3375) ^ 2 * H32 x * H23 x ^ 2 * H31 x ^ 2

end poly

/-! ## 2. Supersingular by the Hasse invariant -/

open Polynomial in
/-- The Hasse invariant of `y² = f(x)` at an odd prime `q`: the coefficient of `x^(q−1)` in `f^((q−1)/2)` mod `q`. The
curve is supersingular exactly when it is 0. On the proof path it is how a level `q` reads a root of the closed
polynomial. -/
noncomputable def hasse (q : ℕ) (f : (ZMod q)[X]) : ZMod q := (f ^ ((q - 1) / 2)).coeff (q - 1)

open Polynomial in
/-- `y² = x³ − x`, of `j = 1728` (discriminant `−4`). -/
noncomputable def f1728 (q : ℕ) : (ZMod q)[X] := X ^ 3 - X

open Polynomial in
/-- `y² = x³ + 4x² + 2x`, of `j = 8000` (discriminant `−8`). -/
noncomputable def f8000 (q : ℕ) : (ZMod q)[X] := X ^ 3 + 4 * X ^ 2 + 2 * X

open Polynomial in
/-- `y² = x³ − 35x − 98`, of `j = −3375` (discriminant `−7`). -/
noncomputable def f3375 (q : ℕ) : (ZMod q)[X] := X ^ 3 - 35 * X - 98

/-- **N1.** `j = 1728` is supersingular mod `q` exactly when `q ≡ 3 mod 4`. (Elementary: `(x³ − x)^m = x^m (x² − 1)^m`,
so the coefficient is that of `x^m` in `(x² − 1)^m`, zero for odd `m` and `± C(m, m/2) ≠ 0 mod q` for even `m`.) -/
theorem hasse_1728 (q : ℕ) [Fact q.Prime] (hq : 5 ≤ q) : hasse q (f1728 q) = 0 ↔ chi4Z q = -1 := sorry

/-- **N2.** `j = 8000` is supersingular mod `q` exactly when `q` is inert in `ℚ(√−2)`. -/
theorem hasse_8000 (q : ℕ) [Fact q.Prime] (hq : 5 ≤ q) : hasse q (f8000 q) = 0 ↔ chi8mZ q = -1 := sorry

/-- **N3.** `j = −3375` is supersingular mod `q` exactly when `q` is inert in `ℚ(√−7)`. -/
theorem hasse_3375 (q : ℕ) [Fact q.Prime] (hq : 5 ≤ q) (h7 : q ≠ 7) :
    hasse q (f3375 q) = 0 ↔ chi7mZ q = -1 := sorry

/-! ## 3. The first rung: the count of supersingular roots is the trace -/

open Classical in
/-- The number of roots of `Φ₂(X, X)`, with multiplicity, that are supersingular mod `q`: 1728 and 8000 once, `−3375`
twice. -/
noncomputable def ssRootsTwo (q : ℕ) : ℤ :=
  (if hasse q (f1728 q) = 0 then 1 else 0) + (if hasse q (f8000 q) = 0 then 1 else 0)
    + (if hasse q (f3375 q) = 0 then 2 else 0)

/-- **N4.** The count of supersingular roots is the coin formula: `2 · ssRootsTwo q = (1 − χ₋₈) + 2(1 − χ₋₇) + (1 − χ₋₄)`
(from N1 to N3 and the characters taking the values `±1` at these primes). -/
theorem ssRootsTwo_eq_coins (q : ℕ) [Fact q.Prime] (hq : 5 ≤ q) (h7 : q ≠ 7) :
    2 * ssRootsTwo q = traceTwoZ q := sorry

/-- At the certified level 11 the trace of the Brandt matrix of `T₂` is the number of supersingular roots of the
closed polynomial. -/
theorem trace_eq_ssRoots_11 : trB c11 = ssRootsTwo 11 := by
  have : Fact (Nat.Prime 11) := ⟨by norm_num⟩
  have h1 := traceTwo_11
  have h2 := ssRootsTwo_eq_coins 11 (by norm_num) (by norm_num)
  omega

/-! ## 4. The third rung on the certificates -/

/-- `χ₋₂₃(n) = (n / 23)`. -/
def chi23mZ (n : ℕ) : ℤ :=
  if n % 23 = 0 then 0
  else if n % 23 ∈ ({1, 2, 3, 4, 6, 8, 9, 12, 13, 16, 18} : Finset ℕ) then 1 else -1

/-- `χ₋₃₁(n) = (n / 31)`. -/
def chi31mZ (n : ℕ) : ℤ :=
  if n % 31 = 0 then 0
  else if n % 31 ∈ ({1, 2, 4, 5, 7, 8, 9, 10, 14, 16, 18, 19, 20, 25, 28} : Finset ℕ) then 1 else -1

/-- The coin formula read off the factors of `Φ₈(X, X)`:
`(1 − χ₋₄) + (1 − χ₋₈) + 2(1 − χ₋₇) + 3(1 − χ₋₂₃) + 3(1 − χ₋₃₁)`. -/
def traceEightZ (q : ℕ) : ℤ :=
  (1 - chi4Z q) + (1 - chi8mZ q) + 2 * (1 - chi7mZ q) + 3 * (1 - chi23mZ q) + 3 * (1 - chi31mZ q)

/-- The trace of the cube of a certificate's Brandt matrix. -/
def trBCube {n : ℕ} (c : BrandtCert n) : ℤ := ∑ i, ∑ j, ∑ k, c.B i j * c.B j k * c.B k i

/-- **Rung 3 at level 11.** `tr B₈ − tr B₂ = tr(B₂³) − 5 tr B₂` (from `T₈ = T₂³ − 4T₂`) is the coin formula of
`Φ₈(X, X)`. -/
theorem traceEight_11 : trBCube c11 - 5 * trB c11 = traceEightZ 11 := by decide +kernel

end RH.ClosedPolynomial
