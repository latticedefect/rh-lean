import Mathlib

namespace Generations

/-!
# The arithmetic sign rule of the octet (2026-10-29 (63))

Owner: "we need to find the arithmetic sign rule. THIS IS THE OBJECT! Discover!"

**The octet** `{±1, ±2, ±3, ±6}` (the eight real characters mod 24, the square roots `√d` spanning `ℚ(ζ₂₄) = ℚ(√−1, √2, √3)`)
is `𝔽₂³`: `d = (−1)^{x₀} 2^{x₁} 3^{x₂}`. The field multiplies `√a·√b = (a,b)_∞ √(ab)` up to squares, with the real
Hilbert symbol `(a,b)_∞ = (−1)^{x₀y₀}` (`fieldSign`): commutative and associative.

**The sign rule** (`octSign`, found from the Galois-invariant Cayley form of `ℚ(ζ₂₄)`, see `Cayley24.lean`):
`e_x e_y = F(x,y) e_{x+y}` with `F(x,y) = (−1)^{x₀y₀ + x₁y₀ + x₁y₁ + x₀y₂ + x₁y₂ + x₂y₂ + x₁x₂y₀ + x₀x₂y₁ + x₀x₁y₂}`:
the field sign, a quadratic twist, and the cubic `x₁x₂y₀ + x₀x₂y₁ + x₀x₁y₂`, symmetric in the three generators
`−1, 2, 3`.
* `octSign_one`, `octSign_sq`, `octSign_anticomm`: unit; every non-identity element squares to `−1` (the energies
  `√2, √3, √6` turn imaginary: `field_sq_energy`); distinct imaginary units anticommute.
* `octSign_assoc`: the associator is `(−1)^{det(x,y,z)}`: any three independent elements of the octet fail to
  associate (the three generators are "Borromean").
* `octSign_gauge`: `F` is the Albuquerque–Majid octonion cocycle up to the sign change `e_x ↦ (−1)^{x₀x₁} e_x` (the
  signs of `√−2`, `√−6`) [prior art, one line: Albuquerque–Majid 1999, the octonions as a twisted group algebra of
  `(ℤ/2)³`].
* `octMul` (basis order `1, √2, √3, √6, √−1, √−2, √−3, √−6`, normalized), `octMul_basis` (it is the table `F`),
  `octMul_norm` (composition: Degen's eight-square identity), `octMul_alternative` (left alternativity), `octMul_one`:
  the octonions. `octMul_grading`: each character of the octet acts by an automorphism (Galois acts on `ℚ(ζ₂₄)` by
  these characters).
-/

/-- The octet `{±1, ±2, ±3, ±6}` as `𝔽₂³`. -/
abbrev Octet := ZMod 2 × ZMod 2 × ZMod 2

/-- The exponent of the arithmetic sign rule. -/
def signExp (x y : Octet) : ZMod 2 :=
  x.1 * y.1 + x.2.1 * y.1 + x.2.1 * y.2.1 + x.1 * y.2.2 + x.2.1 * y.2.2 + x.2.2 * y.2.2 +
    x.2.1 * x.2.2 * y.1 + x.1 * x.2.2 * y.2.1 + x.1 * x.2.1 * y.2.2

/-- The arithmetic sign rule `F(x, y)`. -/
def octSign (x y : Octet) : ℤ := if signExp x y = 0 then 1 else -1

/-- The field's own sign: the real Hilbert symbol `(a, b)_∞`. -/
def fieldSign (x y : Octet) : ℤ := if x.1 * y.1 = 0 then 1 else -1

/-- `det(x, y, z)` over `𝔽₂`. -/
def det3 (x y z : Octet) : ZMod 2 :=
  x.1 * (y.2.1 * z.2.2 + y.2.2 * z.2.1) + x.2.1 * (y.1 * z.2.2 + y.2.2 * z.1) + x.2.2 * (y.1 * z.2.1 + y.2.1 * z.1)

theorem octSign_one : ∀ x : Octet, octSign 0 x = 1 ∧ octSign x 0 = 1 := by decide

theorem octSign_sq : ∀ x : Octet, x ≠ 0 → octSign x x = -1 := by decide

theorem octSign_anticomm : ∀ x y : Octet, x ≠ 0 → y ≠ 0 → x ≠ y → octSign x y = -octSign y x := by decide

theorem octSign_assoc : ∀ x y z : Octet,
    octSign x y * octSign (x + y) z = (if det3 x y z = 0 then 1 else -1) * (octSign y z * octSign x (y + z)) := by
  decide

/-- In the field, the energies `√2, √3, √6` square to `+1` (normalized) and the rotations to `−1`; in the octet algebra
every non-identity element squares to `−1`. -/
theorem field_sq_energy : ∀ x : Octet, x ≠ 0 → (fieldSign x x = 1 ↔ x.1 = 0) := by decide

/-- The Albuquerque–Majid octonion exponent. -/
def amExp (x y : Octet) : ZMod 2 :=
  x.1 * y.1 + x.1 * y.2.1 + x.1 * y.2.2 + x.2.1 * y.2.1 + x.2.1 * y.2.2 + x.2.2 * y.2.2 +
    y.1 * x.2.1 * x.2.2 + x.1 * y.2.1 * x.2.2 + x.1 * x.2.1 * y.2.2

theorem octSign_gauge : ∀ x y : Octet,
    signExp x y = amExp x y + (x.1 * x.2.1 + y.1 * y.2.1 + (x + y).1 * (x + y).2.1) := by decide

/-- The label of the `i`-th basis vector, order `1, √2, √3, √6, √−1, √−2, √−3, √−6`. -/
def octIdx : Fin 8 → Octet := ![(0, 0, 0), (0, 1, 0), (0, 0, 1), (0, 1, 1), (1, 0, 0), (1, 1, 0), (1, 0, 1), (1, 1, 1)]

/-- The octonion product in the normalized octet basis (from the sign rule). -/
def octMul {R : Type*} [CommRing R] (a b : Fin 8 → R) : Fin 8 → R :=
  ![a 0 * b 0 - a 1 * b 1 - a 2 * b 2 - a 3 * b 3 - a 4 * b 4 - a 5 * b 5 - a 6 * b 6 - a 7 * b 7,
    a 0 * b 1 + a 1 * b 0 - a 2 * b 3 + a 3 * b 2 - a 4 * b 5 + a 5 * b 4 + a 6 * b 7 - a 7 * b 6,
    a 0 * b 2 + a 1 * b 3 + a 2 * b 0 - a 3 * b 1 + a 4 * b 6 + a 5 * b 7 - a 6 * b 4 - a 7 * b 5,
    a 0 * b 3 - a 1 * b 2 + a 2 * b 1 + a 3 * b 0 + a 4 * b 7 - a 5 * b 6 + a 6 * b 5 - a 7 * b 4,
    a 0 * b 4 + a 1 * b 5 - a 2 * b 6 - a 3 * b 7 + a 4 * b 0 - a 5 * b 1 + a 6 * b 2 + a 7 * b 3,
    a 0 * b 5 - a 1 * b 4 - a 2 * b 7 + a 3 * b 6 + a 4 * b 1 + a 5 * b 0 - a 6 * b 3 + a 7 * b 2,
    a 0 * b 6 - a 1 * b 7 + a 2 * b 4 - a 3 * b 5 - a 4 * b 2 + a 5 * b 3 + a 6 * b 0 + a 7 * b 1,
    a 0 * b 7 + a 1 * b 6 + a 2 * b 5 + a 3 * b 4 - a 4 * b 3 - a 5 * b 2 - a 6 * b 1 + a 7 * b 0]

/-- `octMul` on basis vectors is the sign rule: `e_i e_j = F(x_i, x_j) e_{x_i + x_j}`. -/
theorem octMul_basis : ∀ i j k : Fin 8,
    octMul (Pi.single i (1 : ℤ)) (Pi.single j 1) k = if octIdx k = octIdx i + octIdx j then octSign (octIdx i) (octIdx j)
      else 0 := by
  decide

theorem octMul_one {R : Type*} [CommRing R] (b : Fin 8 → R) : octMul (Pi.single 0 1) b = b := by
  funext k; fin_cases k <;> simp [octMul]

/-- Composition: `N(ab) = N(a) N(b)` (Degen's eight-square identity). -/
theorem octMul_norm {R : Type*} [CommRing R] (a b : Fin 8 → R) :
    ∑ i, octMul a b i ^ 2 = (∑ i, a i ^ 2) * ∑ i, b i ^ 2 := by
  simp only [Fin.sum_univ_eight, octMul]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

/-- Left alternativity: `(a a) b = a (a b)`. -/
theorem octMul_alternative {R : Type*} [CommRing R] (a b : Fin 8 → R) :
    octMul (octMul a a) b = octMul a (octMul a b) := by
  funext k
  fin_cases k <;> simp only [octMul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> ring

/-- The characters of the octet: `charTab g i = (−1)^{x_g · x_i}` (`charTab_spec`). -/
def charTab : Fin 8 → Fin 8 → ℤ :=
  ![![1, 1, 1, 1, 1, 1, 1, 1], ![1, -1, 1, -1, 1, -1, 1, -1], ![1, 1, -1, -1, 1, 1, -1, -1],
    ![1, -1, -1, 1, 1, -1, -1, 1], ![1, 1, 1, 1, -1, -1, -1, -1], ![1, -1, 1, -1, -1, 1, -1, 1],
    ![1, 1, -1, -1, -1, -1, 1, 1], ![1, -1, -1, 1, -1, 1, 1, -1]]

theorem charTab_spec : ∀ g i : Fin 8, charTab g i =
    if (octIdx g).1 * (octIdx i).1 + (octIdx g).2.1 * (octIdx i).2.1 + (octIdx g).2.2 * (octIdx i).2.2 = 0 then 1
    else -1 := by decide

/-- The character `g` of the octet acting on coordinates. -/
def octAct {R : Type*} [CommRing R] (g : Fin 8) (a : Fin 8 → R) : Fin 8 → R := fun i => (charTab g i : R) * a i

theorem octMul_grading_0 {R : Type*} [CommRing R] (a b : Fin 8 → R) :
    octMul (octAct 0 a) (octAct 0 b) = octAct 0 (octMul a b) := by
  funext k
  fin_cases k <;> simp [octAct, octMul, charTab]

theorem octMul_grading_1 {R : Type*} [CommRing R] (a b : Fin 8 → R) :
    octMul (octAct 1 a) (octAct 1 b) = octAct 1 (octMul a b) := by
  funext k
  fin_cases k <;> simp [octAct, octMul, charTab] <;> ring

theorem octMul_grading_2 {R : Type*} [CommRing R] (a b : Fin 8 → R) :
    octMul (octAct 2 a) (octAct 2 b) = octAct 2 (octMul a b) := by
  funext k
  fin_cases k <;> simp [octAct, octMul, charTab] <;> ring

theorem octMul_grading_3 {R : Type*} [CommRing R] (a b : Fin 8 → R) :
    octMul (octAct 3 a) (octAct 3 b) = octAct 3 (octMul a b) := by
  funext k
  fin_cases k <;> simp [octAct, octMul, charTab] <;> ring

theorem octMul_grading_4 {R : Type*} [CommRing R] (a b : Fin 8 → R) :
    octMul (octAct 4 a) (octAct 4 b) = octAct 4 (octMul a b) := by
  funext k
  fin_cases k <;> simp [octAct, octMul, charTab] <;> ring

theorem octMul_grading_5 {R : Type*} [CommRing R] (a b : Fin 8 → R) :
    octMul (octAct 5 a) (octAct 5 b) = octAct 5 (octMul a b) := by
  funext k
  fin_cases k <;> simp [octAct, octMul, charTab] <;> ring

theorem octMul_grading_6 {R : Type*} [CommRing R] (a b : Fin 8 → R) :
    octMul (octAct 6 a) (octAct 6 b) = octAct 6 (octMul a b) := by
  funext k
  fin_cases k <;> simp [octAct, octMul, charTab] <;> ring

theorem octMul_grading_7 {R : Type*} [CommRing R] (a b : Fin 8 → R) :
    octMul (octAct 7 a) (octAct 7 b) = octAct 7 (octMul a b) := by
  funext k
  fin_cases k <;> simp [octAct, octMul, charTab] <;> ring

/-- Every character of the octet is an automorphism of the octonion product (the Galois group grades `𝕆`). -/
theorem octMul_grading {R : Type*} [CommRing R] (g : Fin 8) (a b : Fin 8 → R) :
    octMul (octAct g a) (octAct g b) = octAct g (octMul a b) := by
  fin_cases g
  exacts [octMul_grading_0 a b, octMul_grading_1 a b, octMul_grading_2 a b, octMul_grading_3 a b,
    octMul_grading_4 a b, octMul_grading_5 a b, octMul_grading_6 a b, octMul_grading_7 a b]

end Generations
