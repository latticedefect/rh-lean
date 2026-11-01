import Mathlib

/-!
# The octonions of the thesis, the 240 unit octavians, and the E₈ Coxeter element (connect_groups, 2026-11-01)
Tom: "we have all the cayley dixon algebra as well", "so not what was copied, what is in the thesis".

**Source.** The thesis's octonion Lean is the 7-dimensional cross product on `Im 𝕆` built from the seven oriented Fano
triples: `new-physics/thesis_final/16_riemann_hypothesis/external/sphere_eversion_s6_2026_09_12/SphereEversion/Global/
OctonionicCrossProduct.lean` (Lean 4.28; bilinear, alternating, orthogonal, Lagrange identity `‖x×y‖² = ‖x‖²‖y‖² − ⟪x,y⟫²`),
used for the S⁶ eversion (`16_riemann_hypothesis/S6_OCTONIONIC_EVERSION_LEAN_2026-09-13.md`); and the integer
dimension tables in `thesis_final/lean/Framework/Substrate/{FanoOctonion,G2AsOctonionAutomorphism,MagicSquareColumn}.lean`,
`Cascade/E8H4GoldenFold.lean` (identities among numerals: `168 = 8·3·7`, `[1,2,4,8]`, `[24,48,120]`, `7·H₄ mod 30`), which
build no algebra. The octavian *ring* appears only in Sage (`11_qm_brandt_arithmetic/sage/78*_octavian*.sage`), not in Lean.

**This file** makes the algebra: `Oct R` with the product `(a, x)(b, y) = (ab − x·y, a y + b x + x × y)` using exactly the
thesis's `cross` (coordinates `x₁..x₇` = its `0..6`), and proves
* `normSq_mul`: `N(xy) = N(x) N(y)` over any commutative ring (the 8-square identity, from the Lagrange identity);
* the Fano plane of `cross` (7 lines, every pair on one line) and `|Aut| = 168` of its automorphism group (kernel);
* `not_assoc`: not associative; a quaternion line `{x₁,x₂,x₃}` embeds Mathlib's `ℍ[R]` multiplicatively (`ofQuat_mul`);
* `Omega`: **240 unit octavians** (doubled coordinates; found by closing `±eᵢ` and `½(1+x₁+x₂+x₄)` under the product):
  all of norm 1 (closure under the product of all 57 600 pairs was verified in Python only: the kernel check exceeds the heartbeat
  limit; Lean proves instead that their `ℤ`-span `L` is a ring, `lattice_ring`), inner products `2⟨u,v⟩ ∈ ℤ` with distribution `1, 56, 126, 56, 1` for every `u`
  (the E₈ root system), three of the seven quaternion lines carry 24 of them (the Hurwitz units, `2T`), the others 8 (`Q₈`);
* simple roots `b₀..b₇ ∈ Ω` with Gram matrix exactly the E₈ Cartan matrix; every element of `Ω` has integral coordinates; and
  **the Coxeter element `coxE8` permutes `Ω` with every orbit of size exactly 30** (8 orbits).
Mathlib only; kernel certificates; no `sorry`. Intake (not built).
-/

open Matrix

namespace RH.Connect.Octavians

/-- Octonions in coordinates: `x0` real, `x1..x7` the imaginary units in the order of the thesis's `cross` (`0..6`). -/
@[ext] structure Oct (R : Type*) where
  x0 : R
  x1 : R
  x2 : R
  x3 : R
  x4 : R
  x5 : R
  x6 : R
  x7 : R
deriving DecidableEq

namespace Oct

section Ring
variable {R : Type*} [CommRing R]

/-- The product `(a, x)(b, y) = (ab − x·y, a y + b x + x × y)`, `×` the thesis's `OctonionicCrossProduct.cross`. -/
def mul (x y : Oct R) : Oct R :=
  ⟨x.x0 * y.x0 - x.x1 * y.x1 - x.x2 * y.x2 - x.x3 * y.x3 - x.x4 * y.x4 - x.x5 * y.x5 - x.x6 * y.x6 - x.x7 * y.x7,
    x.x0 * y.x1 + y.x0 * x.x1 + (x.x2 * y.x3 - x.x3 * y.x2 + x.x4 * y.x5 - x.x5 * y.x4 - x.x6 * y.x7 + x.x7 * y.x6),
    x.x0 * y.x2 + y.x0 * x.x2 + (- x.x1 * y.x3 + x.x3 * y.x1 + x.x4 * y.x6 - x.x6 * y.x4 + x.x5 * y.x7 - x.x7 * y.x5),
    x.x0 * y.x3 + y.x0 * x.x3 + (x.x1 * y.x2 - x.x2 * y.x1 + x.x4 * y.x7 - x.x7 * y.x4 - x.x5 * y.x6 + x.x6 * y.x5),
    x.x0 * y.x4 + y.x0 * x.x4 + (- x.x1 * y.x5 + x.x5 * y.x1 - x.x2 * y.x6 + x.x6 * y.x2 - x.x3 * y.x7 + x.x7 * y.x3),
    x.x0 * y.x5 + y.x0 * x.x5 + (x.x1 * y.x4 - x.x4 * y.x1 - x.x2 * y.x7 + x.x7 * y.x2 + x.x3 * y.x6 - x.x6 * y.x3),
    x.x0 * y.x6 + y.x0 * x.x6 + (x.x1 * y.x7 - x.x7 * y.x1 + x.x2 * y.x4 - x.x4 * y.x2 - x.x3 * y.x5 + x.x5 * y.x3),
    x.x0 * y.x7 + y.x0 * x.x7 + (- x.x1 * y.x6 + x.x6 * y.x1 + x.x2 * y.x5 - x.x5 * y.x2 + x.x3 * y.x4 - x.x4 * y.x3)⟩

def normSq (x : Oct R) : R := x.x0 ^ 2 + x.x1 ^ 2 + x.x2 ^ 2 + x.x3 ^ 2 + x.x4 ^ 2 + x.x5 ^ 2 + x.x6 ^ 2 + x.x7 ^ 2

/-- Euclidean dot product. -/
def dot (x y : Oct R) : R :=
  x.x0 * y.x0 + x.x1 * y.x1 + x.x2 * y.x2 + x.x3 * y.x3 + x.x4 * y.x4 + x.x5 * y.x5 + x.x6 * y.x6 + x.x7 * y.x7

def conj (x : Oct R) : Oct R := ⟨x.x0, -x.x1, -x.x2, -x.x3, -x.x4, -x.x5, -x.x6, -x.x7⟩

/-- **The eight-square identity**: the norm is multiplicative (the octonions are a composition algebra). -/
theorem normSq_mul (x y : Oct R) : normSq (mul x y) = normSq x * normSq y := by
  simp only [normSq, mul]; ring

theorem mul_conj_self (x : Oct R) : mul x (conj x) = ⟨normSq x, 0, 0, 0, 0, 0, 0, 0⟩ := by
  simp only [mul, conj, normSq]; ext <;> simp <;> ring

/-- Alternativity (the weak associativity of 𝕆): `x (x y) = (x x) y`. -/
theorem alternative_left (x y : Oct R) : mul x (mul x y) = mul (mul x x) y := by
  simp only [mul]; congr 1 <;> ring

end Ring

/-- Basis element `eₖ`. -/
def e (k : Fin 8) : Oct ℤ :=
  ⟨if k = 0 then 1 else 0, if k = 1 then 1 else 0, if k = 2 then 1 else 0, if k = 3 then 1 else 0,
   if k = 4 then 1 else 0, if k = 5 then 1 else 0, if k = 6 then 1 else 0, if k = 7 then 1 else 0⟩

/-- **Not associative**: `(e₁ e₃) e₄ ≠ e₁ (e₃ e₄)`. -/
theorem not_assoc : mul (mul (e 1) (e 3)) (e 4) ≠ mul (e 1) (mul (e 3) (e 4)) := by decide +kernel

end Oct

/-- Negation on `Oct ℤ`. -/
def Oct.neg (x : Oct ℤ) : Oct ℤ := ⟨-x.x0, -x.x1, -x.x2, -x.x3, -x.x4, -x.x5, -x.x6, -x.x7⟩

/-! ## The quaternion line `{x₁, x₂, x₃}` is Mathlib's `ℍ[R]` -/

open scoped Quaternion in
/-- Mathlib's quaternions as the subalgebra `⟨1, x₁, x₂, x₃⟩`. -/
def ofQuat {R : Type*} [CommRing R] (q : ℍ[R]) : Oct R := ⟨q.re, q.imI, q.imJ, q.imK, 0, 0, 0, 0⟩

open scoped Quaternion in
/-- The thesis's octonion product restricts to Hamilton's product on that line. -/
theorem ofQuat_mul {R : Type*} [CommRing R] (p q : ℍ[R]) : ofQuat (p * q) = Oct.mul (ofQuat p) (ofQuat q) := by
  simp only [ofQuat, Oct.mul]; ext <;> simp <;> ring

/-! ## The Fano plane of the cross product -/

/-- The seven lines (0-based thesis indices), read off the `cross` formulas: `eᵢ × eⱼ = ±eₖ`. -/
def fanoLines : List (List (Fin 7)) :=
  [[0, 1, 2], [0, 3, 4], [0, 5, 6], [1, 3, 5], [1, 4, 6], [2, 3, 6], [2, 4, 5]]

/-- The imaginary unit `eᵢ`, `i : Fin 7`. -/
def eI (k : Fin 7) : Oct ℤ := Oct.e k.succ

/-- Every pair of distinct points lies on exactly one line. -/
theorem fano_pairs : ∀ i j : Fin 7, i ≠ j → (fanoLines.filter (fun l => i ∈ l ∧ j ∈ l)).length = 1 := by
  decide +kernel

/-- The third point on the line through `i, j`. -/
def thirdPoint (i j : Fin 7) : Option (Fin 7) :=
  ((fanoLines.filter (fun l => i ∈ l ∧ j ∈ l)).head?).bind (fun l => l.find? (fun k => k ≠ i ∧ k ≠ j))

/-- **The product of two imaginary units is `±` the third point of their Fano line.** -/
theorem product_on_lines : ∀ i j : Fin 7, i ≠ j → ∀ k : Fin 7, thirdPoint i j = some k →
    (Oct.mul (eI i) (eI j) = eI k ∨ Oct.mul (eI i) (eI j) = (eI k).neg) := by
  decide +kernel

/-- `eᵢ² = −1`. -/
theorem eI_sq : ∀ i : Fin 7, Oct.mul (eI i) (eI i) = (Oct.e 0).neg := by decide +kernel

def lineSets : Finset (Finset (Fin 7)) :=
  {{0, 1, 2}, {0, 3, 4}, {0, 5, 6}, {1, 3, 5}, {1, 4, 6}, {2, 3, 6}, {2, 4, 5}}

/-- **`|Aut(Fano)| = 168 = |PSL₂(𝔽₇)| = |GL₃(𝔽₂)|`** — the automorphism group of this Fano plane, counted by kernel. -/
theorem fano_aut_card :
    (Finset.univ.filter (fun σ : Equiv.Perm (Fin 7) => ∀ l ∈ lineSets, l.map σ.toEmbedding ∈ lineSets)).card = 168 := by
  decide +kernel

/-! ## The 240 unit octavians -/

/-- Unit octavians in **doubled** coordinates (the vector `u` stands for `u/2`): the multiplicative closure of `±eₖ` and
`½(1 + x₁ + x₂ + x₄)`. -/
def Omega : List (Oct ℤ) := [
  ⟨-2, 0, 0, 0, 0, 0, 0, 0⟩, ⟨-1, -1, -1, 0, -1, 0, 0, 0⟩, ⟨-1, -1, -1, 0, 1, 0, 0, 0⟩, ⟨-1, -1, 0, -1, 0, -1, 0, 0⟩,
  ⟨-1, -1, 0, -1, 0, 1, 0, 0⟩, ⟨-1, -1, 0, 0, 0, 0, -1, -1⟩, ⟨-1, -1, 0, 0, 0, 0, -1, 1⟩, ⟨-1, -1, 0, 0, 0, 0, 1, -1⟩,
  ⟨-1, -1, 0, 0, 0, 0, 1, 1⟩, ⟨-1, -1, 0, 1, 0, -1, 0, 0⟩, ⟨-1, -1, 0, 1, 0, 1, 0, 0⟩, ⟨-1, -1, 1, 0, -1, 0, 0, 0⟩,
  ⟨-1, -1, 1, 0, 1, 0, 0, 0⟩, ⟨-1, 0, -1, -1, 0, 0, -1, 0⟩, ⟨-1, 0, -1, -1, 0, 0, 1, 0⟩, ⟨-1, 0, -1, 0, 0, -1, 0, -1⟩,
  ⟨-1, 0, -1, 0, 0, -1, 0, 1⟩, ⟨-1, 0, -1, 0, 0, 1, 0, -1⟩, ⟨-1, 0, -1, 0, 0, 1, 0, 1⟩, ⟨-1, 0, -1, 1, 0, 0, -1, 0⟩,
  ⟨-1, 0, -1, 1, 0, 0, 1, 0⟩, ⟨-1, 0, 0, -1, -1, 0, 0, -1⟩, ⟨-1, 0, 0, -1, -1, 0, 0, 1⟩, ⟨-1, 0, 0, -1, 1, 0, 0, -1⟩,
  ⟨-1, 0, 0, -1, 1, 0, 0, 1⟩, ⟨-1, 0, 0, 0, -1, -1, -1, 0⟩, ⟨-1, 0, 0, 0, -1, -1, 1, 0⟩, ⟨-1, 0, 0, 0, -1, 1, -1, 0⟩,
  ⟨-1, 0, 0, 0, -1, 1, 1, 0⟩, ⟨-1, 0, 0, 0, 1, -1, -1, 0⟩, ⟨-1, 0, 0, 0, 1, -1, 1, 0⟩, ⟨-1, 0, 0, 0, 1, 1, -1, 0⟩,
  ⟨-1, 0, 0, 0, 1, 1, 1, 0⟩, ⟨-1, 0, 0, 1, -1, 0, 0, -1⟩, ⟨-1, 0, 0, 1, -1, 0, 0, 1⟩, ⟨-1, 0, 0, 1, 1, 0, 0, -1⟩,
  ⟨-1, 0, 0, 1, 1, 0, 0, 1⟩, ⟨-1, 0, 1, -1, 0, 0, -1, 0⟩, ⟨-1, 0, 1, -1, 0, 0, 1, 0⟩, ⟨-1, 0, 1, 0, 0, -1, 0, -1⟩,
  ⟨-1, 0, 1, 0, 0, -1, 0, 1⟩, ⟨-1, 0, 1, 0, 0, 1, 0, -1⟩, ⟨-1, 0, 1, 0, 0, 1, 0, 1⟩, ⟨-1, 0, 1, 1, 0, 0, -1, 0⟩,
  ⟨-1, 0, 1, 1, 0, 0, 1, 0⟩, ⟨-1, 1, -1, 0, -1, 0, 0, 0⟩, ⟨-1, 1, -1, 0, 1, 0, 0, 0⟩, ⟨-1, 1, 0, -1, 0, -1, 0, 0⟩,
  ⟨-1, 1, 0, -1, 0, 1, 0, 0⟩, ⟨-1, 1, 0, 0, 0, 0, -1, -1⟩, ⟨-1, 1, 0, 0, 0, 0, -1, 1⟩, ⟨-1, 1, 0, 0, 0, 0, 1, -1⟩,
  ⟨-1, 1, 0, 0, 0, 0, 1, 1⟩, ⟨-1, 1, 0, 1, 0, -1, 0, 0⟩, ⟨-1, 1, 0, 1, 0, 1, 0, 0⟩, ⟨-1, 1, 1, 0, -1, 0, 0, 0⟩,
  ⟨-1, 1, 1, 0, 1, 0, 0, 0⟩, ⟨0, -2, 0, 0, 0, 0, 0, 0⟩, ⟨0, -1, -1, -1, 0, 0, 0, -1⟩, ⟨0, -1, -1, -1, 0, 0, 0, 1⟩,
  ⟨0, -1, -1, 0, 0, -1, -1, 0⟩, ⟨0, -1, -1, 0, 0, -1, 1, 0⟩, ⟨0, -1, -1, 0, 0, 1, -1, 0⟩, ⟨0, -1, -1, 0, 0, 1, 1, 0⟩,
  ⟨0, -1, -1, 1, 0, 0, 0, -1⟩, ⟨0, -1, -1, 1, 0, 0, 0, 1⟩, ⟨0, -1, 0, -1, -1, 0, -1, 0⟩, ⟨0, -1, 0, -1, -1, 0, 1, 0⟩,
  ⟨0, -1, 0, -1, 1, 0, -1, 0⟩, ⟨0, -1, 0, -1, 1, 0, 1, 0⟩, ⟨0, -1, 0, 0, -1, -1, 0, -1⟩, ⟨0, -1, 0, 0, -1, -1, 0, 1⟩,
  ⟨0, -1, 0, 0, -1, 1, 0, -1⟩, ⟨0, -1, 0, 0, -1, 1, 0, 1⟩, ⟨0, -1, 0, 0, 1, -1, 0, -1⟩, ⟨0, -1, 0, 0, 1, -1, 0, 1⟩,
  ⟨0, -1, 0, 0, 1, 1, 0, -1⟩, ⟨0, -1, 0, 0, 1, 1, 0, 1⟩, ⟨0, -1, 0, 1, -1, 0, -1, 0⟩, ⟨0, -1, 0, 1, -1, 0, 1, 0⟩,
  ⟨0, -1, 0, 1, 1, 0, -1, 0⟩, ⟨0, -1, 0, 1, 1, 0, 1, 0⟩, ⟨0, -1, 1, -1, 0, 0, 0, -1⟩, ⟨0, -1, 1, -1, 0, 0, 0, 1⟩,
  ⟨0, -1, 1, 0, 0, -1, -1, 0⟩, ⟨0, -1, 1, 0, 0, -1, 1, 0⟩, ⟨0, -1, 1, 0, 0, 1, -1, 0⟩, ⟨0, -1, 1, 0, 0, 1, 1, 0⟩,
  ⟨0, -1, 1, 1, 0, 0, 0, -1⟩, ⟨0, -1, 1, 1, 0, 0, 0, 1⟩, ⟨0, 0, -2, 0, 0, 0, 0, 0⟩, ⟨0, 0, -1, -1, -1, -1, 0, 0⟩,
  ⟨0, 0, -1, -1, -1, 1, 0, 0⟩, ⟨0, 0, -1, -1, 1, -1, 0, 0⟩, ⟨0, 0, -1, -1, 1, 1, 0, 0⟩, ⟨0, 0, -1, 0, -1, 0, -1, -1⟩,
  ⟨0, 0, -1, 0, -1, 0, -1, 1⟩, ⟨0, 0, -1, 0, -1, 0, 1, -1⟩, ⟨0, 0, -1, 0, -1, 0, 1, 1⟩, ⟨0, 0, -1, 0, 1, 0, -1, -1⟩,
  ⟨0, 0, -1, 0, 1, 0, -1, 1⟩, ⟨0, 0, -1, 0, 1, 0, 1, -1⟩, ⟨0, 0, -1, 0, 1, 0, 1, 1⟩, ⟨0, 0, -1, 1, -1, -1, 0, 0⟩,
  ⟨0, 0, -1, 1, -1, 1, 0, 0⟩, ⟨0, 0, -1, 1, 1, -1, 0, 0⟩, ⟨0, 0, -1, 1, 1, 1, 0, 0⟩, ⟨0, 0, 0, -2, 0, 0, 0, 0⟩,
  ⟨0, 0, 0, -1, 0, -1, -1, -1⟩, ⟨0, 0, 0, -1, 0, -1, -1, 1⟩, ⟨0, 0, 0, -1, 0, -1, 1, -1⟩, ⟨0, 0, 0, -1, 0, -1, 1, 1⟩,
  ⟨0, 0, 0, -1, 0, 1, -1, -1⟩, ⟨0, 0, 0, -1, 0, 1, -1, 1⟩, ⟨0, 0, 0, -1, 0, 1, 1, -1⟩, ⟨0, 0, 0, -1, 0, 1, 1, 1⟩,
  ⟨0, 0, 0, 0, -2, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, -2, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, -2, 0⟩, ⟨0, 0, 0, 0, 0, 0, 0, -2⟩,
  ⟨0, 0, 0, 0, 0, 0, 0, 2⟩, ⟨0, 0, 0, 0, 0, 0, 2, 0⟩, ⟨0, 0, 0, 0, 0, 2, 0, 0⟩, ⟨0, 0, 0, 0, 2, 0, 0, 0⟩,
  ⟨0, 0, 0, 1, 0, -1, -1, -1⟩, ⟨0, 0, 0, 1, 0, -1, -1, 1⟩, ⟨0, 0, 0, 1, 0, -1, 1, -1⟩, ⟨0, 0, 0, 1, 0, -1, 1, 1⟩,
  ⟨0, 0, 0, 1, 0, 1, -1, -1⟩, ⟨0, 0, 0, 1, 0, 1, -1, 1⟩, ⟨0, 0, 0, 1, 0, 1, 1, -1⟩, ⟨0, 0, 0, 1, 0, 1, 1, 1⟩,
  ⟨0, 0, 0, 2, 0, 0, 0, 0⟩, ⟨0, 0, 1, -1, -1, -1, 0, 0⟩, ⟨0, 0, 1, -1, -1, 1, 0, 0⟩, ⟨0, 0, 1, -1, 1, -1, 0, 0⟩,
  ⟨0, 0, 1, -1, 1, 1, 0, 0⟩, ⟨0, 0, 1, 0, -1, 0, -1, -1⟩, ⟨0, 0, 1, 0, -1, 0, -1, 1⟩, ⟨0, 0, 1, 0, -1, 0, 1, -1⟩,
  ⟨0, 0, 1, 0, -1, 0, 1, 1⟩, ⟨0, 0, 1, 0, 1, 0, -1, -1⟩, ⟨0, 0, 1, 0, 1, 0, -1, 1⟩, ⟨0, 0, 1, 0, 1, 0, 1, -1⟩,
  ⟨0, 0, 1, 0, 1, 0, 1, 1⟩, ⟨0, 0, 1, 1, -1, -1, 0, 0⟩, ⟨0, 0, 1, 1, -1, 1, 0, 0⟩, ⟨0, 0, 1, 1, 1, -1, 0, 0⟩,
  ⟨0, 0, 1, 1, 1, 1, 0, 0⟩, ⟨0, 0, 2, 0, 0, 0, 0, 0⟩, ⟨0, 1, -1, -1, 0, 0, 0, -1⟩, ⟨0, 1, -1, -1, 0, 0, 0, 1⟩,
  ⟨0, 1, -1, 0, 0, -1, -1, 0⟩, ⟨0, 1, -1, 0, 0, -1, 1, 0⟩, ⟨0, 1, -1, 0, 0, 1, -1, 0⟩, ⟨0, 1, -1, 0, 0, 1, 1, 0⟩,
  ⟨0, 1, -1, 1, 0, 0, 0, -1⟩, ⟨0, 1, -1, 1, 0, 0, 0, 1⟩, ⟨0, 1, 0, -1, -1, 0, -1, 0⟩, ⟨0, 1, 0, -1, -1, 0, 1, 0⟩,
  ⟨0, 1, 0, -1, 1, 0, -1, 0⟩, ⟨0, 1, 0, -1, 1, 0, 1, 0⟩, ⟨0, 1, 0, 0, -1, -1, 0, -1⟩, ⟨0, 1, 0, 0, -1, -1, 0, 1⟩,
  ⟨0, 1, 0, 0, -1, 1, 0, -1⟩, ⟨0, 1, 0, 0, -1, 1, 0, 1⟩, ⟨0, 1, 0, 0, 1, -1, 0, -1⟩, ⟨0, 1, 0, 0, 1, -1, 0, 1⟩,
  ⟨0, 1, 0, 0, 1, 1, 0, -1⟩, ⟨0, 1, 0, 0, 1, 1, 0, 1⟩, ⟨0, 1, 0, 1, -1, 0, -1, 0⟩, ⟨0, 1, 0, 1, -1, 0, 1, 0⟩,
  ⟨0, 1, 0, 1, 1, 0, -1, 0⟩, ⟨0, 1, 0, 1, 1, 0, 1, 0⟩, ⟨0, 1, 1, -1, 0, 0, 0, -1⟩, ⟨0, 1, 1, -1, 0, 0, 0, 1⟩,
  ⟨0, 1, 1, 0, 0, -1, -1, 0⟩, ⟨0, 1, 1, 0, 0, -1, 1, 0⟩, ⟨0, 1, 1, 0, 0, 1, -1, 0⟩, ⟨0, 1, 1, 0, 0, 1, 1, 0⟩,
  ⟨0, 1, 1, 1, 0, 0, 0, -1⟩, ⟨0, 1, 1, 1, 0, 0, 0, 1⟩, ⟨0, 2, 0, 0, 0, 0, 0, 0⟩, ⟨1, -1, -1, 0, -1, 0, 0, 0⟩,
  ⟨1, -1, -1, 0, 1, 0, 0, 0⟩, ⟨1, -1, 0, -1, 0, -1, 0, 0⟩, ⟨1, -1, 0, -1, 0, 1, 0, 0⟩, ⟨1, -1, 0, 0, 0, 0, -1, -1⟩,
  ⟨1, -1, 0, 0, 0, 0, -1, 1⟩, ⟨1, -1, 0, 0, 0, 0, 1, -1⟩, ⟨1, -1, 0, 0, 0, 0, 1, 1⟩, ⟨1, -1, 0, 1, 0, -1, 0, 0⟩,
  ⟨1, -1, 0, 1, 0, 1, 0, 0⟩, ⟨1, -1, 1, 0, -1, 0, 0, 0⟩, ⟨1, -1, 1, 0, 1, 0, 0, 0⟩, ⟨1, 0, -1, -1, 0, 0, -1, 0⟩,
  ⟨1, 0, -1, -1, 0, 0, 1, 0⟩, ⟨1, 0, -1, 0, 0, -1, 0, -1⟩, ⟨1, 0, -1, 0, 0, -1, 0, 1⟩, ⟨1, 0, -1, 0, 0, 1, 0, -1⟩,
  ⟨1, 0, -1, 0, 0, 1, 0, 1⟩, ⟨1, 0, -1, 1, 0, 0, -1, 0⟩, ⟨1, 0, -1, 1, 0, 0, 1, 0⟩, ⟨1, 0, 0, -1, -1, 0, 0, -1⟩,
  ⟨1, 0, 0, -1, -1, 0, 0, 1⟩, ⟨1, 0, 0, -1, 1, 0, 0, -1⟩, ⟨1, 0, 0, -1, 1, 0, 0, 1⟩, ⟨1, 0, 0, 0, -1, -1, -1, 0⟩,
  ⟨1, 0, 0, 0, -1, -1, 1, 0⟩, ⟨1, 0, 0, 0, -1, 1, -1, 0⟩, ⟨1, 0, 0, 0, -1, 1, 1, 0⟩, ⟨1, 0, 0, 0, 1, -1, -1, 0⟩,
  ⟨1, 0, 0, 0, 1, -1, 1, 0⟩, ⟨1, 0, 0, 0, 1, 1, -1, 0⟩, ⟨1, 0, 0, 0, 1, 1, 1, 0⟩, ⟨1, 0, 0, 1, -1, 0, 0, -1⟩,
  ⟨1, 0, 0, 1, -1, 0, 0, 1⟩, ⟨1, 0, 0, 1, 1, 0, 0, -1⟩, ⟨1, 0, 0, 1, 1, 0, 0, 1⟩, ⟨1, 0, 1, -1, 0, 0, -1, 0⟩,
  ⟨1, 0, 1, -1, 0, 0, 1, 0⟩, ⟨1, 0, 1, 0, 0, -1, 0, -1⟩, ⟨1, 0, 1, 0, 0, -1, 0, 1⟩, ⟨1, 0, 1, 0, 0, 1, 0, -1⟩,
  ⟨1, 0, 1, 0, 0, 1, 0, 1⟩, ⟨1, 0, 1, 1, 0, 0, -1, 0⟩, ⟨1, 0, 1, 1, 0, 0, 1, 0⟩, ⟨1, 1, -1, 0, -1, 0, 0, 0⟩,
  ⟨1, 1, -1, 0, 1, 0, 0, 0⟩, ⟨1, 1, 0, -1, 0, -1, 0, 0⟩, ⟨1, 1, 0, -1, 0, 1, 0, 0⟩, ⟨1, 1, 0, 0, 0, 0, -1, -1⟩,
  ⟨1, 1, 0, 0, 0, 0, -1, 1⟩, ⟨1, 1, 0, 0, 0, 0, 1, -1⟩, ⟨1, 1, 0, 0, 0, 0, 1, 1⟩, ⟨1, 1, 0, 1, 0, -1, 0, 0⟩,
  ⟨1, 1, 0, 1, 0, 1, 0, 0⟩, ⟨1, 1, 1, 0, -1, 0, 0, 0⟩, ⟨1, 1, 1, 0, 1, 0, 0, 0⟩, ⟨2, 0, 0, 0, 0, 0, 0, 0⟩]

theorem Omega_length : Omega.length = 240 := by decide +kernel
theorem Omega_nodup : Omega.Nodup := by decide +kernel

/-- Every element has doubled norm `4` (norm 1). -/
theorem Omega_norm : ∀ u ∈ Omega, Oct.normSq u = 4 := by decide +kernel

/-- Product of doubled vectors, halved: `(u/2)(v/2) = (uv/4) = ((uv/2)/2)`. -/
def halfMul (u v : Oct ℤ) : Option (Oct ℤ) :=
  let p := Oct.mul u v
  if p.x0 % 2 = 0 ∧ p.x1 % 2 = 0 ∧ p.x2 % 2 = 0 ∧ p.x3 % 2 = 0 ∧ p.x4 % 2 = 0 ∧ p.x5 % 2 = 0 ∧ p.x6 % 2 = 0 ∧
    p.x7 % 2 = 0 then
    some ⟨p.x0 / 2, p.x1 / 2, p.x2 / 2, p.x3 / 2, p.x4 / 2, p.x5 / 2, p.x6 / 2, p.x7 / 2⟩
  else none

/-- All pairings are even: `2⟨u,v⟩ ∈ ℤ` (an integral lattice). -/
theorem Omega_integral : ∀ u ∈ Omega, ∀ v ∈ Omega, Oct.dot u v % 2 = 0 := by decide +kernel

/-- Doubled pairings of `u` against all of `Ω`, halved. -/
def pairings (u : Oct ℤ) : List ℤ := Omega.map (fun v => Oct.dot u v / 2)

/-- **The E₈ root system**: for every `u`, the pairings `⟨u, v⟩` (in the E₈ normalisation `2⟨,⟩`) take the values
`2, 1, 0, −1, −2` exactly `1, 56, 126, 56, 1` times. -/
theorem Omega_e8_distribution : ∀ u ∈ Omega,
    [(pairings u).count 2, (pairings u).count 1, (pairings u).count 0, (pairings u).count (-1), (pairings u).count (-2)] =
      [1, 56, 126, 56, 1] := by
  decide +kernel

/-- Support on the real axis plus a Fano line (`l` 0-based thesis indices ↦ coordinates `x₍ᵢ₊₁₎`). -/
def OnLine (l : List (Fin 7)) (u : Oct ℤ) : Bool :=
  (u.x1 = 0 || (0 : Fin 7) ∈ l) && (u.x2 = 0 || (1 : Fin 7) ∈ l) && (u.x3 = 0 || (2 : Fin 7) ∈ l) &&
  (u.x4 = 0 || (3 : Fin 7) ∈ l) && (u.x5 = 0 || (4 : Fin 7) ∈ l) && (u.x6 = 0 || (5 : Fin 7) ∈ l) &&
  (u.x7 = 0 || (6 : Fin 7) ∈ l)

/-- **Three of the seven quaternion lines carry 24 unit octavians (the Hurwitz units, `2T`), the other four carry 8 (`Q₈`).**
`24 = |2T|` is the automorphism group of the supersingular curve over `𝔽₂` and the Eichler mass `1/24 = (2 − 1)/24`. -/
theorem Omega_quaternion_lines : fanoLines.map (fun l => (Omega.filter (OnLine l)).length) = [8, 8, 24, 8, 24, 24, 8] := by
  decide +kernel

/-! ## The Coxeter element acts on the 240 units -/

def cartanE8 : Matrix (Fin 8) (Fin 8) ℤ := !![2, 0, -1, 0, 0, 0, 0, 0; 0, 2, 0, -1, 0, 0, 0, 0; -1, 0, 2, -1, 0, 0, 0, 0;
  0, -1, -1, 2, -1, 0, 0, 0; 0, 0, 0, -1, 2, -1, 0, 0; 0, 0, 0, 0, -1, 2, -1, 0; 0, 0, 0, 0, 0, -1, 2, -1;
  0, 0, 0, 0, 0, 0, -1, 2]

def cartanE8Inv : Matrix (Fin 8) (Fin 8) ℤ := !![4, 5, 7, 10, 8, 6, 4, 2; 5, 8, 10, 15, 12, 9, 6, 3; 7, 10, 14, 20, 16, 12, 8, 4;
  10, 15, 20, 30, 24, 18, 12, 6; 8, 12, 16, 24, 20, 15, 10, 5; 6, 9, 12, 18, 15, 12, 8, 4; 4, 6, 8, 12, 10, 8, 6, 3;
  2, 3, 4, 6, 5, 4, 3, 2]

/-- The E₈ Coxeter element in the simple-root basis (verbatim from `GoldenFive`). -/
def coxE8 : Matrix (Fin 8) (Fin 8) ℤ := !![0, 1, 0, 0, 0, 0, 0, -1; 0, 0, 1, 0, 0, 0, 0, -1; 1, 1, 0, 0, 0, 0, 0, -1;
  0, 1, 1, 0, 0, 0, 0, -1; 0, 0, 0, 1, 0, 0, 0, -1; 0, 0, 0, 0, 1, 0, 0, -1; 0, 0, 0, 0, 0, 1, 0, -1;
  0, 0, 0, 0, 0, 0, 1, -1]

def Oct.toVec (x : Oct ℤ) : Fin 8 → ℤ := ![x.x0, x.x1, x.x2, x.x3, x.x4, x.x5, x.x6, x.x7]
def Oct.ofVec (v : Fin 8 → ℤ) : Oct ℤ := ⟨v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7⟩

/-- Simple roots: eight unit octavians (doubled) with Gram matrix `2 · cartanE8`. -/
def simpleRoots : Fin 8 → Oct ℤ := ![
  ⟨-2, 0, 0, 0, 0, 0, 0, 0⟩,
  ⟨0, -2, 0, 0, 0, 0, 0, 0⟩,
  ⟨1, 0, -1, -1, 0, 0, -1, 0⟩,
  ⟨0, 1, 0, 1, -1, 0, 1, 0⟩,
  ⟨0, 0, 0, 0, 2, 0, 0, 0⟩,
  ⟨0, 0, 1, -1, -1, -1, 0, 0⟩,
  ⟨0, 0, 0, 0, 0, 2, 0, 0⟩,
  ⟨0, 0, 0, 1, 0, -1, -1, -1⟩]

theorem simple_mem : ∀ i, simpleRoots i ∈ Omega := by decide +kernel
theorem simple_gram : ∀ i j, Oct.dot (simpleRoots i) (simpleRoots j) = 2 * cartanE8 i j := by decide +kernel

/-- Coordinates of `u` in the simple-root basis: `A⁻¹ (⟨bᵢ, u⟩)ᵢ`. -/
def coords (u : Oct ℤ) : Fin 8 → ℤ := cartanE8Inv *ᵥ (fun i => Oct.dot (simpleRoots i) u / 2)

def fromCoords (c : Fin 8 → ℤ) : Oct ℤ := Oct.ofVec (fun j => ∑ i, c i * (simpleRoots i).toVec j)

/-- **Every unit octavian is an integral combination of the simple roots** (the E₈ lattice). -/
theorem coords_roundtrip : ∀ u ∈ Omega, fromCoords (coords u) = u := by decide +kernel

/-- The Coxeter element acting on `Ω`. -/
def coxAct (u : Oct ℤ) : Oct ℤ := fromCoords (coxE8 *ᵥ coords u)

/-- **The E₈ Coxeter element permutes the 240 unit octavians.** -/
theorem coxAct_mem : ∀ u ∈ Omega, coxAct u ∈ Omega := by decide +kernel

/-- **Every orbit has size exactly 30 = h** (so there are `240/30 = 8 = rank` orbits). Checked on coordinate vectors with the
matrix powers `C⁶, C¹⁰, C¹⁵, C³⁰`. -/
theorem coxAct_orbits : ∀ u ∈ Omega,
    (coxE8 ^ 30) *ᵥ coords u = coords u ∧ (coxE8 ^ 6) *ᵥ coords u ≠ coords u ∧ (coxE8 ^ 10) *ᵥ coords u ≠ coords u ∧
      (coxE8 ^ 15) *ᵥ coords u ≠ coords u := by
  decide +kernel

/-- **`L = ℤ`-span of the simple roots is a ring** (the octavian order): every product of two simple roots, halved, is again an
integral combination of the simple roots. By bilinearity `L · L ⊆ L`. -/
theorem lattice_ring : ∀ i j, ∃ w, halfMul (simpleRoots i) (simpleRoots j) = some w ∧ fromCoords (coords w) = w := by
  have h : ∀ i j : Fin 8, (match halfMul (simpleRoots i) (simpleRoots j) with
      | some w => decide (fromCoords (coords w) = w) | none => false) = true := by decide +kernel
  intro i j
  have h2 := h i j
  cases hm : halfMul (simpleRoots i) (simpleRoots j) with
  | none => rw [hm] at h2; simp at h2
  | some w => rw [hm] at h2; exact ⟨w, rfl, by simpa using h2⟩

end RH.Connect.Octavians
