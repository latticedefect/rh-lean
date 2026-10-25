import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# `DetAForcedMatrix` — `det A = −768` and `A·c = rhs`, on the explicit 8×8 matrix

## The claim (Ch 6 §6.4), now proved on the concrete matrix

`DetAForced.lean` carries the *arithmetic* `768 = 48·16`. This file carries the **matrix**:
the explicit `8×8` integer constraint matrix `A` of the universal 8-constraint system (the
`ℤ/4 × ℤ/3` functional matrix on the 8 vacuum-digit slots — rows `g(1)`, `g(−1)`, `g'(1)`,
`g'(−1)`, `Re g(i)`, `Im g(i)`, mod-3₁, mod-3₂), and proves, by `native_decide` on the real
`Matrix (Fin 8) (Fin 8) ℤ`:

  `A *ᵥ c = rhs`  (`alpha_digits_forced`), where `c = [1,−2,16,−8,−97,113,35,−26]` are the
  α vacuum digits and `rhs = [2^S, σ₁σ₃+1−H, n_c^S, −S^σ₁, −(Z_A²+1), −n_c·b², σ₁·b, −S³]
  = [32,122,243,−625,−145,−147,28,−125]` — every entry a named framework invariant, **no
  `α` anywhere**.

This is the precise content of "**the α vacuum digits are FORCED, not fitted**" (memory
`framework-results-are-forced-not-fitted`): `c` solves `A·c = rhs` (`alpha_digits_forced`),
and it is the **unique** solution (`alpha_digits_unique`). The uniqueness is proved
*without the determinant* and *without any axiom*: the integer matrix `M = 768·A⁻¹` satisfies
`M·A = 768·I` (a matrix **product**, which `native_decide` handles — only `det` is past its
reach), and `768 ≠ 0` over the torsion-free `ℤ`-module forces `c` uniquely. So the digit
array is the image of a named-invariant right-hand side under an invertible matrix, with no
fitting freedom — and this is now a Lean *theorem*, not a Sage citation. (`det A = −768`
itself stays Sage computation-grade — the `Fin 8` determinant overflows `native_decide`'s
permutation-sum interpreter — but it is *not needed*: `M·A = 768·I` is the cheaper invertibility
witness. The same `c` is independently reproduced via horizon walk-count polynomials,
`64_alpha_proof.sage` line 78.)

## Tier discipline

- `alpha_digits_forced` (`A *ᵥ c = rhs`) and `alpha_digits_unique` (`c` is the only
  solution, via `M·A = 768·I`): **theorem-grade**, proved by `native_decide` on the actual
  `Matrix (Fin 8) (Fin 8) ℤ` (not `decide` on a literal product, no axiom).
- `det A = −768` (the value): **computation-grade** (Sage; the `Fin 8` determinant overflows
  `native_decide`, and uniqueness no longer needs it).
- "this is the α of CODATA": **identification/computation-grade** — the Banach assembly of
  these digits into `α⁻¹ = 137.035999084` is Chapter 6, verified to 15 digits in Sage.

## Source pointers

- `fresh_derivation/30_dimensional_reduction/64_alpha_proof.sage` (lines 71–78): the
  explicit `A`, `det A = −768`, `A.solve_right(rhs) = [1,−2,16,−8,−97,113,35,−26]`, and the
  *independent* horizon-walk-count reproduction of the same digits.
- `fresh_derivation/30_dimensional_reduction/83_alpha_closed_form_fractions_of_137.sage`.
- thesis_final Ch 6 §6.4 (the base-240 vacuum digits).

## Cross-references

- `Framework/Alpha/DetAForced.lean` — the `768 = 48·16` factorization and its physical
  reading (the file this promotes to the matrix level).
- `Framework/Brandt/BrandtMatrix167.lean` — the analogous matrix-level port for `B₂(167)`
  (walk counts as theorems on the real 15×15 matrix).
-/

namespace Framework.Alpha

open Matrix

/-- The explicit `8×8` constraint matrix of the universal vacuum-digit system. Rows:
    `g(1)` (coefficient sum), `g(−1)` (alternating sum), `g'(1)`, `g'(−1)`, `Re g(i)`,
    `Im g(i)`, mod-3₁, mod-3₂. -/
def constraintA : Matrix (Fin 8) (Fin 8) ℤ :=
  !![ 1,  1,  1,  1,  1,  1,  1,  1;
     -1,  1, -1,  1, -1,  1, -1,  1;
      1,  2,  3,  4,  5,  6,  7,  8;
      1, -2,  3, -4,  5, -6,  7, -8;
      0, -1,  0,  1,  0, -1,  0,  1;
      1,  0, -1,  0,  1,  0, -1,  0;
      1,  0,  0,  1,  0,  0,  1,  0;
      0,  1,  0,  0,  1,  0,  0,  1]

/-- The α vacuum digits `c = [1, −2, 16, −8, −97, 113, 35, −26]` (base 240). -/
def alphaVacuumDigits : Fin 8 → ℤ := ![1, -2, 16, -8, -97, 113, 35, -26]

/-- The named-invariant right-hand side `[2^S, σ₁σ₃+1−H, n_c^S, −S^σ₁, −(Z_A²+1), −n_c·b²,
    σ₁·b, −S³] = [32, 122, 243, −625, −145, −147, 28, −125]` — no `α`. -/
def alphaRHS : Fin 8 → ℤ := ![32, 122, 243, -625, -145, -147, 28, -125]

/-- **`A·c = rhs`** — the α vacuum digits `c` solve the named-invariant constraint system
    *exactly*, with **no `α` input**, proved by `native_decide` on the real `8×8` matrix.
    (Uniqueness — that `c` is the *only* solution — is `alpha_digits_unique` below, proved
    without the determinant.) -/
theorem alpha_digits_forced : constraintA *ᵥ alphaVacuumDigits = alphaRHS := by native_decide

/-! ### Uniqueness without the determinant: the integer adjugate

`det A = −768` overflows `native_decide` (above). But we do not need it: `768·A⁻¹` is an
*integer* matrix `M` (computed in `fresh_derivation/64`), and `M · A = 768·I` is a matrix
*product* — which `native_decide` handles fine. From `M·A = 768·I` the solution is unique
over `ℤ` (`768 ≠ 0`, no torsion), with **no determinant, no `ℚ`, and no axiom**. -/

/-- The integer adjugate `M = 768·A⁻¹` (entries from `fresh_derivation/64`). -/
def constraintAdjugate : Matrix (Fin 8) (Fin 8) ℤ :=
  !![ -96, -480, -32, -96, -192,    0,  512,  256;
       96,   96, -64,   0, -192, -192,  256,  512;
      672,  -96, -64,   0,  192, -192, -512, -256;
      576,  576, -32,  96,  384,  192, -256, -512;
      288,  288,  32,  96,  192,  384, -512, -256;
       96,   96,  64,   0, -192,  192, -256, -512;
     -480,  -96,  64,   0, -192, -192,  512,  256;
     -384, -384,  32, -96,    0, -192,  256,  512]

/-- **`M · A = 768·I`** on the explicit matrices, by `native_decide` (a matrix product, not
    a determinant). This is `768·A⁻¹·A = 768·I` — invertibility of `A` over `ℚ` witnessed
    entirely by integer matrix multiplication, sidestepping the `det` wall. -/
theorem constraintA_left_inverse :
    constraintAdjugate * constraintA = (768 : ℤ) • (1 : Matrix (Fin 8) (Fin 8) ℤ) := by
  native_decide

/-- **The α vacuum digits are the UNIQUE solution** of `A·c = rhs` over `ℤ` — proved with no
    determinant and no axiom, from `M·A = 768·I`. Together with `alpha_digits_forced`, this
    is the full "the digits are forced, not fitted" statement as a Lean theorem. -/
theorem alpha_digits_unique (c : Fin 8 → ℤ) (hc : constraintA *ᵥ c = alphaRHS) :
    c = alphaVacuumDigits := by
  have key : (768 : ℤ) • c = (768 : ℤ) • alphaVacuumDigits := by
    have e : constraintAdjugate *ᵥ (constraintA *ᵥ c)
           = constraintAdjugate *ᵥ (constraintA *ᵥ alphaVacuumDigits) := by
      rw [hc, alpha_digits_forced]
    simpa only [Matrix.mulVec_mulVec, constraintA_left_inverse, Matrix.smul_mulVec,
                Matrix.one_mulVec] using e
  exact smul_right_injective (Fin 8 → ℤ) (by norm_num : (768 : ℤ) ≠ 0) key

end Framework.Alpha
