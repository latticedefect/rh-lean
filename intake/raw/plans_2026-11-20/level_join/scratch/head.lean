import Definitions.Def_RH_Tower_FillM8
import Definitions.Def_U63_DedekindGaussian
import Definitions.Def_RH_Thesis_WeilForm
import Vendor.Whole.Nov20.GzDoor
import Mathlib

/-!
# The Hecke-2 trace of the Brandt levels as a count of quadratic characters

At each certified prime level `q` (the frozen certificates `c11 … c293`), twice the trace of the Brandt matrix of `T₂` is
`(1 − χ₋₈(q)) + 2(1 − χ₋₇(q)) + (1 − χ₋₄(q))` (Eichler's trace formula at `m = 2`: the orders `ℤ[√−2]`,
`ℤ[(1+√−7)/2]` twice, `ℤ[i]`); twelve times the trace of its square is Eichler's count at `m = 4` plus `24 n`; and the
trace of the pencil `8 − T₂²` on the cusp space is a nonnegative count of characters. Summed over the primes up to `x`
with any weight, the trace is half the `χ₋₈` tails plus the `χ₋₇` tails plus half the `χ₋₄` tails. With the Riesz weight,
the levels' dimension minus mass summed over the primes, with the two twisted prime sums and the prime powers, is the
Guinand–Weil sum `Gz`, so a one-sided bound on it is a door to RH.
-/

namespace RH.LevelJoin.HeckeTwo

open RH.FillM8

/-! ## §1 Characters on residues -/

/-- `χ₋₄` on residues, integer-valued. On the proof path it is the `ℤ[i]` term of the level traces. -/
def chi4Z (n : ℕ) : ℤ := if n % 2 = 0 then 0 else if n % 4 = 1 then 1 else -1

/-- `χ₋₃` on residues, integer-valued. On the proof path it is the `ℤ[ω]` term of the trace of `T₂²`. -/
def chi3Z (n : ℕ) : ℤ := if n % 3 = 0 then 0 else if n % 3 = 1 then 1 else -1

/-- `χ₋₈` on residues, integer-valued. On the proof path it is the `ℤ[√−2]` term of the level traces. -/
def chi8mZ (n : ℕ) : ℤ := if n % 2 = 0 then 0 else if n % 8 = 1 ∨ n % 8 = 3 then 1 else -1

/-- `χ₋₇` on residues, integer-valued. On the proof path it is the `ℤ[(1+√−7)/2]` term of the level traces. -/
def chi7mZ (n : ℕ) : ℤ := if n % 7 = 0 then 0 else if n % 7 = 1 ∨ n % 7 = 2 ∨ n % 7 = 4 then 1 else -1

/-- `χ₋₁₅` on residues, integer-valued. On the proof path it is the `ℤ[(1+√−15)/2]` term of the trace of `T₂²`. -/
def chi15mZ (n : ℕ) : ℤ :=
  if n % 3 = 0 ∨ n % 5 = 0 then 0
  else if n % 15 = 1 ∨ n % 15 = 2 ∨ n % 15 = 4 ∨ n % 15 = 8 then 1 else -1

/-- The project's real `χ₋₄` is the cast of `chi4Z`. On the proof path it lets the level traces be read in the
Gaussian comb's character. -/
theorem chi4_eq_chi4Z (n : ℕ) : RH.Plans.DedekindGaussian.chi4 n = (chi4Z n : ℝ) := by
  unfold RH.Plans.DedekindGaussian.chi4 chi4Z
  rw [ZMod.χ₄_nat_eq_if_mod_four]

/-! ## §2 The weights -/

/-- Twice the trace of `T₂` at level `q` by Eichler's formula at `m = 2`. On the proof path it is the level weight that
the certificates confirm and the prime sums carry. -/
def traceTwoZ (q : ℕ) : ℤ := (1 - chi8mZ q) + 2 * (1 - chi7mZ q) + (1 - chi4Z q)

/-- Twelve times the trace of `T₂²` at level `q` with `n` classes (Eichler at `m = 4`, with `T₂² = T₄ + 2`). On the
proof path it is the second moment of the level's Hecke-2 eigenvalues. -/
def traceSqZ (q n : ℕ) : ℤ :=
  ((q : ℤ) - 1) + 9 * (1 - chi4Z q) + 24 * (1 - chi15mZ q) + 16 * (1 - chi3Z q) + 12 * (1 - chi7mZ q) + 24 * n

/-- Twelve times the trace of the pencil `8 − T₂²` on the cusp space at level `q`, as a count of characters. On the
proof path it is the quantity that the bound of Ramanujan at `2` makes nonnegative. -/
def pencilRHSZ (q : ℕ) : ℤ :=
  5 * ((q : ℤ) - 1) + 12 + 9 * (1 - chi4Z q) + 8 * (1 - chi3Z q) - 24 * (1 - chi15mZ q) - 12 * (1 - chi7mZ q)

/-- The trace of a certificate's matrix. -/
def trB {n : ℕ} (c : BrandtCert n) : ℤ := ∑ i, c.B i i

/-- The trace of the square of a certificate's matrix. -/
def trBSq {n : ℕ} (c : BrandtCert n) : ℤ := ∑ i, ∑ j, c.B i j * c.B j i

/-- The trace of `8 − B²` less its value `8 − 9` on the constant vector: `8(n − 1) − (tr B² − 9)`. On the proof path it
is the pencil trace on the cusp space that Ramanujan at `2` bounds below by `0`. -/
def pencilZ {n : ℕ} (c : BrandtCert n) : ℤ := 8 * ((n : ℤ) - 1) - (trBSq c - 9)

/-! ## §3 The kernel checks at the 58 prime levels

`traceTwo_q : 2 tr B₂ = traceTwoZ q`, `traceSq_q : 12 tr B₂² = traceSqZ q n`, `pencilTrace_q : 12 · pencil = pencilRHSZ q`,
`pencilTrace_nonneg_q : 0 ≤ pencil`, each by kernel evaluation of the frozen certificate. -/

