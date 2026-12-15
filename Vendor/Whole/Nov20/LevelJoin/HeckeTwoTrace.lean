-- MOVED from intake/raw/plans_2026-11-20/level_join/HeckeTwoTrace.lean@b75b7a677 (whole file, raw).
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

theorem traceTwo_11 : 2 * trB c11 = traceTwoZ 11 := by decide +kernel
theorem traceTwo_13 : 2 * trB c13 = traceTwoZ 13 := by decide +kernel
theorem traceTwo_17 : 2 * trB c17 = traceTwoZ 17 := by decide +kernel
theorem traceTwo_19 : 2 * trB c19 = traceTwoZ 19 := by decide +kernel
theorem traceTwo_23 : 2 * trB c23 = traceTwoZ 23 := by decide +kernel
theorem traceTwo_29 : 2 * trB c29 = traceTwoZ 29 := by decide +kernel
theorem traceTwo_31 : 2 * trB c31 = traceTwoZ 31 := by decide +kernel
theorem traceTwo_37 : 2 * trB c37 = traceTwoZ 37 := by decide +kernel
theorem traceTwo_41 : 2 * trB c41 = traceTwoZ 41 := by decide +kernel
theorem traceTwo_43 : 2 * trB c43 = traceTwoZ 43 := by decide +kernel
theorem traceTwo_47 : 2 * trB c47 = traceTwoZ 47 := by decide +kernel
theorem traceTwo_53 : 2 * trB c53 = traceTwoZ 53 := by decide +kernel
theorem traceTwo_59 : 2 * trB c59 = traceTwoZ 59 := by decide +kernel
theorem traceTwo_61 : 2 * trB c61 = traceTwoZ 61 := by decide +kernel
theorem traceTwo_67 : 2 * trB c67 = traceTwoZ 67 := by decide +kernel
theorem traceTwo_71 : 2 * trB c71 = traceTwoZ 71 := by decide +kernel
theorem traceTwo_73 : 2 * trB c73 = traceTwoZ 73 := by decide +kernel
theorem traceTwo_79 : 2 * trB c79 = traceTwoZ 79 := by decide +kernel
theorem traceTwo_83 : 2 * trB c83 = traceTwoZ 83 := by decide +kernel
theorem traceTwo_89 : 2 * trB c89 = traceTwoZ 89 := by decide +kernel
theorem traceTwo_97 : 2 * trB c97 = traceTwoZ 97 := by decide +kernel
theorem traceTwo_101 : 2 * trB c101 = traceTwoZ 101 := by decide +kernel
theorem traceTwo_103 : 2 * trB c103 = traceTwoZ 103 := by decide +kernel
theorem traceTwo_107 : 2 * trB c107 = traceTwoZ 107 := by decide +kernel
theorem traceTwo_109 : 2 * trB c109 = traceTwoZ 109 := by decide +kernel
theorem traceTwo_113 : 2 * trB c113 = traceTwoZ 113 := by decide +kernel
theorem traceTwo_127 : 2 * trB c127 = traceTwoZ 127 := by decide +kernel
theorem traceTwo_131 : 2 * trB c131 = traceTwoZ 131 := by decide +kernel
theorem traceTwo_137 : 2 * trB c137 = traceTwoZ 137 := by decide +kernel
theorem traceTwo_139 : 2 * trB c139 = traceTwoZ 139 := by decide +kernel
theorem traceTwo_149 : 2 * trB c149 = traceTwoZ 149 := by decide +kernel
theorem traceTwo_151 : 2 * trB c151 = traceTwoZ 151 := by decide +kernel
theorem traceTwo_157 : 2 * trB c157 = traceTwoZ 157 := by decide +kernel
theorem traceTwo_163 : 2 * trB c163 = traceTwoZ 163 := by decide +kernel
theorem traceTwo_167 : 2 * trB c167 = traceTwoZ 167 := by decide +kernel
theorem traceTwo_173 : 2 * trB c173 = traceTwoZ 173 := by decide +kernel
theorem traceTwo_179 : 2 * trB c179 = traceTwoZ 179 := by decide +kernel
theorem traceTwo_181 : 2 * trB c181 = traceTwoZ 181 := by decide +kernel
theorem traceTwo_191 : 2 * trB c191 = traceTwoZ 191 := by decide +kernel
theorem traceTwo_193 : 2 * trB c193 = traceTwoZ 193 := by decide +kernel
theorem traceTwo_197 : 2 * trB c197 = traceTwoZ 197 := by decide +kernel
theorem traceTwo_199 : 2 * trB c199 = traceTwoZ 199 := by decide +kernel
theorem traceTwo_211 : 2 * trB c211 = traceTwoZ 211 := by decide +kernel
theorem traceTwo_223 : 2 * trB c223 = traceTwoZ 223 := by decide +kernel
theorem traceTwo_227 : 2 * trB c227 = traceTwoZ 227 := by decide +kernel
theorem traceTwo_229 : 2 * trB c229 = traceTwoZ 229 := by decide +kernel
theorem traceTwo_233 : 2 * trB c233 = traceTwoZ 233 := by decide +kernel
theorem traceTwo_239 : 2 * trB c239 = traceTwoZ 239 := by decide +kernel
theorem traceTwo_241 : 2 * trB c241 = traceTwoZ 241 := by decide +kernel
theorem traceTwo_251 : 2 * trB c251 = traceTwoZ 251 := by decide +kernel
theorem traceTwo_257 : 2 * trB c257 = traceTwoZ 257 := by decide +kernel
theorem traceTwo_263 : 2 * trB c263 = traceTwoZ 263 := by decide +kernel
theorem traceTwo_269 : 2 * trB c269 = traceTwoZ 269 := by decide +kernel
theorem traceTwo_271 : 2 * trB c271 = traceTwoZ 271 := by decide +kernel
theorem traceTwo_277 : 2 * trB c277 = traceTwoZ 277 := by decide +kernel
theorem traceTwo_281 : 2 * trB c281 = traceTwoZ 281 := by decide +kernel
theorem traceTwo_283 : 2 * trB c283 = traceTwoZ 283 := by decide +kernel
theorem traceTwo_293 : 2 * trB c293 = traceTwoZ 293 := by decide +kernel

theorem traceSq_11 : 12 * trBSq c11 = traceSqZ 11 2 := by decide +kernel
theorem traceSq_13 : 12 * trBSq c13 = traceSqZ 13 1 := by decide +kernel
theorem traceSq_17 : 12 * trBSq c17 = traceSqZ 17 2 := by decide +kernel
theorem traceSq_19 : 12 * trBSq c19 = traceSqZ 19 2 := by decide +kernel
theorem traceSq_23 : 12 * trBSq c23 = traceSqZ 23 3 := by decide +kernel
theorem traceSq_29 : 12 * trBSq c29 = traceSqZ 29 3 := by decide +kernel
theorem traceSq_31 : 12 * trBSq c31 = traceSqZ 31 3 := by decide +kernel
theorem traceSq_37 : 12 * trBSq c37 = traceSqZ 37 3 := by decide +kernel
theorem traceSq_41 : 12 * trBSq c41 = traceSqZ 41 4 := by decide +kernel
theorem traceSq_43 : 12 * trBSq c43 = traceSqZ 43 4 := by decide +kernel
theorem traceSq_47 : 12 * trBSq c47 = traceSqZ 47 5 := by decide +kernel
theorem traceSq_53 : 12 * trBSq c53 = traceSqZ 53 5 := by decide +kernel
theorem traceSq_59 : 12 * trBSq c59 = traceSqZ 59 6 := by decide +kernel
theorem traceSq_61 : 12 * trBSq c61 = traceSqZ 61 5 := by decide +kernel
theorem traceSq_67 : 12 * trBSq c67 = traceSqZ 67 6 := by decide +kernel
theorem traceSq_71 : 12 * trBSq c71 = traceSqZ 71 7 := by decide +kernel
theorem traceSq_73 : 12 * trBSq c73 = traceSqZ 73 6 := by decide +kernel
theorem traceSq_79 : 12 * trBSq c79 = traceSqZ 79 7 := by decide +kernel
theorem traceSq_83 : 12 * trBSq c83 = traceSqZ 83 8 := by decide +kernel
theorem traceSq_89 : 12 * trBSq c89 = traceSqZ 89 8 := by decide +kernel
theorem traceSq_97 : 12 * trBSq c97 = traceSqZ 97 8 := by decide +kernel
theorem traceSq_101 : 12 * trBSq c101 = traceSqZ 101 9 := by decide +kernel
theorem traceSq_103 : 12 * trBSq c103 = traceSqZ 103 9 := by decide +kernel
theorem traceSq_107 : 12 * trBSq c107 = traceSqZ 107 10 := by decide +kernel
theorem traceSq_109 : 12 * trBSq c109 = traceSqZ 109 9 := by decide +kernel
theorem traceSq_113 : 12 * trBSq c113 = traceSqZ 113 10 := by decide +kernel
theorem traceSq_127 : 12 * trBSq c127 = traceSqZ 127 11 := by decide +kernel
theorem traceSq_131 : 12 * trBSq c131 = traceSqZ 131 12 := by decide +kernel
theorem traceSq_137 : 12 * trBSq c137 = traceSqZ 137 12 := by decide +kernel
theorem traceSq_139 : 12 * trBSq c139 = traceSqZ 139 12 := by decide +kernel
theorem traceSq_149 : 12 * trBSq c149 = traceSqZ 149 13 := by decide +kernel
theorem traceSq_151 : 12 * trBSq c151 = traceSqZ 151 13 := by decide +kernel
theorem traceSq_157 : 12 * trBSq c157 = traceSqZ 157 13 := by decide +kernel
theorem traceSq_163 : 12 * trBSq c163 = traceSqZ 163 14 := by decide +kernel
theorem traceSq_167 : 12 * trBSq c167 = traceSqZ 167 15 := by decide +kernel
theorem traceSq_173 : 12 * trBSq c173 = traceSqZ 173 15 := by decide +kernel
theorem traceSq_179 : 12 * trBSq c179 = traceSqZ 179 16 := by decide +kernel
theorem traceSq_181 : 12 * trBSq c181 = traceSqZ 181 15 := by decide +kernel
theorem traceSq_191 : 12 * trBSq c191 = traceSqZ 191 17 := by decide +kernel
theorem traceSq_193 : 12 * trBSq c193 = traceSqZ 193 16 := by decide +kernel
theorem traceSq_197 : 12 * trBSq c197 = traceSqZ 197 17 := by decide +kernel
theorem traceSq_199 : 12 * trBSq c199 = traceSqZ 199 17 := by decide +kernel
theorem traceSq_211 : 12 * trBSq c211 = traceSqZ 211 18 := by decide +kernel
theorem traceSq_223 : 12 * trBSq c223 = traceSqZ 223 19 := by decide +kernel
theorem traceSq_227 : 12 * trBSq c227 = traceSqZ 227 20 := by decide +kernel
theorem traceSq_229 : 12 * trBSq c229 = traceSqZ 229 19 := by decide +kernel
theorem traceSq_233 : 12 * trBSq c233 = traceSqZ 233 20 := by decide +kernel
theorem traceSq_239 : 12 * trBSq c239 = traceSqZ 239 21 := by decide +kernel
theorem traceSq_241 : 12 * trBSq c241 = traceSqZ 241 20 := by decide +kernel
theorem traceSq_251 : 12 * trBSq c251 = traceSqZ 251 22 := by decide +kernel
theorem traceSq_257 : 12 * trBSq c257 = traceSqZ 257 22 := by decide +kernel
theorem traceSq_263 : 12 * trBSq c263 = traceSqZ 263 23 := by decide +kernel
theorem traceSq_269 : 12 * trBSq c269 = traceSqZ 269 23 := by decide +kernel
theorem traceSq_271 : 12 * trBSq c271 = traceSqZ 271 23 := by decide +kernel
theorem traceSq_277 : 12 * trBSq c277 = traceSqZ 277 23 := by decide +kernel
theorem traceSq_281 : 12 * trBSq c281 = traceSqZ 281 24 := by decide +kernel
theorem traceSq_283 : 12 * trBSq c283 = traceSqZ 283 24 := by decide +kernel
theorem traceSq_293 : 12 * trBSq c293 = traceSqZ 293 25 := by decide +kernel

theorem pencilTrace_11 : 12 * pencilZ c11 = pencilRHSZ 11 := by decide +kernel
theorem pencilTrace_13 : 12 * pencilZ c13 = pencilRHSZ 13 := by decide +kernel
theorem pencilTrace_17 : 12 * pencilZ c17 = pencilRHSZ 17 := by decide +kernel
theorem pencilTrace_19 : 12 * pencilZ c19 = pencilRHSZ 19 := by decide +kernel
theorem pencilTrace_23 : 12 * pencilZ c23 = pencilRHSZ 23 := by decide +kernel
theorem pencilTrace_29 : 12 * pencilZ c29 = pencilRHSZ 29 := by decide +kernel
theorem pencilTrace_31 : 12 * pencilZ c31 = pencilRHSZ 31 := by decide +kernel
theorem pencilTrace_37 : 12 * pencilZ c37 = pencilRHSZ 37 := by decide +kernel
theorem pencilTrace_41 : 12 * pencilZ c41 = pencilRHSZ 41 := by decide +kernel
theorem pencilTrace_43 : 12 * pencilZ c43 = pencilRHSZ 43 := by decide +kernel
theorem pencilTrace_47 : 12 * pencilZ c47 = pencilRHSZ 47 := by decide +kernel
theorem pencilTrace_53 : 12 * pencilZ c53 = pencilRHSZ 53 := by decide +kernel
theorem pencilTrace_59 : 12 * pencilZ c59 = pencilRHSZ 59 := by decide +kernel
theorem pencilTrace_61 : 12 * pencilZ c61 = pencilRHSZ 61 := by decide +kernel
theorem pencilTrace_67 : 12 * pencilZ c67 = pencilRHSZ 67 := by decide +kernel
theorem pencilTrace_71 : 12 * pencilZ c71 = pencilRHSZ 71 := by decide +kernel
theorem pencilTrace_73 : 12 * pencilZ c73 = pencilRHSZ 73 := by decide +kernel
theorem pencilTrace_79 : 12 * pencilZ c79 = pencilRHSZ 79 := by decide +kernel
theorem pencilTrace_83 : 12 * pencilZ c83 = pencilRHSZ 83 := by decide +kernel
theorem pencilTrace_89 : 12 * pencilZ c89 = pencilRHSZ 89 := by decide +kernel
theorem pencilTrace_97 : 12 * pencilZ c97 = pencilRHSZ 97 := by decide +kernel
theorem pencilTrace_101 : 12 * pencilZ c101 = pencilRHSZ 101 := by decide +kernel
theorem pencilTrace_103 : 12 * pencilZ c103 = pencilRHSZ 103 := by decide +kernel
theorem pencilTrace_107 : 12 * pencilZ c107 = pencilRHSZ 107 := by decide +kernel
theorem pencilTrace_109 : 12 * pencilZ c109 = pencilRHSZ 109 := by decide +kernel
theorem pencilTrace_113 : 12 * pencilZ c113 = pencilRHSZ 113 := by decide +kernel
theorem pencilTrace_127 : 12 * pencilZ c127 = pencilRHSZ 127 := by decide +kernel
theorem pencilTrace_131 : 12 * pencilZ c131 = pencilRHSZ 131 := by decide +kernel
theorem pencilTrace_137 : 12 * pencilZ c137 = pencilRHSZ 137 := by decide +kernel
theorem pencilTrace_139 : 12 * pencilZ c139 = pencilRHSZ 139 := by decide +kernel
theorem pencilTrace_149 : 12 * pencilZ c149 = pencilRHSZ 149 := by decide +kernel
theorem pencilTrace_151 : 12 * pencilZ c151 = pencilRHSZ 151 := by decide +kernel
theorem pencilTrace_157 : 12 * pencilZ c157 = pencilRHSZ 157 := by decide +kernel
theorem pencilTrace_163 : 12 * pencilZ c163 = pencilRHSZ 163 := by decide +kernel
theorem pencilTrace_167 : 12 * pencilZ c167 = pencilRHSZ 167 := by decide +kernel
theorem pencilTrace_173 : 12 * pencilZ c173 = pencilRHSZ 173 := by decide +kernel
theorem pencilTrace_179 : 12 * pencilZ c179 = pencilRHSZ 179 := by decide +kernel
theorem pencilTrace_181 : 12 * pencilZ c181 = pencilRHSZ 181 := by decide +kernel
theorem pencilTrace_191 : 12 * pencilZ c191 = pencilRHSZ 191 := by decide +kernel
theorem pencilTrace_193 : 12 * pencilZ c193 = pencilRHSZ 193 := by decide +kernel
theorem pencilTrace_197 : 12 * pencilZ c197 = pencilRHSZ 197 := by decide +kernel
theorem pencilTrace_199 : 12 * pencilZ c199 = pencilRHSZ 199 := by decide +kernel
theorem pencilTrace_211 : 12 * pencilZ c211 = pencilRHSZ 211 := by decide +kernel
theorem pencilTrace_223 : 12 * pencilZ c223 = pencilRHSZ 223 := by decide +kernel
theorem pencilTrace_227 : 12 * pencilZ c227 = pencilRHSZ 227 := by decide +kernel
theorem pencilTrace_229 : 12 * pencilZ c229 = pencilRHSZ 229 := by decide +kernel
theorem pencilTrace_233 : 12 * pencilZ c233 = pencilRHSZ 233 := by decide +kernel
theorem pencilTrace_239 : 12 * pencilZ c239 = pencilRHSZ 239 := by decide +kernel
theorem pencilTrace_241 : 12 * pencilZ c241 = pencilRHSZ 241 := by decide +kernel
theorem pencilTrace_251 : 12 * pencilZ c251 = pencilRHSZ 251 := by decide +kernel
theorem pencilTrace_257 : 12 * pencilZ c257 = pencilRHSZ 257 := by decide +kernel
theorem pencilTrace_263 : 12 * pencilZ c263 = pencilRHSZ 263 := by decide +kernel
theorem pencilTrace_269 : 12 * pencilZ c269 = pencilRHSZ 269 := by decide +kernel
theorem pencilTrace_271 : 12 * pencilZ c271 = pencilRHSZ 271 := by decide +kernel
theorem pencilTrace_277 : 12 * pencilZ c277 = pencilRHSZ 277 := by decide +kernel
theorem pencilTrace_281 : 12 * pencilZ c281 = pencilRHSZ 281 := by decide +kernel
theorem pencilTrace_283 : 12 * pencilZ c283 = pencilRHSZ 283 := by decide +kernel
theorem pencilTrace_293 : 12 * pencilZ c293 = pencilRHSZ 293 := by decide +kernel

theorem pencilTrace_nonneg_11 : 0 ≤ pencilZ c11 := by decide +kernel
theorem pencilTrace_nonneg_13 : 0 ≤ pencilZ c13 := by decide +kernel
theorem pencilTrace_nonneg_17 : 0 ≤ pencilZ c17 := by decide +kernel
theorem pencilTrace_nonneg_19 : 0 ≤ pencilZ c19 := by decide +kernel
theorem pencilTrace_nonneg_23 : 0 ≤ pencilZ c23 := by decide +kernel
theorem pencilTrace_nonneg_29 : 0 ≤ pencilZ c29 := by decide +kernel
theorem pencilTrace_nonneg_31 : 0 ≤ pencilZ c31 := by decide +kernel
theorem pencilTrace_nonneg_37 : 0 ≤ pencilZ c37 := by decide +kernel
theorem pencilTrace_nonneg_41 : 0 ≤ pencilZ c41 := by decide +kernel
theorem pencilTrace_nonneg_43 : 0 ≤ pencilZ c43 := by decide +kernel
theorem pencilTrace_nonneg_47 : 0 ≤ pencilZ c47 := by decide +kernel
theorem pencilTrace_nonneg_53 : 0 ≤ pencilZ c53 := by decide +kernel
theorem pencilTrace_nonneg_59 : 0 ≤ pencilZ c59 := by decide +kernel
theorem pencilTrace_nonneg_61 : 0 ≤ pencilZ c61 := by decide +kernel
theorem pencilTrace_nonneg_67 : 0 ≤ pencilZ c67 := by decide +kernel
theorem pencilTrace_nonneg_71 : 0 ≤ pencilZ c71 := by decide +kernel
theorem pencilTrace_nonneg_73 : 0 ≤ pencilZ c73 := by decide +kernel
theorem pencilTrace_nonneg_79 : 0 ≤ pencilZ c79 := by decide +kernel
theorem pencilTrace_nonneg_83 : 0 ≤ pencilZ c83 := by decide +kernel
theorem pencilTrace_nonneg_89 : 0 ≤ pencilZ c89 := by decide +kernel
theorem pencilTrace_nonneg_97 : 0 ≤ pencilZ c97 := by decide +kernel
theorem pencilTrace_nonneg_101 : 0 ≤ pencilZ c101 := by decide +kernel
theorem pencilTrace_nonneg_103 : 0 ≤ pencilZ c103 := by decide +kernel
theorem pencilTrace_nonneg_107 : 0 ≤ pencilZ c107 := by decide +kernel
theorem pencilTrace_nonneg_109 : 0 ≤ pencilZ c109 := by decide +kernel
theorem pencilTrace_nonneg_113 : 0 ≤ pencilZ c113 := by decide +kernel
theorem pencilTrace_nonneg_127 : 0 ≤ pencilZ c127 := by decide +kernel
theorem pencilTrace_nonneg_131 : 0 ≤ pencilZ c131 := by decide +kernel
theorem pencilTrace_nonneg_137 : 0 ≤ pencilZ c137 := by decide +kernel
theorem pencilTrace_nonneg_139 : 0 ≤ pencilZ c139 := by decide +kernel
theorem pencilTrace_nonneg_149 : 0 ≤ pencilZ c149 := by decide +kernel
theorem pencilTrace_nonneg_151 : 0 ≤ pencilZ c151 := by decide +kernel
theorem pencilTrace_nonneg_157 : 0 ≤ pencilZ c157 := by decide +kernel
theorem pencilTrace_nonneg_163 : 0 ≤ pencilZ c163 := by decide +kernel
theorem pencilTrace_nonneg_167 : 0 ≤ pencilZ c167 := by decide +kernel
theorem pencilTrace_nonneg_173 : 0 ≤ pencilZ c173 := by decide +kernel
theorem pencilTrace_nonneg_179 : 0 ≤ pencilZ c179 := by decide +kernel
theorem pencilTrace_nonneg_181 : 0 ≤ pencilZ c181 := by decide +kernel
theorem pencilTrace_nonneg_191 : 0 ≤ pencilZ c191 := by decide +kernel
theorem pencilTrace_nonneg_193 : 0 ≤ pencilZ c193 := by decide +kernel
theorem pencilTrace_nonneg_197 : 0 ≤ pencilZ c197 := by decide +kernel
theorem pencilTrace_nonneg_199 : 0 ≤ pencilZ c199 := by decide +kernel
theorem pencilTrace_nonneg_211 : 0 ≤ pencilZ c211 := by decide +kernel
theorem pencilTrace_nonneg_223 : 0 ≤ pencilZ c223 := by decide +kernel
theorem pencilTrace_nonneg_227 : 0 ≤ pencilZ c227 := by decide +kernel
theorem pencilTrace_nonneg_229 : 0 ≤ pencilZ c229 := by decide +kernel
theorem pencilTrace_nonneg_233 : 0 ≤ pencilZ c233 := by decide +kernel
theorem pencilTrace_nonneg_239 : 0 ≤ pencilZ c239 := by decide +kernel
theorem pencilTrace_nonneg_241 : 0 ≤ pencilZ c241 := by decide +kernel
theorem pencilTrace_nonneg_251 : 0 ≤ pencilZ c251 := by decide +kernel
theorem pencilTrace_nonneg_257 : 0 ≤ pencilZ c257 := by decide +kernel
theorem pencilTrace_nonneg_263 : 0 ≤ pencilZ c263 := by decide +kernel
theorem pencilTrace_nonneg_269 : 0 ≤ pencilZ c269 := by decide +kernel
theorem pencilTrace_nonneg_271 : 0 ≤ pencilZ c271 := by decide +kernel
theorem pencilTrace_nonneg_277 : 0 ≤ pencilZ c277 := by decide +kernel
theorem pencilTrace_nonneg_281 : 0 ≤ pencilZ c281 := by decide +kernel
theorem pencilTrace_nonneg_283 : 0 ≤ pencilZ c283 := by decide +kernel
theorem pencilTrace_nonneg_293 : 0 ≤ pencilZ c293 := by decide +kernel

/-! ## §4 The sum over the levels -/

/-- The weighted sum of `a` over the primes up to `x`. -/
noncomputable def levelSum (x : ℝ) (w : ℕ → ℝ) (a : ℕ → ℝ) : ℝ :=
  ∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime, w p * a p

/-- The weighted tails `Σ w(p)(1 − χ(p))` of a character over the primes up to `x`. On the proof path these are the
swap combs that the level traces decompose into. -/
noncomputable def tails (x : ℝ) (w : ℕ → ℝ) (χ : ℕ → ℝ) : ℝ :=
  ∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime, w p * (1 - χ p)

/-- `χ₋₈` as a real function. -/
noncomputable def chi8m (n : ℕ) : ℝ := (chi8mZ n : ℝ)
/-- `χ₋₇` as a real function. -/
noncomputable def chi7m (n : ℕ) : ℝ := (chi7mZ n : ℝ)
/-- `χ₋₄` as a real function (equal to the project's `chi4` by `chi4_eq_chi4Z`). -/
noncomputable def chi4R (n : ℕ) : ℝ := (chi4Z n : ℝ)

/-- The trace of `T₂` at level `p` by Eichler's formula at `m = 2`. -/
noncomputable def traceTwo (p : ℕ) : ℝ := (traceTwoZ p : ℝ) / 2

/-- The trace less the eigenvalue `3 = σ₁(2)` of the constant vector: the trace of `T₂` on the cusp space. -/
noncomputable def cuspTraceTwo (p : ℕ) : ℝ := traceTwo p - 3

theorem chi4R_eq (n : ℕ) : chi4R n = RH.Plans.DedekindGaussian.chi4 n := (chi4_eq_chi4Z n).symm

/-- Summed over the primes up to `x` with any weight, the Hecke-2 level trace is half the `χ₋₈` tails plus the `χ₋₇`
tails plus half the `χ₋₄` tails. On the proof path it rewrites the level-summed trace as three swap combs. -/
theorem levelSum_traceTwo (x : ℝ) (w : ℕ → ℝ) :
    levelSum x w traceTwo = (1 / 2) * tails x w chi8m + tails x w chi7m + (1 / 2) * tails x w chi4R := by
  unfold levelSum tails
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  unfold traceTwo traceTwoZ chi8m chi7m chi4R
  push_cast
  ring

/-- Any level data `a` whose doubles are Eichler's count at every prime up to `x` (as the certificates show at each
certified level) has the same level sum. On the proof path it moves certified traces into the swap combs. -/
theorem levelSum_of_traces (x : ℝ) (w : ℕ → ℝ) (a : ℕ → ℝ)
    (ha : ∀ p, p.Prime → p ≤ ⌊x⌋₊ → 2 * a p = (traceTwoZ p : ℝ)) :
    levelSum x w a = (1 / 2) * tails x w chi8m + tails x w chi7m + (1 / 2) * tails x w chi4R := by
  rw [← levelSum_traceTwo]
  unfold levelSum
  refine Finset.sum_congr rfl fun p hp => ?_
  obtain ⟨hp1, hpp⟩ := Finset.mem_filter.1 hp
  have := ha p hpp (Finset.mem_Icc.1 hp1).2
  unfold traceTwo
  rw [← this]
  ring

/-- The level-summed trace of `T₂` on the cusp space is minus the prime count weighted by `w`, less half the weighted
sums of `χ₋₈ + 2χ₋₇ + χ₋₄`. On the proof path it is the cusp part that Ramanujan at `2` controls, as character sums. -/
theorem levelSum_cuspTraceTwo (x : ℝ) (w : ℕ → ℝ) :
    levelSum x w cuspTraceTwo = - levelSum x w (fun _ => 1)
      - (1 / 2) * (levelSum x w chi8m + 2 * levelSum x w chi7m + levelSum x w chi4R) := by
  unfold levelSum
  simp only [Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  unfold cuspTraceTwo traceTwo traceTwoZ chi8m chi7m chi4R
  push_cast
  ring

/-- `levelSum_traceTwo` with the window weight `log p / √p · autocorr g (log p)`. On the proof path it is the level trace
read against the explicit formula's test function. -/
theorem levelSum_traceTwo_window (x : ℝ) (g : ℝ → ℝ) :
    levelSum x (fun p => Real.log p / Real.sqrt p * RH.Thesis.autocorr g (Real.log p)) traceTwo =
      (1 / 2) * tails x (fun p => Real.log p / Real.sqrt p * RH.Thesis.autocorr g (Real.log p)) chi8m
      + tails x (fun p => Real.log p / Real.sqrt p * RH.Thesis.autocorr g (Real.log p)) chi7m
      + (1 / 2) * tails x (fun p => Real.log p / Real.sqrt p * RH.Thesis.autocorr g (Real.log p)) chi4R :=
  levelSum_traceTwo x _

/-- `levelSum_traceTwo` with the Riesz weight `log p · (x/p − 1)`. On the proof path it is the level trace read against
the Riesz-smoothed prime sums of the one-sided doors. -/
theorem levelSum_traceTwo_riesz (x : ℝ) :
    levelSum x (fun p => Real.log p * (x / p - 1)) traceTwo =
      (1 / 2) * tails x (fun p => Real.log p * (x / p - 1)) chi8m
      + tails x (fun p => Real.log p * (x / p - 1)) chi7m
      + (1 / 2) * tails x (fun p => Real.log p * (x / p - 1)) chi4R :=
  levelSum_traceTwo x _

/-! ## §5 The level sum on the Guinand–Weil door -/

open scoped ArithmeticFunction

/-- The Riesz weight `log p · (x/p − 1)`. -/
noncomputable def rieszW (x : ℝ) (p : ℕ) : ℝ := Real.log p * (x / p - 1)

/-- `χ₋₃` as a real function. -/
noncomputable def chi3R (n : ℕ) : ℝ := (chi3Z n : ℝ)

/-- A level's number of supersingular classes less Eichler's mass `(p − 1)/12`. -/
noncomputable def dimSubMass (p : ℕ) : ℝ := (RH.FillM8.ssCount p : ℝ) - ((p : ℝ) - 1) / 12

/-- The prime-power part of the Riesz sum: `Σ Λ(n)(x/n − 1)` over the non-primes `n ≤ x`. -/
noncomputable def powersRiesz (x : ℝ) : ℝ :=
  ∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n => ¬ n.Prime), (Λ n : ℝ) * (x / n - 1)

/-- For `p` not divisible by `4`, dimension minus mass is `(1 − χ₋₄(p))/4 + (1 − χ₋₃(p))/3`. On the proof path it turns
the level count into the two swap combs. -/
theorem dimSubMass_eq (p : ℕ) (hp : ¬ 4 ∣ p) :
    dimSubMass p = (1 - chi4R p) / 4 + (1 - chi3R p) / 3 := by
  obtain ⟨k, r, hr, rfl⟩ : ∃ k r, r < 12 ∧ p = 12 * k + r :=
    ⟨p / 12, p % 12, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod p 12).symm⟩
  unfold dimSubMass chi4R chi3R chi4Z chi3Z RH.FillM8.ssCount
  have hd : (12 * k + r) / 12 = k := by omega
  have hm : (12 * k + r) % 12 = r := by omega
  have h2 : (12 * k + r) % 2 = r % 2 := by omega
  have h4 : (12 * k + r) % 4 = r % 4 := by omega
  have h3 : (12 * k + r) % 3 = r % 3 := by omega
  have h4r : r % 4 ≠ 0 := by omega
  rw [hd, hm, h2, h4, h3]
  push_cast
  interval_cases r <;> first | (exfalso; omega) | (norm_num; done) | (norm_num; linarith)

/-- `dimSubMass_eq` at every prime. -/
theorem dimSubMass_eq_prime (p : ℕ) (hp : p.Prime) :
    dimSubMass p = (1 - chi4R p) / 4 + (1 - chi3R p) / 3 := by
  refine dimSubMass_eq p fun h => ?_
  have h2 : 2 ∣ p := dvd_trans (by norm_num) h
  have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).1 h2
  subst this
  omega

/-- With the Riesz weight, the level-summed dimension minus mass is `7/12` of the Riesz prime sum less a quarter of the
`χ₋₄` twist and a third of the `χ₋₃` twist. On the proof path it expresses the untwisted Riesz prime sum through the
Brandt levels. -/
theorem levelSum_dimSubMass (x : ℝ) :
    levelSum x (rieszW x) dimSubMass = (7 / 12) * levelSum x (rieszW x) (fun _ => 1)
      - (1 / 4) * levelSum x (rieszW x) chi4R - (1 / 3) * levelSum x (rieszW x) chi3R := by
  unfold levelSum
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [dimSubMass_eq_prime p (Finset.mem_filter.1 hp).2]
  ring

/-- `Sz` splits into the Riesz-weighted prime sum and the prime-power part. On the proof path it isolates the prime
terms that the levels carry. -/
theorem Sz_eq_levelSum (x : ℝ) :
    RH.GzDoor.Sz x = levelSum x (rieszW x) (fun _ => 1) + powersRiesz x := by
  unfold RH.GzDoor.Sz levelSum powersRiesz
  rw [← Finset.sum_filter_add_sum_filter_not _ Nat.Prime]
  congr 1
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [ArithmeticFunction.vonMangoldt_apply_prime (Finset.mem_filter.1 hp).2, rieszW, mul_one]

/-- The Guinand–Weil sum `Gz` as the Brandt levels' dimension minus mass with the Riesz weight, the two twisted prime
sums, the prime powers and the main term. On the proof path it is the identity the level door applies. -/
theorem Gz_eq_levels (x : ℝ) :
    RH.GzDoor.Gz x = (12 / 7) * (levelSum x (rieszW x) dimSubMass + (1 / 4) * levelSum x (rieszW x) chi4R
      + (1 / 3) * levelSum x (rieszW x) chi3R) + powersRiesz x - x * Real.log x
      + (1 + Real.eulerMascheroniConstant) * x := by
  rw [RH.GzDoor.Gz, Sz_eq_levelSum, levelSum_dimSubMass]
  ring

/-- A one-sided bound on the Brandt levels' dimension minus mass summed with the Riesz weight, with the two twisted
prime sums and the prime powers, gives RH. On the proof path it is the level-sum door onto `riemannHypothesis_of_Gz_bound`. -/
theorem riemannHypothesis_of_levelRiesz (σ : ℝ) (hσ : σ = 1 ∨ σ = -1)
    (hbound : ∀ ε : ℝ, 0 < ε → ∃ C X0 : ℝ, ∀ x : ℝ, X0 ≤ x →
      σ * ((12 / 7) * (levelSum x (rieszW x) dimSubMass + (1 / 4) * levelSum x (rieszW x) chi4R
        + (1 / 3) * levelSum x (rieszW x) chi3R) + powersRiesz x - x * Real.log x
        + (1 + Real.eulerMascheroniConstant) * x) ≤ C * x ^ (1 / 2 + ε)) :
    _root_.RiemannHypothesis :=
  RH.GzDoor.riemannHypothesis_of_Gz_bound σ hσ fun ε hε => by
    obtain ⟨C, X0, h⟩ := hbound ε hε
    exact ⟨C, X0, fun x hx => by rw [Gz_eq_levels]; exact h x hx⟩

end RH.LevelJoin.HeckeTwo

#print axioms RH.LevelJoin.HeckeTwo.traceTwo_11
#print axioms RH.LevelJoin.HeckeTwo.traceTwo_293
#print axioms RH.LevelJoin.HeckeTwo.traceSq_11
#print axioms RH.LevelJoin.HeckeTwo.traceSq_293
#print axioms RH.LevelJoin.HeckeTwo.pencilTrace_11
#print axioms RH.LevelJoin.HeckeTwo.pencilTrace_293
#print axioms RH.LevelJoin.HeckeTwo.pencilTrace_nonneg_11
#print axioms RH.LevelJoin.HeckeTwo.pencilTrace_nonneg_293
#print axioms RH.LevelJoin.HeckeTwo.chi4_eq_chi4Z
#print axioms RH.LevelJoin.HeckeTwo.levelSum_traceTwo
#print axioms RH.LevelJoin.HeckeTwo.levelSum_of_traces
#print axioms RH.LevelJoin.HeckeTwo.levelSum_cuspTraceTwo
#print axioms RH.LevelJoin.HeckeTwo.levelSum_traceTwo_window
#print axioms RH.LevelJoin.HeckeTwo.levelSum_traceTwo_riesz
#print axioms RH.LevelJoin.HeckeTwo.Gz_eq_levels
#print axioms RH.LevelJoin.HeckeTwo.riemannHypothesis_of_levelRiesz
