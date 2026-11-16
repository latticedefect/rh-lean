-- VENDORED from intake/raw/lattice_collab/pin/V319ShellCount.lean@eda6e1d7 (whole file, sealed as it is; source sha256 eb9e290e308c51d6937ec0227027c8a6b5b8faa248a51c0ae25abdc227b8c317): only the import lines are mapped to the
-- build's modules.
-- Generator: scripts/seal_whole.py. Do not edit; regenerate.
-- rh-lean's own test (2026-11-15; Tom: "seth is asking for help can you see if we have a solution?", "can you test to see
-- maybe a bit more and try and serach a bit more carefully"). Seth Schultz's V319 target, on his own quadratic form, from
-- our sealed `RH.DLadder.rE8_eq` (`#{v ∈ ℤ⁸ : vᵀ E₈ v = 2n} = 240 σ₃(n)`, `E₈` Mathlib's Cartan matrix).
-- His scope (seth-schultz/lattice-collab @ 0d9c598d97ed884b992c1176bae42e935903e073,
-- research/candidates/v319-e8-shell-count/SCOPE.md §1) states the target `(shell n).card = 240 * σ 3 n` and its
-- "equivalent coefficient form ... from the reviewed `V171.coefficientShellEquiv`":
-- `Nat.card {c : VecZ // latticeN c = n} = 240 * σ 3 n`. That coefficient form is `card_latticeN_eq_240_sigma3` below.
-- His two definitions are copied verbatim from that commit: `DesertOctavian.VecZ` (formal/modern/OctavianTypes.lean:5) and
-- `DesertOctavian.latticeN` (formal/modern/LatticeIntegral.lean:7-30). `toOct` is an integer change of basis with integer
-- inverse `ofOct` (columns: a system of simple roots of his lattice in Mathlib's `CartanMatrix.E₈` numbering, found by an
-- exact enumeration of his 240 norm-1 vectors; the computation is not trusted: `two_latticeN_toOct`, `ofOct_toOct`,
-- `toOct_ofOct` are checked here by `ring`). Intake only: not built, not in the DAG. Not done here: his `shell n` itself
-- (his `V171.coefficientShellEquiv` is his own reviewed Lean at his pin, Lean 4.28 / Mathlib 8f9d9cff, not compiled here).
import Mathlib
import Definitions.Def_RH_DLadder
import Theorems.Thm_RH_DLadder_rE8_eq

namespace DesertOctavian

abbrev VecZ := Fin 8 → ℤ

def latticeN (c : VecZ) : ℤ :=
  1 * c 0 ^ 2 +
  -2 * c 0 * c 2 +
  8 * c 0 * c 3 +
  3 * c 0 * c 6 +
  1 * c 1 ^ 2 +
  -4 * c 1 * c 2 +
  -2 * c 1 * c 5 +
  3 * c 1 * c 7 +
  7 * c 2 ^ 2 +
  -16 * c 2 * c 3 +
  1 * c 2 * c 4 +
  4 * c 2 * c 5 +
  -4 * c 2 * c 6 +
  -8 * c 2 * c 7 +
  31 * c 3 ^ 2 +
  1 * c 3 * c 5 +
  16 * c 3 * c 6 +
  6 * c 3 * c 7 +
  1 * c 4 ^ 2 +
  2 * c 5 ^ 2 +
  -6 * c 5 * c 7 +
  3 * c 6 ^ 2 +
  6 * c 7 ^ 2

end DesertOctavian

namespace RH.Connections.SethV319

open DesertOctavian

/-- From coordinates in a simple-root basis (Mathlib's `CartanMatrix.E₈` numbering) to his octavian coefficients. -/
def toOct (v : Fin 8 → ℤ) : VecZ :=
  ![v 6 - 2 * v 7,
    -2 * v 1 + 2 * v 3 - 2 * v 4 + v 5,
    3 * v 0 + v 1 - v 2 - v 4,
    12 * v 0 + 7 * v 1 - 3 * v 2 - 4 * v 3 - v 4 - v 6,
    -2 * v 0 + v 2,
    -48 * v 0 - 29 * v 1 + 12 * v 2 + 17 * v 3 + 3 * v 4 + v 5 + 3 * v 6,
    -30 * v 0 - 18 * v 1 + 7 * v 2 + 11 * v 3 + 2 * v 4 + 2 * v 6 + v 7,
    -28 * v 0 - 17 * v 1 + 7 * v 2 + 10 * v 3 + 2 * v 4 + 2 * v 6]

/-- The inverse change of basis. -/
def ofOct (c : VecZ) : Fin 8 → ℤ :=
  ![c 0 + 2 * c 1 - 5 * c 2 + 3 * c 3 - 2 * c 5 + 2 * c 6 + 2 * c 7,
    2 * c 0 + 2 * c 1 - 6 * c 2 + 6 * c 3 + c 4 - 2 * c 5 + 4 * c 6 + c 7,
    2 * c 0 + 4 * c 1 - 10 * c 2 + 6 * c 3 + c 4 - 4 * c 5 + 4 * c 6 + 4 * c 7,
    4 * c 0 + 5 * c 1 - 14 * c 2 + 13 * c 3 + c 4 - 5 * c 5 + 8 * c 6 + 4 * c 7,
    3 * c 0 + 4 * c 1 - 12 * c 2 + 9 * c 3 - 4 * c 5 + 6 * c 6 + 3 * c 7,
    2 * c 0 + 3 * c 1 - 8 * c 2 + 4 * c 3 - 2 * c 5 + 4 * c 6,
    c 0 + 2 * c 1 - 4 * c 2 - 2 * c 3 - 2 * c 5 + 2 * c 6,
    c 1 - 2 * c 2 - c 3 - c 5 + c 6]

theorem ofOct_toOct (v : Fin 8 → ℤ) : ofOct (toOct v) = v := by
  funext i
  fin_cases i <;> simp [toOct, ofOct] <;> ring

theorem toOct_ofOct (c : VecZ) : toOct (ofOct c) = c := by
  funext i
  fin_cases i <;> simp [toOct, ofOct] <;> ring

/-- His lattice norm in the simple-root basis is half the `E₈` Cartan form: `2 · latticeN (toOct v) = vᵀ E₈ v`. -/
theorem two_latticeN_toOct (v : Fin 8 → ℤ) : 2 * latticeN (toOct v) = RH.DLadder.Qi v := by
  simp [latticeN, toOct, RH.DLadder.Qi, CartanMatrix.E₈, Matrix.mulVec, dotProduct, Fin.sum_univ_eight]
  ring

/-- **His V319 target in its coefficient form**: for `n ≥ 1` the number of coefficient vectors `c ∈ ℤ⁸` with
`latticeN c = n` is `240 σ₃(n)`. From the sealed `RH.DLadder.rE8_eq` through the change of basis. -/
theorem card_latticeN_eq_240_sigma3 (n : ℕ) (hn : 1 ≤ n) :
    Nat.card {c : VecZ // latticeN c = (n : ℤ)} = 240 * ArithmeticFunction.sigma 3 n := by
  rw [← RH.DLadder.rE8_eq n hn]
  unfold RH.DLadder.rE8
  refine Nat.card_congr ⟨fun c => ⟨ofOct c.1, ?_⟩, fun v => ⟨toOct v.1, ?_⟩, ?_, ?_⟩
  · have h := two_latticeN_toOct (ofOct c.1)
    rw [toOct_ofOct] at h
    rw [← h, c.2]
  · have h := two_latticeN_toOct v.1
    have h2 := v.2
    omega
  · intro c
    exact Subtype.ext (toOct_ofOct c.1)
  · intro v
    exact Subtype.ext (ofOct_toOct v.1)

/-- The 240 roots: `240 σ₃(1) = 240`. -/
theorem card_latticeN_one : Nat.card {c : VecZ // latticeN c = 1} = 240 := by
  have h := card_latticeN_eq_240_sigma3 1 le_rfl
  simpa using h

end RH.Connections.SethV319

#print axioms RH.Connections.SethV319.two_latticeN_toOct
#print axioms RH.Connections.SethV319.card_latticeN_eq_240_sigma3
#print axioms RH.Connections.SethV319.card_latticeN_one
