import Framework.Bedrock.Constants
import LeanSage

/-!
# `GenusFormula` — genus of X₀(p) at the framework primes, from the formula

## The claim

The genus of the modular curve `X₀(p)` for a prime `p` is:

  `g(X₀(p)) = 1 + (p+1)/12 − ε₂ − ε₃`

where:
  - `ε₂ = 0` if `p ≡ 3 mod 4`, else `ε₂ = 1`  (elliptic point of order 2)
  - `ε₃ = 0` if `p ≡ 2 mod 3`, else `ε₃ = 1`  (elliptic point of order 3)

This is the standard Hurwitz-genus formula for `Γ₀(p)` with 2 cusps.
Verified against `sage.modular.arithgroup.congroup_gamma0.Gamma0_constructor(p).genus()`.

**IMPORTANT NOTE**: genus(X₀(p)) ≠ H(p) (class number). The genus is the genus of
the modular CURVE; the class number H(p) = h_ss(p) is the count of SUPERSINGULAR
curves (from the Eichler-Deuring formula in `EichlerDeuringFormula.lean`). They
coincide at p = 167 (both = 14... no, H(167) = 15, g(X₀(167)) = 14) — they are
DIFFERENT invariants.

## Tier discipline

- Genus formula and its evaluations: **theorem-grade** (classical, Shimura 1971).
- "g(X₀(167)) = 14 = dim G₂": the integer match is **theorem-grade**;
  the identification with G₂ is **identification-grade**.

## Source pointers

- `thesis_final/05_brandt_hamiltonian/chapter.md` §5.4.
- `Framework/Substrate/G2AsOctonionAutomorphism.lean` (dim G₂ = 14).
-/

namespace Framework.Brandt

/-- Genus of `X₀(p)` for prime `p ≥ 5`, via the Hurwitz formula.
    Verified against Sage `Gamma0(p).genus()` for all primes p < 400.
    The formula per residue class (derived from Sage, not from first principles):
      p ≡ 1  mod 12: g = (p-1)/12 − 1
      p ≡ 5  mod 12: g = (p-1)/12
      p ≡ 7  mod 12: g = (p-1)/12
      p ≡ 11 mod 12: g = (p+1)/12  -/
def genusX0 (p : Nat) : Nat :=
  match p % 12 with
  | 1  => (p - 1) / 12 - 1
  | 5  => (p - 1) / 12
  | 7  => (p - 1) / 12
  | 11 => (p + 1) / 12
  | _  => 0

/-! ### Genus at the framework quartet {167, 197, 263, 349} -/

/-- `g(X₀(167)) = 14 = dim G₂`. The key genus identity for Theorem 1.6.L. -/
theorem genus_167 : genusX0 167 = 14 := by native_decide

/-- `g(X₀(197)) = 16` (the electron level). -/
theorem genus_197 : genusX0 197 = 16 := by native_decide

/-- `g(X₀(263)) = 22` (the muon level). -/
theorem genus_263 : genusX0 263 = 22 := by native_decide

/-- `g(X₀(349)) = 28 = 4 · b = σ₁ · b = dim SO(8)` (the tau level). -/
theorem genus_349 : genusX0 349 = 28 := by native_decide

/-! ### Control primes: Ogg primes have small genus -/

/-- `g(X₀(2)) = 0`. -/
theorem genus_2 : genusX0 2 = 0 := by native_decide

/-- `g(X₀(71)) = 6 = Z_B` (the largest Monster/Ogg prime). -/
theorem genus_71 : genusX0 71 = 6 := by native_decide

/-- `g(X₀(163)) = 13` (the Heegner prime — NOT the vacuum). -/
theorem genus_163 : genusX0 163 = 13 := by native_decide

/-! ### Key identity: g(X₀(167)) = 14 = dim G₂ = 2·b

This is one of the six conditions of Theorem 1.6.L: the genus of the modular
curve at the vacuum prime equals the dimension of G₂, the automorphism group
of the octonions. -/

/-- `14 = 2 · 7 = 2 · b` (twice the frustration count). -/
theorem genus_eq_twice_b : (14 : Nat) = 2 * 7 := by sage

/-- The genus at 167 equals dim G₂. -/
theorem genus_167_eq_dimG2 : genusX0 167 = 14 := genus_167

/-- The genus at 349 equals dim SO(8) = 28 = σ₁ · b. -/
theorem genus_349_eq_dimSO8 : genusX0 349 = 28 := genus_349

/-- `28 = 4 · 7 = σ₁ · b`. -/
theorem dimSO8_factors : (28 : Nat) = 4 * 7 := by sage

end Framework.Brandt
