import Mathlib

/-! Concrete certificates using the existing Generations/Octavians24.lean
table. Vectors carrying the suffix 12 are multiplied by 12. -/
namespace Generations.V110

def fieldConj (u : Fin 8 → ℤ) : Fin 8 → ℤ :=
  ![u 0, u 1, u 2, u 3, -u 4, -u 5, -u 6, -u 7]

def octConj (u : Fin 8 → ℤ) : Fin 8 → ℤ :=
  ![u 0, -u 1, -u 2, -u 3, -u 4, -u 5, -u 6, -u 7]

def wMinus12 : Fin 8 → ℤ := ![6, -6, 8, 2, 0, 0, 2, 4]
def wPlus12 : Fin 8 → ℤ := ![0, -3, 10, -1, -6, 3, -4, -1]
def coordsMinus : Fin 8 → ℤ := ![1, -2, 4, 20, -2, -81, -51, -47]
def coordsPlus : Fin 8 → ℤ := ![0, -1, 5, 21, -3, -84, -53, -49]

theorem paired_membership : ∀ i : Fin 8,
    wMinus12 i = sum8 (fun j => coordsMinus j * octB j i) ∧
    wPlus12 i = sum8 (fun j => coordsPlus j * octB j i) := by decide

theorem paired_field_values :
    normZ wMinus12 = 432 ∧ normZ wPlus12 = 432 ∧
    fieldZ wMinus12 (fieldConj wMinus12) = ![432, 72, 48, -72, 0, 0, 0, 0] ∧
    fieldZ wPlus12 (fieldConj wPlus12) = ![432, -72, 48, -72, 0, 0, 0, 0] := by decide

-- x is 3 times the actual norm-2 input; y,z are unscaled.
def tripleX3 : Fin 8 → ℤ := ![0, 0, 2, 0, 0, 0, 0, 1]
def tripleY : Fin 8 → ℤ := ![1, 0, 0, 0, 0, 1, 0, 0]
def tripleZ : Fin 8 → ℤ := ![1, 0, 0, 0, 2, 0, 0, 0]
def left3 := starZ (starZ tripleX3 tripleY) tripleZ
def right3 := starZ tripleX3 (starZ tripleY tripleZ)

theorem reassociation_moduli :
    normZ left3 = 270 ∧ normZ right3 = 270 ∧
    fieldZ left3 (fieldConj left3) = ![270, 0, 0, 0, 0, 0, 0, 0] ∧
    fieldZ right3 (fieldConj right3) = ![270, 144, 0, 0, 0, 0, 0, 0] := by decide

theorem reassociation_norm_arithmetic :
    ((30:ℤ)^2 - 2*16^2)^2 = 2^4*97^2 ∧ Nat.Prime 97 ∧
    Nat.Prime 241 ∧ Nat.Prime 457 := by norm_num

-- A norm-23 lift has no zero-energy one-step channel; the inverse return
-- still reaches scalar 23 and its ordinary half-radius prime clock.
def x23 : Fin 8 → ℤ := ![2, 1, 0, 0, 3, 2, 0, 0]
theorem sector23_return :
    normZ x23 = 23 ∧
    fieldZ x23 (fieldConj x23) = ![23, 16, 0, 0, 0, 0, 0, 0] ∧
    starZ (octConj x23) x23 = ![23, 0, 0, 0, 0, 0, 0, 0] := by decide

#print axioms paired_membership
#print axioms paired_field_values
#print axioms reassociation_moduli
#print axioms reassociation_norm_arithmetic
#print axioms sector23_return

end Generations.V110
