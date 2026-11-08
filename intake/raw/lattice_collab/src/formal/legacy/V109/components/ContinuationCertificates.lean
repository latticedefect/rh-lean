import Mathlib

/-! Compile after the existing Generations/Octavians24.lean definitions.
These certificates check the concrete witnesses against the project's actual
integer multiplication table. Statements about the log torus, algebraic
integrality, and the universal selection rule are proved on paper in REPORT.md;
they are not claimed to be formalized by this finite certificate file. -/

namespace Generations.V109

def fieldConjZ (u : Fin 8 → ℤ) : Fin 8 → ℤ :=
  ![u 0, u 1, u 2, u 3, -u 4, -u 5, -u 6, -u 7]

def octConjZ (u : Fin 8 → ℤ) : Fin 8 → ℤ :=
  ![u 0, -u 1, -u 2, -u 3, -u 4, -u 5, -u 6, -u 7]

-- Energy witness: all vectors here are 12 times their field elements.
def energyX : Fin 8 → ℤ := ![0, 6, 0, 0, 0, 0, 0, 6]
def energyY : Fin 8 → ℤ := ![0, 0, 12, 0, 0, -12, 0, 0]
def energyW : Fin 8 → ℤ := ![0, 0, 12, -6, -12, 18, 0, 0]

theorem energy_inputs :
    normZ energyX = 144 * 2 ∧ normZ energyY = 144 * 5 ∧
    fieldZ energyX (fieldConjZ energyX) = ![288, 0, 0, 0, 0, 0, 0, 0] ∧
    fieldZ energyY (fieldConjZ energyY) = ![720, 0, 0, 0, 0, 0, 0, 0] := by decide

theorem energy_product :
    starZ energyX energyY = (fun i => 12 * energyW i) ∧
    normZ energyW = 144 * 10 ∧
    fieldZ energyW (fieldConjZ energyW) = ![1440, -864, 0, 0, 0, 0, 0, 0] := by decide

-- z=10-6√2; z/g(z)=(43-30√2)/7 has nonintegral field trace 172/7.
theorem energy_ratio_certificate :
    fieldZ ![43, -30, 0, 0, 0, 0, 0, 0] ![10, 6, 0, 0, 0, 0, 0, 0] =
      ![70, -42, 0, 0, 0, 0, 0, 0] ∧
    ¬ (7 : ℤ) ∣ 172 := by decide

-- Associator witness: x0 and x1 are scaled by 3; y,z are unscaled.
def assocX0 : Fin 8 → ℤ := ![0, 3, 0, 0, 0, 0, 0, 0]
def assocX1 : Fin 8 → ℤ := ![0, 0, 2, 0, 0, 0, 0, 1]
def assocY : Fin 8 → ℤ := ![1, 0, 0, 0, 0, 1, 0, 0]
def assocZ : Fin 8 → ℤ := ![1, 0, 0, 0, 2, 0, 0, 0]
def assocL (x : Fin 8 → ℤ) := starZ (starZ x assocY) assocZ
def assocR (x : Fin 8 → ℤ) := starZ x (starZ assocY assocZ)

theorem associator_inputs :
    normZ assocX0 = 18 ∧ normZ assocX1 = 18 ∧
    normZ assocY = 3 ∧ normZ assocZ = 5 ∧
    fieldZ assocX0 (fieldConjZ assocX0) = ![18, 0, 0, 0, 0, 0, 0, 0] ∧
    fieldZ assocX1 (fieldConjZ assocX1) = ![18, 0, 0, 0, 0, 0, 0, 0] ∧
    fieldZ assocY (fieldConjZ assocY) = ![3, 0, 0, 0, 0, 0, 0, 0] ∧
    fieldZ assocZ (fieldConjZ assocZ) = ![5, 0, 0, 0, 0, 0, 0, 0] := by decide

-- octB contains 12 times the octavian basis. 4*assocXk is 12*xk.
def residueWitness : Fin 8 → ℤ := ![0, -2, 2, 11, -1, -45, -28, -26]
theorem associator_same_residue : ∀ i : Fin 8,
    4 * (assocX1 i - assocX0 i) = 2 * sum8 (fun j => residueWitness j * octB j i) := by decide

theorem associator_first : assocL assocX0 = assocR assocX0 := by decide

theorem associator_second :
    normZ (assocL assocX1) = 270 ∧ normZ (assocR assocX1) = 270 ∧
    normZ (fun i => assocL assocX1 i - assocR assocX1 i) = 576 ∧
    starZ (assocL assocX1) (octConjZ (assocR assocX1)) =
      ![-18, 72, 0, 0, -144, 144, 0, 0] := by decide

-- 2*b3 = 4-√2-√6. Its relative norm to Q(√3) is 4*(2-√3).
theorem fused_relative_norm :
    fieldZ ![4, -1, 0, -1, 0, 0, 0, 0] ![4, 1, 0, 1, 0, 0, 0, 0] =
      ![8, 0, -4, 0, 0, 0, 0, 0] := by decide

#print axioms energy_inputs
#print axioms energy_product
#print axioms energy_ratio_certificate
#print axioms associator_inputs
#print axioms associator_same_residue
#print axioms associator_first
#print axioms associator_second
#print axioms fused_relative_norm

end Generations.V109
