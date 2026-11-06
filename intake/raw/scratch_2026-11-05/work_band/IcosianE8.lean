import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Data.Matrix.Mul

/-!
# The icosian ring is E8 (certificate)

The icosians: the ℤ-span of the 120 unit quaternions of `(−1,−1)` over `ℚ(√5)` (the 600-cell, H4). A ℤ-basis, written in the
ℚ-basis `{1, φ} × {1, i, j, k}` and doubled (`Bz`, rows), was computed in Sage from the 120 units (HNF). The golden-twisted
norm `N(Σ (a_t + b_t φ) e_t) = Σ_t [(a_t + b_t)² + b_t²]` (the reduced norm `α + β√5 ↦ α + β`) has, on the doubled
coordinates, the form matrix `Qf` (blocks `[[1,1],[1,2]]`), so the Gram matrix `G` of the basis satisfies `4·(G/2) = ...`,
i.e. `2 • G = Bz * Qf * Bzᵀ`. Then `Uᵀ G U` is the E8 Cartan matrix with `U` invertible over ℤ (`U * V = 1`).
-/

namespace IcosianE8

open Matrix

def Bz : Matrix (Fin 8) (Fin 8) ℤ := !![1, 0, 0, 0, 0, 1, 1, 1; 0, 1, 0, 0, 1, 1, 1, 0; 0, 0, 1, 0, 1, 1, 0, 1; 0, 0, 0, 1, 1, 0, 1, 1; 0, 0, 0, 0, 2, 0, 0, 0; 0, 0, 0, 0, 0, 2, 0, 0; 0, 0, 0, 0, 0, 0, 2, 0; 0, 0, 0, 0, 0, 0, 0, 2]
def G : Matrix (Fin 8) (Fin 8) ℤ := !![4, 3, 3, 3, 1, 2, 2, 3; 3, 4, 3, 2, 2, 3, 1, 1; 3, 3, 4, 3, 2, 3, 1, 2; 3, 2, 3, 4, 1, 1, 2, 3; 1, 2, 2, 1, 2, 2, 0, 0; 2, 3, 3, 1, 2, 4, 0, 0; 2, 1, 1, 2, 0, 0, 2, 2; 3, 1, 2, 3, 0, 0, 2, 4]
def U : Matrix (Fin 8) (Fin 8) ℤ := !![0, 0, 0, 0, 0, 1, 0, -2; 0, 0, 0, 0, 0, -1, 1, 1; 0, 1, 0, 0, 1, -2, 0, 0; 0, -1, 1, 0, -1, 1, 0, 0; 0, -1, -1, 1, 0, 1, -1, 0; 0, 0, 0, 0, -1, 1, 0, 0; 1, 0, -1, 0, 1, -1, 0, 0; -1, 0, 0, 0, 0, 0, 0, 1]
def V : Matrix (Fin 8) (Fin 8) ℤ := !![-1, 0, -1, -1, 0, -1, -1, -2; -1, 0, -1, -2, 0, -1, -2, -2; -1, 0, -1, -1, 0, -2, -2, -2; -1, 1, -1, -2, 1, -2, -3, -3; -1, 0, -2, -2, 0, -3, -2, -2; -1, 0, -2, -2, 0, -2, -2, -2; 0, 1, -1, -1, 0, -1, -1, -1; -1, 0, -1, -1, 0, -1, -1, -1]

/-- the golden-twisted norm form on the coordinates `(a₀, b₀, a₁, b₁, a₂, b₂, a₃, b₃)` -/
def Qf : Matrix (Fin 8) (Fin 8) ℤ := !![1, 1, 0, 0, 0, 0, 0, 0; 1, 2, 0, 0, 0, 0, 0, 0; 0, 0, 1, 1, 0, 0, 0, 0;
  0, 0, 1, 2, 0, 0, 0, 0; 0, 0, 0, 0, 1, 1, 0, 0; 0, 0, 0, 0, 1, 2, 0, 0; 0, 0, 0, 0, 0, 0, 1, 1; 0, 0, 0, 0, 0, 0, 1, 2]

/-- the E8 Cartan matrix (Bourbaki numbering) -/
def E8 : Matrix (Fin 8) (Fin 8) ℤ := !![2, 0, -1, 0, 0, 0, 0, 0; 0, 2, 0, -1, 0, 0, 0, 0; -1, 0, 2, -1, 0, 0, 0, 0;
  0, -1, -1, 2, -1, 0, 0, 0; 0, 0, 0, -1, 2, -1, 0, 0; 0, 0, 0, 0, -1, 2, -1, 0; 0, 0, 0, 0, 0, -1, 2, -1;
  0, 0, 0, 0, 0, 0, -1, 2]

/-- the Gram matrix is the golden-twisted norm form on the icosian basis -/
theorem gram_eq : (2 : ℤ) • G = Bz * Qf * Bzᵀ := by decide

/-- the icosian lattice is E8 -/
theorem icosian_isometric_E8 : Uᵀ * G * U = E8 := by decide

/-- the change of basis is unimodular -/
theorem U_mul_V : U * V = 1 := by decide

end IcosianE8

#print axioms IcosianE8.gram_eq
#print axioms IcosianE8.icosian_isometric_E8
#print axioms IcosianE8.U_mul_V
