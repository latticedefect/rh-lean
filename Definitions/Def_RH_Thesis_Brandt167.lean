-- GENERATED definitions from new-physics thesis_final/16_riemann_hypothesis/lean_rh_final/ClassicalRH/BrandtData.lean@677706748 :: ClassicalRH.BrandtData.B167, ClassicalRH.HeckeComposition.B4
-- (intake copy intake/raw/thesis_rh/lean_rh_final/ClassicalRH/BrandtData.lean; laid out at the pin as module ClassicalRH.BrandtData = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit10 (Stage 2 spans; namespaces `ClassicalRH` -> `RH.Thesis`, `RHClose` -> `RH.Thesis`).
-- Do not edit; frozen at Gate A.
import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.Matrix.Defs

namespace RH.Thesis.BrandtData

open Matrix

/-- The Brandt matrix B₂(167): the 15 × 15 integer matrix encoding the
    Hecke T₂ action on weight-2 modular forms for Γ₀(167).

    Rows and columns are indexed by the 15 right ideal classes of the
    definite quaternion algebra of discriminant 167. The (i,j) entry counts
    ideal-class isomorphisms of degree 2, weighted by automorphism groups.

    Source: `BrandtModule(167).hecke_matrix(2)` in SageMath. -/
def B167 : Matrix (Fin 15) (Fin 15) ℤ :=
  ![![1, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0],
    ![0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0],
    ![0, 0, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 1, 0],
    ![0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0],
    ![0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0],
    ![0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 1],
    ![0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 2, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 1],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1]]

end RH.Thesis.BrandtData

namespace RH.Thesis.HeckeComposition

open Matrix
open RH.Thesis.BrandtData (B167)

/-- `B(4)` — the Hecke T₄ Brandt matrix at level 167. -/
def B4 : Matrix (Fin 15) (Fin 15) ℤ :=
  ![![1, 2, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![1, 2, 0, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 0, 0],
    ![1, 0, 3, 1, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0],
    ![1, 0, 1, 1, 0, 2, 0, 1, 1, 0, 0, 0, 0, 0, 0],
    ![0, 1, 0, 0, 1, 0, 2, 1, 0, 0, 1, 0, 0, 1, 0],
    ![0, 0, 0, 2, 0, 1, 0, 1, 1, 1, 0, 0, 0, 0, 1],
    ![0, 1, 0, 0, 2, 0, 1, 0, 1, 0, 1, 0, 0, 1, 0],
    ![0, 0, 0, 1, 1, 1, 0, 1, 1, 0, 0, 0, 0, 1, 1],
    ![0, 0, 0, 1, 0, 1, 1, 1, 1, 0, 0, 0, 0, 1, 1],
    ![0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 1, 2, 0, 1],
    ![0, 0, 1, 0, 1, 0, 1, 0, 0, 0, 1, 0, 1, 1, 1],
    ![0, 3, 0, 0, 0, 0, 0, 0, 0, 3, 0, 1, 0, 0, 0],
    ![0, 0, 1, 0, 0, 0, 0, 0, 0, 2, 1, 0, 3, 0, 0],
    ![0, 0, 0, 0, 1, 0, 1, 1, 1, 0, 1, 0, 0, 1, 1],
    ![0, 0, 0, 0, 0, 1, 0, 1, 1, 1, 1, 0, 0, 1, 1]]

end RH.Thesis.HeckeComposition
