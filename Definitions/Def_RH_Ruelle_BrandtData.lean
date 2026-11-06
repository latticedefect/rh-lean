-- GENERATED definitions from intake/raw/plans_2026-11-01/ruelle/BrandtData.lean@3fa75e06 (whole file; commit 3fa75e06, the level-167 Brandt data) :: ClassicalRH.BrandtData.B167, ClassicalRH.BrandtData.orbitA_kernel, ClassicalRH.BrandtData.eichlerWeights, ClassicalRH.BrandtData.D167
-- (intake copy intake/raw/plans_2026-11-01/ruelle/BrandtData.lean; laid out at the pin as module Plans.Nov01.Ruelle.BrandtData = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit34 (Stage 2 spans; namespaces `ClassicalRH.LeeYang` -> `RH.Ruelle`, `ClassicalRH.BrandtData` -> `RH.Ruelle.BrandtData`).
-- Do not edit; frozen at Gate A.
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Matrix.Diagonal
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Convert
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Set
import Mathlib.Tactic.SimpRw

namespace RH.Ruelle.BrandtData

section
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

end

end RH.Ruelle.BrandtData

namespace RH.Ruelle.BrandtData

section
open Matrix

/-- The orbit-a kernel vector `w ∈ ℤ¹⁵`.

    This is a primitive integer vector (gcd of entries = 1) lying in the kernel
    of `B₂(167)² + B₂(167) − I`, witnessing that the orbit-a polynomial
    T² + T − 1 kills an integral eigendirection of B₂(167).

    Derivation: column 4 of Q₁₂(B₂(167)) divided by gcd 8, where
    charpoly(B₂(167)) = (T² + T − 1) · Q₁₂(T). -/
def orbitA_kernel : Fin 15 → ℤ :=
  ![0, 0, 0, 0, -7, 0, 7, -17, 17, 0, 0, 0, 0, 0, 0]

end

end RH.Ruelle.BrandtData

namespace RH.Ruelle.BrandtData

section
open Matrix

/-- Eichler / monodromy weights `w : Fin 15 → ℤ` at level 167, class order
    matching `B167`. Source: `sage/_out/68_brandt_theta_degree_form.json`,
    `data.monodromy_weights`. -/
def eichlerWeights : Fin 15 → ℤ :=
  ![2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 3, 1, 1, 1]

end

end RH.Ruelle.BrandtData

namespace RH.Ruelle.BrandtData

section
open Matrix

/-- `D167 = diag(w)`, the Eichler-weight diagonal matrix. -/
def D167 : Matrix (Fin 15) (Fin 15) ℤ := Matrix.diagonal eichlerWeights

end

end RH.Ruelle.BrandtData
