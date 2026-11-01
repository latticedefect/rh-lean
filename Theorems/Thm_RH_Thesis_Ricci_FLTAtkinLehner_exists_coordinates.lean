-- GENERATED statement from intake/raw/plans_2026-10-31/ricci/FLTAtkinLehner.lean@6299256 (namespace RH.Thesis.Ricci.FLTAtkinLehner; lines 914-1668, Part II; its copies of the FLT files and of CMOrders.lean left out) :: RH.Thesis.Ricci.FLTAtkinLehner.exists_coordinates
-- (intake copy intake/raw/plans_2026-10-31/ricci/FLTAtkinLehner.lean; laid out at the pin as module Plans.Oct31.FLTAtkinLehner = config preamble + lines 914-1668 of the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit17 (Stage 2 spans; namespaces `CFSG` -> `RH.CFSG`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Thesis_Ricci_FLTAtkinLehner_exists_coordinates
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Module.NatInt
import Mathlib.Algebra.Module.Submodule.Defs
import Mathlib.Algebra.Module.Submodule.Lattice
import Mathlib.Algebra.Quaternion
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Algebra.Ring.Rat
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.Rat.Defs
import Mathlib.Data.SetLike.Basic
import Mathlib.LinearAlgebra.Span.Defs
import Mathlib.Order.Notation
import Mathlib.RingTheory.Finiteness.Defs

namespace RH.Thesis.Ricci.FLTAtkinLehner

section
open scoped Quaternion
open _root_.QuaternionAlgebra

/-- A `ℤ`-lattice in a `ℚ`-vector space is the set of vectors with integral coordinates in a `ℚ`-basis. -/
@[blueprint "thm:thesis-ricci-fltatkinlehner-exists-coordinates"]
theorem exists_coordinates {D : Type} [AddCommGroup D] [Module ℚ D] (Λ : Submodule ℤ D) (hfg : Λ.FG)
    (hspan : Submodule.span ℚ (Λ : Set D) = ⊤) :
    ∃ (ι : Type) (_ : Fintype ι) (φ : ι → D →ₗ[ℚ] ℚ), ∀ z : D, z ∈ Λ ↔ ∀ i, ∃ n : ℤ, φ i z = n := by p2m_exact_reverting @P2MW.S_RH_Thesis_Ricci_FLTAtkinLehner_exists_coordinates.solution

end

end RH.Thesis.Ricci.FLTAtkinLehner
