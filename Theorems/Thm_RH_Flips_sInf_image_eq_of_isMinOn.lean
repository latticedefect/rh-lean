-- GENERATED statement from intake/raw/plans_2026-11-01/flips/Flips.lean@0c52d23a (whole file; commit 0c52d23a, dilation-Galerkin reduction of widen_core) :: RH.Flips.sInf_image_eq_of_isMinOn
-- (intake copy intake/raw/plans_2026-11-01/flips/Flips.lean; laid out at the pin as module Plans.Nov01.Flips = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit42 (Stage 2 spans; namespaces `ConnesVS` -> `RH.ConnesVS`, `Doubling` -> `RH.Doubling`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Flips_sInf_image_eq_of_isMinOn
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Defs
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.Order.Filter.Extr
import Mathlib.Order.SetNotation

namespace RH.Flips

section
open Matrix
variable {ι : Type*} [Fintype ι]

/-- If `x ∈ S` is a minimiser of `f` on `S`, then `sInf (f '' S) = f x`. Proof path: widen_core (positivity of the Weil form at level n ≥ 2 on windows of level n+1 with vanishing pole moment, given photon-free positivity at level n) — the principle that along a continuous path of symmetric matrices, definiteness on the orthogonal complement of c is lost only through degeneracy. -/
@[blueprint "thm:rh-flips-sinf-image-eq-of-isminon"]
theorem sInf_image_eq_of_isMinOn {β : Type*} {f : β → ℝ} {S : Set β} {x : β} (hx : x ∈ S)
    (hmin : IsMinOn f S x) : sInf (f '' S) = f x := by p2m_exact_reverting @P2MW.S_RH_Flips_sInf_image_eq_of_isMinOn.solution

end

end RH.Flips
