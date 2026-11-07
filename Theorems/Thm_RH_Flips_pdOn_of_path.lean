-- GENERATED statement from intake/raw/plans_2026-11-01/flips/Flips.lean@0c52d23a (whole file; commit 0c52d23a, dilation-Galerkin reduction of widen_core) :: RH.Flips.pdOn_of_path
-- (intake copy intake/raw/plans_2026-11-01/flips/Flips.lean; laid out at the pin as module Plans.Nov01.Flips = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit42 (Stage 2 spans; namespaces `ConnesVS` -> `RH.ConnesVS`, `Doubling` -> `RH.Doubling`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Flips_pdOn_of_path
import Definitions.Def_RH_DoorsMisc_Flips
import Mathlib.Algebra.Notation.Pi.Defs
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Defs
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.Order.Interval.Set.Defs
import Mathlib.Topology.Constructions
import Mathlib.Topology.Defs.Filter
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UniformSpace.Defs

namespace RH.Flips

section
open Matrix
variable {ι : Type*} [Fintype ι]

/-- Along a continuous path of symmetric matrices with nonzero c, if the form is positive semidefinite on c^⊥ at the start and non-degenerate all along, it is positive definite on c^⊥ all along. Proof path: widen_core (positivity of the Weil form at level n ≥ 2 on windows of level n+1 with vanishing pole moment, given photon-free positivity at level n) — the principle that along a continuous path of symmetric matrices, definiteness on the orthogonal complement of c is lost only through degeneracy. -/
@[blueprint "thm:rh-flips-pdon-of-path"]
theorem pdOn_of_path {a b : ℝ} (A : ℝ → Matrix ι ι ℝ) (c : ℝ → ι → ℝ)
    (hA : ContinuousOn A (Set.Icc a b)) (hc : ContinuousOn c (Set.Icc a b))
    (hsym : ∀ t ∈ Set.Icc a b, (A t)ᵀ = A t) (hc0 : ∀ t ∈ Set.Icc a b, c t ≠ 0)
    (h0 : PSDOn (A a) (c a)) (hnd : ∀ t ∈ Set.Icc a b, NondegOn (A t) (c t)) :
    ∀ t ∈ Set.Icc a b, PDOn (A t) (c t) := by p2m_exact_reverting @P2MW.S_RH_Flips_pdOn_of_path.solution

end

end RH.Flips
