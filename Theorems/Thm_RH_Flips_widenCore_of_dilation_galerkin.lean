-- GENERATED statement from intake/raw/plans_2026-11-01/flips/Flips.lean@0c52d23a (whole file; commit 0c52d23a, dilation-Galerkin reduction of widen_core) :: RH.Flips.widenCore_of_dilation_galerkin
-- (intake copy intake/raw/plans_2026-11-01/flips/Flips.lean; laid out at the pin as module Plans.Nov01.Flips = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit42 (Stage 2 spans; namespaces `ConnesVS` -> `RH.ConnesVS`, `Doubling` -> `RH.Doubling`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Flips_widenCore_of_dilation_galerkin
import Definitions.Def_RH_DoorsMisc_Flips
import Definitions.Def_RH_ConnectWeil
import Definitions.Def_RH_Thesis_WeilForm
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.Order.Filter.AtTopBot.Defs
import Mathlib.Order.Filter.Defs
import Mathlib.Topology.Defs.Filter
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UniformSpace.Defs

namespace RH.Flips

section
open Matrix
open RH.Thesis RH.ConnectWeil
variable {ι : Type*} [Fintype ι]

/-- For `n ≥ 1` and level-2 windows `ψ k`, if every finite Galerkin truncation has continuous non-degenerate dilation path up to `n+1` and the dilated combinations are dense in the stated sense, then `WidenCore n` holds. Proof path: widen_core (positivity of the Weil form at level n ≥ 2 on windows of level n+1 with vanishing pole moment, given photon-free positivity at level n) — nondegeneracy along the dilation path from level 2 to n+1 gives photon-free matrix positivity, span positivity and the widening step. -/
@[blueprint "thm:rh-flips-widencore-of-dilation-galerkin"]
theorem widenCore_of_dilation_galerkin {n : ℕ} (hn : 1 ≤ n) (ψ : ℕ → ℝ → ℝ) (hψ : ∀ k, IsWindow 2 (ψ k))
    (hcont : ∀ N : ℕ, DilationContinuous (fun i : Fin N => ψ i) ((n : ℝ) + 1))
    (hnd : ∀ N : ℕ, NondegAlong (fun i : Fin N => ψ i) ((n : ℝ) + 1))
    (hdense : ∀ g : ℝ → ℝ, IsWindow ((n : ℝ) + 1) g → poleMoment g = 0 →
      ∃ (N : ℕ → ℕ) (v : ∀ k, Fin (N k) → ℝ),
        (∀ k, poleMoment (combo (fun i : Fin (N k) => dilate (σ ((n : ℝ) + 1)) (ψ i)) (v k)) = 0) ∧
        Filter.Tendsto
          (fun k => weilForm (n : ℝ) (combo (fun i : Fin (N k) => dilate (σ ((n : ℝ) + 1)) (ψ i)) (v k)))
          Filter.atTop (nhds (weilForm (n : ℝ) g))) :
    WidenCore n := by p2m_exact_reverting @P2MW.S_RH_Flips_widenCore_of_dilation_galerkin.solution

end

end RH.Flips
