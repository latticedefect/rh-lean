-- GENERATED definitions from intake/raw/plans_2026-11-01/thesis_xi/CasimirMoments.lean@01dd1d1 (whole file, lines 1-254: the closing #print axioms lines left out; from new-physics thesis_final/16_riemann_hypothesis/lean_rh_final/RHClose/CasimirMoments.lean @ new-physics d2df593fa; namespaces renamed) :: RHClose.CasimirMoments.atom, RHClose.CasimirMoments.momentTerm, RHClose.CasimirMoments.moment, RHClose.CasimirMoments.finiteMoment, RHClose.CasimirMoments.hankel, RHClose.CasimirMoments.cone
-- (intake copy intake/raw/plans_2026-11-01/thesis_xi/CasimirMoments.lean; laid out at the pin as module Plans.Nov01.CasimirMoments = config preamble + lines 1-254 of the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit24 (Stage 2 spans; namespaces `RiemannHypothesis` -> `RH.Thesis`, `RHClose` -> `RH.Thesis`).
-- Do not edit; frozen at Gate A.
import Definitions.Def_RH_Thesis_GraphCasimir
import Definitions.Def_RH_Thesis_Hadamard
import Definitions.Def_RH_Thesis_Xi
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Finset.Defs
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.FunLike.Equiv
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Defs
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.Logic.Equiv.Defs
import Mathlib.Order.Filter.Basic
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
import Mathlib.Topology.Algebra.InfiniteSum.Defs
import Mathlib.Topology.Algebra.InfiniteSum.SummationFilter
import Mathlib.Topology.Defs.Filter
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UniformSpace.Defs

namespace RH.Thesis.CasimirMoments

noncomputable section
open RH.Thesis RH.Thesis.Xi RH.Thesis.GraphCasimir

/-- The atom of a zero. -/
def atom (C₀ : ℝ) (u : XiZeros) : ℂ := (casimir u.val - C₀)⁻¹

end

end RH.Thesis.CasimirMoments

namespace RH.Thesis.CasimirMoments

noncomputable section
open RH.Thesis RH.Thesis.Xi RH.Thesis.GraphCasimir

/-- The `k`-th moment term of a zero. -/
def momentTerm (C₀ : ℝ) (k : ℕ) (u : XiZeros) : ℂ :=
  (xiDivisor u.val : ℂ) * atom C₀ u ^ (k + 1)

end

end RH.Thesis.CasimirMoments

namespace RH.Thesis.CasimirMoments

noncomputable section
open RH.Thesis RH.Thesis.Xi RH.Thesis.GraphCasimir

/-- The Casimir resolvent moment `m_k = ½ ∑_ρ m_ρ r_ρ^{k+1}`. -/
def moment (C₀ : ℝ) (k : ℕ) : ℂ := (1 / 2 : ℂ) * ∑' u : XiZeros, momentTerm C₀ k u

end

end RH.Thesis.CasimirMoments

namespace RH.Thesis.CasimirMoments

noncomputable section
open RH.Thesis RH.Thesis.Xi RH.Thesis.GraphCasimir

/-- Moments truncated to a finite set of zeros. -/
def finiteMoment (C₀ : ℝ) (S : Finset XiZeros) (k : ℕ) : ℂ :=
  (1 / 2 : ℂ) * ∑ u ∈ S, momentTerm C₀ k u

end

end RH.Thesis.CasimirMoments

namespace RH.Thesis.CasimirMoments

noncomputable section
open RH.Thesis RH.Thesis.Xi RH.Thesis.GraphCasimir

/-- The `h × h` Hankel matrix of a moment sequence. -/
def hankel (m : ℕ → ℂ) (h : ℕ) : Matrix (Fin h) (Fin h) ℂ :=
  Matrix.of fun i j => m ((i : ℕ) + (j : ℕ))

end

end RH.Thesis.CasimirMoments

namespace RH.Thesis.CasimirMoments

noncomputable section
open RH.Thesis RH.Thesis.Xi RH.Thesis.GraphCasimir
open Filter Topology

/-- The closed cone of nonnegative reals inside `ℂ`. -/
def cone : Set ℂ := {z | z.im = 0 ∧ 0 ≤ z.re}

end

end RH.Thesis.CasimirMoments
