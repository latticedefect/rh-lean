-- GENERATED definitions from intake/raw/plans_2026-11-01/span/Span.lean@84795f27 (whole file; commit 84795f27, scaffold_Tm167 and free_representation_iff) :: RH.Span.sqrtW167, RH.Span.S2_167
-- (intake copy intake/raw/plans_2026-11-01/span/Span.lean; laid out at the pin as module Plans.Nov01.Span = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit42 (Stage 2 spans; namespaces `ConnesVS` -> `RH.ConnesVS`, `Doubling` -> `RH.Doubling`).
-- Do not edit; frozen at Gate A.
import Definitions.Def_RH_Thesis_BrandtData_Eichler
import Definitions.Def_RH_Thesis_DelignePSD167
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Matrix.Diagonal
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Defs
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
import Mathlib.Topology.Defs.Filter

namespace RH.Span

section
open Matrix Filter Topology
open RH.Thesis

/-- `√wᵢ`, the entrywise square root of the Eichler weights at 167 (thesis `sqrtW167`). -/
noncomputable def sqrtW167 : Fin 15 → ℝ := fun i =>
  Real.sqrt (BrandtData.eichlerWeights i : ℝ)

end

end RH.Span

namespace RH.Span

section
open Matrix Filter Topology
open RH.Thesis

/-- The Eichler-symmetrised Hecke-2 operator at 167, `S₂ = D^{-1/2} B₂(167) D^{1/2}` (thesis `S2_167`). -/
noncomputable def S2_167 : Matrix (Fin 15) (Fin 15) ℝ :=
  Matrix.diagonal (fun i => (sqrtW167 i)⁻¹) * DelignePSD167.B167R * Matrix.diagonal sqrtW167

end

end RH.Span
