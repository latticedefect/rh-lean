-- GENERATED definitions from intake/raw/plans_2026-11-01/ruelle/LeeYangFamily.lean@3fa75e06 (whole file; commit 3fa75e06, xi as a Lee-Yang limit of Ising partition functions) :: RH.ConnectRuelle.wFug, RH.ConnectRuelle.wZ, RH.ConnectRuelle.XiIsLeeYangLimit
-- (intake copy intake/raw/plans_2026-11-01/ruelle/LeeYangFamily.lean; laid out at the pin as module Plans.Nov01.Ruelle.LeeYangFamily = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit35 (Stage 2 spans; namespaces `ClassicalRH.LeeYang` -> `RH.Ruelle`, `ClassicalRH.BrandtData` -> `RH.Ruelle.BrandtData`, `RHClose.PrimonFerromagnet` -> `RH.Ruelle.PrimonFerromagnet`).
-- Do not edit; frozen at Gate A.
import Definitions.Def_RH_LeeYangDoors_RealZeroDoor
import Definitions.Def_RH_Ruelle_NSpinFull
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.Order.Filter.AtTopBot.Defs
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
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UniformSpace.Defs
import Mathlib.Topology.UniformSpace.LocallyUniformConvergence

namespace RH.ConnectRuelle

noncomputable section
open Complex Filter Topology RH.Ruelle.NSpinFull RH.ConnectLeeYang

/-- Fugacities `e^{i sigma w_i t}`. -/
def wFug {n : ℕ} (σ : ℝ) (ω : Fin n → ℝ) (t : ℂ) : Fin n → ℂ :=
  fun i => Complex.exp (I * ((σ * ω i : ℝ) : ℂ) * t)

end

end RH.ConnectRuelle

namespace RH.ConnectRuelle

noncomputable section
open Complex Filter Topology RH.Ruelle.NSpinFull RH.ConnectLeeYang

/-- `c * e^{-i sigma Omega t / 2} * Z(e^{i sigma w_i t})`, `Omega = sum w_i`.  The phase is the one that makes the
function real on the real axis (the thesis's uncentered "typed" version is refuted by `TypedDoorUnsatisfiable`). -/
def wZ (n : ℕ) (J : Fin n → Fin n → ℝ) (β σ : ℝ) (ω : Fin n → ℝ) (c : ℂ) (t : ℂ) : ℂ :=
  c * Complex.exp (-(I * ((σ * ∑ i, ω i : ℝ) : ℂ) * t / 2)) * isingZ n J β (wFug σ ω t)

end

end RH.ConnectRuelle

namespace RH.ConnectRuelle

noncomputable section
open Complex Filter Topology RH.Ruelle.NSpinFull RH.ConnectLeeYang

/-- The hypothesis of `rh_of_leeYang_ising_approximants`, as a `Prop`: **`Ξ` is a locally uniform limit of centered
ferromagnetic Ising partition functions** (real symmetric `J ≥ 0`, `β > 0`, site weights `ω_i > 0`, scale `σ > 0`,
constants `c ≠ 0`).  This is the exact input still missing; it is RH-strength (it implies RH, and is not known from RH). -/
def XiIsLeeYangLimit : Prop :=
  ∃ (n : ℕ → ℕ) (J : ∀ k, Fin (n k) → Fin (n k) → ℝ) (β σ : ℕ → ℝ) (ω : ∀ k, Fin (n k) → ℝ) (c : ℕ → ℂ),
    (∀ k, 0 < β k) ∧ (∀ k i j, 0 ≤ J k i j) ∧ (∀ k i j, J k i j = J k j i) ∧ (∀ k, 0 < σ k) ∧
    (∀ k i, 0 < ω k i) ∧ (∀ k, c k ≠ 0) ∧
    TendstoLocallyUniformly (fun k t => wZ (n k) (J k) (β k) (σ k) (ω k) (c k) t) xiLine atTop

end

end RH.ConnectRuelle
