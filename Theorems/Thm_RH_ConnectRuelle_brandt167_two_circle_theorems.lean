-- GENERATED statement from intake/raw/plans_2026-11-01/ruelle/Ising167.lean@3fa75e06 (whole file; commit 3fa75e06, Lee-Yang and Ihara on the 167 graph) :: RH.ConnectRuelle.brandt167_two_circle_theorems
-- (intake copy intake/raw/plans_2026-11-01/ruelle/Ising167.lean; laid out at the pin as module Plans.Nov01.Ruelle.Ising167 = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit35 (Stage 2 spans; namespaces `ClassicalRH.LeeYang` -> `RH.Ruelle`, `ClassicalRH.BrandtData` -> `RH.Ruelle.BrandtData`, `RHClose.PrimonFerromagnet` -> `RH.Ruelle.PrimonFerromagnet`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_ConnectRuelle_brandt167_two_circle_theorems
import Definitions.Def_RH_LeeYangDoors_Ising167
import Definitions.Def_RH_Ruelle_Brandt167
import Definitions.Def_RH_Thesis_Ramanujan167
import Mathlib.Algebra.Group.Action.Pi
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.GroupWithZero.Hom
import Mathlib.Algebra.Notation.Pi.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Defs

namespace RH.ConnectRuelle

noncomputable section
open Complex RH.Ruelle.Brandt167 RH.Thesis.Ramanujan167 Matrix

/-- Both hold: the Lee–Yang circle theorem, that for every `β > 0` the zeros of the one-variable Ising partition function with coupling `Jmass` lie on `‖z‖ = 1`; and the Ihara circle theorem, that for every real eigenvalue `lam` of `brandt167` with real eigenvector `v ≠ 0` orthogonal to `mass167`, every root `u` of `2u² - lam u + 1` has `normSq u = 1/2`. -/
@[blueprint "thm:rh-connectruelle-brandt167-two-circle-theorems"]
theorem brandt167_two_circle_theorems :
    (∀ β : ℝ, 0 < β → ∀ z : ℂ, isingZ_diag 15 Jmass β z = 0 → ‖z‖ = 1) ∧
    (∀ (v : Fin 15 → ℝ) (lam : ℝ), brandt167.map (Int.cast : ℤ → ℝ) *ᵥ v = lam • v →
      (fun i => (mass167 i : ℝ)) ⬝ᵥ v = 0 → v ≠ 0 →
      ∀ u : ℂ, 2 * u ^ 2 - lam * u + 1 = 0 → Complex.normSq u = 1 / 2) := by p2m_exact_reverting @P2MW.S_RH_ConnectRuelle_brandt167_two_circle_theorems.solution

end

end RH.ConnectRuelle
