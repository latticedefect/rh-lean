-- GENERATED definitions from intake/raw/plans_2026-10-31/leeyang_hurwitz/LeeYangHurwitz.lean@be2d7c2 (namespace RH.LeeYangHurwitz) :: RH.LeeYangHurwitz.stage
-- (intake copy intake/raw/plans_2026-10-31/leeyang_hurwitz/LeeYangHurwitz.lean; laid out at the pin as module Plans.Oct31.LeeYangHurwitz = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit12 (Stage 2 spans; namespaces `EulerProbe` -> `RH.Euler`, `ZetaPoleDoor` -> `RH.DeepRH`).
-- Do not edit; frozen at Gate A.
import Definitions.Def_RH_PhotonRenorm_HeckePoly
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Order.Filter.Basic

namespace RH.LeeYangHurwitz

open Filter RH.PhotonRenorm

/-- The Lee–Yang stages: inverse products of squeezed Hecke sites. -/
noncomputable def stage (a : ℕ → ℝ) (N : ℕ) (s : ℂ) : ℂ := ∏ p ∈ N.primesBelow, (heckePoly (a p) p s)⁻¹

end RH.LeeYangHurwitz
