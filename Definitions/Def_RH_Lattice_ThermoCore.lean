-- GENERATED definitions from intake/raw/plans_2026-10-31/thermo_47/Core.lean@029fda21 (whole file; commit 029fda21, Thermo47 core: Ihara / photon-gap block and numerology) :: Thermo47.lucas, Thermo47.cheb, Thermo47.photonNorm
-- (intake copy intake/raw/plans_2026-10-31/thermo_47/Core.lean; laid out at the pin as module Plans.Oct31.ThermoCore = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit40 (Stage 2 spans; namespaces `RH.Plans.GoldenDigamma` -> `RH.GoldenDigamma`, `RH.Plans.Hammer.WeilCohnElkies` -> `RH.Hammer.WeilCohnElkies`).
-- Do not edit; frozen at Gate A.
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Real.Basic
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

namespace Thermo47

section
open Real

/-- Lucas numbers `L₀ = 2, L₁ = 1`. -/
def lucas : ℕ → ℤ
  | 0 => 2
  | 1 => 1
  | n + 2 => lucas (n + 1) + lucas n

end

end Thermo47

namespace Thermo47

section
open Real

/-- The Chebyshev doubling orbit `c₀ ↦ c₀² − 2` (the Hecke `T₄ = T₂² − 2` clock of the source). -/
def cheb (c₀ : ℤ) : ℕ → ℤ
  | 0 => c₀
  | k + 1 => cheb c₀ k ^ 2 - 2

end

end Thermo47

namespace Thermo47

section
open Real

/-- The normalised photon eigenvalue of the power-sum operator `P_e(ℓ)` (eigenvalue `ℓᵉ + 1`, divided by `ℓ^{e/2}`). -/
noncomputable def photonNorm (ℓ e : ℕ) : ℝ := ((ℓ : ℝ) ^ e + 1) / (Real.sqrt ℓ) ^ e

end

end Thermo47
