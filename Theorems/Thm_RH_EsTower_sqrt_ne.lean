-- GENERATED statement from intake/raw/plans_2026-11-02/es_tower/EsTower.lean@37fa95b3 (whole file; commit 37fa95b3, the Eichler-Shimura tower data and its Ramanujan, Hodge and pencil lemmas) :: RH.EsTower.sqrt_ne
-- (intake copy intake/raw/plans_2026-11-02/es_tower/EsTower.lean; laid out at the pin as module Plans.Nov02.EsTower = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit37 (Stage 2 spans; namespaces `RH.Plans.FillM8` -> `RH.FillM8`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_EsTower_sqrt_ne
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Defs

namespace RH.EsTower

section
open scoped RealInnerProductSpace
open Matrix
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable (m : ι → ℝ) (hm : ∀ i, 0 < m i) (B : Matrix ι ι ℝ) (μ : ℝ)

include hm in
/-- For `m i > 0`, `Real.sqrt (m i) ≠ 0`. Proof path: ramanujan chain — spectral: eigenvalues on s-perp in [-b,b] bound the form / norm -/
@[blueprint "thm:rh-estower-sqrt-ne"]
theorem sqrt_ne (i : ι) : Real.sqrt (m i) ≠ 0 := by p2m_exact_reverting @P2MW.S_RH_EsTower_sqrt_ne.solution

end

end RH.EsTower
