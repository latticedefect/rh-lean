-- GENERATED statement from intake/raw/plans_2026-11-03/fill/FillM8.lean@b1c6344f (lines 1-21, 967-2762; commit b1c6344f, FillM8 Parts 1-6 (Part 0, lines 22-966, is a verbatim copy of es_tower/EsTower.lean, imported instead)) :: RH.Plans.FillM8.BrandtCert.lap_gap_two
-- (intake copy intake/raw/plans_2026-11-03/fill/FillM8.lean; laid out at the pin as module Plans.Nov03.FillM8 = config preamble + lines 1-21, 967-2762 of the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit37 (Stage 2 spans; namespaces `RH.Plans.FillM8` -> `RH.FillM8`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_FillM8_BrandtCert_lap_gap_two
import Definitions.Def_RH_Tower_EsTower
import Definitions.Def_RH_Tower_FillM8
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Defs

namespace RH.FillM8.BrandtCert

section
open scoped RealInnerProductSpace
open Matrix RH.EsTower RH.CascadeBridge RH.WeilCS
variable {n : ℕ} (c : BrandtCert n) {q : ℕ}

/-- On vectors with coordinate sum zero, the Laplacian form of a good certificate dominates (3 − 2√2) times the mass-weighted squared norm. Proof path: rh_of_cascadeBridge (a cascade bridge, a family of finite levels satisfying the Hodge hypothesis with exhausting linear maps, implies RH) — spectral gap 3 − 2√2 on degree-zero classes. -/
@[blueprint "thm:rh-fillm8-brandtcert-lap-gap-two"]
theorem lap_gap_two (hq : q.Prime) (hq2 : q ≠ 2) (hg : c.Good q) (r : RamCert n) (hr : r.Good c)
    (x : Fin n → ℝ) (hx : ∑ i, x i = 0) :
    (((2 : ℕ) : ℝ) + 1 - 2 * Real.sqrt 2) * ∑ i, x i ^ 2 / (c.toLevelData hq hq2 hg).m i
      ≤ x ⬝ᵥ (lap (c.toLevelData hq hq2 hg).m (((2 : ℕ) : ℝ) + 1) ((c.toLevelData hq hq2 hg).B 2) *ᵥ x) := by p2m_exact_reverting @P2MW.S_RH_FillM8_BrandtCert_lap_gap_two.solution

end

end RH.FillM8.BrandtCert
