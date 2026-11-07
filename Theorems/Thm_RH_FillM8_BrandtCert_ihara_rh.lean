-- GENERATED statement from intake/raw/plans_2026-11-03/fill/FillM8.lean@b1c6344f (lines 1-21, 967-2762; commit b1c6344f, FillM8 Parts 1-6 (Part 0, lines 22-966, is a verbatim copy of es_tower/EsTower.lean, imported instead)) :: RH.Plans.FillM8.BrandtCert.ihara_rh
-- (intake copy intake/raw/plans_2026-11-03/fill/FillM8.lean; laid out at the pin as module Plans.Nov03.FillM8 = config preamble + lines 1-21, 967-2762 of the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit37 (Stage 2 spans; namespaces `RH.Plans.FillM8` -> `RH.FillM8`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_FillM8_BrandtCert_ihara_rh
import Definitions.Def_RH_Tower_FillM8
import Mathlib.Algebra.Group.Action.Pi
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Notation.Pi.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.FunLike.Equiv
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.Logic.Equiv.Defs

namespace RH.FillM8.BrandtCert

section
open scoped RealInnerProductSpace
open Matrix RH.EsTower RH.CascadeBridge RH.WeilCS
variable {n : ℕ} (c : BrandtCert n) {q : ℕ}

/-- Under the hypotheses of `ramanujan_sq`, every complex root `u` of `2 * u ^ 2 - lam * u + 1 = 0` satisfies `‖u‖ ^ 2 = 1 / 2`. Proof path: rh_of_cascadeBridge (a cascade bridge, a family of finite levels satisfying the Hodge hypothesis with exhausting linear maps, implies RH) — Ihara RH of the level graph, |u|² = 1/2. -/
@[blueprint "thm:rh-fillm8-brandtcert-ihara-rh"]
theorem ihara_rh (hg : c.Good q) (r : RamCert n) (hr : r.Good c) (v : Fin n → ℝ) (lam : ℝ)
    (hv : (Matrix.of c.B).map (Int.cast : ℤ → ℝ) *ᵥ v = lam • v)
    (hperp : (fun i => (c.mass i : ℝ)) ⬝ᵥ v = 0) (hne : v ≠ 0) (u : ℂ)
    (hu : (2 : ℂ) * u ^ 2 - lam * u + 1 = 0) : ‖u‖ ^ 2 = 1 / 2 := by p2m_exact_reverting @P2MW.S_RH_FillM8_BrandtCert_ihara_rh.solution

end

end RH.FillM8.BrandtCert
