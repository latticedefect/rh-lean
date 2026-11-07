-- GENERATED statement from intake/raw/plans_2026-11-07/zq_switch/RungMagic.lean@1241520b (whole file; commit 1241520b, each rung of widen_core as one pointwise certificate for the kernel) :: RH.ZQSwitch.Rung.Kx_succ
-- (intake copy intake/raw/plans_2026-11-07/zq_switch/RungMagic.lean; laid out at the pin as module Plans.Nov07.RungMagic = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit46 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_ZQSwitch_Rung_Kx_succ
import Definitions.Def_RH_Lattice_WeilCohnElkies
import Mathlib.Algebra.Group.Defs
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.NumberTheory.ArithmeticFunction.Defs
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt

namespace RH.ZQSwitch.Rung

section
open MeasureTheory RH.Hammer.WeilCohnElkies

/-- Passing from level `n` to `n + 1`, the kernel loses exactly the new prime's term: `K_{n+1}(τ) = K_n(τ) − 2Λ(n+1)/√(n+1) · cos(τ log(n+1))`. Proof path: riemannHypothesis_of_widen_core (through widen_core) — the level-(n+1) kernel is the level-n kernel minus the new prime's cosine, so a rung needs a certificate for the old kernel only. -/
@[blueprint "thm:rh-zqswitch-rung-kx-succ"]
theorem Kx_succ (n : ℕ) (τ : ℝ) :
    Kx ((n : ℝ) + 1) τ = Kx (n : ℝ) τ -
      2 * (ArithmeticFunction.vonMangoldt (n + 1) / Real.sqrt ((n + 1 : ℕ) : ℝ) * Real.cos (τ * Real.log ((n + 1 : ℕ) : ℝ))) := by p2m_exact_reverting @P2MW.S_RH_ZQSwitch_Rung_Kx_succ.solution

end

end RH.ZQSwitch.Rung
