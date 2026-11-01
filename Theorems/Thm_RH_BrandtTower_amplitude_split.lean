-- GENERATED statement from intake/raw/plans_2026-10-31/ricci/BrandtFixedOdd.lean@3fae58e (namespace RH.BrandtTower) :: RH.BrandtTower.amplitude_split
-- (intake copy intake/raw/plans_2026-10-31/ricci/BrandtFixedOdd.lean; laid out at the pin as module Plans.Oct31.BrandtFixedOdd = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit17 (Stage 2 spans; namespaces `CFSG` -> `RH.CFSG`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_BrandtTower_amplitude_split
import Definitions.Def_RH_BrandtTower_Metric
import Definitions.Def_RH_BrandtTower_Tower
import Mathlib.Algebra.Notation.Pi.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Defs

namespace RH.BrandtTower

section
open Matrix
variable {p : ℕ} (B : BrandtTower p)

/-- **Born–Gross weights split by the flip.** Write a CM vector `P = Pe + Po` (`T p Pe = Pe`, `T p Po = -Po`; at the
three CM(−108) points `T p` acts as a reflection in `S₃`, H78). For a form `f` with `T p f = ±f`, the amplitude
`⟨P, f⟩`, whose square over `‖f‖²` is the Gross–Waldspurger weight `w_f` of `CMWindow.Level`, comes only from the part
of the same parity: ε = +1 forms see only `Pe`, ε = −1 forms only `Po`. -/
@[blueprint "thm:rh-brandttower-amplitude-split"]
theorem amplitude_split {Pe Po f : Fin B.H → ℂ} (he : B.T p *ᵥ Pe = Pe) (ho : B.T p *ᵥ Po = -Po) :
    (B.T p *ᵥ f = f → B.ip (Pe + Po) f = B.ip Pe f) ∧
    (B.T p *ᵥ f = -f → B.ip (Pe + Po) f = B.ip Po f) := by p2m_exact_reverting @P2MW.S_RH_BrandtTower_amplitude_split.solution

end

end RH.BrandtTower
